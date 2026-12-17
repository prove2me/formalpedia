-- Prove2me | solution 1 for ResidualReplay.chunk013
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T17:35:03.900753+00:00
-- url     : https://prove2.me/submissions/e5f10351-7748-470e-9547-f25b2cc72ed9

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r60557 : OptReplay.Span certDb 60557 60558 :=
  OptReplay.advanceRup certDb 60557 [(1169,79), (1172,55), (7312,310), (56428,375), (7342,118), (6481,111), (40667,103), (7321,512)] (by decide +kernel)
private theorem r60558 : OptReplay.Span certDb 60558 60559 :=
  OptReplay.advanceRup certDb 60558 [(56081,127), (56005,39), (46573,103), (1089,23), (6526,63), (37284,31), (1234,148), (23457,79), (52121,512)] (by decide +kernel)
private theorem r60559 : OptReplay.Span certDb 60559 60560 :=
  OptReplay.advanceRup certDb 60559 [(36206,118), (37406,512)] (by decide +kernel)
private theorem r60560 : OptReplay.Span certDb 60560 60561 :=
  OptReplay.advanceRup certDb 60560 [(682,279), (31869,351), (13954,366), (23632,512)] (by decide +kernel)
private theorem r60561 : OptReplay.Span certDb 60561 60562 :=
  OptReplay.advanceRup certDb 60561 [(56627,303), (46559,111), (26696,63), (7339,366), (13979,382), (32375,271), (38708,512)] (by decide +kernel)
private theorem r60562 : OptReplay.Span certDb 60562 60563 :=
  OptReplay.advanceRup certDb 60562 [(55859,3), (59090,123), (7270,26), (37271,106), (1248,460), (46127,445), (32717,428), (41816,50), (58887,512)] (by decide +kernel)
private theorem r60563 : OptReplay.Span certDb 60563 60564 :=
  OptReplay.advanceRup certDb 60563 [(55859,3), (59090,123), (7270,26), (50363,75), (37271,106), (60562,501), (1263,114), (56010,11), (34501,59), (1100,51), (38485,91), (58942,512)] (by decide +kernel)
private theorem r60564 : OptReplay.Span certDb 60564 60565 :=
  OptReplay.advanceRup certDb 60564 [(49959,143), (57328,159), (57972,167), (7377,152), (7381,160), (1041,129), (6209,169), (13994,512)] (by decide +kernel)
private theorem r60565 : OptReplay.Span certDb 60565 60566 :=
  OptReplay.advanceRup certDb 60565 [(45557,271), (24432,359), (7278,14), (7336,102), (56123,512)] (by decide +kernel)
private theorem r60566 : OptReplay.Span certDb 60566 60567 :=
  OptReplay.advanceRup certDb 60566 [(46573,103), (7336,358), (48031,303), (56555,287), (7305,46), (57089,375), (6531,119), (7342,512)] (by decide +kernel)
private theorem r60567 : OptReplay.Span certDb 60567 60568 :=
  OptReplay.advanceRup certDb 60567 [(24431,359), (682,279), (56487,351), (42398,271), (7336,102), (23632,367), (7278,14), (44587,111), (1081,119), (6903,23), (16573,512)] (by decide +kernel)
private theorem r60568 : OptReplay.Span certDb 60568 60569 :=
  OptReplay.advanceRup certDb 60568 [(7568,460), (46861,444), (55978,437), (260,469), (39811,500), (1949,405), (25282,388), (57708,413), (1233,18), (48762,106), (60403,512)] (by decide +kernel)
private theorem r60569 : OptReplay.Span certDb 60569 60570 :=
  OptReplay.advanceRup certDb 60569 [(27415,427), (1242,428), (23572,437), (33874,421), (45655,442), (59030,403), (21868,507), (21382,482), (42901,500), (59217,445), (36060,405), (55968,461), (25932,397), (24895,115), (49791,469), (1233,18), (31307,475), (23351,499), (49100,83), (49101,34), (1254,90), (25667,26), (58714,512)] (by decide +kernel)
private theorem r60570 : OptReplay.Span certDb 60570 60571 :=
  OptReplay.advanceRup certDb 60570 [(36550,405), (35385,437), (25396,445), (36796,485), (56119,397), (1233,18), (49126,122), (49101,34), (57565,500), (57350,421), (53715,512)] (by decide +kernel)
private theorem r60571 : OptReplay.Span certDb 60571 60572 :=
  OptReplay.advanceRup certDb 60571 [(41890,91), (35862,107), (1254,474), (52776,512)] (by decide +kernel)
private theorem r60572 : OptReplay.Span certDb 60572 60573 :=
  OptReplay.advanceRup certDb 60572 [(1233,404), (54898,389), (41778,469), (57037,501), (7572,512)] (by decide +kernel)
private theorem r60573 : OptReplay.Span certDb 60573 60574 :=
  OptReplay.advanceRup certDb 60573 [(55959,11), (49005,35), (59030,403), (48803,394), (27415,427), (52202,67), (56918,75), (1072,83), (1074,59), (21828,51), (1066,107), (41885,98), (1061,115), (25389,499), (52776,475), (1067,27), (1263,500), (27475,418), (2599,459), (58542,512)] (by decide +kernel)
private theorem r60574 : OptReplay.Span certDb 60574 60575 :=
  OptReplay.advanceRup certDb 60574 [(59030,403), (48803,394), (27415,427), (2599,459), (58541,66), (58542,74), (1158,512)] (by decide +kernel)
private theorem r60575 : OptReplay.Span certDb 60575 60576 :=
  OptReplay.advanceRup certDb 60575 [(21868,507), (21382,482), (45655,442), (59030,403), (23351,499), (28625,27), (56646,459), (46484,512)] (by decide +kernel)
private theorem r60576 : OptReplay.Span certDb 60576 60577 :=
  OptReplay.advanceRup certDb 60576 [(45655,442), (59030,403), (21868,507), (21382,482), (27415,427), (34747,459), (52776,106), (2334,491), (37742,512)] (by decide +kernel)
private theorem r60577 : OptReplay.Span certDb 60577 60578 :=
  OptReplay.advanceRup certDb 60577 [(45655,442), (21868,507), (56972,459), (59030,403), (1233,404), (21382,482), (48803,394), (27415,427), (45649,451), (2590,419), (103,499), (52776,106), (2334,491), (57142,493), (38855,59), (1120,75), (1126,11), (45050,82), (1248,460), (37741,428), (28038,509), (56977,444), (18056,91), (18022,512)] (by decide +kernel)
private theorem r60578 : OptReplay.Span certDb 60578 60579 :=
  OptReplay.advanceRup certDb 60578 [(571,307), (567,331), (7491,512)] (by decide +kernel)
private theorem r60579 : OptReplay.Span certDb 60579 60580 :=
  OptReplay.advanceRup certDb 60579 [(20122,342), (23767,512)] (by decide +kernel)
private theorem r60580 : OptReplay.Span certDb 60580 60581 :=
  OptReplay.advanceRup certDb 60580 [(7333,350), (32420,327), (3300,383), (45048,310), (7345,126), (60542,118), (1046,512)] (by decide +kernel)
private theorem r60581 : OptReplay.Span certDb 60581 60582 :=
  OptReplay.advanceRup certDb 60581 [(46560,15), (55943,79), (1047,119), (7324,334), (34280,512)] (by decide +kernel)
private theorem r60582 : OptReplay.Span certDb 60582 60583 :=
  OptReplay.advanceRup certDb 60582 [(755,279), (7336,102), (60580,94), (46560,15), (48310,22), (41374,39), (7271,46), (60581,127), (7345,382), (48210,310), (3261,367), (53583,86), (60529,512)] (by decide +kernel)
private theorem r60583 : OptReplay.Span certDb 60583 60584 :=
  OptReplay.advanceRup certDb 60583 [(739,295), (60582,358), (44102,311), (383,383), (45048,351), (7345,126), (7333,94), (42663,71), (35024,63), (13969,512)] (by decide +kernel)
private theorem r60584 : OptReplay.Span certDb 60584 60585 :=
  OptReplay.advanceRup certDb 60584 [(7278,14), (7345,126), (48146,47), (13942,294), (32082,335), (590,319), (7324,78), (53847,512)] (by decide +kernel)
private theorem r60585 : OptReplay.Span certDb 60585 60586 :=
  OptReplay.advanceRup certDb 60585 [(49928,175), (50442,151), (7391,168), (7370,144), (6200,512)] (by decide +kernel)
private theorem r60586 : OptReplay.Span certDb 60586 60587 :=
  OptReplay.advanceRup certDb 60586 [(42552,23), (36206,118), (60516,87), (49852,207), (57403,247), (54797,150), (58036,175), (50442,215), (41269,512)] (by decide +kernel)
private theorem r60587 : OptReplay.Span certDb 60587 60588 :=
  OptReplay.advanceRup certDb 60587 [(973,169), (7391,174), (52059,255), (808,249), (7435,232), (16710,184), (39271,512)] (by decide +kernel)
private theorem r60588 : OptReplay.Span certDb 60588 60589 :=
  OptReplay.advanceRup certDb 60588 [(729,303), (587,335), (3300,383), (41997,343), (7324,78), (7345,126), (31850,87), (16611,54), (32013,512)] (by decide +kernel)
private theorem r60589 : OptReplay.Span certDb 60589 60590 :=
  OptReplay.advanceRup certDb 60589 [(812,249), (39282,233), (7443,254), (7435,238), (49275,206), (59706,512)] (by decide +kernel)
private theorem r60590 : OptReplay.Span certDb 60590 60591 :=
  OptReplay.advanceRup certDb 60590 [(45534,319), (32220,335), (3261,367), (7315,62), (7324,78), (13983,126), (6316,512)] (by decide +kernel)
private theorem r60591 : OptReplay.Span certDb 60591 60592 :=
  OptReplay.advanceRup certDb 60591 [(739,295), (60588,351), (60590,383), (7345,126), (41704,327), (55984,31), (7487,318), (34704,311), (7312,54), (47092,103), (45736,70), (56006,39), (7336,358), (46466,342), (34123,375), (4523,335), (16593,118), (7324,78), (57178,512)] (by decide +kernel)
private theorem r60592 : OptReplay.Span certDb 60592 60593 :=
  OptReplay.advanceRup certDb 60592 [(7345,126), (47092,55), (1046,119), (7312,310), (25950,342), (27463,350), (4747,512)] (by decide +kernel)
private theorem r60593 : OptReplay.Span certDb 60593 60594 :=
  OptReplay.advanceRup certDb 60593 [(50478,51), (60591,271), (13942,294), (681,327), (45733,111), (554,359), (7336,102), (48877,71), (60592,382), (3297,351), (24506,367), (3332,319), (27463,311), (13983,126), (16622,78), (7315,62), (48795,512)] (by decide +kernel)
private theorem r60594 : OptReplay.Span certDb 60594 60595 :=
  OptReplay.advanceRup certDb 60594 [(48146,15), (56460,103), (55943,79), (1051,111), (51036,71), (7321,512)] (by decide +kernel)
private theorem r60595 : OptReplay.Span certDb 60595 60596 :=
  OptReplay.advanceRup certDb 60595 [(23486,78), (38397,512)] (by decide +kernel)
private theorem r60596 : OptReplay.Span certDb 60596 60597 :=
  OptReplay.advanceRup certDb 60596 [(22399,507), (21382,482), (21383,442), (45649,451), (21381,466), (49454,98), (49463,512)] (by decide +kernel)
private theorem r60597 : OptReplay.Span certDb 60597 60598 :=
  OptReplay.advanceRup certDb 60597 [(45746,71), (56089,103), (56058,94), (49400,110), (7319,326), (60566,55), (7014,31), (57034,512)] (by decide +kernel)
private theorem r60598 : OptReplay.Span certDb 60598 60599 :=
  OptReplay.advanceRup certDb 60598 [(7336,358), (24431,327), (46466,342), (13985,366), (4182,512)] (by decide +kernel)
private theorem r60599 : OptReplay.Span certDb 60599 60600 :=
  OptReplay.advanceRup certDb 60599 [(7267,262), (54501,287), (44102,359), (13946,512)] (by decide +kernel)
private theorem r60600 : OptReplay.Span certDb 60600 60601 :=
  OptReplay.advanceRup certDb 60600 [(58576,75), (45560,512)] (by decide +kernel)
private theorem r60601 : OptReplay.Span certDb 60601 60602 :=
  OptReplay.advanceRup certDb 60601 [(42398,310), (32420,351), (44966,319), (40745,335), (7333,94), (7315,62), (7324,78), (6856,512)] (by decide +kernel)
private theorem r60602 : OptReplay.Span certDb 60602 60603 :=
  OptReplay.advanceRup certDb 60602 [(48877,15), (34982,63), (56082,55), (44590,311), (7312,512)] (by decide +kernel)
private theorem r60603 : OptReplay.Span certDb 60603 60604 :=
  OptReplay.advanceRup certDb 60603 [(56861,51), (60513,512)] (by decide +kernel)
private theorem r60604 : OptReplay.Span certDb 60604 60605 :=
  OptReplay.advanceRup certDb 60604 [(45655,467), (1251,468), (20467,123), (17904,115), (50455,35), (1263,500), (1239,420), (41450,445), (24221,477), (50128,493), (56140,512)] (by decide +kernel)
private theorem r60605 : OptReplay.Span certDb 60605 60606 :=
  OptReplay.advanceRup certDb 60605 [(7329,122), (7297,50), (58923,512)] (by decide +kernel)
private theorem r60606 : OptReplay.Span certDb 60606 60607 :=
  OptReplay.advanceRup certDb 60606 [(35847,11), (22389,507), (45649,451), (60605,114), (52259,74), (34689,27), (23658,58), (34514,50), (6818,512)] (by decide +kernel)
private theorem r60607 : OptReplay.Span certDb 60607 60608 :=
  OptReplay.advanceRup certDb 60607 [(60606,34), (48855,115), (50455,122), (1263,500), (56066,18), (1065,59), (57280,512)] (by decide +kernel)
private theorem r60608 : OptReplay.Span certDb 60608 60609 :=
  OptReplay.advanceRup certDb 60608 [(45655,467), (1251,468), (47734,509), (1263,500), (7329,122), (59088,3), (27224,477), (56873,18), (50128,493), (57007,461), (57742,444), (37540,512)] (by decide +kernel)
private theorem r60609 : OptReplay.Span certDb 60609 60610 :=
  OptReplay.advanceRup certDb 60609 [(7345,382), (48255,270), (3300,512)] (by decide +kernel)
private theorem r60610 : OptReplay.Span certDb 60610 60611 :=
  OptReplay.advanceRup certDb 60610 [(46560,15), (1047,119), (42005,55), (7278,270), (46509,311), (7312,512)] (by decide +kernel)
private theorem r60611 : OptReplay.Span certDb 60611 60612 :=
  OptReplay.advanceRup certDb 60611 [(1252,214), (50442,151), (57936,207), (55137,191), (7424,244), (57999,204), (1246,188), (46499,512)] (by decide +kernel)
private theorem r60612 : OptReplay.Span certDb 60612 60613 :=
  OptReplay.advanceRup certDb 60612 [(58273,126), (48877,71), (42033,23), (7272,512)] (by decide +kernel)
private theorem r60613 : OptReplay.Span certDb 60613 60614 :=
  OptReplay.advanceRup certDb 60613 [(58273,126), (60612,103), (7336,358), (4512,335), (4517,319), (7324,78), (7315,62), (6316,512)] (by decide +kernel)
private theorem r60614 : OptReplay.Span certDb 60614 60615 :=
  OptReplay.advanceRup certDb 60614 [(38692,335), (584,343), (589,295), (58467,119), (13990,382), (33723,287), (38708,311), (32529,512)] (by decide +kernel)
private theorem r60615 : OptReplay.Span certDb 60615 60616 :=
  OptReplay.advanceRup certDb 60615 [(60614,327), (7319,70), (48877,103), (37347,111), (38791,87), (46556,126), (7336,358), (50255,47), (7305,302), (13942,294), (699,319), (3295,383), (4519,287), (56263,367), (56354,343), (16607,62), (32008,512)] (by decide +kernel)
private theorem r60616 : OptReplay.Span certDb 60616 60617 :=
  OptReplay.advanceRup certDb 60616 [(7333,350), (48877,103), (38699,39), (38791,87), (46556,126), (57112,54), (21728,383), (50255,47), (22897,327), (7305,302), (512,367), (46557,343), (13985,78), (32013,512)] (by decide +kernel)
private theorem r60617 : OptReplay.Span certDb 60617 60618 :=
  OptReplay.advanceRup certDb 60617 [(7333,350), (593,287), (7504,362), (37808,67), (58652,74), (1189,43), (1190,27), (60616,71), (7319,326), (46561,310), (22897,382), (39422,359), (3292,303), (21728,102), (13946,126), (7305,46), (56460,512)] (by decide +kernel)
private theorem r60618 : OptReplay.Span certDb 60618 60619 :=
  OptReplay.advanceRup certDb 60618 [(58923,123), (60605,114), (7270,26), (23550,75), (34522,512)] (by decide +kernel)
private theorem r60619 : OptReplay.Span certDb 60619 60620 :=
  OptReplay.advanceRup certDb 60619 [(651,307), (55960,371), (7481,290), (56228,379), (653,259), (43029,315), (5039,267), (52199,299), (57591,282), (4852,347), (24629,323), (37808,67), (60617,106), (58739,512)] (by decide +kernel)
private theorem r60620 : OptReplay.Span certDb 60620 60621 :=
  OptReplay.advanceRup certDb 60620 [(48330,19), (651,307), (55960,371), (7481,290), (56228,379), (5039,267), (4852,347), (43029,315), (24629,323), (653,259), (60619,3), (7267,262), (57150,107), (23551,59), (23550,75), (60583,512)] (by decide +kernel)
private theorem r60621 : OptReplay.Span certDb 60621 60622 :=
  OptReplay.advanceRup certDb 60621 [(58923,123), (60605,114), (7267,262), (23551,59), (23550,75), (58456,31), (60613,86), (60584,382), (46436,62), (391,303), (3297,295), (56495,310), (56504,102), (51079,46), (3322,335), (56329,79), (7324,512)] (by decide +kernel)
private theorem r60622 : OptReplay.Span certDb 60622 60623 :=
  OptReplay.advanceRup certDb 60622 [(651,307), (55960,371), (7481,290), (4852,347), (7333,350), (58923,123), (60605,114), (56228,379), (5039,267), (52199,299), (43029,315), (24629,323), (653,259), (60620,271), (60621,2), (37808,67), (58652,74), (58739,107), (60615,42), (1189,512)] (by decide +kernel)
private theorem r60623 : OptReplay.Span certDb 60623 60624 :=
  OptReplay.advanceRup certDb 60623 [(60609,126), (729,303), (60594,47), (7305,512)] (by decide +kernel)
private theorem r60624 : OptReplay.Span certDb 60624 60625 :=
  OptReplay.advanceRup certDb 60624 [(51036,71), (56041,119), (7319,326), (13954,278), (46257,512)] (by decide +kernel)
private theorem r60625 : OptReplay.Span certDb 60625 60626 :=
  OptReplay.advanceRup certDb 60625 [(593,287), (7345,382), (13946,358), (39423,512)] (by decide +kernel)
private theorem r60626 : OptReplay.Span certDb 60626 60627 :=
  OptReplay.advanceRup certDb 60626 [(7278,270), (60605,114), (48330,19), (58923,123), (37808,67), (58652,74), (58739,107), (1189,43), (1190,27), (60623,263), (38967,367), (60625,126), (60594,47), (60624,39), (7271,512)] (by decide +kernel)
private theorem r60627 : OptReplay.Span certDb 60627 60628 :=
  OptReplay.advanceRup certDb 60627 [(60605,114), (48330,19), (58923,123), (651,307), (55960,371), (7481,290), (56228,379), (5039,267), (4852,347), (52199,299), (43029,315), (24629,323), (653,259), (7333,350), (60622,15), (7278,270), (60626,3), (7267,262), (57150,107), (23551,59), (23550,75), (60583,512)] (by decide +kernel)
private theorem r60628 : OptReplay.Span certDb 60628 60629 :=
  OptReplay.advanceRup certDb 60628 [(56666,2), (56708,67), (55859,83), (58739,512)] (by decide +kernel)
private theorem r60629 : OptReplay.Span certDb 60629 60630 :=
  OptReplay.advanceRup certDb 60629 [(7333,350), (7319,326), (46561,310), (32420,263), (22897,382), (46257,279), (38856,359), (38967,367), (58595,87), (7286,22), (7336,102), (32408,38), (42033,15), (60624,512)] (by decide +kernel)
private theorem r60630 : OptReplay.Span certDb 60630 60631 :=
  OptReplay.advanceRup certDb 60630 [(58652,74), (1190,27), (37808,67), (7512,338), (58923,123), (56620,19), (60628,107), (7279,114), (1100,83), (38061,99), (7333,350), (60627,275), (60625,126), (60629,70), (51036,14), (56060,39), (47681,103), (38353,87), (59699,23), (7336,358), (7286,278), (39422,311), (755,263), (46257,327), (59692,319), (38059,302), (41939,342), (26875,512)] (by decide +kernel)
private theorem r60631 : OptReplay.Span certDb 60631 60632 :=
  OptReplay.advanceRup certDb 60631 [(7279,114), (34245,507), (21382,482), (45649,451), (21381,466), (21383,442), (34467,418), (2342,512)] (by decide +kernel)
private theorem r60632 : OptReplay.Span certDb 60632 60633 :=
  OptReplay.advanceRup certDb 60632 [(45649,451), (7541,458), (42488,512)] (by decide +kernel)
private theorem r60633 : OptReplay.Span certDb 60633 60634 :=
  OptReplay.advanceRup certDb 60633 [(972,145), (47529,161), (971,169), (39802,233), (14026,246), (7381,166), (7391,174), (54337,512)] (by decide +kernel)
private theorem r60634 : OptReplay.Span certDb 60634 60635 :=
  OptReplay.advanceRup certDb 60634 [(52059,255), (6193,199), (7443,248), (7409,192), (5515,512)] (by decide +kernel)
private theorem r60635 : OptReplay.Span certDb 60635 60636 :=
  OptReplay.advanceRup certDb 60635 [(7381,166), (49326,224), (60634,175), (41269,206), (7391,168), (56054,199), (6020,193), (7409,512)] (by decide +kernel)
private theorem r60636 : OptReplay.Span certDb 60636 60637 :=
  OptReplay.advanceRup certDb 60636 [(57333,192), (53884,512)] (by decide +kernel)
private theorem r60637 : OptReplay.Span certDb 60637 60638 :=
  OptReplay.advanceRup certDb 60637 [(3732,297), (3629,369), (51658,512)] (by decide +kernel)
private theorem r60638 : OptReplay.Span certDb 60638 60639 :=
  OptReplay.advanceRup certDb 60638 [(19512,318), (3800,512)] (by decide +kernel)
private theorem r60639 : OptReplay.Span certDb 60639 60640 :=
  OptReplay.advanceRup certDb 60639 [(3801,311), (38226,512)] (by decide +kernel)
private theorem r60640 : OptReplay.Span certDb 60640 60641 :=
  OptReplay.advanceRup certDb 60640 [(34723,465), (59,489), (35701,385), (7510,338), (7520,362), (21378,258), (4390,512)] (by decide +kernel)
private theorem r60641 : OptReplay.Span certDb 60641 60642 :=
  OptReplay.advanceRup certDb 60641 [(649,323), (4390,363), (7504,512)] (by decide +kernel)
private theorem r60642 : OptReplay.Span certDb 60642 60643 :=
  OptReplay.advanceRup certDb 60642 [(32147,400), (2411,489), (40238,512)] (by decide +kernel)
private theorem r60643 : OptReplay.Span certDb 60643 60644 :=
  OptReplay.advanceRup certDb 60643 [(807,209), (801,233), (48394,192), (7361,136), (14026,142), (40368,161), (5522,225), (56928,217), (7381,166), (7431,230), (45603,153), (57239,190), (7377,158), (56115,512)] (by decide +kernel)
private theorem r60644 : OptReplay.Span certDb 60644 60645 :=
  OptReplay.advanceRup certDb 60644 [(40368,161), (6200,177), (969,209), (7381,166), (39429,224), (35920,230), (7420,214), (5522,249), (5929,223), (45001,255), (39025,512)] (by decide +kernel)
private theorem r60645 : OptReplay.Span certDb 60645 60646 :=
  OptReplay.advanceRup certDb 60645 [(58072,150), (951,512)] (by decide +kernel)
private theorem r60646 : OptReplay.Span certDb 60646 60647 :=
  OptReplay.advanceRup certDb 60646 [(56137,207), (56133,191), (41269,214), (60645,512)] (by decide +kernel)
private theorem r60647 : OptReplay.Span certDb 60647 60648 :=
  OptReplay.advanceRup certDb 60647 [(45001,255), (60643,249), (7443,512)] (by decide +kernel)
private theorem r60648 : OptReplay.Span certDb 60648 60649 :=
  OptReplay.advanceRup certDb 60648 [(40368,161), (22272,359), (52114,343), (377,383), (3805,287), (43837,367), (45590,295), (60644,145), (60647,215), (48823,143), (7420,208), (14026,232), (40766,512)] (by decide +kernel)
private theorem r60649 : OptReplay.Span certDb 60649 60650 :=
  OptReplay.advanceRup certDb 60649 [(48823,143), (7420,208), (41285,150), (7360,136), (971,177), (60635,512)] (by decide +kernel)
private theorem r60650 : OptReplay.Span certDb 60650 60651 :=
  OptReplay.advanceRup certDb 60650 [(3805,287), (22272,359), (60639,303), (7391,168), (52114,343), (454,271), (377,383), (31869,327), (60646,199), (7409,192), (40368,161), (60648,310), (40019,366), (457,295), (3758,319), (7381,166), (19516,335), (60649,214), (45001,255), (7443,248), (809,185), (5549,201), (7405,190), (7416,206), (6101,512)] (by decide +kernel)
private theorem r60651 : OptReplay.Span certDb 60651 60652 :=
  OptReplay.advanceRup certDb 60651 [(45001,255), (49021,199), (7443,248), (7409,192), (5522,225), (40368,161), (7382,176), (7431,230), (56939,153), (56084,159), (7377,512)] (by decide +kernel)
private theorem r60652 : OptReplay.Span certDb 60652 60653 :=
  OptReplay.advanceRup certDb 60652 [(3805,287), (22272,359), (60639,303), (7391,168), (52114,343), (454,271), (377,383), (31869,327), (60650,246), (60651,215), (48823,143), (7420,208), (41269,206), (41292,166), (5625,159), (56054,199), (7377,152), (37444,512)] (by decide +kernel)
private theorem r60653 : OptReplay.Span certDb 60653 60654 :=
  OptReplay.advanceRup certDb 60653 [(48823,143), (7420,208), (7360,136), (35474,185), (40155,512)] (by decide +kernel)
private theorem r60654 : OptReplay.Span certDb 60654 60655 :=
  OptReplay.advanceRup certDb 60654 [(797,217), (40725,207), (49021,199), (7409,192), (5522,225), (5549,201), (49349,137), (7431,230), (7416,334), (7362,152), (817,167), (32082,295), (5560,161), (7381,512)] (by decide +kernel)
private theorem r60655 : OptReplay.Span certDb 60655 60656 :=
  OptReplay.advanceRup certDb 60655 [(7431,230), (377,383), (31869,327), (7416,334), (23497,318), (32082,295), (4759,311), (7381,166), (43837,367), (57239,190), (16722,238), (5785,512)] (by decide +kernel)
private theorem r60656 : OptReplay.Span certDb 60656 60657 :=
  OptReplay.advanceRup certDb 60656 [(3805,287), (22272,359), (60639,303), (52114,343), (454,271), (377,383), (31869,327), (7391,168), (60652,240), (60653,214), (45001,255), (7443,248), (795,233), (797,217), (60654,247), (796,225), (60646,199), (7431,230), (7409,192), (49349,137), (5549,201), (7360,142), (53553,177), (7362,152), (5560,161), (60655,206), (5939,167), (14049,310), (7381,294), (457,512)] (by decide +kernel)
private theorem r60657 : OptReplay.Span certDb 60657 60658 :=
  OptReplay.advanceRup certDb 60657 [(52114,343), (7420,208), (25752,265), (454,271), (7360,136), (3805,287), (31869,327), (42072,321), (7409,192), (37444,153), (969,145), (53884,176), (7377,158), (39802,233), (6136,185), (40029,191), (14026,366), (7405,318), (43837,310), (3758,512)] (by decide +kernel)
private theorem r60658 : OptReplay.Span certDb 60658 60659 :=
  OptReplay.advanceRup certDb 60658 [(377,383), (35985,377), (7443,248), (25752,265), (454,271), (7360,136), (52114,343), (7420,208), (47422,161), (47295,201), (7425,222), (60657,198), (56137,207), (921,167), (7416,334), (7381,294), (32082,512)] (by decide +kernel)
private theorem r60659 : OptReplay.Span certDb 60659 60660 :=
  OptReplay.advanceRup certDb 60659 [(25752,265), (42072,321), (35985,377), (377,383), (454,271), (52114,343), (60656,174), (52059,255), (48822,143), (49928,215), (7443,248), (7360,136), (7420,208), (47422,161), (60658,246), (54337,167), (7381,294), (32082,335), (56414,512)] (by decide +kernel)
private theorem r60660 : OptReplay.Span certDb 60660 60661 :=
  OptReplay.advanceRup certDb 60660 [(47012,213), (50237,173), (45968,512)] (by decide +kernel)
private theorem r60661 : OptReplay.Span certDb 60661 60662 :=
  OptReplay.advanceRup certDb 60661 [(56761,102), (44284,111), (1170,87), (47681,127), (34982,63), (6510,119), (47975,512)] (by decide +kernel)
private theorem r60662 : OptReplay.Span certDb 60662 60663 :=
  OptReplay.advanceRup certDb 60662 [(47012,149), (1234,22), (56761,102), (56022,87), (46165,111), (60661,71), (49480,7), (7328,82), (60612,15), (7319,66), (31433,123), (56094,11), (1157,91), (56095,26), (53869,75), (31686,59), (42777,19), (49157,99), (13987,362), (51045,371), (535,275), (44594,379), (51186,259), (7451,512)] (by decide +kernel)
private theorem r60663 : OptReplay.Span certDb 60663 60664 :=
  OptReplay.advanceRup certDb 60663 [(57245,245), (1008,189), (1025,141), (1246,62), (46003,512)] (by decide +kernel)
private theorem r60664 : OptReplay.Span certDb 60664 60665 :=
  OptReplay.advanceRup certDb 60664 [(1240,38), (57198,79), (1234,148), (60546,157), (56004,223), (1246,62), (1152,95), (1255,220), (37432,181), (57659,119), (7400,436), (47491,453), (7408,196), (56804,245), (58056,512)] (by decide +kernel)
private theorem r60665 : OptReplay.Span certDb 60665 60666 :=
  OptReplay.advanceRup certDb 60665 [(279,433), (281,385), (1252,86), (46155,23), (45968,172), (1234,148), (50237,133), (60546,157), (7346,388), (45711,421), (60663,165), (7380,416), (2959,449), (60664,188), (56615,197), (1004,181), (7408,452), (7400,436), (47491,512)] (by decide +kernel)
private theorem r60666 : OptReplay.Span certDb 60666 60667 :=
  OptReplay.advanceRup certDb 60666 [(933,221), (1005,181), (46177,509), (7400,436), (27357,405), (47491,453), (7369,400), (7408,448), (277,512)] (by decide +kernel)
private theorem r60667 : OptReplay.Span certDb 60667 60668 :=
  OptReplay.advanceRup certDb 60667 [(43519,158), (56004,223), (46163,231), (281,385), (276,457), (279,433), (60665,212), (47012,149), (1234,22), (56761,102), (56022,87), (46165,111), (46154,173), (49480,7), (60612,15), (1261,236), (45965,229), (50839,39), (45969,94), (7271,46), (1240,164), (36035,205), (57405,197), (57126,156), (7415,460), (54884,133), (7346,388), (60666,189), (1246,62), (57730,79), (56231,127), (39588,31), (37031,119), (57949,221), (36058,244), (835,181), (46177,509), (7400,436), (27357,405), (47491,453), (7369,400), (7408,448), (277,512)] (by decide +kernel)
private theorem r60668 : OptReplay.Span certDb 60668 60669 :=
  OptReplay.advanceRup certDb 60668 [(47012,149), (1234,22), (56761,102), (49480,7), (56022,87), (60612,15), (56416,343), (7328,82), (60661,71), (46165,111), (46240,11), (1178,75), (23629,59), (1072,123), (7278,266), (7324,330), (7345,378), (60662,322), (674,283), (3586,315), (527,363), (5146,291), (3481,371), (54479,19), (7291,26), (32520,114), (23676,275), (46254,91), (57171,107), (16569,512)] (by decide +kernel)
private theorem r60669 : OptReplay.Span certDb 60669 60670 :=
  OptReplay.advanceRup certDb 60669 [(27415,427), (1242,428), (27317,451), (52913,482), (56043,405), (56424,403), (1233,512)] (by decide +kernel)
private theorem r60670 : OptReplay.Span certDb 60670 60671 :=
  OptReplay.advanceRup certDb 60670 [(27415,427), (27317,451), (21868,507), (1233,402), (7533,452), (46308,490), (56424,483), (19967,459), (56097,90), (59233,75), (50358,27), (59030,443), (45022,475), (52129,500), (100,499), (48926,512)] (by decide +kernel)
private theorem r60671 : OptReplay.Span certDb 60671 60672 :=
  OptReplay.advanceRup certDb 60671 [(55978,437), (56011,493), (1949,501), (39811,476), (218,453), (7400,432), (7408,448), (41735,512)] (by decide +kernel)
private theorem r60672 : OptReplay.Span certDb 60672 60673 :=
  OptReplay.advanceRup certDb 60672 [(47012,149), (1234,22), (46165,111), (1261,236), (46154,173), (45965,229), (57126,156), (54884,133), (57405,197), (46163,231), (56761,102), (56004,223), (45969,94), (36035,205), (49480,7), (56022,87), (60612,15), (50839,39), (7271,46), (56416,343), (7328,82), (27415,427), (43519,158), (1246,62), (57730,79), (56231,127), (39588,31), (37031,119), (57949,221), (36058,244), (835,181), (60668,43), (49100,19), (1242,428), (60669,389), (7346,384), (44145,469), (60670,404), (40157,421), (60671,461), (7415,456), (56147,481), (295,433), (14037,500), (7400,436), (34702,509), (43684,512)] (by decide +kernel)
private theorem r60673 : OptReplay.Span certDb 60673 60674 :=
  OptReplay.advanceRup certDb 60673 [(27415,427), (1242,428), (60669,389), (7346,384), (44145,469), (60670,404), (40157,421), (60671,461), (7415,456), (56147,481), (295,433), (14037,500), (7400,436), (34702,509), (43684,512)] (by decide +kernel)
private theorem r60674 : OptReplay.Span certDb 60674 60675 :=
  OptReplay.advanceRup certDb 60674 [(7328,82), (60673,42), (1178,75), (1072,123), (7324,330), (7345,378), (24378,259), (54486,323), (13944,66), (54483,512)] (by decide +kernel)
private theorem r60675 : OptReplay.Span certDb 60675 60676 :=
  OptReplay.advanceRup certDb 60675 [(43519,158), (56004,223), (46163,231), (56416,343), (47012,149), (1234,22), (56761,102), (56022,87), (46165,111), (46154,173), (60661,71), (49480,7), (7328,82), (60612,15), (1261,236), (45965,229), (50839,39), (45969,94), (7271,46), (1240,164), (36035,205), (57405,197), (57126,156), (54884,133), (60672,188), (5651,245), (933,221), (48793,141), (1005,181), (53469,118), (44853,63), (1046,127), (57242,79), (1081,55), (33494,31), (60674,18), (56065,107), (41887,123), (44216,11), (41803,75), (7345,378), (7278,266), (7324,330), (54486,323), (60662,512)] (by decide +kernel)
private theorem r60676 : OptReplay.Span certDb 60676 60677 :=
  OptReplay.advanceRup certDb 60676 [(60516,7), (56781,103), (51505,512)] (by decide +kernel)
private theorem r60677 : OptReplay.Span certDb 60677 60678 :=
  OptReplay.advanceRup certDb 60677 [(56065,107), (41887,123), (41803,75), (42777,90), (55942,59), (7345,378), (7324,330), (1157,67), (7315,314), (7319,322), (3586,512)] (by decide +kernel)
private theorem r60678 : OptReplay.Span certDb 60678 60679 :=
  OptReplay.advanceRup certDb 60678 [(426,283), (48712,275), (27314,512)] (by decide +kernel)
private theorem r60679 : OptReplay.Span certDb 60679 60680 :=
  OptReplay.advanceRup certDb 60679 [(7380,420), (45711,389), (31435,429), (7346,384), (53568,392), (358,512)] (by decide +kernel)
private theorem r60680 : OptReplay.Span certDb 60680 60681 :=
  OptReplay.advanceRup certDb 60680 [(59,489), (35701,385), (7434,492), (7346,388), (44719,429), (55957,405), (51915,453), (14004,512)] (by decide +kernel)
private theorem r60681 : OptReplay.Span certDb 60681 60682 :=
  OptReplay.advanceRup certDb 60681 [(45711,421), (7380,416), (357,385), (345,433), (49451,457), (7400,436), (7415,460), (3036,405), (58065,512)] (by decide +kernel)
private theorem r60682 : OptReplay.Span certDb 60682 60683 :=
  OptReplay.advanceRup certDb 60682 [(7346,384), (357,417), (7380,420), (358,393), (13993,428), (60679,461), (341,437), (7415,456), (7400,432), (295,512)] (by decide +kernel)
private theorem r60683 : OptReplay.Span certDb 60683 60684 :=
  OptReplay.advanceRup certDb 60683 [(162,489), (295,433), (44134,449), (7434,492), (7400,436), (7408,452), (47535,512)] (by decide +kernel)
private theorem r60684 : OptReplay.Span certDb 60684 60685 :=
  OptReplay.advanceRup certDb 60684 [(23455,508), (52009,512)] (by decide +kernel)
private theorem r60685 : OptReplay.Span certDb 60685 60686 :=
  OptReplay.advanceRup certDb 60685 [(60683,457), (7415,460), (31435,429), (31451,397), (60684,437), (7400,432), (34023,449), (56509,497), (7408,452), (7438,500), (34711,445), (56998,512)] (by decide +kernel)
private theorem r60686 : OptReplay.Span certDb 60686 60687 :=
  OptReplay.advanceRup certDb 60686 [(50237,133), (60680,505), (60681,389), (7346,384), (357,417), (7380,420), (60682,140), (840,245), (60685,196), (55109,512)] (by decide +kernel)
private theorem r60687 : OptReplay.Span certDb 60687 60688 :=
  OptReplay.advanceRup certDb 60687 [(56416,343), (7420,208), (5515,193), (5516,177), (43519,158), (56004,223), (47295,201), (808,129), (798,241), (804,217), (807,169), (60667,465), (7510,466), (60675,213), (1252,86), (46155,23), (45968,172), (1234,148), (50237,133), (60546,157), (60663,165), (1240,38), (56098,55), (57198,79), (57313,71), (60676,95), (1255,220), (37432,181), (56105,253), (8886,30), (7355,228), (44785,103), (46591,110), (60333,237), (51981,47), (60686,204), (33861,245), (33565,141), (32423,62), (46003,512)] (by decide +kernel)
private theorem r60688 : OptReplay.Span certDb 60688 60689 :=
  OptReplay.advanceRup certDb 60688 [(56004,223), (1255,220), (43519,158), (33861,245), (33565,141), (32423,62), (46003,512)] (by decide +kernel)
private theorem r60689 : OptReplay.Span certDb 60689 60690 :=
  OptReplay.advanceRup certDb 60689 [(31435,429), (1242,42), (53568,392), (1074,123), (371,409), (34004,449), (7376,412), (7408,452), (35933,512)] (by decide +kernel)
private theorem r60690 : OptReplay.Span certDb 60690 60691 :=
  OptReplay.advanceRup certDb 60690 [(7346,384), (52048,469), (222,477), (52058,437), (7562,428), (14079,500), (56387,405), (7400,432), (1885,493), (56440,449), (7434,488), (16634,400), (44829,512)] (by decide +kernel)
private theorem r60691 : OptReplay.Span certDb 60691 60692 :=
  OptReplay.advanceRup certDb 60691 [(7346,384), (7380,420), (60689,461), (7415,456), (60690,453), (7408,448), (56440,433), (34004,393), (7400,436), (13993,428), (341,512)] (by decide +kernel)
private theorem r60692 : OptReplay.Span certDb 60692 60693 :=
  OptReplay.advanceRup certDb 60692 [(7346,384), (7510,466), (27415,427), (7488,298), (27317,451), (21868,507), (7524,378), (41754,259), (56121,315), (7315,58), (60691,416), (33529,449), (7502,322), (37925,331), (3597,275), (7324,74), (7286,18), (56130,67), (48709,3), (60677,83), (16543,512)] (by decide +kernel)
private theorem r60693 : OptReplay.Span certDb 60693 60694 :=
  OptReplay.advanceRup certDb 60693 [(33529,449), (56472,489), (27460,400), (7408,452), (7434,492), (1748,433), (47535,437), (7400,512)] (by decide +kernel)
private theorem r60694 : OptReplay.Span certDb 60694 60695 :=
  OptReplay.advanceRup certDb 60694 [(808,129), (7346,384), (45601,401), (28493,393), (7408,452), (16634,468), (50016,512)] (by decide +kernel)
private theorem r60695 : OptReplay.Span certDb 60695 60696 :=
  OptReplay.advanceRup certDb 60695 [(5515,193), (5516,177), (47295,201), (808,129), (798,241), (804,217), (807,169), (7346,384), (60692,504), (24397,409), (7376,412), (60693,417), (7380,420), (46489,405), (60694,448), (33731,457), (58900,469), (7415,460), (56553,512)] (by decide +kernel)
private theorem r60696 : OptReplay.Span certDb 60696 60697 :=
  OptReplay.advanceRup certDb 60696 [(1736,409), (31773,489), (7376,412), (7434,492), (40406,512)] (by decide +kernel)
private theorem r60697 : OptReplay.Span certDb 60697 60698 :=
  OptReplay.advanceRup certDb 60697 [(45711,421), (7380,416), (60696,449), (7408,452), (40786,429), (51915,493), (7434,488), (50230,512)] (by decide +kernel)
private theorem r60698 : OptReplay.Span certDb 60698 60699 :=
  OptReplay.advanceRup certDb 60698 [(306,405), (47491,437), (56085,413), (56080,445), (7548,512)] (by decide +kernel)
private theorem r60699 : OptReplay.Span certDb 60699 60700 :=
  OptReplay.advanceRup certDb 60699 [(5515,193), (7510,466), (21868,507), (27415,427), (7488,298), (60695,388), (45711,421), (7380,416), (60697,505), (7524,378), (56121,315), (7315,58), (60698,453), (7408,448), (31773,489), (35186,441), (7559,512)] (by decide +kernel)
private theorem r60700 : OptReplay.Span certDb 60700 60701 :=
  OptReplay.advanceRup certDb 60700 [(45711,421), (7380,416), (278,385), (2961,393), (19138,433), (7400,436), (53427,397), (37476,429), (16633,512)] (by decide +kernel)
private theorem r60701 : OptReplay.Span certDb 60701 60702 :=
  OptReplay.advanceRup certDb 60701 [(45711,421), (7380,416), (60700,449), (7408,452), (40786,429), (262,469), (47491,437), (56085,413), (41716,509), (7562,460), (7400,432), (7376,408), (21492,397), (31809,385), (2971,393), (16633,512)] (by decide +kernel)
private theorem r60702 : OptReplay.Span certDb 60702 60703 :=
  OptReplay.advanceRup certDb 60702 [(27448,408), (39032,488), (31809,433), (31827,497), (50359,457), (7400,436), (7438,500), (7415,460), (56275,512)] (by decide +kernel)
private theorem r60703 : OptReplay.Span certDb 60703 60704 :=
  OptReplay.advanceRup certDb 60703 [(1252,86), (60546,157), (56004,223), (60676,95), (1255,220), (56105,253), (7355,228), (60333,237), (60516,7), (45968,172), (7443,248), (7420,208), (5515,193), (5516,177), (47295,201), (808,129), (798,241), (807,169), (55183,188), (46003,63), (56615,197), (60699,464), (60701,389), (7346,384), (278,449), (7408,452), (60702,417), (49286,409), (7380,420), (7376,412), (46489,405), (52048,469), (52058,437), (56553,461), (7400,432), (7415,456), (275,512)] (by decide +kernel)
private theorem r60704 : OptReplay.Span certDb 60704 60705 :=
  OptReplay.advanceRup certDb 60704 [(49286,409), (7380,420), (7376,412), (46489,405), (52048,469), (52058,437), (56553,461), (7400,432), (7415,456), (275,512)] (by decide +kernel)
private theorem r60705 : OptReplay.Span certDb 60705 60706 :=
  OptReplay.advanceRup certDb 60705 [(60704,416), (27448,408), (39032,488), (31809,433), (2820,473), (31827,497), (32043,441), (50359,457), (7400,436), (53402,397), (7415,460), (52058,421), (55978,429), (7532,512)] (by decide +kernel)
private theorem r60706 : OptReplay.Span certDb 60706 60707 :=
  OptReplay.advanceRup certDb 60706 [(7510,466), (27415,427), (7488,298), (41754,259), (37925,331), (3597,275), (7324,74), (7286,18), (56130,67), (48709,3), (16543,82), (56065,107), (41803,512)] (by decide +kernel)
private theorem r60707 : OptReplay.Span certDb 60707 60708 :=
  OptReplay.advanceRup certDb 60707 [(808,129), (7346,384), (47295,201), (804,217), (7408,452), (60705,465), (7510,466), (21868,507), (27415,427), (27317,451), (7502,322), (60706,379), (7524,504), (60693,417), (24397,409), (7380,420), (60694,404), (7376,412), (46489,512)] (by decide +kernel)
private theorem r60708 : OptReplay.Span certDb 60708 60709 :=
  OptReplay.advanceRup certDb 60708 [(52048,469), (52058,437), (56553,461), (7400,432), (7415,456), (56440,512)] (by decide +kernel)
private theorem r60709 : OptReplay.Span certDb 60709 60710 :=
  OptReplay.advanceRup certDb 60709 [(46489,405), (1950,501), (35907,477), (23575,445), (14079,504), (50229,512)] (by decide +kernel)
private theorem r60710 : OptReplay.Span certDb 60710 60711 :=
  OptReplay.advanceRup certDb 60710 [(7355,228), (47295,201), (808,129), (798,241), (804,217), (807,169), (7346,384), (60707,448), (278,465), (33529,417), (32053,409), (7380,420), (7376,412), (46489,405), (60708,453), (7533,468), (40348,492), (60709,461), (7415,456), (56440,433), (55907,393), (7400,436), (13993,428), (35385,512)] (by decide +kernel)
private theorem r60711 : OptReplay.Span certDb 60711 60712 :=
  OptReplay.advanceRup certDb 60711 [(35186,441), (60696,505), (31773,489), (7559,512)] (by decide +kernel)
private theorem r60712 : OptReplay.Span certDb 60712 60713 :=
  OptReplay.advanceRup certDb 60712 [(1252,86), (60546,157), (56004,223), (60676,95), (1255,220), (56105,253), (7355,228), (60333,237), (60516,7), (7443,248), (7420,208), (5515,193), (5516,177), (808,129), (804,217), (807,169), (60703,244), (57361,189), (5677,197), (60710,388), (45711,421), (45723,451), (60701,465), (7380,416), (7510,466), (21868,507), (60711,449), (7408,452), (7502,322), (40786,429), (38501,477), (60706,379), (51915,493), (14039,440), (7524,504), (7434,488), (58,512)] (by decide +kernel)
private theorem r60713 : OptReplay.Span certDb 60713 60714 :=
  OptReplay.advanceRup certDb 60713 [(45711,421), (1234,148), (60546,157), (60664,432), (7408,452), (38501,477), (56085,413), (14039,440), (7376,408), (58907,512)] (by decide +kernel)
private theorem r60714 : OptReplay.Span certDb 60714 60715 :=
  OptReplay.advanceRup certDb 60714 [(7488,298), (1242,42), (58337,275), (37925,331), (7286,18), (7324,74), (7508,458), (56918,123), (1178,83), (21322,512)] (by decide +kernel)
private theorem r60715 : OptReplay.Span certDb 60715 60716 :=
  OptReplay.advanceRup certDb 60715 [(27415,467), (55921,395), (21381,402), (49335,458), (57680,512)] (by decide +kernel)
private theorem r60716 : OptReplay.Span certDb 60716 60717 :=
  OptReplay.advanceRup certDb 60716 [(7524,378), (60715,427), (7488,298), (1242,42), (60714,323), (57484,11), (56790,267), (7278,512)] (by decide +kernel)
private theorem r60717 : OptReplay.Span certDb 60717 60718 :=
  OptReplay.advanceRup certDb 60717 [(60716,506), (22389,458), (22399,402), (57680,512)] (by decide +kernel)
private theorem r60718 : OptReplay.Span certDb 60718 60719 :=
  OptReplay.advanceRup certDb 60718 [(7416,206), (1240,38), (56098,55), (1234,148), (60546,157), (57198,79), (56004,223), (60676,95), (37432,181), (8886,30), (1246,62), (45066,15), (45711,421), (45723,451), (7380,416), (60713,448), (33529,385), (244,473), (60711,464), (24984,457), (2961,393), (32710,408), (56310,488), (7415,460), (19138,433), (1736,505), (51662,509), (23590,497), (7400,436), (7438,500), (37476,429), (48928,444), (93,469), (60717,512)] (by decide +kernel)
private theorem r60719 : OptReplay.Span certDb 60719 60720 :=
  OptReplay.advanceRup certDb 60719 [(33529,449), (60693,505), (7408,452), (60702,465), (7510,466), (21868,507), (27415,427), (7524,378), (27317,451), (60706,323), (7502,512)] (by decide +kernel)
private theorem r60720 : OptReplay.Span certDb 60720 60721 :=
  OptReplay.advanceRup certDb 60720 [(7408,452), (7502,322), (60704,465), (60706,379), (7510,466), (7524,506), (21868,512)] (by decide +kernel)
private theorem r60721 : OptReplay.Span certDb 60721 60722 :=
  OptReplay.advanceRup certDb 60721 [(32053,409), (278,465), (34004,393), (7510,466), (21868,507), (27415,427), (7524,378), (7488,298), (41754,259), (60706,323), (56790,267), (7451,274), (7460,394), (3612,283), (38363,411), (7476,512)] (by decide +kernel)
private theorem r60722 : OptReplay.Span certDb 60722 60723 :=
  OptReplay.advanceRup certDb 60722 [(60721,449), (7408,452), (60720,450), (60704,465), (27317,426), (7510,466), (27415,512)] (by decide +kernel)
private theorem r60723 : OptReplay.Span certDb 60723 60724 :=
  OptReplay.advanceRup certDb 60723 [(7408,452), (16634,468), (52048,512)] (by decide +kernel)
private theorem r60724 : OptReplay.Span certDb 60724 60725 :=
  OptReplay.advanceRup certDb 60724 [(7443,248), (7420,208), (5515,193), (5516,177), (47295,201), (7416,206), (56004,223), (808,129), (798,241), (804,217), (48823,143), (7360,136), (1252,86), (46155,23), (45968,172), (60516,7), (1234,148), (60546,157), (60663,165), (1240,38), (50068,127), (56098,55), (57198,79), (57313,71), (60676,95), (1255,220), (37432,181), (56105,253), (8886,30), (7355,228), (44785,103), (46591,110), (60333,237), (51981,47), (60688,205), (60712,140), (55109,197), (840,245), (43563,189), (60718,389), (7346,384), (60719,417), (7380,420), (60722,504), (66,465), (24397,409), (45601,401), (7376,412), (46489,405), (60723,448), (58900,469), (60708,453), (7533,512)] (by decide +kernel)
private theorem r60725 : OptReplay.Span certDb 60725 60726 :=
  OptReplay.advanceRup certDb 60725 [(26481,401), (19060,392), (33731,457), (7369,404), (3142,441), (7415,460), (40157,421), (26557,453), (56011,493), (41717,512)] (by decide +kernel)
private theorem r60726 : OptReplay.Span certDb 60726 60727 :=
  OptReplay.advanceRup certDb 60726 [(47012,149), (835,245), (33085,141), (55714,221), (1006,189), (54990,512)] (by decide +kernel)
private theorem r60727 : OptReplay.Span certDb 60727 60728 :=
  OptReplay.advanceRup certDb 60727 [(7346,384), (47012,149), (1234,22), (49480,7), (60612,15), (50839,39), (7271,46), (52157,253), (53469,118), (43520,188), (44853,63), (1046,127), (57242,79), (933,221), (60677,19), (44145,469), (60670,404), (56013,413), (26557,461), (52024,417), (14024,472), (7415,456), (19480,512)] (by decide +kernel)
private theorem r60728 : OptReplay.Span certDb 60728 60729 :=
  OptReplay.advanceRup certDb 60728 [(7346,384), (47012,149), (832,221), (5690,189), (44145,469), (51922,509), (51886,492), (51885,476), (40256,512)] (by decide +kernel)
private theorem r60729 : OptReplay.Span certDb 60729 60730 :=
  OptReplay.advanceRup certDb 60729 [(936,221), (56732,189), (49039,512)] (by decide +kernel)
private theorem r60730 : OptReplay.Span certDb 60730 60731 :=
  OptReplay.advanceRup certDb 60730 [(47012,149), (1234,22), (49480,7), (60612,15), (50839,39), (7271,46), (52157,253), (7355,156), (7346,384), (66,465), (7510,466), (60725,449), (7408,452), (28493,393), (60728,245), (53469,118), (1046,127), (25084,63), (40102,79), (60729,141), (60677,19), (60727,420), (40157,405), (52048,469), (60670,512)] (by decide +kernel)
private theorem r60731 : OptReplay.Span certDb 60731 60732 :=
  OptReplay.advanceRup certDb 60731 [(56043,405), (37476,437), (44719,493), (40786,453), (7369,400), (7400,432), (7408,448), (280,465), (57140,481), (56544,457), (14067,512)] (by decide +kernel)
private theorem r60732 : OptReplay.Span certDb 60732 60733 :=
  OptReplay.advanceRup certDb 60732 [(47012,149), (1234,22), (56761,102), (49480,7), (56022,87), (60612,15), (33529,417), (32053,409), (200,481), (278,465), (7510,466), (21868,507), (27415,427), (7524,378), (7488,298), (41754,259), (417,363), (52118,11), (7278,266), (60662,322), (32583,371), (733,291), (45399,275), (3553,355), (3613,283), (7478,418), (7518,482), (7476,410), (102,499), (38363,395), (34893,512)] (by decide +kernel)
private theorem r60733 : OptReplay.Span certDb 60733 60734 :=
  OptReplay.advanceRup certDb 60733 [(7328,82), (55859,3), (7510,466), (21868,507), (27415,427), (7524,378), (27317,451), (7488,298), (41754,259), (56121,315), (7502,322), (52118,11), (37925,331), (7278,266), (32583,371), (48830,59), (7315,62), (44795,79), (7324,74), (32520,114), (26022,512)] (by decide +kernel)
private theorem r60734 : OptReplay.Span certDb 60734 60735 :=
  OptReplay.advanceRup certDb 60734 [(7443,248), (7420,208), (47295,201), (7416,206), (46163,231), (7431,224), (5515,193), (5516,177), (43519,158), (56004,223), (808,129), (798,241), (804,217), (807,169), (7381,294), (60724,212), (47012,149), (52157,253), (1234,22), (56761,102), (56022,87), (46165,111), (46154,173), (60661,71), (49480,7), (7328,82), (60612,15), (1261,236), (45965,229), (7390,428), (50839,39), (45969,94), (7355,156), (7271,46), (1240,164), (36035,205), (57405,197), (60726,181), (60731,389), (7346,384), (60730,505), (60732,449), (7408,452), (60733,464), (27696,401), (7369,404), (40157,421), (3119,437), (26557,461), (7400,432), (7415,456), (275,512)] (by decide +kernel)
private theorem r60735 : OptReplay.Span certDb 60735 60736 :=
  OptReplay.advanceRup certDb 60735 [(60660,149), (1234,22), (56761,102), (56022,87), (46165,111), (46155,212), (46154,173), (49480,7), (60612,15), (1261,236), (54884,157), (45965,229), (50839,39), (57126,165), (1240,512)] (by decide +kernel)
private theorem r60736 : OptReplay.Span certDb 60736 60737 :=
  OptReplay.advanceRup certDb 60736 [(27696,401), (7369,404), (40157,421), (3119,437), (26557,461), (7400,432), (7415,456), (275,512)] (by decide +kernel)
private theorem r60737 : OptReplay.Span certDb 60737 60738 :=
  OptReplay.advanceRup certDb 60737 [(41778,469), (40157,421), (143,493), (56013,413), (36061,445), (36060,501), (3119,437), (26557,461), (57337,411), (35376,397), (7400,432), (7415,456), (45649,451), (58891,507), (296,409), (7502,322), (7524,378), (7476,282), (56667,267), (43317,512)] (by decide +kernel)
private theorem r60738 : OptReplay.Span certDb 60738 60739 :=
  OptReplay.advanceRup certDb 60738 [(934,189), (57949,63), (1246,512)] (by decide +kernel)
private theorem r60739 : OptReplay.Span certDb 60739 60740 :=
  OptReplay.advanceRup certDb 60739 [(7570,496), (7426,476), (123,433), (40173,493), (24221,421), (41755,512)] (by decide +kernel)
private theorem r60740 : OptReplay.Span certDb 60740 60741 :=
  OptReplay.advanceRup certDb 60740 [(47012,149), (44145,469), (60731,389), (7408,452), (60736,465), (60737,405), (7369,400), (27380,393), (34717,481), (52129,500), (60739,472), (39209,457), (49131,497), (7415,460), (42327,441), (31435,421), (218,477), (48327,493), (14039,188), (53709,244), (5651,512)] (by decide +kernel)
private theorem r60741 : OptReplay.Span certDb 60741 60742 :=
  OptReplay.advanceRup certDb 60741 [(40157,421), (57037,501), (56751,509), (7572,512)] (by decide +kernel)
private theorem r60742 : OptReplay.Span certDb 60742 60743 :=
  OptReplay.advanceRup certDb 60742 [(40157,421), (7415,460), (26557,453), (56011,493), (14067,512)] (by decide +kernel)
private theorem r60743 : OptReplay.Span certDb 60743 60744 :=
  OptReplay.advanceRup certDb 60743 [(26481,401), (200,481), (7369,404), (40157,421), (60741,476), (60742,456), (56440,433), (7400,436), (41755,492), (35385,512)] (by decide +kernel)
private theorem r60744 : OptReplay.Span certDb 60744 60745 :=
  OptReplay.advanceRup certDb 60744 [(61,481), (40157,421), (60741,476), (60742,456), (143,493), (39227,433), (41755,512)] (by decide +kernel)
private theorem r60745 : OptReplay.Span certDb 60745 60746 :=
  OptReplay.advanceRup certDb 60745 [(60735,133), (43519,158), (56004,223), (46163,231), (47012,149), (52157,253), (1234,22), (56761,102), (56022,87), (46165,111), (46154,173), (49480,7), (60612,15), (1261,236), (45965,229), (7390,428), (50839,39), (45969,94), (7355,156), (1240,164), (36035,205), (57405,197), (60726,181), (60731,389), (7346,384), (60738,221), (44145,469), (60743,449), (7408,452), (60740,504), (60728,245), (28493,393), (60729,141), (60744,405), (7369,400), (40362,497), (1748,433), (53004,492), (7400,436), (47535,512)] (by decide +kernel)
private theorem r60746 : OptReplay.Span certDb 60746 60747 :=
  OptReplay.advanceRup certDb 60746 [(56011,461), (24,509), (35385,437), (58659,477), (7415,456), (7400,432), (275,465), (3088,417), (39227,505), (53586,500), (7380,420), (1885,512)] (by decide +kernel)
private theorem r60747 : OptReplay.Span certDb 60747 60748 :=
  OptReplay.advanceRup certDb 60747 [(1234,148), (56804,245), (55635,119), (58056,512)] (by decide +kernel)
private theorem r60748 : OptReplay.Span certDb 60748 60749 :=
  OptReplay.advanceRup certDb 60748 [(40786,389), (31435,461), (7415,456), (275,465), (60690,512)] (by decide +kernel)
private theorem r60749 : OptReplay.Span certDb 60749 60750 :=
  OptReplay.advanceRup certDb 60749 [(7408,452), (40786,389), (60748,421), (7380,416), (3088,457), (51991,401), (31809,465), (7415,460), (16634,468), (258,512)] (by decide +kernel)
private theorem r60750 : OptReplay.Span certDb 60750 60751 :=
  OptReplay.advanceRup certDb 60750 [(7408,452), (40786,389), (60749,504), (66,465), (60693,417), (1748,401), (7380,420), (60723,512)] (by decide +kernel)
private theorem r60751 : OptReplay.Span certDb 60751 60752 :=
  OptReplay.advanceRup certDb 60751 [(7408,452), (40786,389), (60750,433), (7400,436), (22862,401), (52058,421), (55978,461), (47524,469), (7380,416), (7415,456), (16634,464), (2458,441), (24286,496), (45417,512)] (by decide +kernel)
private theorem r60752 : OptReplay.Span certDb 60752 60753 :=
  OptReplay.advanceRup certDb 60752 [(60751,448), (47499,432), (33529,417), (56440,457), (7380,420), (7415,460), (31435,512)] (by decide +kernel)
private theorem r60753 : OptReplay.Span certDb 60753 60754 :=
  OptReplay.advanceRup certDb 60753 [(60746,493), (7434,488), (60752,512)] (by decide +kernel)
private theorem r60754 : OptReplay.Span certDb 60754 60755 :=
  OptReplay.advanceRup certDb 60754 [(45711,421), (37476,437), (44719,493), (40786,453), (7380,416), (7400,432), (7434,488), (7408,448), (40164,512)] (by decide +kernel)
private theorem r60755 : OptReplay.Span certDb 60755 60756 :=
  OptReplay.advanceRup certDb 60755 [(60754,389), (7346,384), (60753,404), (40157,421), (7380,416), (33529,449), (60693,505), (7408,452), (60737,512)] (by decide +kernel)
private theorem r60756 : OptReplay.Span certDb 60756 60757 :=
  OptReplay.advanceRup certDb 60756 [(5679,245), (43563,141), (7438,500), (53004,404), (36060,512)] (by decide +kernel)
private theorem r60757 : OptReplay.Span certDb 60757 60758 :=
  OptReplay.advanceRup certDb 60757 [(56004,223), (1234,148), (60546,157), (1240,38), (57198,79), (60676,95), (1255,220), (56105,253), (60747,197), (7380,416), (362,393), (33529,449), (7408,452), (51915,493), (7434,488), (2458,441), (49091,497), (60756,189), (60713,389), (14039,476), (7532,396), (56027,469), (35159,405), (19786,485), (58087,509), (35214,512)] (by decide +kernel)
private theorem r60758 : OptReplay.Span certDb 60758 60759 :=
  OptReplay.advanceRup certDb 60758 [(51915,493), (34711,445), (222,477), (52058,437), (52048,469), (7434,488), (7563,508), (7400,432), (7562,460), (38172,413), (49995,404), (42928,501), (7376,408), (50233,505), (14079,464), (2972,512)] (by decide +kernel)
private theorem r60759 : OptReplay.Span certDb 60759 60760 :=
  OptReplay.advanceRup certDb 60759 [(45711,389), (46489,405), (7533,468), (40348,492), (7408,448), (278,465), (33529,417), (47499,432), (2455,393), (56440,457), (13993,140), (7415,460), (43563,189), (60709,512)] (by decide +kernel)
private theorem r60760 : OptReplay.Span certDb 60760 60761 :=
  OptReplay.advanceRup certDb 60760 [(45711,389), (46489,405), (7533,468), (40348,492), (7408,448), (278,465), (56440,457), (38704,497), (7415,460), (53733,504), (60709,188), (58900,244), (5679,512)] (by decide +kernel)
private theorem r60761 : OptReplay.Span certDb 60761 60762 :=
  OptReplay.advanceRup certDb 60761 [(56004,223), (1234,148), (60546,157), (1240,38), (57198,79), (60676,95), (1255,220), (56105,253), (60747,197), (7355,228), (60333,237), (37432,181), (60757,420), (45711,389), (60758,453), (7408,448), (32053,409), (200,481), (278,465), (7376,412), (46489,405), (7533,468), (60759,489), (60760,433), (7400,436), (26874,393), (56069,477), (93,501), (19060,505), (14079,512)] (by decide +kernel)
private theorem r60762 : OptReplay.Span certDb 60762 60763 :=
  OptReplay.advanceRup certDb 60762 [(7416,206), (56004,223), (1234,148), (60546,157), (1240,38), (57198,79), (60676,95), (1255,220), (56105,253), (60747,197), (840,245), (43563,189), (60718,512)] (by decide +kernel)
private theorem r60763 : OptReplay.Span certDb 60763 60764 :=
  OptReplay.advanceRup certDb 60763 [(7443,248), (7420,208), (47295,201), (7416,206), (60735,133), (46163,231), (7431,224), (5515,193), (5516,177), (56004,223), (808,129), (798,241), (804,217), (807,169), (48823,143), (7360,136), (60734,338), (60745,213), (1252,86), (46155,23), (45968,172), (1234,148), (60546,157), (60663,165), (1240,38), (56098,55), (57198,79), (57313,71), (60676,95), (1255,220), (37432,181), (56105,253), (8886,30), (7355,228), (44785,103), (46591,110), (60333,237), (51981,47), (60688,205), (60747,197), (60755,429), (60761,385), (7346,388), (45711,421), (7380,416), (60762,141), (60701,465), (60711,449), (7408,452), (7527,400), (51915,493), (47491,437), (50412,504), (7434,488), (7400,432), (36810,512)] (by decide +kernel)
private theorem r60764 : OptReplay.Span certDb 60764 60765 :=
  OptReplay.advanceRup certDb 60764 [(56004,223), (47012,213), (1252,86), (46155,23), (45968,172), (60546,157), (60663,165), (1240,38), (56098,55), (57198,79), (57313,71), (60676,95), (1255,220), (37432,181), (56105,253), (8886,30), (7355,228), (44785,103), (46591,110), (60333,237), (51981,47), (60686,204), (60688,512)] (by decide +kernel)
private theorem r60765 : OptReplay.Span certDb 60765 60766 :=
  OptReplay.advanceRup certDb 60765 [(46165,111), (56022,87), (56761,102), (39588,63), (56443,127), (6500,119), (47975,512)] (by decide +kernel)
private theorem r60766 : OptReplay.Span certDb 60766 60767 :=
  OptReplay.advanceRup certDb 60766 [(45711,421), (7408,452), (7527,400), (47491,437), (38501,477), (7400,432), (7426,472), (41737,512)] (by decide +kernel)
private theorem r60767 : OptReplay.Span certDb 60767 60768 :=
  OptReplay.advanceRup certDb 60767 [(45711,421), (306,405), (47491,437), (38501,477), (7369,400), (7400,432), (7426,472), (41737,512)] (by decide +kernel)
private theorem r60768 : OptReplay.Span certDb 60768 60769 :=
  OptReplay.advanceRup certDb 60768 [(41735,492), (55957,405), (7369,400), (58953,505), (56675,512)] (by decide +kernel)
private theorem r60769 : OptReplay.Span certDb 60769 60770 :=
  OptReplay.advanceRup certDb 60769 [(7400,436), (3036,405), (288,413), (312,441), (45711,421), (50221,476), (23834,445), (31258,501), (16678,408), (14037,480), (2664,512)] (by decide +kernel)
private theorem r60770 : OptReplay.Span certDb 60770 60771 :=
  OptReplay.advanceRup certDb 60770 [(7342,114), (7522,498), (22665,107), (22634,474), (1260,490), (27828,512)] (by decide +kernel)
private theorem r60771 : OptReplay.Span certDb 60771 60772 :=
  OptReplay.advanceRup certDb 60771 [(60768,433), (7400,436), (58953,505), (59369,457), (7415,460), (60769,493), (41729,444), (52922,500), (14067,480), (93,469), (2663,393), (2664,409), (35219,497), (60770,370), (414,379), (7524,506), (7345,122), (21868,467), (56092,83), (1251,512)] (by decide +kernel)
private theorem r60772 : OptReplay.Span certDb 60772 60773 :=
  OptReplay.advanceRup certDb 60772 [(3036,461), (55952,512)] (by decide +kernel)
private theorem r60773 : OptReplay.Span certDb 60773 60774 :=
  OptReplay.advanceRup certDb 60773 [(7346,388), (60766,448), (60767,453), (60768,433), (7400,436), (60771,401), (7369,404), (60772,512)] (by decide +kernel)
private theorem r60774 : OptReplay.Span certDb 60774 60775 :=
  OptReplay.advanceRup certDb 60774 [(60767,453), (7408,448), (60768,433), (26481,401), (7400,436), (7369,404), (60772,512)] (by decide +kernel)
private theorem r60775 : OptReplay.Span certDb 60775 60776 :=
  OptReplay.advanceRup certDb 60775 [(57480,493), (41778,469), (60743,429), (44744,473), (56652,477), (7426,512)] (by decide +kernel)
private theorem r60776 : OptReplay.Span certDb 60776 60777 :=
  OptReplay.advanceRup certDb 60776 [(7408,452), (60737,429), (52058,421), (26557,461), (57487,512)] (by decide +kernel)
private theorem r60777 : OptReplay.Span certDb 60777 60778 :=
  OptReplay.advanceRup certDb 60777 [(35701,505), (60776,448), (34023,433), (60775,512)] (by decide +kernel)
private theorem r60778 : OptReplay.Span certDb 60778 60779 :=
  OptReplay.advanceRup certDb 60778 [(60774,389), (60777,405), (7369,400), (26702,480), (26481,449), (56147,457), (7408,452), (7415,460), (52058,421), (47535,493), (23455,508), (51881,512)] (by decide +kernel)
private theorem r60779 : OptReplay.Span certDb 60779 60780 :=
  OptReplay.advanceRup certDb 60779 [(1234,22), (49480,7), (60612,15), (50839,39), (1240,164), (7271,46), (52157,253), (7355,156), (53469,244), (5690,189), (57854,62), (56231,127), (60773,384), (60774,389), (60778,437), (7400,432), (295,457), (34023,449), (21858,488), (34866,441), (7415,460), (7408,452), (56155,401), (33520,481), (258,469), (218,477), (7369,404), (14034,412), (60742,429), (46979,509), (24097,512)] (by decide +kernel)
private theorem r60780 : OptReplay.Span certDb 60780 60781 :=
  OptReplay.advanceRup certDb 60780 [(34023,449), (56509,497), (21858,488), (7408,452), (7438,500), (56155,401), (36060,405), (7369,512)] (by decide +kernel)
private theorem r60781 : OptReplay.Span certDb 60781 60782 :=
  OptReplay.advanceRup certDb 60781 [(7346,384), (358,393), (60780,433), (7400,436), (60777,405), (7369,400), (26481,449), (58100,497), (7408,452), (53004,492), (47535,512)] (by decide +kernel)
private theorem r60782 : OptReplay.Span certDb 60782 60783 :=
  OptReplay.advanceRup certDb 60782 [(42024,393), (7438,500), (53004,492), (23079,444), (56177,512)] (by decide +kernel)
private theorem r60783 : OptReplay.Span certDb 60783 60784 :=
  OptReplay.advanceRup certDb 60783 [(45711,421), (47491,453), (60772,405), (7408,448), (60768,433), (7369,400), (58953,505), (26481,385), (59369,457), (312,441), (7415,460), (60782,496), (31483,408), (2664,481), (56536,473), (14067,492), (14037,500), (7426,476), (23834,445), (23079,512)] (by decide +kernel)
private theorem r60784 : OptReplay.Span certDb 60784 60785 :=
  OptReplay.advanceRup certDb 60784 [(7369,400), (59676,505), (123,497), (40381,441), (56675,449), (34933,393), (7408,452), (53004,492), (139,512)] (by decide +kernel)
private theorem r60785 : OptReplay.Span certDb 60785 60786 :=
  OptReplay.advanceRup certDb 60785 [(60781,388), (60783,437), (7400,432), (295,457), (60780,385), (7415,460), (60784,404), (306,453), (7408,448), (60768,512)] (by decide +kernel)
private theorem r60786 : OptReplay.Span certDb 60786 60787 :=
  OptReplay.advanceRup certDb 60786 [(52059,255), (7443,248), (54337,167), (48823,143), (7381,294), (739,271), (32175,303), (681,327), (554,359), (32082,335), (56408,319), (45590,310), (4785,287), (56416,343), (7360,136), (7420,208), (807,169), (804,217), (798,241), (808,129), (47295,201), (7416,206), (858,239), (5624,151), (40418,191), (46163,231), (56004,223), (43519,158), (17547,153), (7405,184), (7431,224), (800,233), (53511,145), (5516,177), (5515,193), (60735,133), (60763,424), (60667,465), (60687,338), (60764,149), (1234,22), (56761,102), (56022,87), (46165,111), (46155,212), (46154,173), (60661,71), (49480,7), (60612,15), (1261,236), (52157,253), (45965,229), (50839,39), (45969,94), (7355,156), (1240,164), (36035,205), (57405,197), (60738,221), (60726,181), (60779,118), (25084,63), (57854,245), (60785,140), (40102,79), (51520,512)] (by decide +kernel)
private theorem r60787 : OptReplay.Span certDb 60787 60788 :=
  OptReplay.advanceRup certDb 60787 [(56659,225), (41917,185), (7371,152), (812,129), (5560,169), (48615,232), (51530,137), (5503,201), (7360,270), (56889,193), (42344,319), (22428,335), (41704,327), (7409,198), (7405,190), (7416,206), (56102,512)] (by decide +kernel)
private theorem r60788 : OptReplay.Span certDb 60788 60789 :=
  OptReplay.advanceRup certDb 60788 [(5529,169), (6009,209), (7392,512)] (by decide +kernel)
private theorem r60789 : OptReplay.Span certDb 60789 60790 :=
  OptReplay.advanceRup certDb 60789 [(969,209), (56527,137), (7420,342), (52923,311), (56488,512)] (by decide +kernel)
private theorem r60790 : OptReplay.Span certDb 60790 60791 :=
  OptReplay.advanceRup certDb 60790 [(7420,342), (56488,310), (4743,319), (52923,136), (7405,184), (56782,512)] (by decide +kernel)
private theorem r60791 : OptReplay.Span certDb 60791 60792 :=
  OptReplay.advanceRup certDb 60791 [(48823,143), (60790,208), (47422,137), (5517,225), (56809,185), (7360,270), (7405,318), (42344,512)] (by decide +kernel)
private theorem r60792 : OptReplay.Span certDb 60792 60793 :=
  OptReplay.advanceRup certDb 60792 [(47422,137), (5517,225), (7360,270), (7431,358), (729,303), (42344,319), (36740,512)] (by decide +kernel)
private theorem r60793 : OptReplay.Span certDb 60793 60794 :=
  OptReplay.advanceRup certDb 60793 [(48823,143), (60792,209), (7420,342), (4756,287), (56488,310), (24342,303), (41997,271), (56435,295), (52923,136), (54863,359), (47108,225), (7431,512)] (by decide +kernel)
private theorem r60794 : OptReplay.Span certDb 60794 60795 :=
  OptReplay.advanceRup certDb 60794 [(52059,255), (48823,143), (7443,248), (60786,160), (60793,230), (41334,191), (60790,208), (60791,145), (47422,137), (47768,201), (60787,176), (59691,512)] (by decide +kernel)
private theorem r60795 : OptReplay.Span certDb 60795 60796 :=
  OptReplay.advanceRup certDb 60795 [(60780,385), (7346,388), (46177,509), (7442,504), (59676,401), (7369,404), (7527,448), (306,453), (60768,512)] (by decide +kernel)
private theorem r60796 : OptReplay.Span certDb 60796 60797 :=
  OptReplay.advanceRup certDb 60796 [(60772,389), (342,413), (7346,384), (35701,505), (39799,441), (7442,508), (46231,452), (57163,420), (52058,512)] (by decide +kernel)
private theorem r60797 : OptReplay.Span certDb 60797 60798 :=
  OptReplay.advanceRup certDb 60797 [(358,393), (58100,497), (14022,512)] (by decide +kernel)
private theorem r60798 : OptReplay.Span certDb 60798 60799 :=
  OptReplay.advanceRup certDb 60798 [(7355,156), (47012,149), (60729,141), (60795,433), (7400,436), (60796,405), (7369,400), (60797,385), (7346,388), (46177,509), (47491,453), (7442,504), (7408,448), (58953,512)] (by decide +kernel)
private theorem r60799 : OptReplay.Span certDb 60799 60800 :=
  OptReplay.advanceRup certDb 60799 [(46177,509), (47491,453), (7442,504), (7408,448), (58953,512)] (by decide +kernel)
private theorem r60800 : OptReplay.Span certDb 60800 60801 :=
  OptReplay.advanceRup certDb 60800 [(41702,493), (60796,405), (7369,400), (43724,477), (58898,409), (7426,472), (56743,480), (60799,389), (7346,384), (35701,505), (39799,441), (39209,457), (23747,433), (7442,508), (7415,460), (38172,413), (58088,396), (56514,445), (16678,512)] (by decide +kernel)
private theorem r60801 : OptReplay.Span certDb 60801 60802 :=
  OptReplay.advanceRup certDb 60801 [(59676,505), (56155,489), (7442,508), (21858,385), (46177,389), (7346,512)] (by decide +kernel)
private theorem r60802 : OptReplay.Span certDb 60802 60803 :=
  OptReplay.advanceRup certDb 60802 [(47012,149), (41702,493), (7355,156), (60798,244), (5690,189), (60800,437), (7400,432), (295,457), (7415,460), (60801,401), (7369,404), (40120,413), (14034,440), (67,505), (55559,481), (34866,385), (57347,512)] (by decide +kernel)
private theorem r60803 : OptReplay.Span certDb 60803 60804 :=
  OptReplay.advanceRup certDb 60803 [(60802,464), (281,385), (34723,505), (7346,388), (7442,508), (46177,512)] (by decide +kernel)
private theorem r60804 : OptReplay.Span certDb 60804 60805 :=
  OptReplay.advanceRup certDb 60804 [(56068,437), (28038,461), (7400,432), (7415,456), (56440,449), (7408,452), (38608,477), (7426,472), (44161,512)] (by decide +kernel)
private theorem r60805 : OptReplay.Span certDb 60805 60806 :=
  OptReplay.advanceRup certDb 60805 [(60735,133), (43519,158), (56004,223), (46163,231), (47012,149), (52157,253), (1234,22), (56761,102), (56022,87), (46165,111), (46154,173), (49480,7), (60612,15), (1261,236), (45965,229), (50839,39), (45969,94), (7355,156), (1240,164), (36035,205), (57405,197), (60738,221), (60726,181), (60803,425), (7390,428), (60731,389), (7346,384), (44145,469), (60804,509), (7442,504), (60725,449), (51885,476), (7408,452), (47487,437), (218,461), (7400,432), (7415,456), (39227,512)] (by decide +kernel)
private theorem r60806 : OptReplay.Span certDb 60806 60807 :=
  OptReplay.advanceRup certDb 60806 [(66,465), (258,469), (139,493), (16634,448), (7434,488), (34728,392), (2455,512)] (by decide +kernel)
private theorem r60807 : OptReplay.Span certDb 60807 60808 :=
  OptReplay.advanceRup certDb 60807 [(39227,457), (1635,497), (7415,460), (24071,441), (40120,405), (60806,453), (7408,448), (7533,468), (43931,489), (260,429), (58900,244), (14054,188), (57361,512)] (by decide +kernel)
private theorem r60808 : OptReplay.Span certDb 60808 60809 :=
  OptReplay.advanceRup certDb 60808 [(66,465), (7400,436), (7558,456), (23255,393), (342,405), (33731,449), (50227,452), (16634,468), (47524,512)] (by decide +kernel)
private theorem r60809 : OptReplay.Span certDb 60809 60810 :=
  OptReplay.advanceRup certDb 60809 [(60693,417), (45601,401), (60808,432), (39227,457), (60807,508), (7415,460), (38172,512)] (by decide +kernel)
private theorem r60810 : OptReplay.Span certDb 60810 60811 :=
  OptReplay.advanceRup certDb 60810 [(60809,388), (367,405), (40406,493), (56085,453), (7434,488), (7408,448), (43931,512)] (by decide +kernel)
private theorem r60811 : OptReplay.Span certDb 60811 60812 :=
  OptReplay.advanceRup certDb 60811 [(24397,409), (7376,412), (60810,512)] (by decide +kernel)
private theorem r60812 : OptReplay.Span certDb 60812 60813 :=
  OptReplay.advanceRup certDb 60812 [(7442,508), (35,389), (51966,405), (27583,437), (38172,461), (7400,432), (7415,456), (56440,449), (275,465), (7408,452), (51951,469), (41721,493), (16634,400), (7434,488), (44829,512)] (by decide +kernel)
private theorem r60813 : OptReplay.Span certDb 60813 60814 :=
  OptReplay.advanceRup certDb 60813 [(45575,405), (7522,498), (7342,114), (37249,419), (1239,34), (36858,59), (56618,75), (27582,91), (36364,475), (1254,512)] (by decide +kernel)
private theorem r60814 : OptReplay.Span certDb 60814 60815 :=
  OptReplay.advanceRup certDb 60814 [(56004,223), (57198,79), (60676,95), (1255,220), (56105,253), (44785,103), (56098,55), (57313,71), (60811,505), (7442,508), (42714,378), (60812,413), (59661,469), (7376,408), (32053,449), (370,401), (371,393), (7408,452), (41716,389), (49051,485), (38608,477), (35993,429), (41721,493), (60758,421), (7434,488), (45575,405), (7532,396), (31827,497), (36637,457), (16634,464), (49993,436), (7415,460), (49286,416), (1401,501), (45488,445), (60702,244), (36065,459), (57361,189), (7508,330), (1246,62), (57659,119), (45066,15), (60813,370), (412,355), (24314,323), (32575,267), (7336,98), (7319,66), (7278,10), (56093,59), (48746,512)] (by decide +kernel)
private theorem r60815 : OptReplay.Span certDb 60815 60816 :=
  OptReplay.advanceRup certDb 60815 [(35,413), (35093,493), (46090,437), (41716,453), (7376,408), (7434,488), (7400,432), (7408,448), (32086,512)] (by decide +kernel)
private theorem r60816 : OptReplay.Span certDb 60816 60817 :=
  OptReplay.advanceRup certDb 60816 [(1662,433), (56909,393), (7400,436), (56470,449), (47491,453), (7408,512)] (by decide +kernel)
private theorem r60817 : OptReplay.Span certDb 60817 60818 :=
  OptReplay.advanceRup certDb 60817 [(60816,409), (7376,412), (367,405), (56085,453), (7408,448), (43931,512)] (by decide +kernel)
private theorem r60818 : OptReplay.Span certDb 60818 60819 :=
  OptReplay.advanceRup certDb 60818 [(60815,509), (7442,504), (60817,489), (7434,492), (44719,429), (40406,413), (55957,405), (51915,453), (7376,408), (7408,448), (44009,512)] (by decide +kernel)
private theorem r60819 : OptReplay.Span certDb 60819 60820 :=
  OptReplay.advanceRup certDb 60819 [(52059,255), (48823,143), (54337,167), (60794,382), (383,359), (56495,310), (33723,287), (384,343), (3300,271), (45477,327), (391,303), (45860,335), (25949,319), (3297,295), (7420,208), (7360,136), (7381,160), (47529,177), (1028,169), (853,241), (946,217), (1033,129), (49522,193), (47422,249), (53495,145), (56773,201), (49305,206), (858,239), (5624,151), (40418,191), (46163,231), (56004,223), (60735,133), (7405,184), (7431,224), (5891,233), (48941,153), (60805,213), (1252,86), (46155,23), (45968,172), (1234,148), (60546,157), (60663,165), (1240,38), (56098,55), (57198,79), (57313,71), (60676,95), (1255,220), (37432,181), (56105,253), (60747,197), (8886,30), (7355,228), (44785,103), (46591,110), (60333,237), (51981,47), (60688,205), (60818,389), (7346,384), (60814,424), (35701,505), (358,393), (357,417), (281,465), (60683,457), (7442,508), (60812,413), (7415,460), (7376,408), (28038,429), (48281,448), (32096,496), (13993,140), (34023,433), (56547,489), (840,245), (7400,436), (7434,492), (60685,421), (60410,477), (50221,512)] (by decide +kernel)
private theorem r60820 : OptReplay.Span certDb 60820 60821 :=
  OptReplay.advanceRup certDb 60820 [(48823,143), (384,343), (3300,271), (45477,327), (3297,295), (7420,208), (7360,136), (853,161), (52848,193), (7381,166), (7409,198), (921,512)] (by decide +kernel)
private theorem r60821 : OptReplay.Span certDb 60821 60822 :=
  OptReplay.advanceRup certDb 60821 [(25732,337), (726,281), (716,313), (31091,369), (5315,297), (35985,377), (36309,329), (40834,289), (52090,360), (43675,353), (60659,375), (25752,265), (42072,321), (52059,255), (60819,247), (7439,240), (7425,222), (60820,383), (7443,248), (798,209), (796,225), (7420,342), (584,327), (4756,287), (56488,310), (24342,303), (41997,271), (56435,295), (52923,136), (54863,359), (853,161), (7431,230), (7381,166), (921,199), (40421,207), (56128,159), (7409,192), (58670,512)] (by decide +kernel)
private theorem r60822 : OptReplay.Span certDb 60822 60823 :=
  OptReplay.advanceRup certDb 60822 [(798,209), (7420,342), (56488,310), (24342,303), (52923,136), (7391,168), (49349,512)] (by decide +kernel)
private theorem r60823 : OptReplay.Span certDb 60823 60824 :=
  OptReplay.advanceRup certDb 60823 [(4756,287), (56488,310), (4743,319), (7377,152), (7405,184), (810,512)] (by decide +kernel)
private theorem r60824 : OptReplay.Span certDb 60824 60825 :=
  OptReplay.advanceRup certDb 60824 [(48823,143), (41292,166), (41269,206), (60822,241), (7439,246), (5625,159), (46163,231), (43577,191), (60823,343), (7420,208), (5541,153), (5515,225), (7377,286), (7431,358), (555,512)] (by decide +kernel)
private theorem r60825 : OptReplay.Span certDb 60825 60826 :=
  OptReplay.advanceRup certDb 60825 [(48823,143), (41292,166), (41269,206), (56054,199), (60824,193), (7409,326), (584,343), (56487,310), (7420,208), (56627,303), (807,169), (7391,512)] (by decide +kernel)
private theorem r60826 : OptReplay.Span certDb 60826 60827 :=
  OptReplay.advanceRup certDb 60826 [(48823,143), (41292,166), (41269,206), (56054,199), (7409,326), (32420,271), (56487,310), (39045,287), (7360,136), (56627,303), (7391,168), (60653,241), (46985,201), (886,233), (7439,246), (7410,224), (5625,159), (44224,153), (7377,512)] (by decide +kernel)
private theorem r60827 : OptReplay.Span certDb 60827 60828 :=
  OptReplay.advanceRup certDb 60827 [(6140,161), (6020,225), (49326,512)] (by decide +kernel)
private theorem r60828 : OptReplay.Span certDb 60828 60829 :=
  OptReplay.advanceRup certDb 60828 [(938,217), (47385,201), (969,145), (41292,166), (7391,168), (59764,233), (60827,137), (60062,225), (7361,240), (7360,270), (7362,152), (42344,319), (3300,383), (36740,359), (5758,185), (7431,230), (7405,190), (5948,512)] (by decide +kernel)
private theorem r60829 : OptReplay.Span certDb 60829 60830 :=
  OptReplay.advanceRup certDb 60829 [(729,271), (969,145), (40019,366), (40673,287), (4206,327), (37444,153), (54696,185), (7371,512)] (by decide +kernel)
private theorem r60830 : OptReplay.Span certDb 60830 60831 :=
  OptReplay.advanceRup certDb 60830 [(41292,166), (56054,199), (35389,177), (60828,302), (729,271), (7360,136), (60829,311), (7468,366), (43837,512)] (by decide +kernel)
private theorem r60831 : OptReplay.Span certDb 60831 60832 :=
  OptReplay.advanceRup certDb 60831 [(48823,143), (41292,166), (41269,206), (56054,199), (7409,326), (60826,342), (584,512)] (by decide +kernel)
private theorem r60832 : OptReplay.Span certDb 60832 60833 :=
  OptReplay.advanceRup certDb 60832 [(25732,337), (726,281), (716,313), (31091,369), (5315,297), (35985,377), (36309,329), (40834,289), (52090,360), (43675,353), (60659,375), (25752,265), (42072,321), (48823,143), (60821,175), (41269,206), (41292,166), (45817,150), (48533,254), (60825,249), (60831,192), (60830,209), (7420,342), (4756,287), (56488,310), (24342,303), (41997,271), (4743,319), (56435,295), (52923,136), (7391,168), (54863,359), (54696,185), (6020,225), (7405,190), (7431,230), (5956,512)] (by decide +kernel)
private theorem r60833 : OptReplay.Span certDb 60833 60834 :=
  OptReplay.advanceRup certDb 60833 [(5549,201), (5522,225), (7416,206), (7431,230), (5939,167), (55383,159), (7381,160), (7377,152), (5560,512)] (by decide +kernel)
private theorem r60834 : OptReplay.Span certDb 60834 60835 :=
  OptReplay.advanceRup certDb 60834 [(49928,175), (45001,255), (584,327), (4756,287), (56488,310), (24342,303), (41997,271), (36020,383), (583,335), (4743,319), (56435,295), (7391,168), (54863,359), (7443,248), (809,185), (7405,190), (60833,193), (7409,198), (49021,247), (56133,512)] (by decide +kernel)
private theorem r60835 : OptReplay.Span certDb 60835 60836 :=
  OptReplay.advanceRup certDb 60835 [(5618,247), (56115,143), (7439,240), (7360,136), (854,512)] (by decide +kernel)
private theorem r60836 : OptReplay.Span certDb 60836 60837 :=
  OptReplay.advanceRup certDb 60836 [(49928,175), (49021,247), (60646,512)] (by decide +kernel)
private theorem r60837 : OptReplay.Span certDb 60837 60838 :=
  OptReplay.advanceRup certDb 60837 [(60836,199), (49928,175), (45001,255), (7409,326), (32420,271), (588,319), (45477,383), (56487,310), (39045,287), (56627,303), (7443,248), (7391,168), (809,185), (48394,144), (7405,190), (5561,153), (60835,159), (7377,512)] (by decide +kernel)
private theorem r60838 : OptReplay.Span certDb 60838 60839 :=
  OptReplay.advanceRup certDb 60838 [(49928,175), (45001,255), (32420,271), (38692,335), (588,319), (589,295), (45477,383), (24431,359), (56487,310), (39045,287), (56627,303), (7443,248), (7391,168), (60833,191), (809,185), (7405,512)] (by decide +kernel)
private theorem r60839 : OptReplay.Span certDb 60839 60840 :=
  OptReplay.advanceRup certDb 60839 [(60836,199), (45001,255), (7405,318), (56723,166), (4517,359), (25994,335), (7431,230), (7416,206), (40421,512)] (by decide +kernel)
private theorem r60840 : OptReplay.Span certDb 60840 60841 :=
  OptReplay.advanceRup certDb 60840 [(4517,359), (590,295), (25994,335), (60833,512)] (by decide +kernel)
private theorem r60841 : OptReplay.Span certDb 60841 60842 :=
  OptReplay.advanceRup certDb 60841 [(60546,157), (840,245), (43563,189), (55899,512)] (by decide +kernel)
private theorem r60842 : OptReplay.Span certDb 60842 60843 :=
  OptReplay.advanceRup certDb 60842 [(56018,239), (915,223), (40725,247), (49959,151), (49928,175), (55912,95), (40402,86), (55789,23), (48852,110), (1234,148), (47012,213), (59078,15), (60546,157), (38423,103), (51981,47), (1243,172), (56907,228), (60333,237), (7434,492), (60841,141), (7359,396), (45804,437), (7400,180), (1004,189), (830,245), (55899,512)] (by decide +kernel)
private theorem r60843 : OptReplay.Span certDb 60843 60844 :=
  OptReplay.advanceRup certDb 60843 [(35467,111), (48852,512)] (by decide +kernel)
private theorem r60844 : OptReplay.Span certDb 60844 60845 :=
  OptReplay.advanceRup certDb 60844 [(40292,119), (56250,512)] (by decide +kernel)
private theorem r60845 : OptReplay.Span certDb 60845 60846 :=
  OptReplay.advanceRup certDb 60845 [(1264,244), (33020,229), (835,181), (839,141), (7430,484), (7400,436), (7359,396), (2581,512)] (by decide +kernel)
private theorem r60846 : OptReplay.Span certDb 60846 60847 :=
  OptReplay.advanceRup certDb 60846 [(35810,39), (1240,164), (46560,15), (56018,239), (1261,236), (49400,7), (39438,46), (60844,102), (60845,118), (51481,71), (25084,63), (8898,188), (1006,181), (56732,141), (7400,436), (7359,396), (59600,512)] (by decide +kernel)
private theorem r60847 : OptReplay.Span certDb 60847 60848 :=
  OptReplay.advanceRup certDb 60847 [(56018,239), (915,223), (40725,247), (49959,151), (49928,175), (60842,221), (1255,94), (46560,15), (46185,79), (55918,149), (1234,22), (7369,404), (51879,156), (35810,39), (41778,469), (7419,212), (60843,87), (60846,110), (44284,71), (49472,127), (1114,63), (1079,119), (48860,512)] (by decide +kernel)
private theorem r60848 : OptReplay.Span certDb 60848 60849 :=
  OptReplay.advanceRup certDb 60848 [(41778,469), (59600,437), (7419,212), (7400,180), (53711,512)] (by decide +kernel)
private theorem r60849 : OptReplay.Span certDb 60849 60850 :=
  OptReplay.advanceRup certDb 60849 [(915,223), (204,481), (370,401), (371,393), (56215,465), (23616,433), (60847,196), (53551,141), (7359,396), (60848,405), (7369,148), (55918,95), (872,237), (1255,220), (7434,492), (56135,181), (45804,437), (7400,512)] (by decide +kernel)
private theorem r60850 : OptReplay.Span certDb 60850 60851 :=
  OptReplay.advanceRup certDb 60850 [(55918,95), (40402,86), (47012,213), (60546,157), (55789,23), (59078,15), (38423,103), (56018,239), (48852,110), (51981,47), (51528,133), (7355,228), (60333,237), (7434,492), (915,223), (1255,220), (60842,196), (53551,141), (56135,181), (7359,396), (7400,436), (45804,512)] (by decide +kernel)
private theorem r60851 : OptReplay.Span certDb 60851 60852 :=
  OptReplay.advanceRup certDb 60851 [(47445,453), (41778,405), (53551,141), (900,165), (7359,396), (7380,420), (55954,477), (56119,429), (43562,461), (87,501), (34571,412), (58061,485), (19952,445), (57996,411), (57349,459), (45649,451), (7476,282), (22389,507), (52375,474), (7524,378), (16962,443), (49301,291), (56067,347), (48299,512)] (by decide +kernel)
private theorem r60852 : OptReplay.Span certDb 60852 60853 :=
  OptReplay.advanceRup certDb 60852 [(55918,95), (40402,86), (47012,213), (60546,157), (55789,23), (59078,15), (38423,103), (56018,239), (48852,110), (51981,47), (51528,133), (7355,228), (60333,237), (7434,492), (915,223), (1255,220), (40725,247), (60850,432), (21858,425), (49430,465), (38516,473), (53733,496), (40278,449), (7559,440), (7419,468), (7539,456), (3088,417), (60851,197), (60841,141), (7359,396), (55954,477), (43562,461), (36415,484), (23506,444), (58061,421), (56298,413), (7380,164), (16664,204), (32409,512)] (by decide +kernel)
private theorem r60853 : OptReplay.Span certDb 60853 60854 :=
  OptReplay.advanceRup certDb 60853 [(7355,228), (979,205), (1004,189), (830,245), (43579,512)] (by decide +kernel)
private theorem r60854 : OptReplay.Span certDb 60854 60855 :=
  OptReplay.advanceRup certDb 60854 [(7380,420), (45711,389), (60853,181), (7400,436), (59568,469), (49772,512)] (by decide +kernel)
private theorem r60855 : OptReplay.Span certDb 60855 60856 :=
  OptReplay.advanceRup certDb 60855 [(47012,213), (60546,157), (7355,228), (60333,237), (51981,47), (60841,141), (60854,164), (32409,205), (933,189), (55714,181), (831,245), (36985,512)] (by decide +kernel)
private theorem r60856 : OptReplay.Span certDb 60856 60857 :=
  OptReplay.advanceRup certDb 60856 [(60849,409), (56018,239), (915,223), (40725,247), (49928,175), (47012,213), (55918,95), (59078,15), (40402,86), (1255,220), (60516,7), (55789,23), (48852,110), (38423,103), (57530,30), (60546,157), (51981,47), (56699,38), (1243,172), (51528,133), (7355,228), (60333,237), (7434,492), (60852,392), (362,417), (34004,449), (57618,433), (60855,196), (56135,181), (900,165), (7400,436), (59568,469), (7380,420), (41586,460), (57480,405), (56553,512)] (by decide +kernel)
private theorem r60857 : OptReplay.Span certDb 60857 60858 :=
  OptReplay.advanceRup certDb 60857 [(990,189), (900,229), (53551,141), (49959,151), (1234,22), (1261,110), (7365,244), (35955,181), (52073,205), (36355,212), (59905,512)] (by decide +kernel)
private theorem r60858 : OptReplay.Span certDb 60858 60859 :=
  OptReplay.advanceRup certDb 60858 [(900,229), (990,189), (60857,236), (56645,181), (5877,173), (868,205), (35952,212), (59812,512)] (by decide +kernel)
private theorem r60859 : OptReplay.Span certDb 60859 60860 :=
  OptReplay.advanceRup certDb 60859 [(27380,401), (34004,449), (7369,404), (41778,469), (60772,389), (13995,512)] (by decide +kernel)
private theorem r60860 : OptReplay.Span certDb 60860 60861 :=
  OptReplay.advanceRup certDb 60860 [(54987,244), (839,141), (7359,396), (45804,493), (59600,405), (56047,421), (43724,477), (7369,400), (7426,472), (26481,449), (39209,457), (14039,440), (42327,512)] (by decide +kernel)
private theorem r60861 : OptReplay.Span certDb 60861 60862 :=
  OptReplay.advanceRup certDb 60861 [(54236,133), (7354,212), (60859,393), (60860,188), (5690,245), (56732,141), (7359,396), (45804,493), (59600,405), (56047,421), (43724,477), (7369,400), (53709,496), (7426,472), (56826,512)] (by decide +kernel)
private theorem r60862 : OptReplay.Span certDb 60862 60863 :=
  OptReplay.advanceRup certDb 60862 [(1006,189), (54236,133), (7354,212), (33085,141), (980,205), (835,245), (58038,173), (55161,512)] (by decide +kernel)
private theorem r60863 : OptReplay.Span certDb 60863 60864 :=
  OptReplay.advanceRup certDb 60863 [(60862,228), (903,512)] (by decide +kernel)
private theorem r60864 : OptReplay.Span certDb 60864 60865 :=
  OptReplay.advanceRup certDb 60864 [(60859,393), (60861,237), (60860,188), (56482,512)] (by decide +kernel)
private theorem r60865 : OptReplay.Span certDb 60865 60866 :=
  OptReplay.advanceRup certDb 60865 [(56018,239), (915,223), (40725,247), (49959,151), (49928,175), (60856,149), (1234,22), (60843,87), (40402,94), (46185,79), (55912,221), (51879,156), (35810,39), (1240,164), (60858,197), (60863,181), (60864,437), (7400,432), (49430,465), (23194,401), (38516,473), (53733,496), (7369,404), (7426,476), (38704,449), (41778,469), (55947,389), (53570,512)] (by decide +kernel)
private theorem r60866 : OptReplay.Span certDb 60866 60867 :=
  OptReplay.advanceRup certDb 60866 [(56482,236), (48793,141), (6117,205), (7359,396), (7415,460), (56050,512)] (by decide +kernel)
private theorem r60867 : OptReplay.Span certDb 60867 60868 :=
  OptReplay.advanceRup certDb 60867 [(41778,469), (43535,149), (54236,133), (7354,212), (55947,389), (13995,448), (33818,393), (19457,441), (56440,457), (60866,189), (54987,244), (7404,444), (5684,205), (39772,461), (7415,512)] (by decide +kernel)
private theorem r60868 : OptReplay.Span certDb 60868 60869 :=
  OptReplay.advanceRup certDb 60868 [(43535,149), (54236,133), (7354,212), (33818,393), (19457,441), (56440,457), (60866,189), (54987,244), (7404,444), (839,141), (35665,397), (7359,512)] (by decide +kernel)
private theorem r60869 : OptReplay.Span certDb 60869 60870 :=
  OptReplay.advanceRup certDb 60869 [(54987,244), (43676,393), (839,141), (7359,512)] (by decide +kernel)
private theorem r60870 : OptReplay.Span certDb 60870 60871 :=
  OptReplay.advanceRup certDb 60870 [(60868,449), (41778,469), (43535,149), (60867,477), (13995,388), (45711,421), (56070,500), (56043,429), (373,397), (56545,485), (60869,188), (56482,236), (48793,141), (5989,229), (7359,392), (7430,480), (34600,512)] (by decide +kernel)
private theorem r60871 : OptReplay.Span certDb 60871 60872 :=
  OptReplay.advanceRup certDb 60871 [(43535,149), (54236,133), (7354,212), (60870,400), (40381,441), (27380,393), (44829,457), (60866,189), (54987,244), (7404,444), (839,141), (35665,397), (7359,512)] (by decide +kernel)
private theorem r60872 : OptReplay.Span certDb 60872 60873 :=
  OptReplay.advanceRup certDb 60872 [(54987,244), (5684,205), (839,141), (7415,460), (7359,396), (31451,421), (43561,477), (41737,512)] (by decide +kernel)
private theorem r60873 : OptReplay.Span certDb 60873 60874 :=
  OptReplay.advanceRup certDb 60873 [(56018,239), (49959,151), (43535,149), (54236,133), (1234,22), (7354,212), (60843,87), (40402,94), (55912,221), (60863,181), (60864,437), (7400,432), (60871,405), (7369,400), (280,465), (123,497), (56155,425), (40381,441), (27380,393), (44829,457), (57619,472), (60872,188), (5690,245), (56482,236), (48793,141), (6117,205), (14022,492), (7359,396), (7415,460), (43562,512)] (by decide +kernel)
private theorem r60874 : OptReplay.Span certDb 60874 60875 :=
  OptReplay.advanceRup certDb 60874 [(49959,151), (60843,87), (35810,78), (40402,94), (46185,512)] (by decide +kernel)
private theorem r60875 : OptReplay.Span certDb 60875 60876 :=
  OptReplay.advanceRup certDb 60875 [(56018,239), (915,223), (40725,247), (49959,151), (49928,175), (60873,165), (1240,38), (60874,23), (1234,148), (50068,127), (47012,213), (60546,87), (8904,512)] (by decide +kernel)
private theorem r60876 : OptReplay.Span certDb 60876 60877 :=
  OptReplay.advanceRup certDb 60876 [(31451,421), (43561,477), (7380,416), (49071,512)] (by decide +kernel)
private theorem r60877 : OptReplay.Span certDb 60877 60878 :=
  OptReplay.advanceRup certDb 60877 [(7359,396), (60876,461), (7415,456), (56440,449), (275,465), (3088,417), (7419,468), (34794,472), (7380,420), (59540,509), (56153,497), (350,429), (225,477), (56229,441), (7404,444), (19952,484), (57351,499), (58061,493), (52787,114), (27344,451), (7522,370), (57179,507), (7502,322), (24314,331), (7524,378), (7324,74), (56896,275), (50041,19), (7286,512)] (by decide +kernel)
private theorem r60878 : OptReplay.Span certDb 60878 60879 :=
  OptReplay.advanceRup certDb 60878 [(60877,392), (362,417), (56485,465), (163,457), (45380,441), (7380,420), (7419,468), (7415,460), (7404,444), (45711,389), (325,429), (56559,412), (24112,512)] (by decide +kernel)
private theorem r60879 : OptReplay.Span certDb 60879 60880 :=
  OptReplay.advanceRup certDb 60879 [(47012,213), (1240,38), (50068,127), (55899,244), (49055,205), (60878,512)] (by decide +kernel)
private theorem r60880 : OptReplay.Span certDb 60880 60881 :=
  OptReplay.advanceRup certDb 60880 [(362,417), (34004,449), (56485,465), (163,457), (32255,497), (7380,420), (7419,468), (7415,460), (45711,389), (56672,485), (56561,509), (14045,436), (23455,512)] (by decide +kernel)
private theorem r60881 : OptReplay.Span certDb 60881 60882 :=
  OptReplay.advanceRup certDb 60881 [(31451,421), (43562,493), (7380,416), (14022,496), (56787,441), (49091,512)] (by decide +kernel)
private theorem r60882 : OptReplay.Span certDb 60882 60883 :=
  OptReplay.advanceRup certDb 60882 [(60880,393), (7359,396), (60881,461), (7415,456), (275,465), (3088,417), (34794,472), (7380,420), (56153,497), (56047,437), (14022,492), (14045,484), (58061,512)] (by decide +kernel)
private theorem r60883 : OptReplay.Span certDb 60883 60884 :=
  OptReplay.advanceRup certDb 60883 [(60882,404), (41778,469), (7419,464), (275,457), (35658,393), (7415,460), (7359,396), (56050,512)] (by decide +kernel)
private theorem r60884 : OptReplay.Span certDb 60884 60885 :=
  OptReplay.advanceRup certDb 60884 [(40725,247), (915,223), (1240,38), (49476,103), (51981,47), (60841,141), (49928,175), (1243,172), (47012,213), (56098,55), (56018,239), (60879,188), (32426,205), (5679,245), (60883,512)] (by decide +kernel)
private theorem r60885 : OptReplay.Span certDb 60885 60886 :=
  OptReplay.advanceRup certDb 60885 [(7359,396), (59600,405), (45804,493), (56047,421), (14022,496), (7380,416), (19136,440), (2458,512)] (by decide +kernel)
private theorem r60886 : OptReplay.Span certDb 60886 60887 :=
  OptReplay.advanceRup certDb 60886 [(168,425), (56485,465), (163,457), (7558,512)] (by decide +kernel)
private theorem r60887 : OptReplay.Span certDb 60887 60888 :=
  OptReplay.advanceRup certDb 60887 [(1237,30), (56018,239), (915,223), (40725,247), (49959,151), (49928,175), (1240,38), (60874,23), (49476,103), (1234,148), (50068,127), (47012,213), (55918,95), (43689,86), (1255,220), (48852,110), (51981,47), (40403,79), (1243,172), (51528,133), (60841,141), (56907,228), (60333,237), (60853,181), (60884,433), (7400,436), (60886,393), (7359,396), (60885,244), (59600,405), (45804,493), (56047,421), (57361,189), (43724,477), (7380,416), (49071,512)] (by decide +kernel)
private theorem r60888 : OptReplay.Span certDb 60888 60889 :=
  OptReplay.advanceRup certDb 60888 [(1237,30), (56018,239), (47012,213), (55918,95), (44785,103), (40402,86), (1255,220), (48852,110), (51981,47), (32409,205), (933,189), (50209,228), (55899,244), (831,512)] (by decide +kernel)
private theorem r60889 : OptReplay.Span certDb 60889 60890 :=
  OptReplay.advanceRup certDb 60889 [(56018,239), (915,223), (40725,247), (49959,151), (60875,157), (1237,30), (60887,164), (60888,149), (1234,22), (60843,87), (57214,79), (40402,94), (51879,512)] (by decide +kernel)
private theorem r60890 : OptReplay.Span certDb 60890 60891 :=
  OptReplay.advanceRup certDb 60890 [(60858,220), (57478,181), (56543,512)] (by decide +kernel)
private theorem r60891 : OptReplay.Span certDb 60891 60892 :=
  OptReplay.advanceRup certDb 60891 [(992,133), (900,229), (7355,156), (43535,149), (60890,512)] (by decide +kernel)
private theorem r60892 : OptReplay.Span certDb 60892 60893 :=
  OptReplay.advanceRup certDb 60892 [(7416,206), (56018,239), (915,223), (40725,247), (49959,151), (49928,175), (60865,488), (60889,196), (53551,141), (60891,165), (1240,38), (60874,23), (1234,148), (50068,127), (47012,213), (55918,95), (8904,86), (1255,220), (60546,157), (56804,245), (928,205), (56135,181), (60883,433), (7400,436), (60886,393), (60885,512)] (by decide +kernel)
private theorem r60893 : OptReplay.Span certDb 60893 60894 :=
  OptReplay.advanceRup certDb 60893 [(1234,148), (60546,157), (33548,118), (5696,245), (54006,71), (34399,62), (43580,512)] (by decide +kernel)
private theorem r60894 : OptReplay.Span certDb 60894 60895 :=
  OptReplay.advanceRup certDb 60894 [(24397,409), (66,465), (35701,425), (7558,432), (7415,460), (1748,401), (44827,509), (27460,417), (7380,420), (31451,397), (17797,477), (14016,512)] (by decide +kernel)
private theorem r60895 : OptReplay.Span certDb 60895 60896 :=
  OptReplay.advanceRup certDb 60895 [(66,465), (56018,239), (915,223), (40725,247), (49959,151), (49928,175), (1240,38), (48807,7), (56098,55), (60874,23), (1234,148), (50068,127), (47012,213), (55918,95), (59078,15), (18587,30), (44785,103), (8904,86), (7419,468), (1255,220), (48852,110), (60546,157), (51981,47), (40403,79), (1243,172), (60893,205), (60894,456), (33731,449), (34995,489), (39227,433), (28493,393), (60850,512)] (by decide +kernel)
private theorem r60896 : OptReplay.Span certDb 60896 60897 :=
  OptReplay.advanceRup certDb 60896 [(56018,239), (60891,197), (43535,157), (60888,512)] (by decide +kernel)
private theorem r60897 : OptReplay.Span certDb 60897 60898 :=
  OptReplay.advanceRup certDb 60897 [(61,481), (33731,449), (34995,489), (39227,433), (28493,393), (56516,473), (7400,436), (7426,476), (60860,188), (56482,236), (48793,141), (5989,229), (7359,396), (7430,484), (59600,405), (45804,493), (56990,512)] (by decide +kernel)
private theorem r60898 : OptReplay.Span certDb 60898 60899 :=
  OptReplay.advanceRup certDb 60898 [(49054,82), (41754,259), (38926,466), (45753,75), (27415,427), (7324,330), (7488,298), (35221,339), (673,267), (52118,11), (7278,512)] (by decide +kernel)
private theorem r60899 : OptReplay.Span certDb 60899 60900 :=
  OptReplay.advanceRup certDb 60899 [(47164,35), (1239,418), (34957,451), (61,481), (35701,425), (57484,43), (35071,107), (37271,27), (1260,490), (7291,282), (1236,410), (57286,395), (41424,466), (28426,427), (567,355), (7488,298), (25780,347), (7518,482), (56793,291), (23331,442), (48803,512)] (by decide +kernel)
private theorem r60900 : OptReplay.Span certDb 60900 60901 :=
  OptReplay.advanceRup certDb 60900 [(7360,142), (49959,151), (1234,22), (24397,409), (35701,425), (47164,35), (60899,11), (53584,266), (45701,51), (58091,259), (39940,283), (56746,67), (7452,354), (7319,322), (565,512)] (by decide +kernel)
private theorem r60901 : OptReplay.Span certDb 60901 60902 :=
  OptReplay.advanceRup certDb 60901 [(40120,413), (41778,469), (35701,425), (60900,74), (45753,83), (1251,466), (7328,338), (27415,427), (647,299), (7488,512)] (by decide +kernel)
private theorem r60902 : OptReplay.Span certDb 60902 60903 :=
  OptReplay.advanceRup certDb 60902 [(56050,397), (40120,413), (41778,469), (66,465), (35701,425), (7558,432), (1748,401), (27460,417), (49446,497), (24071,441), (7360,142), (49959,151), (1234,22), (59699,15), (56018,239), (60843,87), (40402,94), (61,481), (56516,473), (7566,448), (7426,476), (39772,445), (27298,493), (55947,389), (34369,501), (7404,188), (1008,173), (5690,245), (5989,229), (52127,118), (60048,7), (7430,484), (1047,127), (51481,71), (40292,102), (1089,55), (6500,31), (180,437), (23690,421), (19786,428), (58891,507), (21449,509), (60898,379), (7345,122), (60901,331), (25081,458), (7324,74), (22472,43), (45753,83), (13977,306), (41694,512)] (by decide +kernel)
private theorem r60903 : OptReplay.Span certDb 60903 60904 :=
  OptReplay.advanceRup certDb 60903 [(41778,469), (66,465), (35701,425), (7558,432), (54236,133), (7354,212), (7360,142), (49959,151), (1234,22), (7416,206), (60836,199), (56050,397), (60902,488), (41573,472), (52072,388), (1649,393), (45711,421), (55947,477), (60866,189), (60869,512)] (by decide +kernel)
private theorem r60904 : OptReplay.Span certDb 60904 60905 :=
  OptReplay.advanceRup certDb 60904 [(7416,206), (56018,239), (915,223), (40725,247), (7360,142), (49959,151), (49928,175), (60892,504), (35701,425), (66,465), (60895,164), (60891,197), (60896,149), (1234,22), (60843,87), (60874,39), (40402,94), (46185,79), (55912,221), (51879,156), (60863,181), (54236,133), (7354,212), (60897,457), (7558,432), (1748,401), (7369,404), (60903,461), (7415,204), (6117,189), (51508,245), (54987,512)] (by decide +kernel)
private theorem r60905 : OptReplay.Span certDb 60905 60906 :=
  OptReplay.advanceRup certDb 60905 [(45711,421), (60772,437), (55952,460), (55947,477), (56014,444), (7400,432), (7426,472), (56403,485), (62,465), (52816,401), (41581,417), (56131,441), (45741,489), (7527,448), (40587,481), (41431,425), (7430,228), (54125,512)] (by decide +kernel)
private theorem r60906 : OptReplay.Span certDb 60906 60907 :=
  OptReplay.advanceRup certDb 60906 [(58038,228), (5974,512)] (by decide +kernel)
private theorem r60907 : OptReplay.Span certDb 60907 60908 :=
  OptReplay.advanceRup certDb 60907 [(60729,237), (49939,512)] (by decide +kernel)
private theorem r60908 : OptReplay.Span certDb 60908 60909 :=
  OptReplay.advanceRup certDb 60908 [(54236,133), (7354,212), (839,245), (57394,229), (982,205), (60907,512)] (by decide +kernel)
private theorem r60909 : OptReplay.Span certDb 60909 60910 :=
  OptReplay.advanceRup certDb 60909 [(7346,388), (59675,401), (60905,405), (7369,512)] (by decide +kernel)
private theorem r60910 : OptReplay.Span certDb 60910 60911 :=
  OptReplay.advanceRup certDb 60910 [(60772,437), (55947,477), (7400,432), (7426,472), (36798,512)] (by decide +kernel)
private theorem r60911 : OptReplay.Span certDb 60911 60912 :=
  OptReplay.advanceRup certDb 60911 [(7524,506), (7345,122), (21868,467), (56092,83), (1251,512)] (by decide +kernel)
private theorem r60912 : OptReplay.Span certDb 60912 60913 :=
  OptReplay.advanceRup certDb 60912 [(22389,458), (22399,402), (57680,512)] (by decide +kernel)
private theorem r60913 : OptReplay.Span certDb 60913 60914 :=
  OptReplay.advanceRup certDb 60913 [(288,413), (39861,493), (55978,429), (46060,499), (57680,403), (7522,370), (1233,18), (414,339), (60677,83), (7328,512)] (by decide +kernel)
private theorem r60914 : OptReplay.Span certDb 60914 60915 :=
  OptReplay.advanceRup certDb 60914 [(55978,429), (288,413), (45711,421), (39861,493), (56070,500), (7555,444), (93,469), (60911,378), (60913,459), (7508,330), (3586,315), (645,339), (7315,58), (54486,122), (31609,512)] (by decide +kernel)
private theorem r60915 : OptReplay.Span certDb 60915 60916 :=
  OptReplay.advanceRup certDb 60915 [(22389,507), (7508,330), (32575,371), (7524,378), (3586,315), (527,363), (25203,291), (7522,498), (14116,426), (7478,418), (35353,512)] (by decide +kernel)
private theorem r60916 : OptReplay.Span certDb 60916 60917 :=
  OptReplay.advanceRup certDb 60916 [(7360,142), (60048,7), (7346,388), (45723,451), (45711,421), (49959,151), (1234,22), (53417,424), (7359,392), (168,489), (47083,457), (42620,417), (7415,460), (60909,505), (60910,405), (7369,400), (3179,441), (125,497), (33576,449), (7502,322), (34933,433), (58506,275), (7400,436), (288,413), (55978,429), (180,485), (58088,509), (60914,476), (43724,492), (31258,501), (23834,445), (57029,469), (52926,11), (53584,266), (60915,458), (22473,75), (22438,443), (7324,330), (7500,314), (4052,371), (36525,258), (36522,512)] (by decide +kernel)
private theorem r60917 : OptReplay.Span certDb 60917 60918 :=
  OptReplay.advanceRup certDb 60917 [(7346,388), (7416,206), (7360,142), (40402,94), (49959,151), (1234,22), (40725,247), (1264,118), (1047,127), (51481,71), (57236,111), (56254,63), (60916,396), (373,405), (53427,437), (46217,477), (41723,493), (7369,400), (7400,432), (7426,472), (123,497), (37918,393), (14022,512)] (by decide +kernel)
private theorem r60918 : OptReplay.Span certDb 60918 60919 :=
  OptReplay.advanceRup certDb 60918 [(45711,421), (373,405), (53427,437), (46217,477), (7369,400), (7400,432), (7426,472), (41737,512)] (by decide +kernel)
private theorem r60919 : OptReplay.Span certDb 60919 60920 :=
  OptReplay.advanceRup certDb 60919 [(7346,388), (45711,421), (7354,212), (60917,244), (5690,189), (60918,397), (53417,424), (7359,392), (60909,505), (47083,457), (60910,405), (7415,460), (7369,400), (3179,441), (125,497), (33576,449), (7404,444), (34933,433), (14039,476), (23834,493), (7400,436), (43724,512)] (by decide +kernel)
private theorem r60920 : OptReplay.Span certDb 60920 60921 :=
  OptReplay.advanceRup certDb 60920 [(6117,189), (51508,245), (54987,512)] (by decide +kernel)
private theorem r60921 : OptReplay.Span certDb 60921 60922 :=
  OptReplay.advanceRup certDb 60921 [(7416,206), (56018,239), (915,223), (40725,247), (7360,142), (49959,151), (49928,175), (1234,22), (60843,87), (60874,39), (40402,94), (1240,164), (59699,15), (46185,79), (55912,221), (60891,197), (51879,156), (60863,181), (54236,133), (7354,212), (7346,388), (60906,173), (60908,141), (60920,205), (60919,452), (46232,228), (60767,188), (5989,512)] (by decide +kernel)
private theorem r60922 : OptReplay.Span certDb 60922 60923 :=
  OptReplay.advanceRup certDb 60922 [(40786,429), (262,469), (47491,437), (7562,460), (7419,464), (7400,432), (56552,397), (46537,393), (7359,512)] (by decide +kernel)
private theorem r60923 : OptReplay.Span certDb 60923 60924 :=
  OptReplay.advanceRup certDb 60923 [(7400,432), (3087,457), (23350,401), (46537,465), (7527,448), (7419,468), (31773,489), (49577,493), (7434,512)] (by decide +kernel)
private theorem r60924 : OptReplay.Span certDb 60924 60925 :=
  OptReplay.advanceRup certDb 60924 [(3087,457), (46537,465), (7415,460), (7419,468), (93,501), (23507,512)] (by decide +kernel)
private theorem r60925 : OptReplay.Span certDb 60925 60926 :=
  OptReplay.advanceRup certDb 60925 [(93,501), (52922,492), (23507,461), (59568,408), (7415,456), (40738,512)] (by decide +kernel)
private theorem r60926 : OptReplay.Span certDb 60926 60927 :=
  OptReplay.advanceRup certDb 60926 [(22389,507), (7508,330), (32575,371), (7524,378), (60714,426), (607,347), (14127,466), (27415,512)] (by decide +kernel)
private theorem r60927 : OptReplay.Span certDb 60927 60928 :=
  OptReplay.advanceRup certDb 60927 [(7359,392), (36430,445), (16661,488), (52926,11), (1654,505), (52927,266), (60926,458), (22473,75), (57803,427), (7324,330), (7488,298), (673,512)] (by decide +kernel)
private theorem r60928 : OptReplay.Span certDb 60928 60929 :=
  OptReplay.advanceRup certDb 60928 [(47012,213), (60922,453), (45723,451), (7359,392), (42620,425), (37920,473), (124,497), (60923,436), (60772,405), (58088,509), (37476,429), (60924,433), (60925,469), (7419,464), (2949,457), (59486,401), (2961,449), (7415,460), (7502,322), (180,485), (60927,500), (31258,477), (32654,493), (14016,408), (16721,480), (2680,512)] (by decide +kernel)
private theorem r60929 : OptReplay.Span certDb 60929 60930 :=
  OptReplay.advanceRup certDb 60929 [(47012,213), (60928,396), (373,405), (53427,437), (46235,469), (41723,493), (7400,432), (60923,393), (7419,464), (14022,496), (47322,512)] (by decide +kernel)
private theorem r60930 : OptReplay.Span certDb 60930 60931 :=
  OptReplay.advanceRup certDb 60930 [(45711,421), (53427,437), (46217,477), (55845,441), (7400,432), (60923,393), (14039,448), (34685,512)] (by decide +kernel)
private theorem r60931 : OptReplay.Span certDb 60931 60932 :=
  OptReplay.advanceRup certDb 60931 [(49094,409), (14016,512)] (by decide +kernel)
private theorem r60932 : OptReplay.Span certDb 60932 60933 :=
  OptReplay.advanceRup certDb 60932 [(45711,421), (60546,157), (7360,142), (48852,110), (47012,213), (7416,206), (60841,141), (60929,244), (57361,189), (60930,397), (7359,392), (60923,436), (60772,405), (60924,433), (60925,469), (7419,464), (2949,457), (7415,460), (60931,476), (31258,501), (20104,445), (14030,408), (7404,440), (2680,481), (2459,489), (55797,512)] (by decide +kernel)
private theorem r60933 : OptReplay.Span certDb 60933 60934 :=
  OptReplay.advanceRup certDb 60933 [(45711,421), (7380,416), (45723,451), (47012,213), (7359,392), (42620,425), (37920,473), (124,497), (60923,436), (60772,405), (58088,509), (37476,429), (60924,433), (60925,469), (7419,464), (2949,457), (59486,401), (2961,449), (7415,460), (7502,322), (288,413), (180,485), (60927,500), (48928,444), (31258,477), (32654,493), (60912,507), (50225,505), (7524,378), (60714,426), (27415,467), (47543,43), (1251,82), (7305,298), (49100,19), (58337,275), (7286,512)] (by decide +kernel)
private theorem r60934 : OptReplay.Span certDb 60934 60935 :=
  OptReplay.advanceRup certDb 60934 [(45711,421), (7380,416), (60546,157), (47012,213), (60932,196), (53551,141), (56804,245), (60933,396), (373,405), (53427,437), (46235,469), (41723,493), (7400,432), (60923,393), (7419,464), (14022,496), (47322,512)] (by decide +kernel)
private theorem r60935 : OptReplay.Span certDb 60935 60936 :=
  OptReplay.advanceRup certDb 60935 [(7416,206), (56018,239), (915,223), (40725,247), (25752,265), (7360,142), (49959,151), (49928,175), (42072,321), (35985,377), (60904,385), (60921,148), (47012,213), (55918,95), (59078,15), (60896,165), (40402,86), (1255,220), (60516,7), (55789,23), (48852,110), (38355,127), (38423,103), (57530,30), (60546,157), (57224,55), (51981,47), (40403,79), (1243,172), (51528,133), (60893,205), (7346,388), (57994,237), (60934,180), (6195,197), (57396,141), (60853,512)] (by decide +kernel)
private theorem r60936 : OptReplay.Span certDb 60936 60937 :=
  OptReplay.advanceRup certDb 60936 [(49959,151), (52157,213), (56018,239), (46185,79), (55918,149), (51879,156), (1234,22), (38859,165), (60874,39), (1240,512)] (by decide +kernel)
private theorem r60937 : OptReplay.Span certDb 60937 60938 :=
  OptReplay.advanceRup certDb 60937 [(60936,95), (40402,86), (1255,220), (56105,512)] (by decide +kernel)
private theorem r60938 : OptReplay.Span certDb 60938 60939 :=
  OptReplay.advanceRup certDb 60938 [(25752,265), (807,209), (5522,225), (7431,230), (49488,159), (7377,152), (806,217), (45603,240), (48698,137), (7360,142), (5557,177), (5560,161), (5561,145), (5549,201), (809,185), (811,129), (801,233), (49928,175), (7416,206), (60833,294), (40725,247), (915,223), (5939,167), (32175,303), (38541,383), (60935,252), (60937,512)] (by decide +kernel)
private theorem r60939 : OptReplay.Span certDb 60939 60940 :=
  OptReplay.advanceRup certDb 60939 [(53427,437), (46235,469), (38374,485), (55845,441), (7400,432), (7419,464), (7430,480), (56583,512)] (by decide +kernel)
private theorem r60940 : OptReplay.Span certDb 60940 60941 :=
  OptReplay.advanceRup certDb 60940 [(7359,392), (168,489), (7434,492), (59657,497), (36855,440), (279,433), (3179,401), (47692,449), (23626,409), (7400,436), (16661,500), (14030,444), (56177,512)] (by decide +kernel)
private theorem r60941 : OptReplay.Span certDb 60941 60942 :=
  OptReplay.advanceRup certDb 60941 [(60939,397), (7359,392), (45711,421), (168,489), (7434,492), (55957,405), (60940,465), (7419,468), (45717,485), (1873,501), (7430,480), (23507,461), (2663,449), (59218,512)] (by decide +kernel)
private theorem r60942 : OptReplay.Span certDb 60942 60943 :=
  OptReplay.advanceRup certDb 60942 [(50409,481), (7419,468), (7430,484), (45717,512)] (by decide +kernel)
private theorem r60943 : OptReplay.Span certDb 60943 60944 :=
  OptReplay.advanceRup certDb 60943 [(45711,421), (60939,397), (7359,392), (60941,425), (53417,384), (46226,449), (371,409), (362,417), (28493,505), (60942,464), (56485,489), (7434,492), (57618,433), (55957,405), (44719,429), (7400,436), (59568,469), (14030,444), (34629,480), (50221,476), (23834,461), (2641,457), (16711,512)] (by decide +kernel)
private theorem r60944 : OptReplay.Span certDb 60944 60945 :=
  OptReplay.advanceRup certDb 60944 [(371,409), (66,505), (278,449), (56485,489), (7434,492), (57618,433), (7400,436), (59568,469), (49772,512)] (by decide +kernel)
private theorem r60945 : OptReplay.Span certDb 60945 60946 :=
  OptReplay.advanceRup certDb 60945 [(49842,437), (24325,420), (14060,460), (56672,512)] (by decide +kernel)
private theorem r60946 : OptReplay.Span certDb 60946 60947 :=
  OptReplay.advanceRup certDb 60946 [(7419,468), (41778,405), (60945,493), (7542,500), (49963,460), (56742,512)] (by decide +kernel)
private theorem r60947 : OptReplay.Span certDb 60947 60948 :=
  OptReplay.advanceRup certDb 60947 [(7359,392), (358,425), (60944,465), (60946,485), (7430,480), (61,505), (50409,512)] (by decide +kernel)
private theorem r60948 : OptReplay.Span certDb 60948 60949 :=
  OptReplay.advanceRup certDb 60948 [(358,425), (61,505), (50409,512)] (by decide +kernel)
private theorem r60949 : OptReplay.Span certDb 60949 60950 :=
  OptReplay.advanceRup certDb 60949 [(60886,432), (43561,477), (56672,421), (43676,512)] (by decide +kernel)
private theorem r60950 : OptReplay.Span certDb 60950 60951 :=
  OptReplay.advanceRup certDb 60950 [(358,425), (41778,405), (7434,488), (60886,432), (60949,461), (40147,436), (57212,421), (43724,477), (43676,512)] (by decide +kernel)
private theorem r60951 : OptReplay.Span certDb 60951 60952 :=
  OptReplay.advanceRup certDb 60951 [(358,425), (60948,481), (7430,484), (60950,492), (45804,437), (43562,461), (14060,512)] (by decide +kernel)
private theorem r60952 : OptReplay.Span certDb 60952 60953 :=
  OptReplay.advanceRup certDb 60952 [(45804,437), (43562,461), (55954,477), (58061,421), (7400,432), (14060,424), (34866,441), (34023,449), (14039,512)] (by decide +kernel)
private theorem r60953 : OptReplay.Span certDb 60953 60954 :=
  OptReplay.advanceRup certDb 60953 [(7488,298), (1242,42), (57484,11), (52927,266), (56892,315), (5021,339), (7315,58), (7328,82), (23629,512)] (by decide +kernel)
private theorem r60954 : OptReplay.Span certDb 60954 60955 :=
  OptReplay.advanceRup certDb 60954 [(60953,426), (27415,467), (55921,395), (38362,507), (7510,338), (39819,306), (7524,378), (3574,315), (3537,355), (651,275), (7315,58), (7336,98), (7286,18), (48719,11), (26751,42), (34528,115), (6939,75), (34534,90), (24390,512)] (by decide +kernel)
private theorem r60955 : OptReplay.Span certDb 60955 60956 :=
  OptReplay.advanceRup certDb 60955 [(56547,425), (23590,449), (47012,213), (7419,468), (41778,405), (49963,501), (14060,436), (44012,453), (57212,421), (56478,429), (43724,477), (57264,444), (53737,417), (14039,440), (23727,433), (60954,323), (7502,450), (23485,507), (22749,395), (27317,426), (28486,483), (34957,419), (7524,378), (7460,266), (27415,467), (7518,354), (7478,290), (1239,34), (43283,283), (27312,307), (7510,338), (46309,275), (57046,512)] (by decide +kernel)
private theorem r60956 : OptReplay.Span certDb 60956 60957 :=
  OptReplay.advanceRup certDb 60956 [(47012,213), (7419,468), (60951,393), (59540,509), (41778,405), (7430,484), (60952,493), (7434,488), (14022,496), (50226,505), (56547,425), (23590,449), (60955,460), (43561,477), (180,437), (56672,421), (7400,432), (14039,440), (23727,512)] (by decide +kernel)
private theorem r60957 : OptReplay.Span certDb 60957 60958 :=
  OptReplay.advanceRup certDb 60957 [(47012,213), (60947,396), (7419,468), (41778,405), (59540,509), (60951,393), (60956,480), (204,409), (49030,444), (57357,484), (60952,493), (7434,488), (14022,496), (24151,512)] (by decide +kernel)
private theorem r60958 : OptReplay.Span certDb 60958 60959 :=
  OptReplay.advanceRup certDb 60958 [(47012,213), (7431,230), (56120,133), (56105,87), (36480,118), (779,245), (36449,237), (787,189), (56519,141), (56882,79), (41485,23), (57750,55), (1261,110), (1249,204), (7308,46), (37795,103), (22804,39), (35127,181), (928,197), (44738,173), (54325,229), (60943,389), (7346,384), (60947,396), (60957,464), (278,449), (60944,393), (37473,481), (59588,488), (7430,484), (2434,441), (56486,497), (49595,405), (14022,492), (55954,477), (58061,421), (14039,512)] (by decide +kernel)
private theorem r60959 : OptReplay.Span certDb 60959 60960 :=
  OptReplay.advanceRup certDb 60959 [(278,449), (2434,441), (7404,444), (2262,421), (2253,477), (14039,512)] (by decide +kernel)
private theorem r60960 : OptReplay.Span certDb 60960 60961 :=
  OptReplay.advanceRup certDb 60960 [(7419,468), (60952,397), (7359,392), (60945,424), (358,512)] (by decide +kernel)
private theorem r60961 : OptReplay.Span certDb 60961 60962 :=
  OptReplay.advanceRup certDb 60961 [(60960,464), (60959,489), (56215,409), (49430,433), (7400,436), (59568,469), (49772,512)] (by decide +kernel)
private theorem r60962 : OptReplay.Span certDb 60962 60963 :=
  OptReplay.advanceRup certDb 60962 [(7359,392), (7543,476), (36696,473), (47487,453), (56235,445), (16694,512)] (by decide +kernel)
private theorem r60963 : OptReplay.Span certDb 60963 60964 :=
  OptReplay.advanceRup certDb 60963 [(281,425), (66,505), (278,449), (39032,417), (49430,433), (7559,440), (7400,436), (31181,413), (180,461), (184,421), (60962,396), (2581,405), (43724,477), (7426,472), (36696,393), (56788,512)] (by decide +kernel)
private theorem r60964 : OptReplay.Span certDb 60964 60965 :=
  OptReplay.advanceRup certDb 60964 [(5315,297), (31091,369), (52090,360), (25752,265), (42072,321), (35985,377), (25732,337), (56651,509), (184,421), (47524,453), (93,501), (56478,429), (17098,477), (7426,472), (56516,505), (38516,433), (44744,449), (14039,440), (37477,425), (36696,393), (7558,456), (60954,323), (7502,450), (35899,266), (23485,507), (27344,498), (28486,483), (7524,378), (36870,459), (22852,362), (44594,512)] (by decide +kernel)
private theorem r60965 : OptReplay.Span certDb 60965 60966 :=
  OptReplay.advanceRup certDb 60965 [(47012,213), (60963,465), (7419,468), (60964,437), (7400,432), (21858,425), (38516,473), (60946,396), (14060,460), (7426,476), (43561,512)] (by decide +kernel)
private theorem r60966 : OptReplay.Span certDb 60966 60967 :=
  OptReplay.advanceRup certDb 60966 [(7419,468), (41778,405), (60946,396), (14060,460), (43561,477), (56672,421), (60949,393), (7426,472), (14022,496), (56613,449), (2060,441), (14039,512)] (by decide +kernel)
private theorem r60967 : OptReplay.Span certDb 60967 60968 :=
  OptReplay.advanceRup certDb 60967 [(7419,468), (41778,405), (7400,432), (60966,424), (358,393), (34023,449), (23533,497), (14022,512)] (by decide +kernel)
private theorem r60968 : OptReplay.Span certDb 60968 60969 :=
  OptReplay.advanceRup certDb 60968 [(47012,213), (7419,468), (41778,405), (14022,496), (24151,481), (60955,512)] (by decide +kernel)
private theorem r60969 : OptReplay.Span certDb 60969 60970 :=
  OptReplay.advanceRup certDb 60969 [(47012,213), (7419,468), (41778,405), (60967,436), (180,461), (56651,509), (184,421), (17098,477), (7426,472), (48538,505), (60968,392), (60886,432), (43676,512)] (by decide +kernel)
private theorem r60970 : OptReplay.Span certDb 60970 60971 :=
  OptReplay.advanceRup certDb 60970 [(47012,213), (31091,369), (52090,360), (5315,297), (35985,377), (43675,353), (40834,289), (25752,265), (42072,321), (25732,337), (60961,493), (60965,488), (60969,464), (2434,441), (56485,393), (56486,497), (7404,444), (7359,396), (14022,404), (35665,512)] (by decide +kernel)
private theorem r60971 : OptReplay.Span certDb 60971 60972 :=
  OptReplay.advanceRup certDb 60971 [(47514,465), (34600,393), (24151,497), (23529,441), (7419,468), (7359,396), (53420,509), (7404,444), (57357,512)] (by decide +kernel)
private theorem r60972 : OptReplay.Span certDb 60972 60973 :=
  OptReplay.advanceRup certDb 60972 [(204,409), (7419,468), (60948,393), (41778,405), (7359,396), (49030,444), (59540,509), (57357,512)] (by decide +kernel)
private theorem r60973 : OptReplay.Span certDb 60973 60974 :=
  OptReplay.advanceRup certDb 60973 [(47012,213), (7346,384), (60970,485), (7430,480), (200,449), (48799,417), (60971,489), (60972,464), (49430,433), (2628,473), (7400,436), (7426,476), (47487,453), (56235,445), (55962,421), (16694,512)] (by decide +kernel)
private theorem r60974 : OptReplay.Span certDb 60974 60975 :=
  OptReplay.advanceRup certDb 60974 [(45711,421), (46226,449), (358,425), (362,417), (28493,505), (60942,464), (56485,489), (57618,433), (7559,440), (7400,436), (34629,480), (36696,473), (60772,405), (37476,429), (2641,457), (7426,476), (16694,444), (43724,492), (2735,469), (23834,461), (16711,512)] (by decide +kernel)
private theorem r60975 : OptReplay.Span certDb 60975 60976 :=
  OptReplay.advanceRup certDb 60975 [(21382,410), (1257,98), (48761,427), (1242,42), (37976,466), (55945,35), (7296,290), (5146,331), (3487,371), (58382,512)] (by decide +kernel)
private theorem r60976 : OptReplay.Span certDb 60976 60977 :=
  OptReplay.advanceRup certDb 60976 [(21380,418), (37976,466), (2599,459), (102,499), (32575,371), (7522,512)] (by decide +kernel)
private theorem r60977 : OptReplay.Span certDb 60977 60978 :=
  OptReplay.advanceRup certDb 60977 [(45723,451), (45711,421), (48761,411), (49363,459), (55848,512)] (by decide +kernel)
private theorem r60978 : OptReplay.Span certDb 60978 60979 :=
  OptReplay.advanceRup certDb 60978 [(36309,329), (31091,369), (60975,482), (60976,512)] (by decide +kernel)
private theorem r60979 : OptReplay.Span certDb 60979 60980 :=
  OptReplay.advanceRup certDb 60979 [(60910,405), (47083,457), (168,489), (45723,451), (45711,421), (31091,369), (52090,360), (25752,265), (42072,321), (35985,377), (34723,505), (59657,497), (36855,440), (279,433), (47692,449), (23626,409), (2844,473), (3179,401), (7400,436), (14030,444), (7502,322), (7426,476), (37476,429), (46090,509), (2735,469), (60911,378), (323,413), (46219,485), (56205,492), (56634,11), (56177,501), (23834,461), (52927,266), (53392,395), (60977,427), (60978,506), (21868,467), (40604,499), (7522,370), (52087,512)] (by decide +kernel)
private theorem r60980 : OptReplay.Span certDb 60980 60981 :=
  OptReplay.advanceRup certDb 60980 [(35985,377), (40834,289), (7381,166), (922,223), (31091,369), (52090,360), (5315,297), (43675,353), (7431,230), (49488,159), (6101,207), (5785,239), (49928,175), (50327,148), (59079,30), (59080,157), (47012,213), (25752,265), (7360,142), (49959,151), (44252,63), (42072,321), (25732,337), (60958,221), (1255,94), (1148,79), (1055,127), (1249,204), (58002,245), (44738,173), (56836,164), (49024,141), (59234,181), (1264,118), (53163,133), (59241,189), (51551,236), (59240,229), (37192,111), (59232,197), (34619,87), (57963,103), (47637,39), (7321,70), (51547,23), (60973,388), (45711,421), (46232,453), (60939,397), (7359,392), (60974,385), (53417,424), (60910,405), (60979,465), (7419,468), (45717,485), (7430,480), (2663,449), (7527,400), (43731,444), (3179,441), (2735,477), (14039,512)] (by decide +kernel)
private theorem r60981 : OptReplay.Span certDb 60981 60982 :=
  OptReplay.advanceRup certDb 60981 [(362,385), (49094,409), (7346,388), (56549,489), (56070,500), (60923,436), (7434,492), (32654,512)] (by decide +kernel)
private theorem r60982 : OptReplay.Span certDb 60982 60983 :=
  OptReplay.advanceRup certDb 60982 [(60930,384), (60398,505), (55845,441), (357,425), (49071,489), (7559,512)] (by decide +kernel)
private theorem r60983 : OptReplay.Span certDb 60983 60984 :=
  OptReplay.advanceRup certDb 60983 [(7380,416), (60981,393), (7359,396), (60982,389), (7346,384), (48799,481), (33529,449), (49071,489), (7566,456), (7434,492), (3088,433), (45804,437), (7400,512)] (by decide +kernel)
private theorem r60984 : OptReplay.Span certDb 60984 60985 :=
  OptReplay.advanceRup certDb 60984 [(31451,461), (7434,492), (23616,409), (58061,485), (40278,449), (14071,512)] (by decide +kernel)
private theorem r60985 : OptReplay.Span certDb 60985 60986 :=
  OptReplay.advanceRup certDb 60985 [(57357,445), (7404,440), (2458,417), (23727,497), (14045,512)] (by decide +kernel)
private theorem r60986 : OptReplay.Span certDb 60986 60987 :=
  OptReplay.advanceRup certDb 60986 [(52882,19), (7286,274), (651,339), (3597,299), (58814,512)] (by decide +kernel)
private theorem r60987 : OptReplay.Span certDb 60987 60988 :=
  OptReplay.advanceRup certDb 60987 [(35687,405), (59208,453), (45711,389), (7533,468), (49975,509), (350,429), (31451,461), (56047,437), (60984,488), (60985,484), (58061,493), (14022,496), (7563,444), (50226,505), (40348,413), (52787,114), (56547,425), (23590,449), (57351,499), (27344,451), (57179,507), (7502,322), (7524,378), (60986,307), (28708,267), (29086,355), (7278,10), (7336,98), (44217,512)] (by decide +kernel)
private theorem r60988 : OptReplay.Span certDb 60988 60989 :=
  OptReplay.advanceRup certDb 60988 [(45711,389), (56047,437), (35687,405), (31451,461), (350,429), (59208,453), (49975,509), (7400,432), (7533,468), (60987,392), (362,417), (60944,465), (32260,457), (34930,441), (60948,481), (34670,497), (7404,444), (14045,484), (2262,493), (57351,499), (7434,488), (52787,114), (27344,451), (7522,370), (57179,507), (2455,449), (7502,322), (28493,505), (7524,378), (3481,331), (414,339), (412,355), (3487,291), (7508,458), (7510,466), (7518,482), (7478,418), (2599,512)] (by decide +kernel)
private theorem r60989 : OptReplay.Span certDb 60989 60990 :=
  OptReplay.advanceRup certDb 60989 [(41778,405), (362,417), (163,457), (60886,432), (34670,497), (34930,441), (7404,444), (45496,501), (7542,492), (2262,485), (56844,437), (14045,512)] (by decide +kernel)
private theorem r60990 : OptReplay.Span certDb 60990 60991 :=
  OptReplay.advanceRup certDb 60990 [(60983,420), (45711,389), (7346,384), (60988,397), (7359,392), (362,417), (27380,401), (371,409), (60944,465), (7419,468), (41778,405), (60989,489), (7434,492), (60854,432), (32260,457), (34930,441), (34670,497), (7404,444), (16661,500), (45496,512)] (by decide +kernel)
private theorem r60991 : OptReplay.Span certDb 60991 60992 :=
  OptReplay.advanceRup certDb 60991 [(45711,389), (55962,437), (25132,445), (225,397), (7346,384), (7400,432), (7404,440), (7359,392), (34930,512)] (by decide +kernel)
private theorem r60992 : OptReplay.Span certDb 60992 60993 :=
  OptReplay.advanceRup certDb 60992 [(7359,392), (124,497), (3087,457), (46537,465), (23350,401), (7419,468), (31755,409), (27224,501), (56549,489), (16661,512)] (by decide +kernel)
private theorem r60993 : OptReplay.Span certDb 60993 60994 :=
  OptReplay.advanceRup certDb 60993 [(55947,405), (27224,501), (2735,445), (16661,400), (43731,512)] (by decide +kernel)
private theorem r60994 : OptReplay.Span certDb 60994 60995 :=
  OptReplay.advanceRup certDb 60994 [(55947,405), (43724,492), (7359,392), (124,497), (60993,469), (7419,464), (59486,401), (2961,449), (16661,500), (85,485), (31258,461), (14071,512)] (by decide +kernel)
private theorem r60995 : OptReplay.Span certDb 60995 60996 :=
  OptReplay.advanceRup certDb 60995 [(47012,213), (5315,297), (25752,265), (42072,321), (35985,377), (716,313), (25732,337), (7359,392), (362,385), (42620,425), (37920,473), (124,497), (7346,388), (45723,451), (60923,436), (55947,405), (49345,429), (43724,492), (60992,433), (60994,488), (163,457), (56549,408), (2457,441), (7558,464), (56909,505), (2962,449), (7404,444), (7502,322), (2735,469), (60911,378), (56177,501), (56634,11), (52927,266), (60977,427), (28708,306), (7488,298), (56121,315), (37925,331), (3553,355), (45392,347), (3494,371), (7315,58), (7500,442), (58382,467), (7336,98), (14127,506), (56110,27), (56086,512)] (by decide +kernel)
private theorem r60996 : OptReplay.Span certDb 60996 60997 :=
  OptReplay.advanceRup certDb 60996 [(31091,369), (52090,360), (5315,297), (35985,377), (43675,353), (7431,230), (40834,289), (7381,166), (5785,239), (49488,159), (922,223), (49928,175), (6101,207), (50327,148), (59079,30), (48814,7), (25752,265), (7360,142), (59078,15), (59080,157), (47012,213), (49959,151), (44252,63), (36309,329), (42072,321), (25732,337), (1264,118), (7424,220), (56114,127), (49933,79), (44253,237), (41485,23), (49945,141), (8904,86), (1249,204), (56577,47), (59244,189), (59232,197), (56031,103), (6064,181), (1243,172), (51528,133), (42167,165), (60990,476), (60991,421), (7380,416), (60995,396), (46217,389), (55954,493), (7346,384), (7434,488), (362,393), (49595,405), (2458,441), (14022,496), (49091,512)] (by decide +kernel)
private theorem r60997 : OptReplay.Span certDb 60997 60998 :=
  OptReplay.advanceRup certDb 60997 [(60991,421), (43561,461), (55954,493), (7380,416), (7415,456), (7434,488), (36637,409), (56467,433), (2446,401), (2458,441), (7546,512)] (by decide +kernel)
private theorem r60998 : OptReplay.Span certDb 60998 60999 :=
  OptReplay.advanceRup certDb 60998 [(840,141), (838,181), (828,237), (47012,213), (7355,228), (7346,384), (56799,220), (54325,172), (831,165), (5658,189), (5696,205), (60997,477), (60983,420), (56047,437), (31451,461), (350,429), (49975,509), (56051,501), (7400,432), (7562,468), (7415,456), (60984,488), (275,465), (162,425), (56440,449), (34995,505), (34794,472), (56153,497), (19196,441), (7404,444), (57357,484), (57351,499), (58061,493), (27344,451), (7522,370), (1263,114), (57179,507), (7502,322), (7524,378), (412,355), (32583,267), (56896,275), (7336,98), (7278,10), (7286,18), (48719,512)] (by decide +kernel)
private theorem r60999 : OptReplay.Span certDb 60999 61000 :=
  OptReplay.advanceRup certDb 60999 [(828,237), (47012,213), (51528,46), (58909,204), (56577,119), (35534,512)] (by decide +kernel)
private theorem r61000 : OptReplay.Span certDb 61000 61001 :=
  OptReplay.advanceRup certDb 61000 [(7355,228), (56799,220), (54325,172), (5696,205), (5677,197), (5658,189), (831,165), (840,141), (838,181), (828,237), (47012,213), (7346,384), (60998,392), (60997,477), (60983,420), (56047,437), (31451,461), (7400,432), (7415,456), (32260,512)] (by decide +kernel)
private theorem r61001 : OptReplay.Span certDb 61001 61002 :=
  OptReplay.advanceRup certDb 61001 [(7355,228), (56799,220), (5677,197), (5658,189), (831,165), (840,141), (838,181), (828,237), (47012,213), (61000,388), (45711,421), (46217,477), (60983,512)] (by decide +kernel)
private theorem r61002 : OptReplay.Span certDb 61002 61003 :=
  OptReplay.advanceRup certDb 61002 [(45711,421), (7380,416), (60983,476), (362,385), (42620,425), (124,497), (55947,405), (60923,436), (60924,433), (43724,492), (60925,469), (7419,464), (2961,449), (2949,457), (7415,460), (23834,445), (7404,440), (14030,408), (57498,480), (55849,512)] (by decide +kernel)
private theorem r61003 : OptReplay.Span certDb 61003 61004 :=
  OptReplay.advanceRup certDb 61003 [(726,281), (35985,377), (36309,329), (40834,289), (31091,369), (52090,360), (5315,297), (43675,353), (25732,337), (716,313), (60659,375), (60832,214), (42072,321), (25752,265), (60837,192), (809,185), (5549,201), (5522,225), (60839,190), (60840,319), (807,209), (811,129), (801,233), (7468,366), (43837,310), (60838,327), (60834,343), (49928,175), (7431,230), (49488,159), (7377,152), (806,217), (5561,145), (5560,161), (5557,177), (45603,240), (48698,137), (7360,142), (49959,151), (60938,334), (4762,295), (45860,383), (7381,166), (60654,247), (922,223), (6101,207), (5785,239), (50327,148), (44252,63), (47012,213), (59080,157), (59079,30), (59078,15), (60980,253), (60996,244), (828,237), (838,181), (840,141), (1261,110), (40357,23), (37795,103), (48404,86), (56699,38), (60999,133), (7355,228), (56799,220), (54325,172), (831,165), (5658,189), (5677,197), (5696,205), (61001,397), (7359,392), (61002,389), (7346,384), (362,417), (371,409), (7380,420), (60991,477), (14016,456), (163,489), (32260,433), (7434,492), (60854,512)] (by decide +kernel)
private theorem r61004 : OptReplay.Span certDb 61004 61005 :=
  OptReplay.advanceRup certDb 61004 [(726,281), (716,313), (31091,369), (35985,377), (42072,321), (25752,265), (5315,297), (25732,337), (36309,329), (40834,289), (52090,360), (43675,353), (60659,375), (60832,214), (60837,192), (809,185), (5549,201), (5522,225), (60839,190), (61003,358), (554,295), (4512,335), (7416,206), (6101,167), (55383,159), (7381,160), (7377,152), (5560,512)] (by decide +kernel)
private theorem r61005 : OptReplay.Span certDb 61005 61006 :=
  OptReplay.advanceRup certDb 61005 [(7416,206), (40725,247), (7439,240), (798,209), (796,225), (7392,176), (7431,230), (851,161), (5939,167), (7381,512)] (by decide +kernel)
private theorem r61006 : OptReplay.Span certDb 61006 61007 :=
  OptReplay.advanceRup certDb 61006 [(53884,176), (21798,241), (42326,247), (7439,512)] (by decide +kernel)
private theorem r61007 : OptReplay.Span certDb 61007 61008 :=
  OptReplay.advanceRup certDb 61007 [(25732,337), (726,281), (716,313), (31091,369), (5315,297), (35985,377), (36309,329), (40834,289), (52090,360), (43675,353), (60659,375), (7468,366), (43837,310), (42072,321), (25752,265), (60832,214), (60837,192), (60834,343), (49928,175), (61004,169), (7391,302), (32175,295), (695,319), (663,335), (4192,359), (61005,200), (56679,153), (7377,158), (61006,137), (7360,142), (49380,185), (56115,191), (7405,512)] (by decide +kernel)
private theorem r61008 : OptReplay.Span certDb 61008 61009 :=
  OptReplay.advanceRup certDb 61008 [(726,281), (716,313), (31091,369), (35985,377), (42072,321), (25752,265), (5315,297), (25732,337), (36309,329), (40834,289), (52090,360), (43675,353), (60659,375), (60832,214), (60837,192), (60834,343), (49928,175), (7468,366), (43837,310), (61007,286), (664,335), (23621,295), (18506,319), (40673,303), (7391,168), (809,185), (5549,201), (7405,190), (7416,206), (40725,247), (6101,167), (7439,240), (7381,160), (797,217), (49349,137), (5560,153), (7362,512)] (by decide +kernel)
private theorem r61009 : OptReplay.Span certDb 61009 61010 :=
  OptReplay.advanceRup certDb 61009 [(726,281), (716,313), (31091,369), (35985,377), (42072,321), (25752,265), (5315,297), (25732,337), (36309,329), (40834,289), (52090,360), (43675,353), (60659,375), (60832,214), (60837,192), (49928,175), (61008,270), (593,287), (729,303), (739,295), (42344,319), (22428,335), (3300,383), (36740,359), (7391,168), (809,185), (60833,191), (7405,512)] (by decide +kernel)
private theorem r61010 : OptReplay.Span certDb 61010 61011 :=
  OptReplay.advanceRup certDb 61010 [(371,409), (163,489), (32260,433), (7434,492), (59568,512)] (by decide +kernel)
private theorem r61011 : OptReplay.Span certDb 61011 61012 :=
  OptReplay.advanceRup certDb 61011 [(853,137), (7359,392), (851,177), (7346,384), (371,409), (60944,465), (7419,468), (61010,457), (33402,476), (7415,460), (60991,421), (35193,493), (38464,412), (40344,512)] (by decide +kernel)
private theorem r61012 : OptReplay.Span certDb 61012 61013 :=
  OptReplay.advanceRup certDb 61012 [(27224,501), (2735,445), (23507,461), (7404,440), (7415,456), (1729,512)] (by decide +kernel)
private theorem r61013 : OptReplay.Span certDb 61013 61014 :=
  OptReplay.advanceRup certDb 61013 [(55947,405), (38361,509), (7442,504), (61012,469), (7419,464), (1654,489), (59545,401), (7434,492), (23415,409), (47649,457), (7415,460), (23834,445), (7404,440), (14030,432), (56197,512)] (by decide +kernel)
private theorem r61014 : OptReplay.Span certDb 61014 61015 :=
  OptReplay.advanceRup certDb 61014 [(56070,500), (45711,421), (46743,429), (56998,453), (7555,512)] (by decide +kernel)
private theorem r61015 : OptReplay.Span certDb 61015 61016 :=
  OptReplay.advanceRup certDb 61015 [(1729,457), (68,409), (33402,512)] (by decide +kernel)
private theorem r61016 : OptReplay.Span certDb 61016 61017 :=
  OptReplay.advanceRup certDb 61016 [(45711,421), (5755,209), (847,217), (851,177), (853,137), (40481,449), (61015,505), (7442,508), (35,413), (35093,493), (46090,437), (33991,385), (7434,488), (7400,432), (57498,480), (19106,512)] (by decide +kernel)
private theorem r61017 : OptReplay.Span certDb 61017 61018 :=
  OptReplay.advanceRup certDb 61017 [(36855,425), (7442,508), (50331,481), (36926,457), (7559,488), (35093,493), (41716,453), (48390,485), (16721,448), (2432,512)] (by decide +kernel)
private theorem r61018 : OptReplay.Span certDb 61018 61019 :=
  OptReplay.advanceRup certDb 61018 [(845,225), (61016,441), (61017,504), (1654,489), (59545,401), (23415,409), (47649,457), (40736,512)] (by decide +kernel)
private theorem r61019 : OptReplay.Span certDb 61019 61020 :=
  OptReplay.advanceRup certDb 61019 [(996,129), (5755,209), (851,177), (853,137), (7359,392), (61011,388), (61013,477), (56070,500), (61018,465), (7419,468), (1873,493), (93,437), (7434,488), (7400,432), (163,457), (56510,409), (33402,512)] (by decide +kernel)
private theorem r61020 : OptReplay.Span certDb 61020 61021 :=
  OptReplay.advanceRup certDb 61020 [(60398,505), (53427,437), (46013,460), (7442,508), (56821,512)] (by decide +kernel)
private theorem r61021 : OptReplay.Span certDb 61021 61022 :=
  OptReplay.advanceRup certDb 61021 [(59540,469), (28004,429), (49975,421), (45575,405), (49993,453), (7533,512)] (by decide +kernel)
private theorem r61022 : OptReplay.Span certDb 61022 61023 :=
  OptReplay.advanceRup certDb 61022 [(645,339), (3586,379), (5136,299), (7510,466), (54048,512)] (by decide +kernel)
private theorem r61023 : OptReplay.Span certDb 61023 61024 :=
  OptReplay.advanceRup certDb 61023 [(61022,323), (7502,450), (22749,395), (34957,419), (7460,266), (7478,290), (48712,275), (56431,512)] (by decide +kernel)
private theorem r61024 : OptReplay.Span certDb 61024 61025 :=
  OptReplay.advanceRup certDb 61024 [(27344,498), (34957,419), (22942,403), (48114,512)] (by decide +kernel)
private theorem r61025 : OptReplay.Span certDb 61025 61026 :=
  OptReplay.advanceRup certDb 61025 [(7400,432), (61021,509), (7442,504), (66,465), (35701,425), (39227,457), (1748,401), (1635,497), (7419,468), (7415,460), (27460,417), (24071,441), (57063,501), (258,453), (43561,477), (43562,493), (31451,421), (57523,75), (7404,444), (7554,484), (7434,488), (7324,330), (24099,59), (41573,472), (1649,393), (23599,449), (61023,315), (7315,62), (7500,442), (1193,71), (61024,451), (7502,322), (565,355), (645,339), (7336,98), (7510,466), (60706,379), (48746,11), (54048,298), (7278,266), (673,512)] (by decide +kernel)
private theorem r61026 : OptReplay.Span certDb 61026 61027 :=
  OptReplay.advanceRup certDb 61026 [(7442,504), (23455,461), (34995,457), (7415,512)] (by decide +kernel)
private theorem r61027 : OptReplay.Span certDb 61027 61028 :=
  OptReplay.advanceRup certDb 61027 [(61025,436), (45804,493), (7434,488), (61026,508), (59540,469), (7419,464), (2434,441), (56486,497), (7404,444), (24286,457), (56514,461), (7415,512)] (by decide +kernel)
private theorem r61028 : OptReplay.Span certDb 61028 61029 :=
  OptReplay.advanceRup certDb 61028 [(47012,213), (996,129), (5755,209), (851,177), (845,225), (7405,190), (56018,239), (838,181), (840,141), (57361,189), (5677,197), (61019,396), (61020,389), (7346,384), (61027,512)] (by decide +kernel)
private theorem r61029 : OptReplay.Span certDb 61029 61030 :=
  OptReplay.advanceRup certDb 61029 [(45804,493), (7434,488), (61026,508), (59540,469), (56671,485), (7419,464), (60944,393), (56486,497), (53420,512)] (by decide +kernel)
private theorem r61030 : OptReplay.Span certDb 61030 61031 :=
  OptReplay.advanceRup certDb 61030 [(61029,437), (7400,432), (61021,509), (7442,504), (66,465), (39227,457), (7419,468), (7415,460), (41778,405), (43562,493), (7434,488), (41573,472), (48538,512)] (by decide +kernel)
private theorem r61031 : OptReplay.Span certDb 61031 61032 :=
  OptReplay.advanceRup certDb 61031 [(47012,213), (61020,389), (7346,384), (61027,188), (43563,141), (61030,512)] (by decide +kernel)
private theorem r61032 : OptReplay.Span certDb 61032 61033 :=
  OptReplay.advanceRup certDb 61032 [(851,177), (371,409), (60944,465), (7419,468), (61010,457), (33402,476), (7415,460), (56673,492), (56271,512)] (by decide +kernel)
private theorem r61033 : OptReplay.Span certDb 61033 61034 :=
  OptReplay.advanceRup certDb 61033 [(55109,197), (60841,512)] (by decide +kernel)
private theorem r61034 : OptReplay.Span certDb 61034 61035 :=
  OptReplay.advanceRup certDb 61034 [(7346,384), (61032,512)] (by decide +kernel)
private theorem r61035 : OptReplay.Span certDb 61035 61036 :=
  OptReplay.advanceRup certDb 61035 [(7359,392), (27380,401), (55957,405), (35093,509), (7442,504), (66,465), (28493,448), (23255,432), (7419,468), (38704,497), (2455,489), (1873,501), (16661,512)] (by decide +kernel)
private theorem r61036 : OptReplay.Span certDb 61036 61037 :=
  OptReplay.advanceRup certDb 61036 [(7359,392), (362,417), (371,409), (61035,493), (52922,500), (41729,444), (7434,488), (31284,460), (2455,449), (163,457), (60886,432), (32255,497), (46123,512)] (by decide +kernel)
private theorem r61037 : OptReplay.Span certDb 61037 61038 :=
  OptReplay.advanceRup certDb 61037 [(851,177), (845,225), (52922,500), (41729,444), (7434,488), (31284,460), (163,457), (56911,409), (33402,476), (46123,496), (38361,509), (25749,505), (7442,512)] (by decide +kernel)
private theorem r61038 : OptReplay.Span certDb 61038 61039 :=
  OptReplay.advanceRup certDb 61038 [(163,457), (56911,409), (1654,465), (25749,497), (7415,460), (7419,468), (46123,501), (23507,512)] (by decide +kernel)
private theorem r61039 : OptReplay.Span certDb 61039 61040 :=
  OptReplay.advanceRup certDb 61039 [(55957,405), (45711,421), (7359,392), (56070,476), (16661,400), (49589,485), (59545,465), (7554,436), (7419,468), (60925,432), (23507,461), (38893,448), (7415,456), (56544,512)] (by decide +kernel)
private theorem r61040 : OptReplay.Span certDb 61040 61041 :=
  OptReplay.advanceRup certDb 61040 [(845,225), (851,177), (5755,209), (853,137), (7359,392), (61037,492), (35093,509), (7442,504), (61038,489), (61039,500), (1873,469), (7419,464), (61018,476), (59545,401), (47649,457), (46046,461), (7415,512)] (by decide +kernel)
private theorem r61041 : OptReplay.Span certDb 61041 61042 :=
  OptReplay.advanceRup certDb 61041 [(845,225), (853,137), (851,177), (5755,209), (47012,213), (61036,385), (7359,392), (847,217), (60929,417), (61037,492), (35093,509), (7442,504), (61040,496), (56517,401), (1638,425), (56,465), (27318,448), (59400,457), (7419,468), (7415,460), (1873,501), (23507,512)] (by decide +kernel)
private theorem r61042 : OptReplay.Span certDb 61042 61043 :=
  OptReplay.advanceRup certDb 61042 [(61014,444), (5755,209), (124,417), (61037,492), (40406,413), (35093,509), (57529,469), (7442,504), (7419,464), (56,512)] (by decide +kernel)
private theorem r61043 : OptReplay.Span certDb 61043 61044 :=
  OptReplay.advanceRup certDb 61043 [(56070,500), (45711,421), (851,177), (845,225), (61037,492), (50221,437), (85,485), (14045,512)] (by decide +kernel)
private theorem r61044 : OptReplay.Span certDb 61044 61045 :=
  OptReplay.advanceRup certDb 61044 [(7405,190), (6101,167), (7381,160), (996,129), (5755,209), (49928,175), (7391,168), (5725,233), (851,177), (853,137), (6209,145), (845,225), (56001,159), (41292,142), (40725,247), (915,223), (60937,253), (56018,239), (48998,151), (47012,213), (55918,95), (59078,15), (60896,165), (40402,86), (1255,220), (1240,38), (60516,7), (55789,23), (48852,110), (38355,127), (38423,103), (60546,157), (40403,79), (56098,55), (51981,47), (1243,172), (51528,133), (60893,205), (57994,237), (61028,245), (1264,118), (49642,63), (6539,71), (32800,181), (61031,397), (61033,141), (7359,392), (61034,388), (61036,385), (61041,196), (991,189), (61013,477), (56070,500), (61014,444), (61042,497), (61043,416), (60922,453), (60923,436), (60924,433), (40733,509), (32654,493), (7442,504), (7434,488), (56909,409), (56549,512)] (by decide +kernel)
private theorem r61045 : OptReplay.Span certDb 61045 61046 :=
  OptReplay.advanceRup certDb 61045 [(56482,189), (7397,512)] (by decide +kernel)
private theorem r61046 : OptReplay.Span certDb 61046 61047 :=
  OptReplay.advanceRup certDb 61046 [(7415,456), (45458,512)] (by decide +kernel)
private theorem r61047 : OptReplay.Span certDb 61047 61048 :=
  OptReplay.advanceRup certDb 61047 [(55957,405), (35093,509), (7369,400), (7442,504), (39778,441), (7404,444), (61046,460), (23834,477), (23334,437), (7426,472), (7400,432), (52816,512)] (by decide +kernel)
private theorem r61048 : OptReplay.Span certDb 61048 61049 :=
  OptReplay.advanceRup certDb 61048 [(242,457), (52071,429), (62,465), (1649,489), (56131,441), (31043,448), (39218,432), (41431,425), (2836,401), (16712,508), (7369,404), (44148,512)] (by decide +kernel)
private theorem r61049 : OptReplay.Span certDb 61049 61050 :=
  OptReplay.advanceRup certDb 61049 [(41729,444), (45723,451), (45711,421), (7426,472), (61048,505), (7442,508), (42714,378), (28467,449), (44148,405), (35,413), (46090,437), (28000,429), (26100,469), (414,339), (7502,322), (49053,123), (54481,512)] (by decide +kernel)
private theorem r61050 : OptReplay.Span certDb 61050 61051 :=
  OptReplay.advanceRup certDb 61050 [(41729,444), (55947,405), (46219,485), (43724,437), (7369,400), (7430,480), (7400,432), (34935,512)] (by decide +kernel)
private theorem r61051 : OptReplay.Span certDb 61051 61052 :=
  OptReplay.advanceRup certDb 61051 [(1234,22), (7354,212), (60920,205), (60906,173), (59699,15), (40725,247), (54987,244), (827,229), (48325,62), (44690,119), (46232,453), (24308,55), (26696,71), (61047,493), (52922,500), (61050,477), (7426,472), (61049,371), (119,497), (60770,512)] (by decide +kernel)
private theorem r61052 : OptReplay.Span certDb 61052 61053 :=
  OptReplay.advanceRup certDb 61052 [(37918,401), (40732,481), (7369,404), (7430,484), (56403,512)] (by decide +kernel)
private theorem r61053 : OptReplay.Span certDb 61053 61054 :=
  OptReplay.advanceRup certDb 61053 [(52922,500), (41729,444), (61050,477), (31284,460), (7426,472), (119,497), (242,457), (37920,417), (61052,433), (7400,436), (7550,480), (60772,405), (46090,509), (93,469), (55756,465), (7442,504), (39218,512)] (by decide +kernel)
private theorem r61054 : OptReplay.Span certDb 61054 61055 :=
  OptReplay.advanceRup certDb 61054 [(40406,413), (45711,421), (7426,472), (61014,444), (50221,437), (7543,460), (61052,433), (7400,512)] (by decide +kernel)
private theorem r61055 : OptReplay.Span certDb 61055 61056 :=
  OptReplay.advanceRup certDb 61055 [(1234,22), (60863,181), (60908,141), (7359,392), (54236,133), (7354,212), (60906,173), (61045,236), (61051,188), (5690,245), (5989,229), (61053,492), (55957,405), (35093,509), (7369,400), (7442,504), (27380,385), (39778,441), (1752,425), (59545,465), (61054,476), (49589,485), (7430,480), (60418,417), (57140,449), (27486,473), (7551,512)] (by decide +kernel)
private theorem r61056 : OptReplay.Span certDb 61056 61057 :=
  OptReplay.advanceRup certDb 61056 [(1234,22), (54236,133), (7354,212), (60920,205), (60863,181), (60908,141), (7359,392), (61055,389), (7346,384), (27380,401), (39767,441), (45976,457), (7369,404), (7415,460), (34670,497), (41778,469), (13995,448), (200,481), (2842,473), (7426,476), (39772,445), (7404,188), (5690,245), (5989,229), (14075,508), (7430,484), (21449,420), (46969,429), (20469,512)] (by decide +kernel)
private theorem r61057 : OptReplay.Span certDb 61057 61058 :=
  OptReplay.advanceRup certDb 61057 [(27380,401), (45976,457), (7369,404), (7415,460), (56050,512)] (by decide +kernel)
private theorem r61058 : OptReplay.Span certDb 61058 61059 :=
  OptReplay.advanceRup certDb 61058 [(5989,229), (41778,469), (60866,456), (58084,512)] (by decide +kernel)
private theorem r61059 : OptReplay.Span certDb 61059 61060 :=
  OptReplay.advanceRup certDb 61059 [(2446,489), (39209,473), (23194,433), (7426,476), (7400,436), (55954,493), (43724,512)] (by decide +kernel)
private theorem r61060 : OptReplay.Span certDb 61060 61061 :=
  OptReplay.advanceRup certDb 61060 [(61057,393), (5690,245), (61058,405), (7369,400), (370,409), (61059,457), (7415,460), (7539,472), (43562,493), (56826,497), (14022,512)] (by decide +kernel)
private theorem r61061 : OptReplay.Span certDb 61061 61062 :=
  OptReplay.advanceRup certDb 61061 [(61057,393), (7369,400), (370,409), (61059,457), (7539,472), (42327,441), (39770,445), (7404,512)] (by decide +kernel)
private theorem r61062 : OptReplay.Span certDb 61062 61063 :=
  OptReplay.advanceRup certDb 61062 [(7405,190), (49928,175), (45001,255), (7443,382), (391,303), (7391,168), (45860,335), (383,359), (49305,206), (40725,247), (915,223), (56001,159), (56018,239), (6101,167), (7439,240), (7377,152), (48998,151), (41292,142), (7381,160), (60937,253), (845,225), (6209,145), (853,137), (851,177), (847,217), (5725,233), (5755,209), (996,129), (61044,149), (1234,22), (60843,87), (60874,39), (40402,94), (1240,164), (59699,15), (46185,79), (55912,221), (60891,197), (51879,156), (54236,133), (60863,181), (7354,212), (60908,141), (60906,173), (60920,205), (1243,46), (60048,7), (60844,102), (50915,31), (61045,236), (61056,396), (61020,389), (7346,384), (61060,189), (54987,244), (827,229), (61061,404), (41778,469), (56050,461), (58084,457), (7415,512)] (by decide +kernel)
private theorem r61063 : OptReplay.Span certDb 61063 61064 :=
  OptReplay.advanceRup certDb 61063 [(41778,469), (59600,437), (49595,489), (7419,464), (7400,432), (49430,512)] (by decide +kernel)
private theorem r61064 : OptReplay.Span certDb 61064 61065 :=
  OptReplay.advanceRup certDb 61064 [(7419,464), (7533,452), (278,449), (59208,421), (39768,477), (14039,440), (7426,472), (55760,480), (46222,512)] (by decide +kernel)
private theorem r61065 : OptReplay.Span certDb 61065 61066 :=
  OptReplay.advanceRup certDb 61065 [(2628,481), (2820,417), (13997,408), (49286,512)] (by decide +kernel)
private theorem r61066 : OptReplay.Span certDb 61066 61067 :=
  OptReplay.advanceRup certDb 61066 [(59540,509), (939,217), (46984,137), (278,449), (61065,473), (7426,476), (43561,461), (55954,493), (39768,453), (55930,429), (56867,484), (27224,501), (40152,444), (60963,488), (53738,417), (2434,441), (7551,512)] (by decide +kernel)
private theorem r61067 : OptReplay.Span certDb 61067 61068 :=
  OptReplay.advanceRup certDb 61067 [(40443,505), (7426,476), (7570,496), (55954,493), (45803,489), (43724,437), (7400,432), (115,481), (23616,409), (13997,512)] (by decide +kernel)
private theorem r61068 : OptReplay.Span certDb 61068 61069 :=
  OptReplay.advanceRup certDb 61068 [(55954,493), (43724,437), (7400,432), (38516,488), (45803,497), (51550,393), (44816,512)] (by decide +kernel)
private theorem r61069 : OptReplay.Span certDb 61069 61070 :=
  OptReplay.advanceRup certDb 61069 [(13997,408), (7430,484), (58907,441), (45706,449), (58061,421), (14039,512)] (by decide +kernel)
private theorem r61070 : OptReplay.Span certDb 61070 61071 :=
  OptReplay.advanceRup certDb 61070 [(60939,389), (40443,505), (45804,437), (7400,432), (61069,480), (22420,449), (60972,484), (2634,441), (58061,421), (14039,512)] (by decide +kernel)
private theorem r61071 : OptReplay.Span certDb 61071 61072 :=
  OptReplay.advanceRup certDb 61071 [(45803,497), (51550,393), (44816,512)] (by decide +kernel)
private theorem r61072 : OptReplay.Span certDb 61072 61073 :=
  OptReplay.advanceRup certDb 61072 [(716,313), (7405,190), (25752,265), (46984,137), (7360,142), (56115,159), (49928,175), (50327,148), (59079,30), (59080,157), (47012,213), (49959,151), (44252,63), (939,217), (879,233), (1255,94), (43653,173), (1148,79), (1055,127), (1243,46), (1249,204), (51878,245), (56033,39), (49024,141), (59234,181), (59241,189), (59232,197), (56802,133), (1264,118), (51551,236), (59240,229), (20164,87), (57963,103), (33494,70), (60939,389), (51547,23), (7346,384), (61063,405), (61064,468), (59540,509), (61066,465), (61067,472), (61068,477), (61070,493), (61071,489), (38516,433), (7400,436), (60964,485), (23455,461), (57157,512)] (by decide +kernel)
private theorem r61073 : OptReplay.Span certDb 61073 61074 :=
  OptReplay.advanceRup certDb 61073 [(7434,488), (45803,497), (51550,393), (14022,512)] (by decide +kernel)
private theorem r61074 : OptReplay.Span certDb 61074 61075 :=
  OptReplay.advanceRup certDb 61074 [(45804,437), (7400,432), (55954,477), (40443,505), (61070,473), (46680,409), (7570,496), (13997,480), (115,512)] (by decide +kernel)
private theorem r61075 : OptReplay.Span certDb 61075 61076 :=
  OptReplay.advanceRup certDb 61075 [(61063,405), (61073,492), (45804,437), (7400,432), (61074,464), (275,457), (2972,409), (49430,488), (35658,393), (61065,473), (7539,512)] (by decide +kernel)
private theorem r61076 : OptReplay.Span certDb 61076 61077 :=
  OptReplay.advanceRup certDb 61076 [(61075,508), (59540,469), (55928,493), (56671,485), (7434,488), (7430,480), (60971,512)] (by decide +kernel)
private theorem r61077 : OptReplay.Span certDb 61077 61078 :=
  OptReplay.advanceRup certDb 61077 [(48832,133), (7346,384), (47012,213), (54325,229), (7397,252), (779,245), (61076,512)] (by decide +kernel)
private theorem r61078 : OptReplay.Span certDb 61078 61079 :=
  OptReplay.advanceRup certDb 61078 [(55714,181), (56543,197), (933,189), (42167,205), (17266,228), (1249,78), (50213,253), (831,245), (42031,38), (36985,512)] (by decide +kernel)
private theorem r61079 : OptReplay.Span certDb 61079 61080 :=
  OptReplay.advanceRup certDb 61079 [(716,313), (7405,190), (25752,265), (46984,137), (7360,142), (56115,159), (49928,175), (50327,148), (59079,30), (59080,157), (47012,213), (49959,151), (44252,63), (45001,255), (41279,230), (939,217), (879,233), (61072,220), (933,189), (49945,141), (55714,181), (5859,237), (56543,197), (1261,110), (51602,23), (61078,173), (54325,229), (61077,388), (60939,512)] (by decide +kernel)
private theorem r61080 : OptReplay.Span certDb 61080 61081 :=
  OptReplay.advanceRup certDb 61080 [(7359,392), (362,417), (358,425), (27380,401), (371,409), (46226,449), (28493,505), (60942,464), (56485,489), (7434,492), (49430,433), (34629,480), (55957,405), (7400,436), (14030,444), (2091,497), (56177,501), (16661,512)] (by decide +kernel)
private theorem r61081 : OptReplay.Span certDb 61081 61082 :=
  OptReplay.advanceRup certDb 61081 [(47012,213), (48832,133), (7355,252), (58955,204), (44738,173), (7359,392), (5859,237), (779,245), (61080,385), (53417,424), (168,489), (7434,492), (55957,405), (60940,465), (7419,468), (45717,485), (56299,445), (1873,501), (7430,480), (43731,401), (16661,496), (31127,512)] (by decide +kernel)
private theorem r61082 : OptReplay.Span certDb 61082 61083 :=
  OptReplay.advanceRup certDb 61082 [(35093,509), (40406,413), (45711,421), (59656,497), (2663,449), (34740,433), (38880,505), (7400,436), (50221,476), (49589,485), (16637,408), (32147,400), (369,512)] (by decide +kernel)
private theorem r61083 : OptReplay.Span certDb 61083 61084 :=
  OptReplay.advanceRup certDb 61083 [(46698,444), (37493,500), (85,512)] (by decide +kernel)
private theorem r61084 : OptReplay.Span certDb 61084 61085 :=
  OptReplay.advanceRup certDb 61084 [(44719,429), (61082,481), (7430,484), (61083,512)] (by decide +kernel)
private theorem r61085 : OptReplay.Span certDb 61085 61086 :=
  OptReplay.advanceRup certDb 61085 [(45717,469), (43642,437), (7419,464), (7400,432), (279,512)] (by decide +kernel)
private theorem r61086 : OptReplay.Span certDb 61086 61087 :=
  OptReplay.advanceRup certDb 61086 [(45711,421), (53417,424), (60910,405), (61084,493), (52922,500), (41729,444), (61085,485), (7430,480), (59656,497), (2663,449), (53414,472), (34740,433), (2844,441), (7400,436), (14039,476), (43724,512)] (by decide +kernel)
private theorem r61087 : OptReplay.Span certDb 61087 61088 :=
  OptReplay.advanceRup certDb 61087 [(7359,392), (47012,213), (48832,133), (7355,252), (58955,204), (44738,173), (61081,221), (1255,94), (1148,79), (51878,245), (57956,197), (61086,384), (362,417), (358,425), (371,409), (46226,449), (28493,505), (60942,464), (56485,489), (49430,433), (7559,440), (7400,436), (34629,480), (46222,473), (60772,405), (46090,509), (49030,444), (2091,497), (7426,476), (24436,469), (14075,512)] (by decide +kernel)
private theorem r61088 : OptReplay.Span certDb 61088 61089 :=
  OptReplay.advanceRup certDb 61088 [(874,237), (1008,173), (5702,245), (933,221), (51551,512)] (by decide +kernel)
private theorem r61089 : OptReplay.Span certDb 61089 61090 :=
  OptReplay.advanceRup certDb 61089 [(49928,175), (50327,148), (59079,30), (59080,157), (44252,63), (45001,255), (41279,230), (61088,189), (61087,228), (831,245), (1264,118), (49933,79), (1249,204), (42167,173), (59240,512)] (by decide +kernel)
private theorem r61090 : OptReplay.Span certDb 61090 61091 :=
  OptReplay.advanceRup certDb 61090 [(49928,175), (50327,148), (59079,30), (59080,157), (47012,213), (61089,140), (876,237), (1025,173), (935,221), (35934,189), (53572,253), (53425,197), (49024,205), (44825,229), (7413,512)] (by decide +kernel)
private theorem r61091 : OptReplay.Span certDb 61091 61092 :=
  OptReplay.advanceRup certDb 61091 [(47012,213), (55675,173), (838,245), (56055,237), (6197,197), (55714,221), (57396,141), (51551,512)] (by decide +kernel)
private theorem r61092 : OptReplay.Span certDb 61092 61093 :=
  OptReplay.advanceRup certDb 61092 [(7359,392), (371,409), (362,417), (7400,436), (53642,440), (324,405), (58088,509), (23455,461), (323,413), (3142,449), (41586,421), (60962,512)] (by decide +kernel)
private theorem r61093 : OptReplay.Span certDb 61093 61094 :=
  OptReplay.advanceRup certDb 61093 [(324,405), (58088,509), (23455,461), (56235,477), (323,413), (7543,512)] (by decide +kernel)
private theorem r61094 : OptReplay.Span certDb 61094 61095 :=
  OptReplay.advanceRup certDb 61094 [(32260,457), (34670,497), (40443,505), (51550,489), (53733,512)] (by decide +kernel)
private theorem r61095 : OptReplay.Span certDb 61095 61096 :=
  OptReplay.advanceRup certDb 61095 [(7359,392), (358,425), (61092,432), (34930,441), (61094,508), (43613,485), (41578,477), (7430,480), (7426,472), (27486,505), (50331,512)] (by decide +kernel)
private theorem r61096 : OptReplay.Span certDb 61096 61097 :=
  OptReplay.advanceRup certDb 61096 [(49928,175), (47012,213), (7396,204), (49056,141), (7359,392), (7346,384), (362,417), (1255,94), (1148,79), (51878,245), (59232,197), (59240,229), (61095,445), (7404,440), (34930,433), (3142,449), (36696,473), (7400,436), (7426,476), (60991,421), (47487,453), (16694,512)] (by decide +kernel)
private theorem r61097 : OptReplay.Span certDb 61097 61098 :=
  OptReplay.advanceRup certDb 61097 [(61091,181), (47012,213), (49928,175), (7396,204), (49056,141), (56802,133), (7359,392), (61088,189), (7346,384), (371,409), (61096,220), (5859,237), (54325,229), (60944,465), (7419,468), (60948,481), (13997,508), (7430,484), (59661,412), (26104,420), (24488,512)] (by decide +kernel)
private theorem r61098 : OptReplay.Span certDb 61098 61099 :=
  OptReplay.advanceRup certDb 61098 [(35985,377), (40834,289), (49928,175), (5315,297), (7391,168), (968,209), (939,217), (7421,240), (5764,161), (7381,166), (45001,255), (716,313), (7405,190), (25752,265), (46984,137), (7360,142), (56115,159), (41279,230), (5929,223), (5939,207), (33274,239), (817,247), (50327,148), (59079,30), (59080,157), (47012,213), (49959,151), (44252,63), (25732,337), (52063,225), (53830,145), (56654,129), (879,233), (983,177), (61079,397), (61091,181), (61090,389), (61097,172), (1008,189), (42167,205), (43653,220), (57994,237), (56543,197), (51602,23), (1261,110), (61078,512)] (by decide +kernel)
private theorem r61099 : OptReplay.Span certDb 61099 61100 :=
  OptReplay.advanceRup certDb 61099 [(371,409), (47012,213), (57994,237), (14016,456), (60944,465), (61010,469), (7419,512)] (by decide +kernel)
private theorem r61100 : OptReplay.Span certDb 61100 61101 :=
  OptReplay.advanceRup certDb 61100 [(7359,392), (47012,213), (48832,133), (7353,172), (7346,384), (362,417), (27380,401), (7380,420), (60991,477), (61099,204), (57744,237), (5696,245), (60944,465), (7419,468), (60948,481), (41778,405), (61010,457), (60989,489), (34670,497), (7434,492), (7566,448), (16661,500), (53834,444), (45496,512)] (by decide +kernel)
private theorem r61101 : OptReplay.Span certDb 61101 61102 :=
  OptReplay.advanceRup certDb 61101 [(49928,175), (50327,148), (59080,157), (49945,141), (61100,188), (5680,245), (1264,118), (59244,205), (49933,79), (1249,512)] (by decide +kernel)
private theorem r61102 : OptReplay.Span certDb 61102 61103 :=
  OptReplay.advanceRup certDb 61102 [(47012,213), (1255,94), (50214,204), (1148,79), (56836,253), (51878,245), (7424,512)] (by decide +kernel)
private theorem r61103 : OptReplay.Span certDb 61103 61104 :=
  OptReplay.advanceRup certDb 61103 [(362,417), (60944,465), (7380,420), (7419,468), (56047,437), (49975,509), (61010,457), (7442,504), (34670,497), (28493,448), (14045,484), (2455,489), (58061,493), (7434,512)] (by decide +kernel)
private theorem r61104 : OptReplay.Span certDb 61104 61105 :=
  OptReplay.advanceRup certDb 61104 [(56047,437), (49975,509), (7400,432), (7442,504), (31369,465), (50226,492), (39227,457), (31174,417), (1635,497), (58061,485), (14045,512)] (by decide +kernel)
private theorem r61105 : OptReplay.Span certDb 61105 61106 :=
  OptReplay.advanceRup certDb 61105 [(56836,253), (47012,213), (51567,133), (59244,189), (7346,384), (61063,405), (61103,393), (61104,421), (60983,476), (55954,493), (40558,509), (50226,505), (7442,512)] (by decide +kernel)
private theorem r61106 : OptReplay.Span certDb 61106 61107 :=
  OptReplay.advanceRup certDb 61106 [(56836,253), (39297,237), (928,197), (61105,244), (5680,189), (5696,173), (7397,512)] (by decide +kernel)
private theorem r61107 : OptReplay.Span certDb 61107 61108 :=
  OptReplay.advanceRup certDb 61107 [(7380,416), (60983,476), (55954,493), (40558,509), (7434,488), (7442,504), (56472,512)] (by decide +kernel)
private theorem r61108 : OptReplay.Span certDb 61108 61109 :=
  OptReplay.advanceRup certDb 61108 [(31369,465), (40834,289), (7510,466), (27415,427), (54048,298), (1242,42), (55923,11), (7278,266), (4052,315), (673,331), (56392,291), (52952,355), (7315,58), (7478,418), (54050,395), (7518,482), (33876,512)] (by decide +kernel)
private theorem r61109 : OptReplay.Span certDb 61109 61110 :=
  OptReplay.advanceRup certDb 61109 [(24629,275), (23137,298), (7286,18), (44207,82), (1101,512)] (by decide +kernel)
private theorem r61110 : OptReplay.Span certDb 61110 61111 :=
  OptReplay.advanceRup certDb 61110 [(39227,457), (35701,425), (61,481), (31369,465), (19060,449), (7502,322), (61109,339), (61108,378), (3481,331), (3487,291), (32583,267), (54050,395), (7460,512)] (by decide +kernel)
private theorem r61111 : OptReplay.Span certDb 61111 61112 :=
  OptReplay.advanceRup certDb 61111 [(25752,265), (7360,142), (716,313), (7405,190), (56115,159), (49928,175), (50327,148), (59078,15), (59079,30), (59080,157), (47012,213), (49959,151), (44252,63), (45001,255), (41279,230), (7421,240), (31091,369), (52090,360), (5315,297), (35985,377), (43675,353), (42072,321), (25732,337), (61102,220), (49945,141), (61101,396), (61106,205), (1249,78), (57994,237), (7396,172), (40354,228), (56030,103), (49933,119), (50237,133), (1264,244), (33361,189), (36480,253), (50328,23), (7346,384), (5677,197), (61063,405), (61107,420), (56047,437), (31451,461), (350,429), (59208,453), (49975,509), (56051,501), (7400,432), (7562,468), (7442,504), (22867,401), (1635,497), (27460,417), (24071,441), (7404,444), (19952,484), (57351,499), (58061,493), (27344,451), (1263,114), (7522,370), (61110,392), (28493,448), (7434,488), (2455,512)] (by decide +kernel)
private theorem r61112 : OptReplay.Span certDb 61112 61113 :=
  OptReplay.advanceRup certDb 61112 [(838,245), (56055,237), (1264,118), (1261,110), (49933,79), (6477,95), (1249,204), (1255,220), (6064,512)] (by decide +kernel)
private theorem r61113 : OptReplay.Span certDb 61113 61114 :=
  OptReplay.advanceRup certDb 61113 [(45711,421), (7380,416), (49928,175), (59080,157), (47012,213), (56114,127), (49933,79), (44253,237), (1249,204), (49055,245), (56836,253), (928,197), (51567,133), (59244,189), (61020,397), (60983,476), (7359,392), (55947,405), (49345,429), (38361,509), (362,385), (124,497), (60923,436), (60992,433), (56652,492), (7442,504), (56909,409), (56549,489), (14030,444), (59568,469), (56177,501), (7419,464), (16661,400), (59545,512)] (by decide +kernel)
private theorem r61114 : OptReplay.Span certDb 61114 61115 :=
  OptReplay.advanceRup certDb 61114 [(60832,214), (49928,175), (5315,297), (45001,255), (35985,377), (61009,249), (7443,382), (391,303), (7391,168), (3297,295), (25949,319), (25732,337), (726,281), (716,313), (31091,369), (36309,329), (40834,289), (52090,360), (43675,353), (60659,375), (45860,335), (3300,271), (33723,287), (56495,310), (383,359), (42072,321), (25752,265), (60837,192), (60838,327), (60834,343), (7405,190), (61062,200), (46984,137), (983,177), (968,209), (879,233), (939,217), (56654,129), (7360,142), (7421,240), (49959,151), (56115,159), (5764,161), (52063,225), (41279,230), (53830,145), (7381,166), (5939,207), (817,247), (5929,223), (33274,239), (44252,63), (50327,148), (47012,213), (59080,157), (59079,30), (61098,165), (61112,181), (61102,220), (61111,388), (49945,141), (45711,421), (7380,416), (61113,119), (1264,244), (36480,253), (828,237), (5680,189), (5677,197), (61020,397), (7397,172), (48832,133), (7359,392), (60983,476), (362,385), (60923,436), (55947,405), (38361,509), (43724,492), (7442,504), (55908,465), (7419,468), (31755,409), (2735,445), (59568,432), (7404,440), (36659,512)] (by decide +kernel)
private theorem r61115 : OptReplay.Span certDb 61115 61116 :=
  OptReplay.advanceRup certDb 61115 [(31091,369), (52090,360), (5315,297), (35985,377), (43675,353), (40834,289), (36309,329), (25752,265), (42072,321), (716,313), (726,281), (25732,337), (60659,375), (60832,214), (45001,255), (49928,175), (60837,192), (61009,249), (7443,382), (383,359), (56495,310), (391,303), (3297,295), (7391,168), (61114,184), (942,217), (882,233), (1014,161), (6178,201), (43641,145), (58763,225), (7381,166), (49305,206), (7431,230), (40421,512)] (by decide +kernel)
private theorem r61116 : OptReplay.Span certDb 61116 61117 :=
  OptReplay.advanceRup certDb 61116 [(14026,232), (56655,185), (5893,177), (56493,153), (7371,512)] (by decide +kernel)
private theorem r61117 : OptReplay.Span certDb 61117 61118 :=
  OptReplay.advanceRup certDb 61117 [(842,241), (60409,209), (19189,270), (52410,512)] (by decide +kernel)
private theorem r61118 : OptReplay.Span certDb 61118 61119 :=
  OptReplay.advanceRup certDb 61118 [(49928,175), (391,303), (7391,168), (45001,255), (55476,326), (45534,319), (40476,375), (14065,184), (7439,240), (5737,512)] (by decide +kernel)
private theorem r61119 : OptReplay.Span certDb 61119 61120 :=
  OptReplay.advanceRup certDb 61119 [(49928,175), (45001,255), (7443,382), (391,303), (7391,168), (47665,295), (24506,367), (915,223), (40725,247), (60836,199), (7381,166), (6101,191), (40421,231), (14040,216), (7399,238), (56073,143), (7431,224), (61116,144), (61117,233), (61118,271), (45477,327), (7360,136), (7409,192), (23604,512)] (by decide +kernel)
private theorem r61120 : OptReplay.Span certDb 61120 61121 :=
  OptReplay.advanceRup certDb 61120 [(847,241), (943,193), (7439,374), (7409,326), (40423,512)] (by decide +kernel)
private theorem r61121 : OptReplay.Span certDb 61121 61122 :=
  OptReplay.advanceRup certDb 61121 [(49928,175), (391,303), (7391,168), (45001,255), (45477,270), (56625,310), (40476,375), (44966,319), (7439,240), (54041,512)] (by decide +kernel)
private theorem r61122 : OptReplay.Span certDb 61122 61123 :=
  OptReplay.advanceRup certDb 61122 [(40725,247), (60836,199), (49928,175), (45001,255), (7443,382), (24506,367), (391,303), (47665,295), (7391,168), (61119,160), (1028,137), (1020,177), (61121,327), (7409,192), (55476,271), (57399,311), (909,225), (7360,142), (14049,166), (56073,190), (35392,512)] (by decide +kernel)
private theorem r61123 : OptReplay.Span certDb 61123 61124 :=
  OptReplay.advanceRup certDb 61123 [(60836,199), (49928,175), (45001,255), (392,287), (24506,367), (391,303), (47665,295), (7391,168), (801,233), (809,185), (14065,318), (45534,271), (45477,327), (7409,192), (5522,225), (7431,230), (5939,167), (890,159), (7381,160), (7377,152), (5560,512)] (by decide +kernel)
private theorem r61124 : OptReplay.Span certDb 61124 61125 :=
  OptReplay.advanceRup certDb 61124 [(943,217), (5549,201), (1028,137), (5560,153), (7362,512)] (by decide +kernel)
private theorem r61125 : OptReplay.Span certDb 61125 61126 :=
  OptReplay.advanceRup certDb 61125 [(40725,247), (49928,175), (909,225), (7431,230), (5939,167), (890,159), (56035,151), (61124,169), (7391,302), (32175,295), (23539,287), (7377,152), (33555,311), (41912,177), (14049,512)] (by decide +kernel)
private theorem r61126 : OptReplay.Span certDb 61126 61127 :=
  OptReplay.advanceRup certDb 61126 [(60836,199), (45001,255), (7381,166), (6101,191), (40421,231), (14040,216), (7431,224), (59904,177), (55758,512)] (by decide +kernel)
private theorem r61127 : OptReplay.Span certDb 61127 61128 :=
  OptReplay.advanceRup certDb 61127 [(61123,383), (40725,247), (60836,199), (49928,175), (7409,192), (61125,161), (61126,294), (32175,303), (27463,311), (7391,168), (5522,225), (7431,230), (5939,167), (890,159), (14049,176), (5557,153), (7377,286), (45005,241), (7439,374), (3766,367), (7497,318), (23569,512)] (by decide +kernel)
private theorem r61128 : OptReplay.Span certDb 61128 61129 :=
  OptReplay.advanceRup certDb 61128 [(60836,199), (61126,193), (7381,166), (6101,191), (14040,216), (56073,143), (52176,137), (7360,512)] (by decide +kernel)
private theorem r61129 : OptReplay.Span certDb 61129 61130 :=
  OptReplay.advanceRup certDb 61129 [(45001,255), (6101,191), (40421,231), (56073,143), (7431,224), (7360,136), (52992,512)] (by decide +kernel)
private theorem r61130 : OptReplay.Span certDb 61130 61131 :=
  OptReplay.advanceRup certDb 61130 [(49928,175), (45001,255), (1020,169), (1011,185), (59691,200), (7391,302), (5915,233), (55549,512)] (by decide +kernel)
private theorem r61131 : OptReplay.Span certDb 61131 61132 :=
  OptReplay.advanceRup certDb 61131 [(49928,175), (45001,255), (14049,224), (5529,169), (799,233), (5517,209), (7391,302), (54880,185), (55549,512)] (by decide +kernel)
private theorem r61132 : OptReplay.Span certDb 61132 61133 :=
  OptReplay.advanceRup certDb 61132 [(40725,247), (49928,175), (45001,255), (25752,265), (42072,321), (35985,377), (61122,248), (61123,383), (61127,326), (681,295), (41704,271), (631,343), (23632,367), (31868,374), (56428,311), (61128,160), (61129,167), (61131,176), (1020,169), (1011,185), (61130,136), (7391,302), (51530,233), (55549,512)] (by decide +kernel)
private theorem r61133 : OptReplay.Span certDb 61133 61134 :=
  OptReplay.advanceRup certDb 61133 [(60836,199), (49928,175), (45001,255), (42072,321), (35985,377), (61132,358), (24431,327), (554,295), (383,383), (24336,303), (7409,192), (7443,248), (7391,168), (61124,161), (7381,166), (6101,191), (14040,216), (55758,176), (6091,512)] (by decide +kernel)
private theorem r61134 : OptReplay.Span certDb 61134 61135 :=
  OptReplay.advanceRup certDb 61134 [(61124,161), (801,233), (60836,199), (6200,145), (5557,153), (6091,217), (7377,158), (14040,190), (5618,247), (56115,143), (14026,512)] (by decide +kernel)
private theorem r61135 : OptReplay.Span certDb 61135 61136 :=
  OptReplay.advanceRup certDb 61135 [(60836,199), (49928,175), (555,287), (24431,327), (554,295), (24336,303), (56314,311), (7409,192), (7391,168), (49976,367), (5549,201), (61124,161), (7416,334), (4523,343), (46466,271), (61134,177), (53884,137), (55758,217), (7360,142), (14017,158), (14040,190), (56115,512)] (by decide +kernel)
private theorem r61136 : OptReplay.Span certDb 61136 61137 :=
  OptReplay.advanceRup certDb 61136 [(7487,318), (7409,192), (53884,137), (55758,217), (51549,201), (56889,233), (7362,152), (14040,190), (802,225), (7431,230), (49488,159), (5785,239), (14017,270), (16722,366), (56694,512)] (by decide +kernel)
private theorem r61137 : OptReplay.Span certDb 61137 61138 :=
  OptReplay.advanceRup certDb 61137 [(42173,311), (510,303), (7486,374), (7391,168), (3766,287), (5522,225), (5557,153), (7431,230), (7377,158), (49488,512)] (by decide +kernel)
private theorem r61138 : OptReplay.Span certDb 61138 61139 :=
  OptReplay.advanceRup certDb 61138 [(49488,231), (56115,143), (7431,224), (799,233), (41673,145), (14026,512)] (by decide +kernel)
private theorem r61139 : OptReplay.Span certDb 61139 61140 :=
  OptReplay.advanceRup certDb 61139 [(5522,169), (802,153), (7391,302), (7377,286), (23539,512)] (by decide +kernel)
private theorem r61140 : OptReplay.Span certDb 61140 61141 :=
  OptReplay.advanceRup certDb 61140 [(7409,192), (801,233), (5549,201), (16722,512)] (by decide +kernel)
private theorem r61141 : OptReplay.Span certDb 61141 61142 :=
  OptReplay.advanceRup certDb 61141 [(60836,199), (7409,192), (53553,136), (7487,318), (49928,175), (5617,247), (61137,367), (61138,159), (33274,239), (61139,225), (61140,169), (7391,302), (23539,287), (7377,152), (40340,233), (48721,201), (16722,512)] (by decide +kernel)
private theorem r61142 : OptReplay.Span certDb 61142 61143 :=
  OptReplay.advanceRup certDb 61142 [(60836,199), (7409,192), (61135,359), (49928,175), (7487,318), (7381,166), (61136,176), (61141,191), (14040,216), (59904,225), (6091,169), (5496,233), (5536,145), (7431,230), (7391,302), (817,247), (57239,143), (510,367), (14026,512)] (by decide +kernel)
private theorem r61143 : OptReplay.Span certDb 61143 61144 :=
  OptReplay.advanceRup certDb 61143 [(809,185), (801,233), (47665,383), (739,271), (60836,199), (49928,175), (45001,255), (7399,238), (56723,166), (7405,318), (57239,143), (34017,247), (34848,374), (7360,136), (3807,343), (53884,176), (32022,367), (6200,145), (14026,512)] (by decide +kernel)
private theorem r61144 : OptReplay.Span certDb 61144 61145 :=
  OptReplay.advanceRup certDb 61144 [(7409,192), (5522,225), (7431,230), (49488,159), (5549,201), (801,233), (16722,238), (7497,318), (23569,287), (33274,167), (56000,247), (7377,152), (14049,176), (5557,512)] (by decide +kernel)
private theorem r61145 : OptReplay.Span certDb 61145 61146 :=
  OptReplay.advanceRup certDb 61145 [(60836,199), (7409,192), (61135,359), (49928,175), (32175,303), (27463,311), (47665,383), (7391,168), (5549,201), (5522,225), (7416,334), (7431,230), (61143,190), (61144,366), (32022,342), (4216,512)] (by decide +kernel)
private theorem r61146 : OptReplay.Span certDb 61146 61147 :=
  OptReplay.advanceRup certDb 61146 [(14017,136), (7377,152), (51530,233), (53618,512)] (by decide +kernel)
private theorem r61147 : OptReplay.Span certDb 61147 61148 :=
  OptReplay.advanceRup certDb 61147 [(61135,359), (60836,199), (49928,175), (7409,192), (61145,295), (7487,318), (61142,160), (943,217), (909,225), (61124,169), (7431,230), (7391,302), (729,271), (23539,287), (510,367), (61146,158), (44934,238), (34884,143), (56084,247), (7360,136), (51530,233), (56527,145), (14026,512)] (by decide +kernel)
private theorem r61148 : OptReplay.Span certDb 61148 61149 :=
  OptReplay.advanceRup certDb 61148 [(56500,319), (40814,335), (7416,200), (879,233), (55549,184), (49380,136), (5551,512)] (by decide +kernel)
private theorem r61149 : OptReplay.Span certDb 61149 61150 :=
  OptReplay.advanceRup certDb 61149 [(23632,367), (681,295), (60836,199), (49928,175), (45001,255), (61148,303), (7391,168), (56670,287), (801,233), (809,185), (5549,201), (61124,161), (61134,177), (14065,318), (7416,334), (53884,137), (55758,217), (5074,271), (7360,142), (14017,158), (14040,190), (56115,512)] (by decide +kernel)
private theorem r61150 : OptReplay.Span certDb 61150 61151 :=
  OptReplay.advanceRup certDb 61150 [(809,185), (56115,191), (56693,247), (34884,231), (7431,224), (5529,161), (796,241), (7383,216), (35920,176), (59904,512)] (by decide +kernel)
private theorem r61151 : OptReplay.Span certDb 61151 61152 :=
  OptReplay.advanceRup certDb 61151 [(631,343), (681,295), (49928,175), (45001,255), (7391,168), (56670,287), (801,233), (809,185), (48394,144), (14065,318), (5561,153), (44966,311), (7377,158), (57122,271), (44934,238), (61150,143), (7360,136), (1028,161), (57333,512)] (by decide +kernel)
private theorem r61152 : OptReplay.Span certDb 61152 61153 :=
  OptReplay.advanceRup certDb 61152 [(49928,175), (45001,255), (5551,185), (56772,233), (55549,512)] (by decide +kernel)
private theorem r61153 : OptReplay.Span certDb 61153 61154 :=
  OptReplay.advanceRup certDb 61153 [(56500,319), (40814,335), (7416,200), (729,271), (55549,232), (7405,190), (41895,129), (56115,159), (47776,217), (14017,512)] (by decide +kernel)
private theorem r61154 : OptReplay.Span certDb 61154 61155 :=
  OptReplay.advanceRup certDb 61154 [(60836,199), (49928,175), (45001,255), (61135,359), (61147,326), (681,295), (23632,367), (61149,193), (61151,302), (729,271), (56500,319), (40814,335), (7416,200), (61152,137), (7360,142), (61153,184), (805,217), (14017,158), (44934,238), (56115,191), (34884,231), (35737,145), (14040,160), (7431,224), (56659,512)] (by decide +kernel)
private theorem r61155 : OptReplay.Span certDb 61155 61156 :=
  OptReplay.advanceRup certDb 61155 [(49928,175), (5315,297), (45001,255), (35985,377), (726,281), (716,313), (31091,369), (42072,321), (25752,265), (36309,329), (40834,289), (52090,360), (43675,353), (61115,351), (61133,207), (61154,249), (7443,382), (391,303), (7391,168), (47665,295), (24506,367), (392,287), (60836,199), (44624,344), (7409,326), (35987,310), (44966,319), (49305,200), (880,233), (14065,184), (6187,145), (6186,153), (1014,161), (56655,217), (7377,158), (14040,190), (49020,247), (56115,143), (14026,512)] (by decide +kernel)
private theorem r61156 : OptReplay.Span certDb 61156 61157 :=
  OptReplay.advanceRup certDb 61156 [(7443,382), (391,303), (7391,168), (45477,270), (56625,310), (45534,319), (49305,200), (879,233), (6178,185), (14065,512)] (by decide +kernel)
private theorem r61157 : OptReplay.Span certDb 61157 61158 :=
  OptReplay.advanceRup certDb 61157 [(47385,209), (939,217), (46985,137), (7421,240), (14017,158), (7360,142), (5764,161), (56115,191), (14040,512)] (by decide +kernel)
private theorem r61158 : OptReplay.Span certDb 61158 61159 :=
  OptReplay.advanceRup certDb 61158 [(56115,191), (34884,231), (815,247), (7431,224), (909,161), (40625,177), (14040,216), (35920,240), (5727,512)] (by decide +kernel)
private theorem r61159 : OptReplay.Span certDb 61159 61160 :=
  OptReplay.advanceRup certDb 61159 [(60836,199), (44934,238), (61158,143), (7360,136), (50938,225), (23604,217), (1028,161), (7431,230), (14040,190), (49488,512)] (by decide +kernel)
private theorem r61160 : OptReplay.Span certDb 61160 61161 :=
  OptReplay.advanceRup certDb 61160 [(45001,255), (41279,230), (49928,175), (41292,166), (7368,222), (5929,512)] (by decide +kernel)
private theorem r61161 : OptReplay.Span certDb 61161 61162 :=
  OptReplay.advanceRup certDb 61161 [(6020,225), (886,233), (16722,512)] (by decide +kernel)
private theorem r61162 : OptReplay.Span certDb 61162 61163 :=
  OptReplay.advanceRup certDb 61162 [(61161,137), (14017,216), (5904,233), (6094,145), (16722,224), (7361,240), (5729,512)] (by decide +kernel)
private theorem r61163 : OptReplay.Span certDb 61163 61164 :=
  OptReplay.advanceRup certDb 61163 [(61115,351), (31091,369), (52090,360), (5315,297), (35985,377), (43675,353), (40834,289), (36309,329), (25752,265), (42072,321), (716,313), (726,281), (45001,255), (49928,175), (60836,199), (61133,207), (61154,249), (7443,382), (383,359), (392,287), (24506,367), (391,303), (47665,295), (7391,168), (61155,192), (61156,327), (55476,271), (57399,311), (61157,201), (61159,159), (7377,152), (61160,142), (49959,151), (41280,190), (61162,238), (33274,167), (7381,160), (943,217), (1028,137), (14017,512)] (by decide +kernel)
private theorem r61164 : OptReplay.Span certDb 61164 61165 :=
  OptReplay.advanceRup certDb 61164 [(48823,143), (49275,255), (41269,174), (7443,382), (383,359), (392,287), (36020,343), (47665,295), (7420,208), (35389,177), (47385,201), (49305,311), (48210,271), (7360,136), (6141,153), (49522,161), (7377,158), (7381,166), (56128,512)] (by decide +kernel)
private theorem r61165 : OptReplay.Span certDb 61165 61166 :=
  OptReplay.advanceRup certDb 61165 [(890,231), (55383,191), (7431,224), (909,161), (40625,177), (7381,166), (45869,199), (5625,247), (14040,216), (23604,137), (938,209), (5727,241), (52923,311), (35920,512)] (by decide +kernel)
private theorem r61166 : OptReplay.Span certDb 61166 61167 :=
  OptReplay.advanceRup certDb 61166 [(24336,303), (7391,168), (24431,327), (7487,318), (56314,311), (46466,342), (34123,375), (44712,335), (7439,240), (14064,200), (5764,161), (939,217), (14040,512)] (by decide +kernel)
private theorem r61167 : OptReplay.Span certDb 61167 61168 :=
  OptReplay.advanceRup certDb 61167 [(35639,239), (55383,191), (48823,143), (61165,358), (24431,327), (383,383), (24336,303), (7443,254), (52059,175), (52054,166), (50224,199), (54563,150), (7391,168), (5625,247), (58888,177), (61166,271), (54863,343), (7360,136), (7420,208), (60827,512)] (by decide +kernel)
private theorem r61168 : OptReplay.Span certDb 61168 61169 :=
  OptReplay.advanceRup certDb 61168 [(48823,143), (890,231), (61167,294), (739,271), (32175,303), (554,359), (27463,311), (47665,383), (7431,224), (7443,254), (50938,169), (52059,175), (7391,512)] (by decide +kernel)
private theorem r61169 : OptReplay.Span certDb 61169 61170 :=
  OptReplay.advanceRup certDb 61169 [(48823,143), (739,271), (32175,303), (554,359), (27463,311), (47665,383), (7360,136), (7443,254), (50131,177), (17539,201), (52059,175), (52054,166), (14064,334), (7391,168), (50938,225), (60827,209), (7431,230), (39424,185), (7420,342), (5948,191), (7405,318), (39037,374), (3807,512)] (by decide +kernel)
private theorem r61170 : OptReplay.Span certDb 61170 61171 :=
  OptReplay.advanceRup certDb 61170 [(50131,177), (23604,217), (49522,161), (50132,233), (48895,145), (14040,190), (5949,231), (43577,247), (7431,224), (14026,366), (48896,241), (42173,311), (35920,512)] (by decide +kernel)
private theorem r61171 : OptReplay.Span certDb 61171 61172 :=
  OptReplay.advanceRup certDb 61171 [(48823,143), (43846,367), (7486,374), (23567,343), (7420,208), (35389,177), (969,145), (6008,225), (59764,233), (14026,246), (7431,230), (46163,512)] (by decide +kernel)
private theorem r61172 : OptReplay.Span certDb 61172 61173 :=
  OptReplay.advanceRup certDb 61172 [(48823,143), (41292,166), (45817,150), (56054,199), (61170,137), (7360,270), (54501,287), (729,303), (7377,152), (7391,168), (61171,310), (42173,367), (52923,208), (35389,177), (969,145), (6008,225), (59764,233), (14026,246), (7431,230), (46163,512)] (by decide +kernel)
private theorem r61173 : OptReplay.Span certDb 61173 61174 :=
  OptReplay.advanceRup certDb 61173 [(48823,143), (61172,174), (52059,255), (56127,167), (40418,191), (7443,382), (41279,230), (7381,160), (41280,150), (888,199), (994,185), (61170,137), (7405,318), (7360,270), (45534,512)] (by decide +kernel)
private theorem r61174 : OptReplay.Span certDb 61174 61175 :=
  OptReplay.advanceRup certDb 61174 [(54563,150), (52059,175), (54664,239), (58888,512)] (by decide +kernel)
private theorem r61175 : OptReplay.Span certDb 61175 61176 :=
  OptReplay.advanceRup certDb 61175 [(54563,150), (52054,166), (52059,175), (61174,177), (14064,200), (939,217), (6183,161), (50422,512)] (by decide +kernel)
private theorem r61176 : OptReplay.Span certDb 61176 61177 :=
  OptReplay.advanceRup certDb 61176 [(879,233), (6190,145), (14026,512)] (by decide +kernel)
private theorem r61177 : OptReplay.Span certDb 61177 61178 :=
  OptReplay.advanceRup certDb 61177 [(52059,175), (7391,168), (48823,143), (61175,190), (43577,247), (61176,201), (14064,176), (1020,161), (50131,137), (34317,145), (6091,217), (35210,233), (14026,512)] (by decide +kernel)
private theorem r61178 : OptReplay.Span certDb 61178 61179 :=
  OptReplay.advanceRup certDb 61178 [(61173,358), (555,287), (24431,327), (383,383), (24336,303), (56314,311), (7377,152), (7443,254), (49976,367), (52059,175), (50224,199), (7391,168), (61177,334), (4523,343), (7420,208), (46466,271), (60649,160), (6140,512)] (by decide +kernel)
private theorem r61179 : OptReplay.Span certDb 61179 61180 :=
  OptReplay.advanceRup certDb 61179 [(61164,206), (61168,159), (61169,295), (61178,512)] (by decide +kernel)
private theorem r61180 : OptReplay.Span certDb 61180 61181 :=
  OptReplay.advanceRup certDb 61180 [(24431,327), (383,383), (7409,198), (7443,254), (50224,512)] (by decide +kernel)
private theorem r61181 : OptReplay.Span certDb 61181 61182 :=
  OptReplay.advanceRup certDb 61181 [(56670,287), (7391,168), (60633,177), (7377,152), (1028,161), (44224,225), (49326,512)] (by decide +kernel)
private theorem r61182 : OptReplay.Span certDb 61182 61183 :=
  OptReplay.advanceRup certDb 61182 [(972,145), (39802,233), (35864,239), (14026,246), (16706,190), (43577,512)] (by decide +kernel)
private theorem r61183 : OptReplay.Span certDb 61183 61184 :=
  OptReplay.advanceRup certDb 61183 [(31054,190), (58777,145), (881,233), (43577,247), (14026,512)] (by decide +kernel)
private theorem r61184 : OptReplay.Span certDb 61184 61185 :=
  OptReplay.advanceRup certDb 61184 [(631,343), (7420,208), (23632,367), (48823,143), (41704,271), (7515,374), (7360,136), (56428,311), (61181,302), (56500,319), (40814,335), (61183,201), (14064,176), (971,169), (61182,512)] (by decide +kernel)
private theorem r61185 : OptReplay.Span certDb 61185 61186 :=
  OptReplay.advanceRup certDb 61185 [(61180,359), (52059,175), (50224,199), (54563,150), (7409,326), (631,343), (7420,208), (61184,382), (392,287), (391,303), (40423,375), (7377,152), (7391,168), (968,201), (6008,225), (7431,230), (7410,232), (760,247), (5714,241), (7439,512)] (by decide +kernel)
private theorem r61186 : OptReplay.Span certDb 61186 61187 :=
  OptReplay.advanceRup certDb 61186 [(35985,377), (42072,321), (61180,359), (48823,143), (25752,265), (61185,255), (7443,382), (40422,167), (41279,230), (43519,247), (392,287), (36020,343), (7381,160), (888,199), (33742,239), (7367,150), (7420,208), (61120,217), (7409,326), (35987,310), (45477,270), (40423,375), (34704,319), (51923,240), (33567,233), (32828,512)] (by decide +kernel)
private theorem r61187 : OptReplay.Span certDb 61187 61188 :=
  OptReplay.advanceRup certDb 61187 [(681,327), (47665,383), (7409,198), (7443,254), (50224,512)] (by decide +kernel)
private theorem r61188 : OptReplay.Span certDb 61188 61189 :=
  OptReplay.advanceRup certDb 61188 [(49821,161), (972,177), (854,241), (35920,512)] (by decide +kernel)
private theorem r61189 : OptReplay.Span certDb 61189 61190 :=
  OptReplay.advanceRup certDb 61189 [(23632,367), (631,343), (7431,224), (41704,271), (7515,374), (7360,136), (56428,311), (61188,145), (14026,232), (843,241), (39802,177), (56524,161), (35920,512)] (by decide +kernel)
private theorem r61190 : OptReplay.Span certDb 61190 61191 :=
  OptReplay.advanceRup certDb 61190 [(890,231), (7431,224), (55383,191), (48823,143), (52059,175), (52054,166), (50224,199), (5625,247), (7409,326), (631,343), (7420,208), (61189,382), (391,303), (45477,270), (40423,375), (7391,168), (45534,319), (7439,240), (7405,184), (5737,512)] (by decide +kernel)
private theorem r61191 : OptReplay.Span certDb 61191 61192 :=
  OptReplay.advanceRup certDb 61191 [(24506,367), (36020,343), (58081,335), (40423,375), (32320,319), (14081,216), (7405,184), (944,512)] (by decide +kernel)
private theorem r61192 : OptReplay.Span certDb 61192 61193 :=
  OptReplay.advanceRup certDb 61192 [(46177,509), (41729,444), (7442,504), (51888,429), (7390,424), (60798,464), (34723,512)] (by decide +kernel)
private theorem r61193 : OptReplay.Span certDb 61193 61194 :=
  OptReplay.advanceRup certDb 61193 [(7346,384), (35701,425), (7390,428), (44145,469), (60804,509), (60725,449), (51885,476), (7408,452), (47487,437), (218,461), (7400,432), (7415,456), (39227,512)] (by decide +kernel)
private theorem r61194 : OptReplay.Span certDb 61194 61195 :=
  OptReplay.advanceRup certDb 61194 [(41702,493), (61192,389), (7346,384), (61193,505), (7442,508), (60804,429), (7390,424), (281,465), (60798,512)] (by decide +kernel)
private theorem r61195 : OptReplay.Span certDb 61195 61196 :=
  OptReplay.advanceRup certDb 61195 [(7400,436), (16678,404), (60796,512)] (by decide +kernel)
private theorem r61196 : OptReplay.Span certDb 61196 61197 :=
  OptReplay.advanceRup certDb 61196 [(41702,493), (7346,384), (61193,505), (7442,508), (60804,429), (7390,424), (39799,441), (46231,452), (47528,469), (56557,477), (46979,413), (7426,472), (38346,497), (32096,409), (23296,457), (7415,460), (42928,501), (17708,445), (61195,432), (60801,401), (7369,404), (14034,436), (60796,512)] (by decide +kernel)
private theorem r61197 : OptReplay.Span certDb 61197 61198 :=
  OptReplay.advanceRup certDb 61197 [(46177,509), (7442,504), (60801,401), (56211,392), (7369,404), (60910,512)] (by decide +kernel)
private theorem r61198 : OptReplay.Span certDb 61198 61199 :=
  OptReplay.advanceRup certDb 61198 [(55383,191), (35639,239), (7399,174), (6162,151), (40422,167), (918,223), (7425,246), (60735,133), (890,231), (1234,22), (56761,102), (56022,87), (46165,111), (46155,212), (49480,7), (60612,15), (1261,236), (52157,253), (46154,173), (60661,71), (50839,39), (45965,229), (57078,94), (1240,164), (60401,156), (60738,221), (36035,205), (57405,197), (60726,181), (41702,493), (61194,244), (5690,189), (61196,388), (46177,509), (41729,444), (7442,504), (51888,429), (7390,424), (61197,433), (7400,436), (60796,405), (60799,401), (7369,512)] (by decide +kernel)
private theorem r61199 : OptReplay.Span certDb 61199 61200 :=
  OptReplay.advanceRup certDb 61199 [(47012,213), (60818,389), (7346,384), (35701,505), (358,393), (357,417), (281,465), (60683,457), (7442,508), (60812,413), (13993,140), (7415,460), (7376,408), (840,245), (48281,448), (60685,421), (34023,433), (47499,489), (21449,477), (53810,512)] (by decide +kernel)
private theorem r61200 : OptReplay.Span certDb 61200 61201 :=
  OptReplay.advanceRup certDb 61200 [(7508,330), (413,347), (32575,267), (3481,323), (45554,307), (54846,512)] (by decide +kernel)
private theorem r61201 : OptReplay.Span certDb 61201 61202 :=
  OptReplay.advanceRup certDb 61201 [(22749,395), (27317,426), (49335,466), (27415,512)] (by decide +kernel)
private theorem r61202 : OptReplay.Span certDb 61202 61203 :=
  OptReplay.advanceRup certDb 61202 [(47012,213), (60818,389), (7346,384), (61199,425), (60811,505), (7442,508), (42714,378), (60812,413), (16942,507), (7376,408), (59661,469), (370,401), (371,393), (32053,449), (7408,452), (41721,493), (56557,477), (60758,421), (7434,488), (48943,396), (56751,405), (31827,497), (36637,457), (61021,436), (16634,464), (7415,460), (1401,501), (49286,416), (2972,433), (2820,473), (45488,445), (7438,244), (36065,459), (57361,189), (7508,330), (1246,62), (61200,371), (61201,451), (7502,322), (37925,299), (607,347), (7488,426), (14127,466), (27415,512)] (by decide +kernel)
private theorem r61203 : OptReplay.Span certDb 61203 61204 :=
  OptReplay.advanceRup certDb 61203 [(7442,508), (60812,413), (35993,453), (44146,449), (7408,512)] (by decide +kernel)
private theorem r61204 : OptReplay.Span certDb 61204 61205 :=
  OptReplay.advanceRup certDb 61204 [(60811,424), (35701,512)] (by decide +kernel)
private theorem r61205 : OptReplay.Span certDb 61205 61206 :=
  OptReplay.advanceRup certDb 61205 [(35985,377), (42072,321), (25752,265), (61179,193), (61187,295), (61180,359), (48823,143), (61186,158), (55383,191), (890,231), (35639,239), (918,223), (7431,224), (61190,255), (7443,382), (40422,167), (7399,174), (7425,246), (36020,343), (24506,367), (7381,160), (6162,151), (60735,133), (7420,208), (845,241), (911,177), (44821,129), (6009,145), (61191,327), (55476,271), (57399,311), (7360,136), (1028,169), (946,217), (48941,153), (56773,201), (56524,233), (61198,148), (47012,213), (1252,86), (46155,23), (45968,172), (60546,157), (60663,165), (1240,38), (56098,55), (57198,79), (57313,71), (60676,95), (37432,181), (1255,220), (8886,30), (56105,253), (49476,103), (56810,110), (7355,228), (60747,197), (51981,47), (60688,205), (60333,237), (60818,389), (7346,384), (61202,428), (61203,504), (61204,512)] (by decide +kernel)
private theorem r61206 : OptReplay.Span certDb 61206 61207 :=
  OptReplay.advanceRup certDb 61206 [(35985,377), (49275,255), (7443,382), (392,287), (42072,321), (61187,295), (25752,265), (14026,246), (54337,167), (7381,160), (32828,241), (6132,201), (7361,136), (49305,311), (7410,224), (48941,153), (35987,198), (35988,327), (7377,158), (55939,231), (14068,512)] (by decide +kernel)
private theorem r61207 : OptReplay.Span certDb 61207 61208 :=
  OptReplay.advanceRup certDb 61207 [(35985,377), (49275,255), (7443,382), (392,287), (42072,321), (61187,295), (7393,184), (61206,144), (1015,153), (56809,224), (7377,158), (6009,161), (56497,167), (7381,512)] (by decide +kernel)
private theorem r61208 : OptReplay.Span certDb 61208 61209 :=
  OptReplay.advanceRup certDb 61208 [(49275,255), (7443,382), (887,137), (54838,201), (60034,310), (49305,512)] (by decide +kernel)
private theorem r61209 : OptReplay.Span certDb 61209 61210 :=
  OptReplay.advanceRup certDb 61209 [(56908,160), (56770,185), (56524,225), (7431,230), (5951,191), (891,167), (55897,150), (16699,222), (14049,246), (5604,512)] (by decide +kernel)
private theorem r61210 : OptReplay.Span certDb 61210 61211 :=
  OptReplay.advanceRup certDb 61210 [(35985,377), (49275,255), (7443,382), (392,287), (42072,321), (61180,359), (25752,265), (35987,198), (35988,327), (60034,136), (56684,129), (52177,217), (61209,153), (7377,158), (7371,184), (7350,224), (56497,167), (5891,161), (7381,512)] (by decide +kernel)
private theorem r61211 : OptReplay.Span certDb 61211 61212 :=
  OptReplay.advanceRup certDb 61211 [(35985,377), (49275,255), (7443,382), (36020,343), (7420,208), (24506,367), (41269,174), (42072,321), (25752,265), (61179,193), (61187,295), (48823,143), (61207,232), (61208,145), (61210,310), (49305,200), (3227,375), (937,217), (5907,185), (14081,240), (7371,152), (7383,160), (5766,512)] (by decide +kernel)
private theorem r61212 : OptReplay.Span certDb 61212 61213 :=
  OptReplay.advanceRup certDb 61212 [(35985,377), (49275,255), (7443,382), (42072,321), (61187,295), (61180,359), (25752,265), (968,201), (49305,311), (35987,198), (48210,271), (35988,327), (7360,136), (1028,161), (886,233), (7381,166), (14068,230), (891,512)] (by decide +kernel)
private theorem r61213 : OptReplay.Span certDb 61213 61214 :=
  OptReplay.advanceRup certDb 61213 [(61212,169), (35985,377), (49275,255), (7443,382), (392,287), (42072,321), (61187,295), (7393,184), (61206,144), (1015,153), (56809,224), (7377,158), (6009,161), (56128,167), (7381,512)] (by decide +kernel)
private theorem r61214 : OptReplay.Span certDb 61214 61215 :=
  OptReplay.advanceRup certDb 61214 [(41269,174), (54337,247), (56945,512)] (by decide +kernel)
private theorem r61215 : OptReplay.Span certDb 61215 61216 :=
  OptReplay.advanceRup certDb 61215 [(35985,377), (49275,255), (7443,382), (392,287), (42072,321), (5801,199), (7409,326), (35987,310), (40423,375), (49305,200), (32448,512)] (by decide +kernel)
private theorem r61216 : OptReplay.Span certDb 61216 61217 :=
  OptReplay.advanceRup certDb 61216 [(35985,377), (49275,255), (7443,382), (41269,174), (42072,321), (61180,359), (25752,265), (61214,167), (7381,160), (61215,223), (21804,151), (51373,198), (55897,231), (7431,224), (877,201), (56524,137), (49305,311), (60034,512)] (by decide +kernel)
private theorem r61217 : OptReplay.Span certDb 61217 61218 :=
  OptReplay.advanceRup certDb 61217 [(48823,143), (25752,265), (42072,321), (35985,377), (61179,193), (61187,295), (61205,207), (49275,255), (41269,174), (7443,382), (36020,343), (24506,367), (391,303), (7420,208), (61212,169), (61213,232), (61216,239), (61211,176), (967,201), (60633,137), (49305,311), (60034,512)] (by decide +kernel)
private theorem r61218 : OptReplay.Span certDb 61218 61219 :=
  OptReplay.advanceRup certDb 61218 [(54703,185), (57333,160), (49183,512)] (by decide +kernel)
private theorem r61219 : OptReplay.Span certDb 61219 61220 :=
  OptReplay.advanceRup certDb 61219 [(49275,255), (48823,143), (39041,241), (39807,209), (7420,342), (33943,311), (42171,367), (34709,318), (61218,137), (7360,270), (23657,358), (44712,335), (3776,375), (7416,200), (14081,216), (5530,512)] (by decide +kernel)
private theorem r61220 : OptReplay.Span certDb 61220 61221 :=
  OptReplay.advanceRup certDb 61220 [(46790,374), (47385,209), (36509,334), (7420,342), (44712,512)] (by decide +kernel)
private theorem r61221 : OptReplay.Span certDb 61221 61222 :=
  OptReplay.advanceRup certDb 61221 [(49275,255), (48823,143), (729,303), (61220,201), (7416,334), (44712,343), (507,367), (7420,208), (60633,512)] (by decide +kernel)
private theorem r61222 : OptReplay.Span certDb 61222 61223 :=
  OptReplay.advanceRup certDb 61222 [(804,217), (6138,161), (7381,166), (1002,191), (56128,159), (54541,151), (14040,198), (56053,512)] (by decide +kernel)
private theorem r61223 : OptReplay.Span certDb 61223 61224 :=
  OptReplay.advanceRup certDb 61223 [(7381,166), (1002,191), (56128,159), (54541,151), (14040,198), (56053,512)] (by decide +kernel)
private theorem r61224 : OptReplay.Span certDb 61224 61225 :=
  OptReplay.advanceRup certDb 61224 [(61223,160), (909,225), (61146,158), (51530,233), (16722,198), (7431,230), (55939,512)] (by decide +kernel)
private theorem r61225 : OptReplay.Span certDb 61225 61226 :=
  OptReplay.advanceRup certDb 61225 [(61224,216), (806,153), (946,161), (7377,158), (7381,166), (56497,512)] (by decide +kernel)
private theorem r61226 : OptReplay.Span certDb 61226 61227 :=
  OptReplay.advanceRup certDb 61226 [(33943,311), (42171,367), (34709,318), (631,327), (7416,334), (4523,359), (39037,374), (3808,287), (61225,512)] (by decide +kernel)
private theorem r61227 : OptReplay.Span certDb 61227 61228 :=
  OptReplay.advanceRup certDb 61227 [(61226,200), (939,217), (6184,161), (61223,512)] (by decide +kernel)
private theorem r61228 : OptReplay.Span certDb 61228 61229 :=
  OptReplay.advanceRup certDb 61228 [(41269,174), (61219,192), (53553,136), (61221,271), (61222,209), (7420,342), (61227,512)] (by decide +kernel)
private theorem r61229 : OptReplay.Span certDb 61229 61230 :=
  OptReplay.advanceRup certDb 61229 [(41269,174), (48823,143), (53884,137), (55758,217), (56889,233), (7360,270), (61223,160), (729,303), (40367,209), (7420,342), (52923,311), (44712,335), (41275,512)] (by decide +kernel)
private theorem r61230 : OptReplay.Span certDb 61230 61231 :=
  OptReplay.advanceRup certDb 61230 [(729,303), (49275,255), (33943,311), (36020,383), (42171,367), (34709,318), (23657,358), (44712,335), (3776,375), (41275,208), (34231,512)] (by decide +kernel)
private theorem r61231 : OptReplay.Span certDb 61231 61232 :=
  OptReplay.advanceRup certDb 61231 [(41269,174), (49275,255), (48823,143), (61230,343), (7420,208), (46466,359), (50337,374), (804,217), (40476,327), (36509,334), (61223,160), (7409,198), (25333,311), (5517,225), (7431,230), (55939,159), (891,167), (55897,150), (7368,222), (14049,246), (5604,512)] (by decide +kernel)
private theorem r61232 : OptReplay.Span certDb 61232 61233 :=
  OptReplay.advanceRup certDb 61232 [(41269,174), (49275,255), (48823,143), (61229,193), (61231,271), (7360,136), (52176,217), (56772,233), (61223,160), (47422,209), (853,241), (7420,342), (14081,374), (631,327), (33943,311), (42171,367), (32340,334), (3808,287), (7409,198), (14068,230), (61146,158), (55939,512)] (by decide +kernel)
private theorem r61233 : OptReplay.Span certDb 61233 61234 :=
  OptReplay.advanceRup certDb 61233 [(41269,174), (48823,143), (61232,176), (61219,192), (61228,238), (53553,136), (61222,209), (61214,167), (61221,271), (7420,342), (7381,160), (33943,311), (24342,303), (42171,367), (54863,359), (909,225), (51530,233), (56527,145), (7431,230), (14026,246), (34017,512)] (by decide +kernel)
private theorem r61234 : OptReplay.Span certDb 61234 61235 :=
  OptReplay.advanceRup certDb 61234 [(27463,311), (32175,303), (49275,255), (58832,366), (4216,335), (3751,375), (7416,200), (34231,209), (46790,177), (41275,512)] (by decide +kernel)
private theorem r61235 : OptReplay.Span certDb 61235 61236 :=
  OptReplay.advanceRup certDb 61235 [(47422,161), (53884,193), (53530,184), (7409,198), (56772,233), (14068,230), (810,153), (55939,159), (7377,512)] (by decide +kernel)
private theorem r61236 : OptReplay.Span certDb 61236 61237 :=
  OptReplay.advanceRup certDb 61236 [(48823,143), (61233,294), (739,271), (32175,303), (681,327), (554,359), (27463,311), (47665,383), (7360,136), (61234,343), (7420,208), (32022,367), (52869,318), (23569,287), (61235,176), (5546,153), (5516,225), (972,145), (39802,233), (7377,158), (7431,230), (14026,246), (56084,512)] (by decide +kernel)
private theorem r61237 : OptReplay.Span certDb 61237 61238 :=
  OptReplay.advanceRup certDb 61237 [(739,271), (58832,366), (7360,136), (4216,335), (46985,201), (7416,512)] (by decide +kernel)
private theorem r61238 : OptReplay.Span certDb 61238 61239 :=
  OptReplay.advanceRup certDb 61238 [(809,185), (1028,161), (61223,216), (57333,192), (60636,176), (6091,512)] (by decide +kernel)
private theorem r61239 : OptReplay.Span certDb 61239 61240 :=
  OptReplay.advanceRup certDb 61239 [(48823,143), (41269,174), (61236,168), (801,233), (807,209), (7420,342), (631,327), (33943,311), (61237,295), (42171,367), (61238,137), (7360,270), (54501,287), (44712,335), (7416,200), (5549,193), (48394,144), (7409,198), (14068,230), (5561,153), (55939,159), (7377,512)] (by decide +kernel)
private theorem r61240 : OptReplay.Span certDb 61240 61241 :=
  OptReplay.advanceRup certDb 61240 [(809,185), (801,233), (7409,198), (56054,167), (917,223), (56102,191), (7381,160), (16699,216), (5529,225), (6090,201), (7410,512)] (by decide +kernel)
private theorem r61241 : OptReplay.Span certDb 61241 61242 :=
  OptReplay.advanceRup certDb 61241 [(61240,192), (5549,201), (61124,161), (53553,177), (55758,217), (14064,174), (61223,512)] (by decide +kernel)
private theorem r61242 : OptReplay.Span certDb 61242 61243 :=
  OptReplay.advanceRup certDb 61242 [(46775,177), (55758,217), (52084,241), (14081,512)] (by decide +kernel)
private theorem r61243 : OptReplay.Span certDb 61243 61244 :=
  OptReplay.advanceRup certDb 61243 [(7381,160), (14081,240), (16699,184), (5487,512)] (by decide +kernel)
private theorem r61244 : OptReplay.Span certDb 61244 61245 :=
  OptReplay.advanceRup certDb 61244 [(46969,421), (26104,512)] (by decide +kernel)
private theorem r61245 : OptReplay.Span certDb 61245 61246 :=
  OptReplay.advanceRup certDb 61245 [(59660,485), (23508,493), (33912,500), (7434,488), (56993,445), (93,437), (58,441), (25749,497), (7404,188), (14045,244), (5680,512)] (by decide +kernel)
private theorem r61246 : OptReplay.Span certDb 61246 61247 :=
  OptReplay.advanceRup certDb 61246 [(60693,417), (59660,485), (61245,420), (325,445), (341,437), (52048,453), (28635,501), (7400,432), (7408,448), (1635,497), (44720,188), (53829,244), (5680,512)] (by decide +kernel)
private theorem r61247 : OptReplay.Span certDb 61247 61248 :=
  OptReplay.advanceRup certDb 61247 [(7438,500), (89,485), (93,437), (55335,512)] (by decide +kernel)
private theorem r61248 : OptReplay.Span certDb 61248 61249 :=
  OptReplay.advanceRup certDb 61248 [(47012,213), (66,465), (7419,468), (41778,405), (35701,425), (52048,453), (7408,448), (19060,392), (33731,457), (38852,497), (56512,441), (2842,473), (61247,244), (52916,444), (23601,509), (48525,461), (323,437), (16707,512)] (by decide +kernel)
private theorem r61249 : OptReplay.Span certDb 61249 61250 :=
  OptReplay.advanceRup certDb 61249 [(47012,213), (1252,86), (60546,157), (56105,253), (7355,228), (7371,144), (60693,417), (24397,409), (66,465), (35701,425), (7376,412), (7419,468), (56109,389), (61246,429), (61248,421), (7532,396), (50231,493), (290,461), (55973,437), (7434,488), (16707,456), (34995,512)] (by decide +kernel)
private theorem r61250 : OptReplay.Span certDb 61250 61251 :=
  OptReplay.advanceRup certDb 61250 [(45711,421), (56109,413), (262,453), (45717,485), (7376,408), (7408,448), (60816,489), (23415,465), (60,481), (60696,417), (7434,492), (56299,445), (1873,501), (52654,245), (7438,496), (16696,432), (1634,512)] (by decide +kernel)
private theorem r61251 : OptReplay.Span certDb 61251 61252 :=
  OptReplay.advanceRup certDb 61251 [(7434,492), (23415,409), (40406,413), (7376,512)] (by decide +kernel)
private theorem r61252 : OptReplay.Span certDb 61252 61253 :=
  OptReplay.advanceRup certDb 61252 [(62,473), (61251,488), (1654,393), (60816,409), (1650,457), (7539,512)] (by decide +kernel)
private theorem r61253 : OptReplay.Span certDb 61253 61254 :=
  OptReplay.advanceRup certDb 61253 [(47012,213), (1252,86), (60546,157), (56105,253), (7355,228), (61249,385), (7346,388), (61252,465), (7419,468), (50156,429), (61250,512)] (by decide +kernel)
private theorem r61254 : OptReplay.Span certDb 61254 61255 :=
  OptReplay.advanceRup certDb 61254 [(7346,388), (56109,413), (45717,485), (14006,512)] (by decide +kernel)
private theorem r61255 : OptReplay.Span certDb 61255 61256 :=
  OptReplay.advanceRup certDb 61255 [(45711,421), (56109,413), (262,453), (45717,485), (7376,408), (36614,473), (7408,448), (204,481), (371,393), (56537,441), (7570,496), (46680,433), (33529,417), (19275,457), (48316,489), (7400,436), (58109,512)] (by decide +kernel)
private theorem r61256 : OptReplay.Span certDb 61256 61257 :=
  OptReplay.advanceRup certDb 61256 [(7434,492), (23616,433), (56844,437), (7400,512)] (by decide +kernel)
private theorem r61257 : OptReplay.Span certDb 61257 61258 :=
  OptReplay.advanceRup certDb 61257 [(41778,405), (7376,408), (59661,509), (36866,444), (7534,484), (59654,396), (61256,488), (31827,497), (36637,457), (32096,425), (33507,449), (7408,452), (2908,429), (47524,437), (258,461), (16707,512)] (by decide +kernel)
private theorem r61258 : OptReplay.Span certDb 61258 61259 :=
  OptReplay.advanceRup certDb 61258 [(371,393), (7570,472), (33507,449), (32157,417), (7408,452), (2552,485), (2910,397), (47524,437), (7359,140), (14045,244), (840,512)] (by decide +kernel)
private theorem r61259 : OptReplay.Span certDb 61259 61260 :=
  OptReplay.advanceRup certDb 61259 [(47012,213), (371,393), (61258,496), (2160,433), (31827,489), (7400,436), (61256,445), (55973,397), (47524,453), (7359,140), (7408,448), (57246,189), (56537,441), (7404,512)] (by decide +kernel)
private theorem r61260 : OptReplay.Span certDb 61260 61261 :=
  OptReplay.advanceRup certDb 61260 [(7286,274), (1233,402), (44632,59), (38002,512)] (by decide +kernel)
private theorem r61261 : OptReplay.Span certDb 61261 61262 :=
  OptReplay.advanceRup certDb 61261 [(55955,59), (23565,91), (56734,123), (57558,512)] (by decide +kernel)
private theorem r61262 : OptReplay.Span certDb 61262 61263 :=
  OptReplay.advanceRup certDb 61262 [(41778,405), (7434,492), (40349,420), (47445,453), (7408,448), (25788,425), (34004,393), (40278,433), (7400,436), (55973,397), (58088,509), (56069,477), (93,501), (56844,445), (288,461), (31181,485), (56872,99), (35385,429), (50451,114), (7359,140), (44116,507), (57246,189), (7524,378), (1246,62), (57659,119), (45066,15), (61261,19), (1233,402), (61260,323), (46595,395), (7319,66), (7460,266), (54845,370), (32583,512)] (by decide +kernel)
private theorem r61263 : OptReplay.Span certDb 61263 61264 :=
  OptReplay.advanceRup certDb 61263 [(41778,405), (55973,397), (47524,453), (56069,477), (93,501), (7408,448), (27574,429), (7542,492), (57685,420), (25788,425), (33529,417), (34004,393), (23590,497), (13993,140), (61247,244), (840,512)] (by decide +kernel)
private theorem r61264 : OptReplay.Span certDb 61264 61265 :=
  OptReplay.advanceRup certDb 61264 [(7438,500), (55335,484), (43652,512)] (by decide +kernel)
private theorem r61265 : OptReplay.Span certDb 61265 61266 :=
  OptReplay.advanceRup certDb 61265 [(25788,425), (33529,417), (34004,393), (23590,497), (61264,244), (840,141), (13993,428), (7359,396), (59658,512)] (by decide +kernel)
private theorem r61266 : OptReplay.Span certDb 61266 61267 :=
  OptReplay.advanceRup certDb 61266 [(2904,445), (2910,397), (47528,509), (7359,392), (46198,188), (362,417), (119,497), (5680,245), (61264,512)] (by decide +kernel)
private theorem r61267 : OptReplay.Span certDb 61267 61268 :=
  OptReplay.advanceRup certDb 61267 [(47012,213), (1252,86), (60546,157), (7391,174), (52059,255), (34231,209), (7392,200), (60408,233), (61255,389), (61257,412), (61259,409), (61262,488), (61263,437), (7400,432), (34794,472), (61265,449), (7408,452), (2552,485), (2904,445), (61266,140), (840,245), (57246,189), (7404,440), (2458,417), (23727,497), (55335,512)] (by decide +kernel)
private theorem r61268 : OptReplay.Span certDb 61268 61269 :=
  OptReplay.advanceRup certDb 61268 [(47012,213), (1252,86), (60546,157), (56105,253), (7355,228), (7391,174), (52059,255), (34231,209), (7392,200), (60408,233), (61254,384), (61267,464), (278,449), (7408,452), (262,389), (47445,493), (47524,437), (7434,488), (7400,432), (56486,497), (2434,441), (31809,417), (2972,409), (7551,472), (7376,412), (61266,140), (61264,244), (840,512)] (by decide +kernel)
private theorem r61269 : OptReplay.Span certDb 61269 61270 :=
  OptReplay.advanceRup certDb 61269 [(47322,497), (47012,213), (840,245), (57246,189), (7438,500), (49562,512)] (by decide +kernel)
private theorem r61270 : OptReplay.Span certDb 61270 61271 :=
  OptReplay.advanceRup certDb 61270 [(47322,497), (35658,393), (49398,481), (43646,449), (23589,441), (7408,452), (56013,405), (56085,389), (7346,384), (31809,417), (61269,141), (13993,428), (7359,396), (52129,500), (56264,445), (50003,244), (7404,188), (57361,512)] (by decide +kernel)
private theorem r61271 : OptReplay.Span certDb 61271 61272 :=
  OptReplay.advanceRup certDb 61271 [(7400,432), (61270,489), (7434,492), (49430,385), (40406,389), (7346,512)] (by decide +kernel)
private theorem r61272 : OptReplay.Span certDb 61272 61273 :=
  OptReplay.advanceRup certDb 61272 [(47012,213), (61271,436), (55973,397), (56069,477), (323,445), (27583,509), (7572,500), (61014,389), (32654,493), (7346,384), (7434,488), (56485,393), (2434,441), (7359,140), (7404,188), (57246,512)] (by decide +kernel)
private theorem r61273 : OptReplay.Span certDb 61273 61274 :=
  OptReplay.advanceRup certDb 61273 [(278,449), (56215,488), (2972,433), (7408,452), (36637,457), (47487,477), (14052,428), (56580,512)] (by decide +kernel)
private theorem r61274 : OptReplay.Span certDb 61274 61275 :=
  OptReplay.advanceRup certDb 61274 [(61273,385), (7346,388), (37476,429), (47491,453), (7408,448), (24984,457), (2962,393), (14052,432), (43646,512)] (by decide +kernel)
private theorem r61275 : OptReplay.Span certDb 61275 61276 :=
  OptReplay.advanceRup certDb 61275 [(7391,174), (52059,255), (34231,209), (7392,200), (60408,233), (5998,225), (56137,246), (56127,167), (858,239), (40418,191), (6153,151), (60735,133), (917,223), (1261,110), (46165,23), (41949,127), (1234,148), (47012,213), (1252,86), (45968,172), (60516,7), (60546,157), (56105,253), (60282,95), (60663,165), (57739,103), (60747,197), (1240,38), (57368,55), (7273,30), (51981,47), (57198,79), (57241,71), (60688,205), (61253,505), (61268,469), (7419,464), (61272,413), (7376,408), (61274,437), (7400,432), (279,425), (2972,385), (2971,393), (19138,449), (7346,388), (14006,484), (7408,452), (183,512)] (by decide +kernel)
private theorem r61276 : OptReplay.Span certDb 61276 61277 :=
  OptReplay.advanceRup certDb 61276 [(39297,205), (56132,197), (55935,141), (1234,148), (51584,172), (47012,213), (828,245), (874,189), (49343,157), (5859,165), (1252,86), (60332,512)] (by decide +kernel)
private theorem r61277 : OptReplay.Span certDb 61277 61278 :=
  OptReplay.advanceRup certDb 61277 [(7391,174), (52059,255), (56137,246), (56127,167), (858,239), (40418,191), (6153,151), (60735,133), (888,231), (41279,158), (917,223), (61275,236), (55935,141), (61276,22), (56761,102), (46155,212), (46154,173), (59749,229), (7353,164), (60401,156), (45969,94), (60738,512)] (by decide +kernel)
private theorem r61278 : OptReplay.Span certDb 61278 61279 :=
  OptReplay.advanceRup certDb 61278 [(44719,493), (55946,413), (40786,453), (352,397), (44697,393), (7359,512)] (by decide +kernel)
private theorem r61279 : OptReplay.Span certDb 61279 61280 :=
  OptReplay.advanceRup certDb 61279 [(7408,448), (41735,492), (38689,481), (35093,509), (49840,477), (7430,484), (7572,500), (85,512)] (by decide +kernel)
private theorem r61280 : OptReplay.Span certDb 61280 61281 :=
  OptReplay.advanceRup certDb 61280 [(14034,400), (59363,512)] (by decide +kernel)
private theorem r61281 : OptReplay.Span certDb 61281 61282 :=
  OptReplay.advanceRup certDb 61281 [(7400,432), (61278,429), (7390,424), (61279,452), (49026,441), (183,485), (61280,412), (56085,512)] (by decide +kernel)
private theorem r61282 : OptReplay.Span certDb 61282 61283 :=
  OptReplay.advanceRup certDb 61282 [(34023,449), (21858,488), (13995,400), (56155,512)] (by decide +kernel)
private theorem r61283 : OptReplay.Span certDb 61283 61284 :=
  OptReplay.advanceRup certDb 61283 [(27380,393), (26481,449), (59417,501), (7359,396), (35376,512)] (by decide +kernel)
private theorem r61284 : OptReplay.Span certDb 61284 61285 :=
  OptReplay.advanceRup certDb 61284 [(13995,448), (200,481), (56440,457), (56512,441), (7430,484), (7404,444), (14034,412), (2574,512)] (by decide +kernel)
private theorem r61285 : OptReplay.Span certDb 61285 61286 :=
  OptReplay.advanceRup certDb 61285 [(7400,432), (61281,389), (7346,384), (61282,425), (7390,428), (61284,400), (26481,449), (61283,453), (7408,512)] (by decide +kernel)
private theorem r61286 : OptReplay.Span certDb 61286 61287 :=
  OptReplay.advanceRup certDb 61286 [(7346,384), (49772,493), (61282,425), (7390,428), (321,445), (14062,504), (7404,440), (41580,497), (24071,512)] (by decide +kernel)
private theorem r61287 : OptReplay.Span certDb 61287 61288 :=
  OptReplay.advanceRup certDb 61287 [(61286,388), (60772,405), (37476,429), (53427,397), (47491,453), (7390,424), (7359,392), (7408,448), (279,465), (358,385), (33818,504), (59750,400), (59676,512)] (by decide +kernel)
private theorem r61288 : OptReplay.Span certDb 61288 61289 :=
  OptReplay.advanceRup certDb 61288 [(37476,429), (53427,397), (7390,424), (14052,456), (7359,392), (47083,512)] (by decide +kernel)
private theorem r61289 : OptReplay.Span certDb 61289 61290 :=
  OptReplay.advanceRup certDb 61289 [(358,393), (7359,396), (55973,413), (59600,405), (40378,485), (43724,477), (7430,480), (56580,429), (55915,457), (14052,512)] (by decide +kernel)
private theorem r61290 : OptReplay.Span certDb 61290 61291 :=
  OptReplay.advanceRup certDb 61290 [(7392,200), (5998,225), (61285,436), (61287,433), (61288,389), (7346,384), (49772,493), (61289,425), (7390,428), (321,445), (14062,504), (7404,440), (44720,449), (56152,401), (13995,512)] (by decide +kernel)
private theorem r61291 : OptReplay.Span certDb 61291 61292 :=
  OptReplay.advanceRup certDb 61291 [(47524,453), (7408,448), (7346,384), (200,481), (33529,417), (7430,484), (7550,496), (31181,413), (56478,429), (49842,493), (32254,505), (59661,509), (16636,408), (7390,424), (46231,440), (56156,512)] (by decide +kernel)
private theorem r61292 : OptReplay.Span certDb 61292 61293 :=
  OptReplay.advanceRup certDb 61292 [(7400,436), (47524,453), (7408,448), (61291,388), (46235,397), (50156,429), (45717,485), (7359,392), (7390,424), (7430,480), (2663,512)] (by decide +kernel)
private theorem r61293 : OptReplay.Span certDb 61293 61294 :=
  OptReplay.advanceRup certDb 61293 [(262,453), (50156,429), (45717,485), (7408,448), (7390,424), (7430,480), (38689,512)] (by decide +kernel)
private theorem r61294 : OptReplay.Span certDb 61294 61295 :=
  OptReplay.advanceRup certDb 61294 [(7346,384), (358,393), (34023,449), (21858,488), (35701,505), (7359,396), (7408,452), (48281,409), (56155,401), (23609,481), (59540,509), (2910,413), (16636,512)] (by decide +kernel)
private theorem r61295 : OptReplay.Span certDb 61295 61296 :=
  OptReplay.advanceRup certDb 61295 [(47528,509), (2908,397), (46198,444), (34708,512)] (by decide +kernel)
private theorem r61296 : OptReplay.Span certDb 61296 61297 :=
  OptReplay.advanceRup certDb 61296 [(7392,200), (5998,225), (61290,468), (41778,405), (61292,432), (61293,389), (7346,384), (61294,425), (7390,428), (61295,453), (7408,448), (200,481), (56440,457), (7430,484), (14067,492), (36796,512)] (by decide +kernel)
private theorem r61297 : OptReplay.Span certDb 61297 61298 :=
  OptReplay.advanceRup certDb 61297 [(260,461), (200,481), (38704,497), (7430,484), (7438,500), (59660,413), (49791,444), (22136,397), (57025,512)] (by decide +kernel)
private theorem r61298 : OptReplay.Span certDb 61298 61299 :=
  OptReplay.advanceRup certDb 61298 [(61297,449), (7408,452), (47445,493), (2908,397), (34708,445), (7359,392), (14062,504), (28493,512)] (by decide +kernel)
private theorem r61299 : OptReplay.Span certDb 61299 61300 :=
  OptReplay.advanceRup certDb 61299 [(13995,400), (41715,393), (123,497), (49395,481), (7359,396), (7438,500), (7430,484), (27534,413), (22136,512)] (by decide +kernel)
private theorem r61300 : OptReplay.Span certDb 61300 61301 :=
  OptReplay.advanceRup certDb 61300 [(38926,466), (27415,427), (7488,298), (56121,315), (417,363), (14116,512)] (by decide +kernel)
private theorem r61301 : OptReplay.Span certDb 61301 61302 :=
  OptReplay.advanceRup certDb 61301 [(61300,506), (21868,467), (38362,427), (7510,338), (7488,298), (414,371), (56351,512)] (by decide +kernel)
private theorem r61302 : OptReplay.Span certDb 61302 61303 :=
  OptReplay.advanceRup certDb 61302 [(56742,461), (1904,445), (85,493), (36060,405), (49780,115), (31037,477), (61301,379), (7345,122), (54485,83), (1251,466), (27415,427), (60670,18), (27317,451), (7488,298), (52781,43), (52249,34), (60569,410), (47164,74), (38363,395), (27421,418), (36076,107), (57520,27), (28552,490), (7339,362), (42073,331), (7291,282), (52934,259), (49426,275), (4387,339), (43485,347), (32353,291), (54060,512)] (by decide +kernel)
private theorem r61303 : OptReplay.Span certDb 61303 61304 :=
  OptReplay.advanceRup certDb 61303 [(31433,83), (43463,19), (1251,466), (60670,512)] (by decide +kernel)
private theorem r61304 : OptReplay.Span certDb 61304 61305 :=
  OptReplay.advanceRup certDb 61304 [(7346,384), (7390,428), (61298,469), (44144,465), (41579,417), (61299,448), (26481,401), (200,481), (38704,497), (56440,457), (7430,484), (7438,500), (56512,441), (40380,397), (56742,461), (85,493), (7359,392), (14067,452), (2455,489), (2842,473), (36060,405), (31037,477), (23572,437), (61302,323), (7319,66), (61303,123), (7345,378), (61300,506), (21868,467), (38362,427), (1251,82), (57436,512)] (by decide +kernel)
private theorem r61305 : OptReplay.Span certDb 61305 61306 :=
  OptReplay.advanceRup certDb 61305 [(7346,384), (61304,424), (61282,468), (61294,512)] (by decide +kernel)
private theorem r61306 : OptReplay.Span certDb 61306 61307 :=
  OptReplay.advanceRup certDb 61306 [(358,393), (21858,488), (7359,396), (56155,401), (23609,481), (38374,485), (7430,512)] (by decide +kernel)
private theorem r61307 : OptReplay.Span certDb 61307 61308 :=
  OptReplay.advanceRup certDb 61307 [(56211,505), (7359,396), (38374,485), (368,413), (14006,512)] (by decide +kernel)
private theorem r61308 : OptReplay.Span certDb 61308 61309 :=
  OptReplay.advanceRup certDb 61308 [(295,457), (61306,385), (61307,392), (36798,473), (34740,448), (33818,504), (1638,497), (56840,481), (7438,500), (7430,484), (85,493), (183,453), (14067,512)] (by decide +kernel)
private theorem r61309 : OptReplay.Span certDb 61309 61310 :=
  OptReplay.advanceRup certDb 61309 [(61305,388), (45711,421), (61293,469), (61308,425), (7390,428), (44719,493), (40786,453), (56043,405), (56637,444), (352,397), (52922,500), (7408,448), (7359,392), (1904,485), (33818,504), (7430,480), (61,385), (34935,401), (1676,465), (16635,512)] (by decide +kernel)
private theorem r61310 : OptReplay.Span certDb 61310 61311 :=
  OptReplay.advanceRup certDb 61310 [(46560,15), (7392,200), (60408,233), (5998,225), (729,303), (7391,174), (52059,255), (56127,167), (858,239), (40418,191), (60735,133), (54501,287), (56761,102), (56022,87), (46165,111), (46155,212), (49480,7), (41374,39), (1261,236), (47012,149), (52157,253), (46154,173), (60661,71), (1240,164), (7271,46), (36035,205), (45965,229), (57405,197), (57354,156), (60908,141), (61296,188), (5690,245), (53469,118), (1046,127), (6500,31), (40102,79), (39186,99), (61309,433), (7400,436), (61292,469), (61288,389), (7346,384), (49772,493), (44144,465), (61289,425), (7558,456), (7390,428), (321,445), (14062,504), (61,481), (33731,449), (7430,484), (7408,452), (23572,476), (47487,512)] (by decide +kernel)
private theorem r61311 : OptReplay.Span certDb 61311 61312 :=
  OptReplay.advanceRup certDb 61311 [(61310,23), (1234,148), (48310,103), (47012,213), (1258,228), (1252,86), (56799,512)] (by decide +kernel)
private theorem r61312 : OptReplay.Span certDb 61312 61313 :=
  OptReplay.advanceRup certDb 61312 [(48823,143), (7360,270), (729,303), (7391,174), (6153,151), (56137,246), (888,231), (917,223), (52059,255), (34231,209), (61277,221), (1255,94), (61311,512)] (by decide +kernel)
private theorem r61313 : OptReplay.Span certDb 61313 61314 :=
  OptReplay.advanceRup certDb 61313 [(45965,172), (903,157), (39865,237), (43566,149), (1004,189), (36976,512)] (by decide +kernel)
private theorem r61314 : OptReplay.Span certDb 61314 61315 :=
  OptReplay.advanceRup certDb 61314 [(1258,102), (48310,22), (41374,39), (46165,111), (46155,212), (1240,164), (1261,236), (53711,197), (958,205), (60401,156), (60726,512)] (by decide +kernel)
private theorem r61315 : OptReplay.Span certDb 61315 61316 :=
  OptReplay.advanceRup certDb 61315 [(45965,172), (903,157), (902,165), (898,205), (830,245), (61313,220), (49548,213), (1004,189), (40610,237), (53612,141), (36976,148), (60105,512)] (by decide +kernel)
private theorem r61316 : OptReplay.Span certDb 61316 61317 :=
  OptReplay.advanceRup certDb 61316 [(48823,143), (7360,270), (729,303), (631,327), (33943,311), (36020,383), (42171,367), (40424,318), (23657,358), (44712,335), (3776,375), (61241,169), (7391,174), (52059,255), (858,239), (56127,167), (40418,191), (34231,209), (7381,160), (46775,177), (61242,193), (7409,198), (917,223), (888,231), (56137,246), (6153,151), (60735,133), (61243,216), (806,153), (797,241), (805,185), (41908,129), (61312,180), (61315,229), (61314,95), (1255,220), (37417,205), (55714,165), (57478,157), (56017,141), (40354,173), (7353,512)] (by decide +kernel)
private theorem r61317 : OptReplay.Span certDb 61317 61318 :=
  OptReplay.advanceRup certDb 61317 [(48823,143), (7360,270), (54501,287), (729,303), (61316,343), (7420,208), (46466,359), (807,169), (804,217), (7391,174), (61223,160), (52059,255), (858,239), (40418,191), (5517,225), (50330,374), (7431,230), (40476,327), (888,199), (890,159), (41285,150), (7409,192), (7377,152), (48668,512)] (by decide +kernel)
private theorem r61318 : OptReplay.Span certDb 61318 61319 :=
  OptReplay.advanceRup certDb 61318 [(48823,143), (47422,209), (52992,225), (51530,233), (56527,145), (7420,342), (7431,230), (33943,311), (42171,367), (46163,247), (14026,512)] (by decide +kernel)
private theorem r61319 : OptReplay.Span certDb 61319 61320 :=
  OptReplay.advanceRup certDb 61319 [(7381,166), (45817,150), (40422,254), (61223,175), (50422,190), (774,159), (5949,231), (61139,225), (7431,512)] (by decide +kernel)
private theorem r61320 : OptReplay.Span certDb 61320 61321 :=
  OptReplay.advanceRup certDb 61320 [(61318,161), (7381,166), (61319,216), (56127,175), (804,209), (7391,302), (7420,342), (24342,512)] (by decide +kernel)
private theorem r61321 : OptReplay.Span certDb 61321 61322 :=
  OptReplay.advanceRup certDb 61321 [(48823,143), (24336,303), (56314,311), (49976,367), (7391,174), (60633,209), (52059,255), (56127,167), (7420,342), (7381,160), (3776,375), (46775,512)] (by decide +kernel)
private theorem r61322 : OptReplay.Span certDb 61322 61323 :=
  OptReplay.advanceRup certDb 61322 [(53884,176), (61321,359), (61318,161), (61320,326), (7381,166), (631,343), (45817,150), (7420,208), (804,217), (5515,225), (50422,190), (7431,230), (5949,512)] (by decide +kernel)
private theorem r61323 : OptReplay.Span certDb 61323 61324 :=
  OptReplay.advanceRup certDb 61323 [(52176,217), (61218,177), (7381,166), (57333,184), (61223,175), (56054,199), (5551,201), (7391,302), (7409,326), (56627,311), (56500,319), (14064,334), (40814,512)] (by decide +kernel)
private theorem r61324 : OptReplay.Span certDb 61324 61325 :=
  OptReplay.advanceRup certDb 61324 [(61322,193), (52176,217), (61323,160), (47422,209), (56782,185), (7420,342), (631,327), (7409,198), (56054,167), (917,223), (56102,191), (16699,512)] (by decide +kernel)
private theorem r61325 : OptReplay.Span certDb 61325 61326 :=
  OptReplay.advanceRup certDb 61325 [(48823,143), (61317,136), (61324,168), (801,233), (807,209), (809,185), (61238,175), (1028,161), (7420,342), (41292,166), (57333,192), (60636,176), (33943,311), (42171,367), (45817,150), (6200,145), (6091,217), (14026,246), (50422,190), (43577,512)] (by decide +kernel)
private theorem r61326 : OptReplay.Span certDb 61326 61327 :=
  OptReplay.advanceRup certDb 61326 [(53884,176), (56127,175), (45817,150), (7391,168), (807,209), (809,185), (5522,225), (49349,241), (5557,153), (7420,342), (7431,230), (47807,512)] (by decide +kernel)
private theorem r61327 : OptReplay.Span certDb 61327 61328 :=
  OptReplay.advanceRup certDb 61327 [(807,209), (58889,374), (7420,342), (56414,334), (3807,512)] (by decide +kernel)
private theorem r61328 : OptReplay.Span certDb 61328 61329 :=
  OptReplay.advanceRup certDb 61328 [(58832,366), (4216,335), (3751,375), (56408,319), (7405,184), (805,217), (21807,241), (14081,512)] (by decide +kernel)
private theorem r61329 : OptReplay.Span certDb 61329 61330 :=
  OptReplay.advanceRup certDb 61329 [(48823,143), (739,271), (7360,136), (47665,383), (27463,311), (554,359), (32175,303), (53884,176), (61326,167), (52054,255), (41292,174), (40418,191), (61328,343), (7420,208), (32022,367), (969,145), (5515,225), (5909,233), (14026,246), (7431,230), (46163,512)] (by decide +kernel)
private theorem r61330 : OptReplay.Span certDb 61330 61331 :=
  OptReplay.advanceRup certDb 61330 [(48823,143), (41292,174), (5624,151), (60735,133), (61315,229), (61314,95), (1255,220), (37417,205), (55714,165), (57478,157), (56017,141), (40354,173), (7353,512)] (by decide +kernel)
private theorem r61331 : OptReplay.Span certDb 61331 61332 :=
  OptReplay.advanceRup certDb 61331 [(7355,252), (57739,111), (36449,237), (1261,512)] (by decide +kernel)
private theorem r61332 : OptReplay.Span certDb 61332 61333 :=
  OptReplay.advanceRup certDb 61332 [(1258,102), (53812,141), (61331,156), (788,253), (929,205), (934,189), (1246,62), (44249,245), (46003,173), (43520,95), (45968,212), (45969,512)] (by decide +kernel)
private theorem r61333 : OptReplay.Span certDb 61333 61334 :=
  OptReplay.advanceRup certDb 61333 [(47470,129), (41673,145), (7349,208), (47768,201), (48394,169), (52992,161), (802,153), (796,241), (56772,233), (52176,217), (61218,177), (60682,425), (7346,384), (60761,428), (60753,404), (341,421), (3119,453), (7380,416), (7408,448), (33529,512)] (by decide +kernel)
private theorem r61334 : OptReplay.Span certDb 61334 61335 :=
  OptReplay.advanceRup certDb 61334 [(1252,86), (48823,143), (41292,174), (5624,151), (46155,23), (1234,148), (60546,157), (60663,165), (41673,145), (48394,169), (52992,161), (802,153), (796,241), (47470,129), (56772,233), (52176,217), (61218,177), (61333,388), (45711,421), (60772,405), (37476,429), (47491,453), (60757,385), (14004,464), (60665,425), (60701,512)] (by decide +kernel)
private theorem r61335 : OptReplay.Span certDb 61335 61336 :=
  OptReplay.advanceRup certDb 61335 [(1234,148), (60546,157), (45711,421), (60713,448), (7380,416), (52020,504), (60696,464), (56310,488), (40164,512)] (by decide +kernel)
private theorem r61336 : OptReplay.Span certDb 61336 61337 :=
  OptReplay.advanceRup certDb 61336 [(47470,129), (41673,145), (7349,208), (47768,201), (48394,169), (52992,161), (802,153), (796,241), (56772,233), (52176,217), (61218,177), (60682,425), (7346,384), (60761,428), (60753,404), (40157,421), (7380,416), (33529,449), (3088,457), (7408,452), (7415,460), (26557,512)] (by decide +kernel)
private theorem r61337 : OptReplay.Span certDb 61337 61338 :=
  OptReplay.advanceRup certDb 61337 [(49548,213), (1252,86), (48823,143), (41292,174), (5624,151), (46155,23), (1234,148), (60546,157), (60663,165), (56105,253), (41673,145), (48394,169), (52992,161), (802,153), (796,241), (47470,129), (56772,233), (52176,217), (61218,177), (61334,437), (7400,432), (61336,388), (45711,421), (60754,429), (61335,188), (7380,416), (60757,385), (5680,245), (345,425), (60701,465), (60711,449), (60697,505), (7527,400), (50412,512)] (by decide +kernel)
private theorem r61338 : OptReplay.Span certDb 61338 61339 :=
  OptReplay.advanceRup certDb 61338 [(47470,129), (41673,145), (7349,208), (47768,201), (52992,161), (802,153), (796,241), (56772,233), (52176,217), (61218,177), (7380,416), (60757,428), (33529,449), (3088,457), (60753,404), (7408,452), (7415,460), (26557,512)] (by decide +kernel)
private theorem r61339 : OptReplay.Span certDb 61339 61340 :=
  OptReplay.advanceRup certDb 61339 [(7349,208), (60753,404), (40157,512)] (by decide +kernel)
private theorem r61340 : OptReplay.Span certDb 61340 61341 :=
  OptReplay.advanceRup certDb 61340 [(47470,129), (41673,145), (7349,208), (47768,201), (48394,169), (48823,143), (41292,174), (5624,151), (60735,133), (52992,161), (796,241), (56772,233), (52176,217), (61218,177), (60667,465), (60764,512)] (by decide +kernel)
private theorem r61341 : OptReplay.Span certDb 61341 61342 :=
  OptReplay.advanceRup certDb 61341 [(47470,129), (41673,145), (7349,208), (47768,201), (48394,169), (52992,161), (802,153), (796,241), (56772,233), (52176,217), (61218,177), (60761,428), (60753,404), (61339,421), (7380,416), (61338,433), (33529,449), (7400,436), (7408,452), (3119,512)] (by decide +kernel)
private theorem r61342 : OptReplay.Span certDb 61342 61343 :=
  OptReplay.advanceRup certDb 61342 [(61330,181), (25752,265), (48823,143), (7360,136), (47470,129), (41673,145), (7349,208), (47768,201), (41292,174), (5624,151), (60735,133), (52992,161), (802,153), (796,241), (56772,233), (52176,217), (61218,177), (35985,377), (36309,329), (5315,297), (25732,337), (61332,228), (45965,172), (49548,213), (1252,86), (46155,23), (60516,7), (56105,253), (1234,148), (61276,237), (60546,157), (60663,165), (1261,110), (56059,127), (1240,38), (60747,197), (60282,95), (57739,103), (56098,55), (57198,79), (57241,71), (51981,47), (60688,205), (61337,140), (840,245), (57246,189), (1246,62), (57659,119), (56504,15), (61340,425), (61341,385), (7346,388), (45711,421), (45723,451), (60815,509), (60754,429), (61335,433), (60713,448), (7380,416), (7400,436), (60711,464), (32710,408), (35186,441), (3075,457), (244,473), (60772,405), (44094,505), (2961,393), (19393,497), (7415,460), (7438,500), (32717,444), (93,469), (60911,378), (60912,507), (60715,427), (1242,42), (37976,466), (7488,298), (57484,11), (7278,266), (3613,283), (673,331), (23660,371), (58382,512)] (by decide +kernel)
private theorem r61343 : OptReplay.Span certDb 61343 61344 :=
  OptReplay.advanceRup certDb 61343 [(60676,78), (1145,512)] (by decide +kernel)
private theorem r61344 : OptReplay.Span certDb 61344 61345 :=
  OptReplay.advanceRup certDb 61344 [(44795,63), (58894,126), (32527,512)] (by decide +kernel)
private theorem r61345 : OptReplay.Span certDb 61345 61346 :=
  OptReplay.advanceRup certDb 61345 [(48823,143), (41292,174), (5624,151), (60735,133), (47470,129), (7346,388), (45965,229), (41673,145), (7349,208), (47768,201), (48394,169), (52992,161), (796,241), (56772,233), (52176,217), (61218,177), (7390,424), (60667,465), (60783,437), (7400,432), (295,457), (7415,460), (60784,404), (41778,469), (367,413), (55947,477), (306,453), (373,397), (47352,500), (56545,485), (38177,512)] (by decide +kernel)
private theorem r61346 : OptReplay.Span certDb 61346 61347 :=
  OptReplay.advanceRup certDb 61346 [(60731,424), (37476,437), (40786,453), (7400,432), (7408,448), (60768,512)] (by decide +kernel)
private theorem r61347 : OptReplay.Span certDb 61347 61348 :=
  OptReplay.advanceRup certDb 61347 [(45965,229), (48823,143), (41292,174), (5624,151), (60735,133), (41673,145), (47470,129), (56772,233), (61218,177), (7346,388), (61345,428), (61346,512)] (by decide +kernel)
private theorem r61348 : OptReplay.Span certDb 61348 61349 :=
  OptReplay.advanceRup certDb 61348 [(60780,433), (7400,436), (35385,493), (3119,405), (60797,401), (7369,512)] (by decide +kernel)
private theorem r61349 : OptReplay.Span certDb 61349 61350 :=
  OptReplay.advanceRup certDb 61349 [(7409,198), (56102,191), (917,223), (1255,94), (56137,246), (61343,87), (1252,212), (48823,143), (56054,167), (41292,174), (5624,151), (47012,149), (1234,22), (56761,102), (41374,39), (857,239), (46165,111), (1261,236), (49480,7), (46560,15), (7271,46), (50224,255), (46154,173), (45965,229), (60735,133), (60401,156), (61344,79), (52157,253), (1240,164), (57405,197), (888,231), (61330,181), (60908,141), (36035,205), (47470,129), (41673,145), (7349,208), (47768,201), (48394,169), (52992,161), (802,153), (796,241), (56772,233), (52176,217), (61218,177), (61346,389), (44145,469), (61193,505), (60743,449), (7408,452), (60736,465), (61348,425), (60745,339), (7328,82), (7510,466), (21868,507), (27415,427), (7524,378), (27317,451), (7488,298), (41754,259), (7502,322), (417,363), (52118,11), (37925,331), (7339,106), (7278,266), (56065,19), (45392,347), (3613,283), (13944,66), (46255,90), (1157,512)] (by decide +kernel)
private theorem r61350 : OptReplay.Span certDb 61350 61351 :=
  OptReplay.advanceRup certDb 61350 [(358,393), (47524,469), (51915,493), (56557,477), (52058,421), (7426,472), (7532,396), (38346,497), (59600,405), (53004,512)] (by decide +kernel)
private theorem r61351 : OptReplay.Span certDb 61351 61352 :=
  OptReplay.advanceRup certDb 61351 [(48823,143), (7409,198), (56054,167), (41292,174), (56137,246), (5624,151), (917,223), (1255,94), (61343,87), (1252,212), (52157,253), (47012,149), (1234,22), (56761,102), (41374,39), (1240,164), (857,239), (46165,111), (1261,236), (57405,197), (50224,255), (888,231), (56102,191), (61330,181), (46154,173), (45965,229), (60735,133), (60401,156), (60908,141), (36035,205), (60661,71), (47470,129), (41673,145), (7349,208), (47768,201), (48394,169), (52992,161), (796,241), (56772,233), (52176,217), (61218,177), (1246,188), (57854,245), (58893,127), (16486,118), (61347,384), (61349,429), (7390,424), (60667,465), (60780,433), (7400,436), (60783,389), (61350,453), (7408,448), (26481,401), (60775,405), (7369,512)] (by decide +kernel)
private theorem r61352 : OptReplay.Span certDb 61352 61353 :=
  OptReplay.advanceRup certDb 61352 [(26481,401), (34023,433), (7369,404), (7400,436), (60775,512)] (by decide +kernel)
private theorem r61353 : OptReplay.Span certDb 61353 61354 :=
  OptReplay.advanceRup certDb 61353 [(47487,477), (52058,421), (7426,472), (14039,440), (37477,512)] (by decide +kernel)
private theorem r61354 : OptReplay.Span certDb 61354 61355 :=
  OptReplay.advanceRup certDb 61354 [(60774,389), (61352,449), (7408,452), (61353,437), (7400,432), (295,457), (21858,488), (34866,441), (7415,460), (56155,401), (14034,412), (7369,404), (40120,512)] (by decide +kernel)
private theorem r61355 : OptReplay.Span certDb 61355 61356 :=
  OptReplay.advanceRup certDb 61355 [(56121,315), (417,363), (49413,512)] (by decide +kernel)
private theorem r61356 : OptReplay.Span certDb 61356 61357 :=
  OptReplay.advanceRup certDb 61356 [(58810,371), (58382,330), (3573,339), (3586,323), (60678,512)] (by decide +kernel)
private theorem r61357 : OptReplay.Span certDb 61357 61358 :=
  OptReplay.advanceRup certDb 61357 [(312,441), (5315,297), (35985,377), (31091,369), (716,313), (27415,427), (1242,42), (49104,11), (7278,266), (61356,315), (7500,442), (49413,362), (24895,115), (56338,499), (43511,371), (7522,512)] (by decide +kernel)
private theorem r61358 : OptReplay.Span certDb 61358 61359 :=
  OptReplay.advanceRup certDb 61358 [(42072,321), (7409,198), (857,239), (56137,246), (48823,143), (56054,167), (41292,174), (5624,151), (917,223), (1255,94), (61343,87), (1252,212), (47012,149), (1234,22), (46165,111), (1261,236), (56761,102), (41374,39), (1240,164), (57405,197), (888,231), (56102,191), (36035,205), (50224,255), (46154,173), (45965,229), (49480,7), (60661,71), (46560,15), (61330,181), (60735,133), (35985,377), (36309,329), (25752,265), (25732,337), (7390,424), (60667,465), (61354,385), (7346,388), (45723,451), (46177,509), (60767,453), (60766,448), (60768,433), (7400,436), (60772,405), (7369,400), (58953,505), (59369,457), (7415,460), (60769,493), (52922,500), (41729,444), (14067,480), (93,469), (60911,378), (60912,507), (2663,393), (2664,409), (35219,497), (61357,467), (46540,395), (7510,338), (21381,402), (7460,266), (3573,331), (57680,459), (7508,512)] (by decide +kernel)
private theorem r61359 : OptReplay.Span certDb 61359 61360 :=
  OptReplay.advanceRup certDb 61359 [(31091,369), (52090,360), (5315,297), (35985,377), (43675,353), (40834,289), (36309,329), (44624,344), (25752,265), (42072,321), (716,313), (726,281), (25732,337), (61115,351), (61163,215), (48823,143), (61217,248), (61239,206), (61325,294), (739,271), (32175,303), (681,327), (554,359), (27463,311), (47665,383), (7360,136), (61329,193), (61218,177), (52176,217), (56772,233), (47470,129), (7409,198), (50224,255), (56054,167), (917,223), (888,231), (857,239), (56102,191), (56137,246), (41292,174), (41279,158), (7431,224), (5624,151), (796,241), (802,153), (41673,145), (52992,161), (60735,133), (14081,374), (48394,169), (7349,208), (47768,201), (56414,334), (19516,318), (3807,343), (32022,367), (23569,287), (61330,181), (61342,221), (1255,94), (46560,15), (61343,87), (1252,212), (47012,149), (1234,22), (52157,253), (60661,71), (56761,102), (46165,111), (49480,7), (46154,173), (41374,39), (1261,236), (45965,229), (1240,164), (7271,46), (36035,205), (60401,156), (57405,197), (60908,141), (61344,79), (60765,31), (61351,62), (37031,119), (44853,244), (55965,127), (5690,189), (61358,428), (61346,389), (7346,384), (61193,505), (61354,425), (44145,469), (60745,339), (60743,449), (7328,82), (7408,452), (55859,3), (60736,465), (7510,466), (21868,507), (27415,427), (7524,378), (27317,451), (7488,298), (41754,259), (49140,123), (7502,322), (417,363), (37925,331), (52118,11), (51083,51), (7339,106), (51649,291), (7278,266), (56065,19), (32583,371), (42337,99), (13971,512)] (by decide +kernel)
private theorem r61360 : OptReplay.Span certDb 61360 61361 :=
  OptReplay.advanceRup certDb 61360 [(635,343), (58685,351), (32080,375), (7515,512)] (by decide +kernel)
private theorem r61361 : OptReplay.Span certDb 61361 61362 :=
  OptReplay.advanceRup certDb 61361 [(7409,198), (50224,255), (60836,215), (55938,143), (56054,207), (7443,248), (7420,208), (7360,136), (61219,177), (61235,512)] (by decide +kernel)
private theorem r61362 : OptReplay.Span certDb 61362 61363 :=
  OptReplay.advanceRup certDb 61362 [(49275,255), (7443,248), (53884,137), (61136,198), (7360,142), (55938,512)] (by decide +kernel)
private theorem r61363 : OptReplay.Span certDb 61363 61364 :=
  OptReplay.advanceRup certDb 61363 [(7381,166), (56054,199), (56127,175), (7391,168), (60649,214), (45001,255), (61128,249), (7443,512)] (by decide +kernel)
private theorem r61364 : OptReplay.Span certDb 61364 61365 :=
  OptReplay.advanceRup certDb 61364 [(983,201), (5918,233), (48861,225), (6091,217), (16722,238), (7431,230), (14040,190), (5785,512)] (by decide +kernel)
private theorem r61365 : OptReplay.Span certDb 61365 61366 :=
  OptReplay.advanceRup certDb 61365 [(49928,215), (61222,209), (7420,512)] (by decide +kernel)
private theorem r61366 : OptReplay.Span certDb 61366 61367 :=
  OptReplay.advanceRup certDb 61366 [(61360,295), (7381,166), (682,327), (635,343), (25388,287), (755,271), (44628,311), (7515,374), (7487,318), (42320,367), (42434,303), (3785,359), (61361,192), (61363,207), (49275,255), (61362,176), (7443,248), (53553,136), (61365,175), (41269,214), (7391,168), (60836,199), (61364,512)] (by decide +kernel)
private theorem r61367 : OptReplay.Span certDb 61367 61368 :=
  OptReplay.advanceRup certDb 61367 [(635,343), (698,311), (34951,512)] (by decide +kernel)
private theorem r61368 : OptReplay.Span certDb 61368 61369 :=
  OptReplay.advanceRup certDb 61368 [(61006,201), (7416,206), (56127,175), (60825,214), (6101,191), (40725,247), (7405,184), (7439,240), (21807,512)] (by decide +kernel)
private theorem r61369 : OptReplay.Span certDb 61369 61370 :=
  OptReplay.advanceRup certDb 61369 [(61368,137), (7360,142), (51549,201), (49380,185), (48823,214), (7416,206), (7405,190), (6101,512)] (by decide +kernel)
private theorem r61370 : OptReplay.Span certDb 61370 61371 :=
  OptReplay.advanceRup certDb 61370 [(7381,166), (61369,249), (7443,254), (52059,175), (45001,215), (55922,143), (50224,199), (54563,150), (7420,208), (7360,136), (35389,177), (47385,201), (60635,302), (60829,311), (14064,512)] (by decide +kernel)
private theorem r61371 : OptReplay.Span certDb 61371 61372 :=
  OptReplay.advanceRup certDb 61371 [(61360,295), (682,327), (635,343), (25388,287), (755,271), (7381,166), (61366,350), (60638,375), (22527,335), (61367,319), (61370,193), (7409,198), (60837,215), (55938,143), (56054,207), (921,223), (45869,159), (7368,512)] (by decide +kernel)
private theorem r61372 : OptReplay.Span certDb 61372 61373 :=
  OptReplay.advanceRup certDb 61372 [(50224,255), (60836,215), (7443,248), (48823,143), (7420,208), (7360,136), (47422,512)] (by decide +kernel)
private theorem r61373 : OptReplay.Span certDb 61373 61374 :=
  OptReplay.advanceRup certDb 61373 [(48823,143), (7420,208), (7360,136), (6138,177), (49522,512)] (by decide +kernel)
private theorem r61374 : OptReplay.Span certDb 61374 61375 :=
  OptReplay.advanceRup certDb 61374 [(682,327), (635,343), (755,271), (61371,160), (61372,199), (7409,192), (994,185), (61373,214), (45001,255), (49928,175), (7443,248), (61124,169), (7391,302), (34755,358), (4192,367), (24336,350), (4517,319), (14065,232), (51530,137), (56889,512)] (by decide +kernel)
private theorem r61375 : OptReplay.Span certDb 61375 61376 :=
  OptReplay.advanceRup certDb 61375 [(49928,175), (45001,255), (7405,190), (14065,232), (56115,159), (878,225), (5918,177), (7377,152), (5904,217), (14017,206), (35392,167), (40725,247), (14049,512)] (by decide +kernel)
private theorem r61376 : OptReplay.Span certDb 61376 61377 :=
  OptReplay.advanceRup certDb 61376 [(49928,175), (45001,255), (14049,246), (56780,159), (43521,207), (14017,512)] (by decide +kernel)
private theorem r61377 : OptReplay.Span certDb 61377 61378 :=
  OptReplay.advanceRup certDb 61377 [(942,217), (45001,255), (40626,177), (61376,166), (817,247), (5929,223), (16728,512)] (by decide +kernel)
private theorem r61378 : OptReplay.Span certDb 61378 61379 :=
  OptReplay.advanceRup certDb 61378 [(61377,248), (49380,512)] (by decide +kernel)
private theorem r61379 : OptReplay.Span certDb 61379 61380 :=
  OptReplay.advanceRup certDb 61379 [(7360,142), (49959,151), (61375,184), (942,217), (6178,201), (5737,225), (7362,152), (7431,230), (5758,209), (61378,512)] (by decide +kernel)
private theorem r61380 : OptReplay.Span certDb 61380 61381 :=
  OptReplay.advanceRup certDb 61380 [(49928,175), (45001,255), (61379,136), (886,233), (21807,185), (14065,512)] (by decide +kernel)
private theorem r61381 : OptReplay.Span certDb 61381 61382 :=
  OptReplay.advanceRup certDb 61381 [(886,233), (6020,225), (14065,184), (39424,512)] (by decide +kernel)
private theorem r61382 : OptReplay.Span certDb 61382 61383 :=
  OptReplay.advanceRup certDb 61382 [(45001,255), (49928,175), (7391,168), (61380,241), (7439,246), (43521,207), (61381,137), (7360,142), (61375,184), (815,239), (942,217), (44934,159), (14017,512)] (by decide +kernel)
private theorem r61383 : OptReplay.Span certDb 61383 61384 :=
  OptReplay.advanceRup certDb 61383 [(45591,294), (3332,319), (53458,375), (38541,334), (56139,367), (3297,351), (3322,311), (391,303), (383,359), (635,343), (25388,287), (755,271), (61382,215), (48823,143), (7420,208), (7360,136), (938,217), (6141,153), (52848,241), (7377,158), (43897,254), (7439,246), (49275,206), (52054,166), (5625,512)] (by decide +kernel)
private theorem r61384 : OptReplay.Span certDb 61384 61385 :=
  OptReplay.advanceRup certDb 61384 [(56068,437), (46969,421), (28038,461), (7400,432), (7380,416), (7415,456), (3088,512)] (by decide +kernel)
private theorem r61385 : OptReplay.Span certDb 61385 61386 :=
  OptReplay.advanceRup certDb 61385 [(42072,321), (27415,427), (27317,451), (7502,322), (61359,278), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (25752,265), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (60836,215), (45591,294), (38541,334), (56139,367), (635,343), (7420,208), (755,271), (48823,143), (7360,136), (50224,255), (43897,216), (52177,233), (3332,319), (53458,375), (7439,246), (25388,287), (947,153), (7377,158), (56084,231), (14068,206), (45869,167), (917,223), (857,239), (56102,191), (61330,181), (41292,174), (5624,151), (47642,177), (941,201), (946,161), (3297,351), (50337,249), (47012,213), (1252,86), (46155,23), (45968,172), (61343,95), (35947,103), (60546,157), (60663,165), (1255,220), (1258,228), (57368,55), (60333,237), (1240,38), (56105,253), (57313,71), (1261,110), (57198,79), (7442,508), (60747,197), (51981,47), (7408,452), (60688,205), (41721,493), (7434,488), (61384,429), (46979,413), (7376,408), (48281,425), (36637,457), (31827,497), (7488,298), (37925,331), (3494,371), (58382,512)] (by decide +kernel)
private theorem r61386 : OptReplay.Span certDb 61386 61387 :=
  OptReplay.advanceRup certDb 61386 [(358,393), (27415,427), (27317,451), (716,313), (7415,460), (7539,472), (42928,501), (38346,497), (37477,441), (61356,315), (7500,442), (48865,114), (25944,83), (7328,338), (414,371), (3573,331), (58382,512)] (by decide +kernel)
private theorem r61387 : OptReplay.Span certDb 61387 61388 :=
  OptReplay.advanceRup certDb 61387 [(27415,427), (7390,424), (1242,42), (48281,409), (61386,456), (295,433), (23296,496), (7400,436), (58100,401), (52058,421), (7369,404), (45575,512)] (by decide +kernel)
private theorem r61388 : OptReplay.Span certDb 61388 61389 :=
  OptReplay.advanceRup certDb 61388 [(42072,321), (27415,427), (27317,451), (7502,322), (61359,278), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (25752,265), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (60836,215), (45591,294), (38541,334), (56139,367), (635,343), (7420,208), (755,271), (48823,143), (7360,136), (50224,255), (43897,216), (52177,233), (3332,319), (53458,375), (7439,246), (25388,287), (947,153), (7377,158), (56084,231), (14068,206), (45869,167), (917,223), (857,239), (56102,191), (61330,181), (41292,174), (5624,151), (60735,133), (3297,351), (50337,249), (56835,129), (7350,224), (56957,169), (7393,184), (21786,145), (47642,177), (941,201), (28708,306), (61385,149), (1234,22), (56761,102), (56022,87), (46165,111), (46155,212), (46154,173), (42192,39), (1261,236), (52157,253), (45965,229), (45969,94), (1240,164), (36035,205), (7442,508), (57405,197), (7408,452), (41721,493), (41716,389), (38608,477), (61387,428), (56068,437), (44161,473), (60736,465), (60741,405), (7400,432), (7570,496), (7369,400), (123,512)] (by decide +kernel)
private theorem r61389 : OptReplay.Span certDb 61389 61390 :=
  OptReplay.advanceRup certDb 61389 [(61343,87), (1252,212), (7328,82), (47012,149), (52157,253), (1234,22), (7442,508), (56761,102), (46154,173), (56343,51), (8889,46), (7312,54), (1200,63), (50954,512)] (by decide +kernel)
private theorem r61390 : OptReplay.Span certDb 61390 61391 :=
  OptReplay.advanceRup certDb 61390 [(7333,90), (55969,107), (54436,82), (43107,51), (7339,110), (7312,54), (60559,7), (39402,38), (56098,512)] (by decide +kernel)
private theorem r61391 : OptReplay.Span certDb 61391 61392 :=
  OptReplay.advanceRup certDb 61391 [(42072,321), (27415,427), (27317,451), (7502,322), (61359,278), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (25752,265), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (60836,215), (48823,143), (25388,287), (755,271), (7360,136), (50224,255), (43897,216), (947,153), (7377,158), (45869,167), (41292,174), (45591,294), (3332,319), (53458,375), (7439,246), (38541,334), (56139,367), (635,343), (7420,208), (52177,233), (56084,231), (14068,206), (5624,151), (56102,191), (857,239), (3297,351), (50337,249), (3322,311), (61388,267), (7278,10), (49317,307), (23496,363), (56863,347), (43317,339), (61390,94), (61343,87), (61389,429), (1252,212), (1242,42), (47012,149), (1126,107), (1234,22), (7339,110), (46165,512)] (by decide +kernel)
private theorem r61392 : OptReplay.Span certDb 61392 61393 :=
  OptReplay.advanceRup certDb 61392 [(56084,231), (46560,95), (46556,71), (1255,220), (61332,228), (45965,172), (49548,213), (1252,86), (46155,23), (56105,253), (1234,148), (61276,237), (7442,508), (60546,157), (1261,110), (57739,103), (60663,165), (1080,119), (56504,63), (60747,197), (32819,205), (1246,188), (7408,452), (61384,429), (5680,245), (41721,493), (46979,413), (7434,488), (7376,408), (36637,457), (31827,497), (7415,460), (7438,500), (42928,512)] (by decide +kernel)
private theorem r61393 : OptReplay.Span certDb 61393 61394 :=
  OptReplay.advanceRup certDb 61393 [(46540,395), (60836,215), (50224,255), (917,223), (857,239), (56102,191), (61330,181), (48823,143), (41292,174), (5624,151), (60735,133), (1255,220), (61332,228), (45965,172), (49548,213), (1252,86), (46155,23), (60516,7), (35947,103), (56105,253), (1234,148), (61276,237), (57530,30), (57368,55), (7442,508), (60546,157), (1261,110), (44935,38), (57313,71), (16942,507), (46979,413), (60663,165), (51981,47), (57198,79), (7376,408), (60747,197), (60688,205), (371,393), (60818,389), (7408,452), (41721,493), (38608,477), (7434,488), (36637,457), (31827,497), (7415,460), (42928,501), (17708,445), (7438,244), (840,141), (51989,416), (32157,473), (46680,433), (49335,458), (7400,436), (52058,421), (45575,405), (36065,512)] (by decide +kernel)
private theorem r61394 : OptReplay.Span certDb 61394 61395 :=
  OptReplay.advanceRup certDb 61394 [(46540,395), (60836,215), (48823,143), (41292,174), (5624,151), (61393,94), (61343,87), (1252,212), (47012,149), (52157,253), (1234,22), (7442,508), (46154,173), (16942,507), (7390,424), (37976,426), (281,465), (357,417), (358,393), (48281,409), (7510,338), (7460,266), (3584,283), (3582,291), (7476,410), (7478,418), (53806,512)] (by decide +kernel)
private theorem r61395 : OptReplay.Span certDb 61395 61396 :=
  OptReplay.advanceRup certDb 61395 [(16942,507), (24,493), (33496,499), (50403,410), (37976,426), (27344,451), (7571,474), (53806,419), (46542,482), (47037,512)] (by decide +kernel)
private theorem r61396 : OptReplay.Span certDb 61396 61397 :=
  OptReplay.advanceRup certDb 61396 [(60836,215), (50224,255), (52157,213), (1252,86), (45968,172), (56105,221), (53797,512)] (by decide +kernel)
private theorem r61397 : OptReplay.Span certDb 61397 61398 :=
  OptReplay.advanceRup certDb 61397 [(42072,321), (61359,278), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (25752,265), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (45591,294), (3332,319), (53458,375), (7439,246), (38541,334), (56139,367), (635,343), (60836,215), (7420,208), (755,271), (48823,143), (7360,136), (50224,255), (43897,216), (52177,233), (25388,287), (947,153), (7377,158), (56084,231), (14068,206), (45869,167), (41292,174), (5624,151), (61396,253), (917,223), (857,239), (56102,191), (61330,181), (60735,133), (3297,351), (50337,249), (56835,129), (7350,224), (56957,169), (7393,184), (21786,145), (47642,177), (941,201), (946,161), (61392,15), (7442,508), (42714,378), (61391,467), (61394,428), (61395,512)] (by decide +kernel)
private theorem r61398 : OptReplay.Span certDb 61398 61399 :=
  OptReplay.advanceRup certDb 61398 [(28493,393), (35701,425), (61395,466), (56068,437), (33496,499), (50403,410), (27415,427), (7400,432), (27344,451), (38363,395), (7488,298), (1635,497), (39227,457), (7502,322), (28552,490), (7460,266), (56892,315), (673,331), (24071,441), (7508,458), (7500,442), (56107,512)] (by decide +kernel)
private theorem r61399 : OptReplay.Span certDb 61399 61400 :=
  OptReplay.advanceRup certDb 61399 [(34995,457), (58,441), (7508,458), (7500,442), (56107,512)] (by decide +kernel)
private theorem r61400 : OptReplay.Span certDb 61400 61401 :=
  OptReplay.advanceRup certDb 61400 [(35701,425), (27415,427), (7488,298), (27317,451), (38363,395), (28552,490), (7460,266), (56101,363), (56892,315), (45399,275), (673,331), (45392,347), (733,291), (19995,401), (27460,417), (61399,489), (56516,473), (14095,498), (48299,442), (26683,512)] (by decide +kernel)
private theorem r61401 : OptReplay.Span certDb 61401 61402 :=
  OptReplay.advanceRup certDb 61401 [(35701,425), (7488,298), (56101,363), (56892,315), (733,291), (19995,401), (7478,416), (27460,512)] (by decide +kernel)
private theorem r61402 : OptReplay.Span certDb 61402 61403 :=
  OptReplay.advanceRup certDb 61402 [(56118,141), (61332,228), (934,189), (57314,245), (1246,62), (46003,512)] (by decide +kernel)
private theorem r61403 : OptReplay.Span certDb 61403 61404 :=
  OptReplay.advanceRup certDb 61403 [(24397,409), (35701,425), (56102,191), (857,239), (917,223), (60836,215), (50224,255), (61398,429), (46979,413), (7390,172), (7376,156), (61402,221), (1255,94), (61343,87), (43544,149), (1252,212), (1234,22), (46154,512)] (by decide +kernel)
private theorem r61404 : OptReplay.Span certDb 61404 61405 :=
  OptReplay.advanceRup certDb 61404 [(35701,425), (48823,143), (41292,174), (5624,151), (61343,87), (1252,212), (47012,149), (1234,22), (46165,111), (46154,173), (42192,39), (1261,236), (45965,229), (7390,428), (1240,164), (36035,205), (57405,197), (7408,452), (61346,389), (41721,493), (60744,405), (7369,400), (52129,500), (45601,416), (1748,433), (51672,397), (7400,436), (61093,445), (341,421), (55978,461), (47487,477), (23572,485), (45499,459), (27586,499), (1248,74), (27344,451), (27951,442), (37761,475), (57030,91), (1254,512)] (by decide +kernel)
private theorem r61405 : OptReplay.Span certDb 61405 61406 :=
  OptReplay.advanceRup certDb 61405 [(42072,321), (61359,278), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (25752,265), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (45591,294), (3332,319), (53458,375), (7439,246), (38541,334), (56139,367), (635,343), (60836,215), (7420,208), (755,271), (48823,143), (7360,136), (50224,255), (43897,216), (52177,233), (25388,287), (947,153), (7377,158), (56084,231), (14068,206), (45869,167), (41292,174), (5624,151), (61396,253), (917,223), (857,239), (56102,191), (61330,181), (60735,133), (3297,351), (50337,249), (56835,129), (7350,224), (56957,169), (7393,184), (21786,145), (47642,177), (941,201), (946,161), (61397,504), (35701,425), (24397,409), (61403,509), (61404,95), (1255,220), (61332,228), (45965,172), (49548,213), (61402,157), (1252,86), (46155,23), (58110,148), (60663,165), (7376,412), (61276,237), (1240,38), (60747,197), (1261,110), (60810,204), (56098,55), (57198,79), (57241,71), (37699,103), (51981,47), (60688,512)] (by decide +kernel)
private theorem r61406 : OptReplay.Span certDb 61406 61407 :=
  OptReplay.advanceRup certDb 61406 [(61330,181), (48823,143), (41292,174), (5624,151), (60735,133), (61332,228), (45965,172), (49548,213), (61402,157), (1252,86), (46155,23), (58110,148), (60663,165), (61343,95), (61276,237), (1240,38), (60747,197), (1261,110), (56098,55), (57198,79), (57241,71), (37699,103), (7408,452), (51981,47), (47528,509), (60688,205), (7442,504), (61204,512)] (by decide +kernel)
private theorem r61407 : OptReplay.Span certDb 61407 61408 :=
  OptReplay.advanceRup certDb 61407 [(42072,321), (61359,278), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (25752,265), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (45591,294), (3332,319), (53458,375), (7439,246), (38541,334), (56139,367), (635,343), (60836,215), (7420,208), (755,271), (48823,143), (7360,136), (50224,255), (43897,216), (52177,233), (25388,287), (947,153), (7377,158), (56084,231), (14068,206), (45869,167), (41292,174), (5624,151), (61396,253), (917,223), (857,239), (56102,191), (61330,181), (3297,351), (50337,249), (56835,129), (7350,224), (56957,169), (7393,184), (21786,145), (47642,177), (941,201), (61405,468), (41778,405), (61406,221), (1255,94), (61343,87), (1252,212), (47012,149), (1234,22), (7369,400), (46165,111), (42192,39), (1261,236), (1240,164), (57405,197), (7408,452), (47524,437), (47528,509), (7400,432), (7442,504), (1748,512)] (by decide +kernel)
private theorem r61408 : OptReplay.Span certDb 61408 61409 :=
  OptReplay.advanceRup certDb 61408 [(61343,87), (40008,22), (1047,119), (42663,71), (1055,31), (42005,55), (35024,63), (57244,111), (1252,212), (8886,156), (1246,188), (1261,236), (58893,512)] (by decide +kernel)
private theorem r61409 : OptReplay.Span certDb 61409 61410 :=
  OptReplay.advanceRup certDb 61409 [(56102,191), (857,239), (917,223), (60836,215), (50224,255), (61408,95), (1255,220), (61332,228), (45965,172), (49548,213), (1252,86), (37950,102), (56926,512)] (by decide +kernel)
private theorem r61410 : OptReplay.Span certDb 61410 61411 :=
  OptReplay.advanceRup certDb 61410 [(46979,413), (7376,408), (32053,424), (33507,496), (34023,433), (31827,489), (7400,436), (7434,492), (49772,512)] (by decide +kernel)
private theorem r61411 : OptReplay.Span certDb 61411 61412 :=
  OptReplay.advanceRup certDb 61411 [(33529,417), (61330,181), (48823,143), (41292,174), (5624,151), (60735,133), (61332,228), (45965,172), (49548,213), (61402,157), (1252,86), (46155,23), (58110,148), (60663,165), (61343,95), (61276,237), (1240,38), (60747,197), (7380,420), (1261,110), (60818,389), (56098,55), (57198,79), (57241,71), (37699,103), (51981,47), (60688,205), (61204,505), (7442,508), (34004,393), (61384,429), (51989,140), (840,245), (61410,468), (1497,437), (21,501), (7400,432), (7438,496), (38704,512)] (by decide +kernel)
private theorem r61412 : OptReplay.Span certDb 61412 61413 :=
  OptReplay.advanceRup certDb 61412 [(26481,401), (7369,404), (41778,469), (44148,389), (60743,429), (7390,424), (45575,420), (34023,433), (36508,441), (7400,436), (52058,453), (49772,493), (46231,512)] (by decide +kernel)
private theorem r61413 : OptReplay.Span certDb 61413 61414 :=
  OptReplay.advanceRup certDb 61413 [(25752,265), (61359,278), (755,271), (42072,321), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (60836,215), (48823,143), (7360,136), (635,343), (7420,208), (45591,294), (3332,319), (53458,375), (3297,351), (50224,255), (50337,249), (38541,334), (56139,367), (25388,287), (43897,216), (7439,246), (946,161), (947,153), (941,201), (52177,233), (56835,129), (7377,158), (7350,224), (47642,177), (56084,231), (45869,167), (56957,169), (14068,206), (41292,174), (7393,184), (917,223), (857,239), (56102,191), (5624,151), (21786,145), (60735,133), (61330,181), (61396,253), (61409,127), (61407,448), (61411,221), (1255,94), (61343,87), (1252,212), (47012,149), (1234,22), (46165,111), (46154,173), (42192,39), (1261,236), (45965,229), (1240,164), (36035,205), (57405,197), (61412,509), (7442,504), (35701,425), (60725,429), (7390,512)] (by decide +kernel)
private theorem r61414 : OptReplay.Span certDb 61414 61415 :=
  OptReplay.advanceRup certDb 61414 [(35701,425), (60725,429), (7390,512)] (by decide +kernel)
private theorem r61415 : OptReplay.Span certDb 61415 61416 :=
  OptReplay.advanceRup certDb 61415 [(26481,401), (61330,181), (60735,133), (47012,149), (1234,22), (7369,404), (56761,102), (46165,111), (46154,173), (42192,39), (1261,236), (45965,229), (45969,94), (1240,164), (36035,205), (61332,221), (57405,197), (41702,493), (61414,505), (7442,508), (60804,429), (7390,424), (60796,437), (34023,433), (7400,512)] (by decide +kernel)
private theorem r61416 : OptReplay.Span certDb 61416 61417 :=
  OptReplay.advanceRup certDb 61416 [(33529,417), (7380,420), (61384,429), (61410,468), (1497,437), (44827,461), (7400,432), (7415,456), (56440,512)] (by decide +kernel)
private theorem r61417 : OptReplay.Span certDb 61417 61418 :=
  OptReplay.advanceRup certDb 61417 [(7571,466), (1254,90), (27415,427), (23437,59), (7488,298), (1245,442), (671,307), (59030,403), (7312,50), (1233,18), (56740,512)] (by decide +kernel)
private theorem r61418 : OptReplay.Span certDb 61418 61419 :=
  OptReplay.advanceRup certDb 61418 [(26607,491), (234,419), (7567,482), (7478,290), (34672,411), (45536,283), (7476,512)] (by decide +kernel)
private theorem r61419 : OptReplay.Span certDb 61419 61420 :=
  OptReplay.advanceRup certDb 61419 [(1263,114), (1245,58), (7500,314), (59697,307), (23437,91), (7312,50), (36849,512)] (by decide +kernel)
private theorem r61420 : OptReplay.Span certDb 61420 61421 :=
  OptReplay.advanceRup certDb 61420 [(22389,507), (7508,330), (61417,474), (61418,512)] (by decide +kernel)
private theorem r61421 : OptReplay.Span certDb 61421 61422 :=
  OptReplay.advanceRup certDb 61421 [(7522,370), (1263,114), (61419,442), (61420,458), (39800,427), (26809,475), (1242,42), (1254,90), (21501,411), (58778,507), (23437,59), (7476,282), (27578,419), (7315,314), (45633,291), (7478,512)] (by decide +kernel)
private theorem r61422 : OptReplay.Span certDb 61422 61423 :=
  OptReplay.advanceRup certDb 61422 [(37158,114), (44048,512)] (by decide +kernel)
private theorem r61423 : OptReplay.Span certDb 61423 61424 :=
  OptReplay.advanceRup certDb 61423 [(37249,419), (55955,19), (23437,91), (56560,467), (46542,482), (1233,402), (1254,474), (27822,10), (21630,512)] (by decide +kernel)
private theorem r61424 : OptReplay.Span certDb 61424 61425 :=
  OptReplay.advanceRup certDb 61424 [(23485,507), (27344,498), (27317,426), (28486,483), (34957,419), (61300,379), (61422,459), (27415,467), (7518,354), (7478,290), (7508,330), (7510,338), (567,283), (572,259), (56112,347), (23238,275), (5009,267), (32109,512)] (by decide +kernel)
private theorem r61425 : OptReplay.Span certDb 61425 61426 :=
  OptReplay.advanceRup certDb 61425 [(7518,354), (1257,98), (565,323), (56093,67), (7319,512)] (by decide +kernel)
private theorem r61426 : OptReplay.Span certDb 61426 61427 :=
  OptReplay.advanceRup certDb 61426 [(42072,321), (61359,278), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (25752,265), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (60836,215), (25388,287), (61413,240), (755,271), (48823,143), (7360,136), (635,343), (7420,208), (40155,184), (21787,153), (7377,158), (56884,246), (56084,231), (45591,294), (38541,334), (56139,367), (843,233), (14068,206), (391,303), (60653,169), (7391,174), (5624,151), (50224,255), (45869,167), (56102,191), (857,239), (60735,133), (917,223), (61330,181), (61409,127), (61396,253), (21791,129), (23899,201), (846,217), (850,145), (39029,177), (853,161), (3332,319), (53458,375), (3297,351), (50337,249), (3322,311), (200,481), (33529,417), (278,465), (61415,213), (1252,86), (46155,23), (45968,172), (61343,95), (1234,148), (1255,220), (60546,157), (61276,237), (60663,165), (1261,110), (1240,38), (60747,197), (7380,420), (57739,103), (56098,55), (57198,79), (57241,71), (60818,389), (51981,47), (60688,205), (61416,509), (7442,504), (56108,405), (35701,425), (24397,409), (33731,457), (19060,392), (32254,497), (60708,453), (7376,412), (56512,441), (7558,432), (7415,460), (2455,489), (2842,473), (50812,429), (58951,188), (7533,468), (40348,492), (17797,477), (57523,75), (1950,501), (56672,485), (24112,445), (290,397), (43563,141), (5680,245), (46003,63), (61424,451), (61421,498), (24128,58), (61422,459), (61423,115), (22389,507), (7508,330), (48865,443), (7500,314), (61425,482), (56335,411), (57334,467), (7476,282), (55473,259), (56432,512)] (by decide +kernel)
private theorem r61427 : OptReplay.Span certDb 61427 61428 :=
  OptReplay.advanceRup certDb 61427 [(56108,405), (7369,148), (47012,213), (1252,86), (46155,23), (45968,172), (60723,196), (61343,95), (60546,157), (40341,228), (900,165), (1255,220), (60747,512)] (by decide +kernel)
private theorem r61428 : OptReplay.Span certDb 61428 61429 :=
  OptReplay.advanceRup certDb 61428 [(25633,115), (1163,59), (56338,450), (57035,411), (45649,512)] (by decide +kernel)
private theorem r61429 : OptReplay.Span certDb 61429 61430 :=
  OptReplay.advanceRup certDb 61429 [(45711,389), (61427,512)] (by decide +kernel)
private theorem r61430 : OptReplay.Span certDb 61430 61431 :=
  OptReplay.advanceRup certDb 61430 [(24256,475), (61428,91), (1254,512)] (by decide +kernel)
private theorem r61431 : OptReplay.Span certDb 61431 61432 :=
  OptReplay.advanceRup certDb 61431 [(31174,417), (28597,507), (1239,34), (61430,443), (1245,58), (7500,314), (1163,91), (61023,331), (1254,474), (7508,458), (55931,512)] (by decide +kernel)
private theorem r61432 : OptReplay.Span certDb 61432 61433 :=
  OptReplay.advanceRup certDb 61432 [(7442,504), (35701,425), (66,465), (28493,393), (31174,417), (49446,497), (7558,432), (45601,401), (24071,441), (61429,421), (61431,418), (34957,451), (35353,427), (102,483), (25311,443), (7502,322), (7488,298), (41460,395), (7500,314), (56892,267), (7460,512)] (by decide +kernel)
private theorem r61433 : OptReplay.Span certDb 61433 61434 :=
  OptReplay.advanceRup certDb 61433 [(34957,451), (35353,427), (102,483), (7502,322), (37925,299), (3586,315), (527,363), (565,355), (59684,481), (7518,512)] (by decide +kernel)
private theorem r61434 : OptReplay.Span certDb 61434 61435 :=
  OptReplay.advanceRup certDb 61434 [(33496,429), (21284,501), (16942,507), (61396,253), (45575,405), (40784,493), (7555,452), (38001,413), (47528,469), (49051,485), (38838,460), (61403,505), (36065,459), (42714,378), (7508,330), (61433,419), (1239,34), (23190,19), (27582,91), (61430,443), (35063,491), (1233,402), (1254,474), (7561,426), (22462,75), (37351,451), (42183,411), (7502,322), (56837,283), (3586,315), (7476,408), (7500,440), (56539,512)] (by decide +kernel)
private theorem r61435 : OptReplay.Span certDb 61435 61436 :=
  OptReplay.advanceRup certDb 61435 [(7502,322), (56887,411), (21382,482), (25628,459), (7508,330), (37925,299), (56837,283), (7476,408), (48281,425), (56539,441), (7488,426), (7500,442), (2008,512)] (by decide +kernel)
private theorem r61436 : OptReplay.Span certDb 61436 61437 :=
  OptReplay.advanceRup certDb 61436 [(3481,371), (645,339), (607,347), (565,355), (7510,464), (7518,480), (49443,497), (2628,473), (14127,512)] (by decide +kernel)
private theorem r61437 : OptReplay.Span certDb 61437 61438 :=
  OptReplay.advanceRup certDb 61437 [(28486,483), (27317,426), (56593,493), (2045,403), (55931,475), (18079,512)] (by decide +kernel)
private theorem r61438 : OptReplay.Span certDb 61438 61439 :=
  OptReplay.advanceRup certDb 61438 [(59661,469), (16942,507), (57939,453), (27746,436), (48708,98), (24390,492), (49772,512)] (by decide +kernel)
private theorem r61439 : OptReplay.Span certDb 61439 61440 :=
  OptReplay.advanceRup certDb 61439 [(57386,95), (1255,220), (61332,228), (5966,512)] (by decide +kernel)
private theorem r61440 : OptReplay.Span certDb 61440 61441 :=
  OptReplay.advanceRup certDb 61440 [(49975,397), (39782,389), (33496,429), (21284,501), (16942,507), (7409,198), (61396,253), (56102,191), (857,239), (917,223), (50224,255), (61435,450), (27317,426), (28486,483), (45649,410), (47705,413), (27415,467), (57035,58), (59661,469), (36913,460), (1251,82), (26549,404), (55953,443), (48262,491), (31686,67), (7500,440), (56539,409), (7376,156), (61437,459), (7508,330), (61436,323), (7319,70), (61439,197), (7408,452), (52058,437), (182,485), (31448,493), (35160,34), (19386,512)] (by decide +kernel)
private theorem r61441 : OptReplay.Span certDb 61441 61442 :=
  OptReplay.advanceRup certDb 61441 [(16942,507), (7409,198), (61440,379), (7524,504), (61403,468), (49446,497), (44827,461), (56140,492), (24071,441), (56635,443), (7500,512)] (by decide +kernel)
private theorem r61442 : OptReplay.Span certDb 61442 61443 :=
  OptReplay.advanceRup certDb 61442 [(52048,453), (44827,461), (7408,196), (7415,204), (928,221), (957,213), (1255,94), (1252,86), (61343,512)] (by decide +kernel)
private theorem r61443 : OptReplay.Span certDb 61443 61444 :=
  OptReplay.advanceRup certDb 61443 [(416,363), (58755,347), (33496,429), (46979,413), (39782,389), (21284,501), (1245,58), (56560,467), (1251,82), (55859,3), (31686,67), (61438,91), (1254,474), (7333,94), (55931,459), (61343,87), (7508,330), (1252,212), (3586,323), (47012,149), (7319,70), (1234,22), (60661,512)] (by decide +kernel)
private theorem r61444 : OptReplay.Span certDb 61444 61445 :=
  OptReplay.advanceRup certDb 61444 [(49975,397), (39782,389), (21284,501), (26549,404), (7409,198), (60836,215), (61441,314), (61443,442), (23491,459), (55953,451), (7508,330), (7502,322), (3586,512)] (by decide +kernel)
private theorem r61445 : OptReplay.Span certDb 61445 61446 :=
  OptReplay.advanceRup certDb 61445 [(7409,198), (61396,253), (56102,191), (917,223), (60836,215), (50224,255), (61432,508), (16942,507), (61434,420), (61442,469), (61403,505), (42714,378), (61444,418), (22829,459), (61433,331), (7508,512)] (by decide +kernel)
private theorem r61446 : OptReplay.Span certDb 61446 61447 :=
  OptReplay.advanceRup certDb 61446 [(33,413), (59661,469), (49975,397), (34711,453), (61093,437), (43613,485), (38177,512)] (by decide +kernel)
private theorem r61447 : OptReplay.Span certDb 61447 61448 :=
  OptReplay.advanceRup certDb 61447 [(22829,459), (61433,331), (7508,512)] (by decide +kernel)
private theorem r61448 : OptReplay.Span certDb 61448 61449 :=
  OptReplay.advanceRup certDb 61448 [(60836,215), (7377,158), (56884,246), (7391,174), (5624,151), (61396,253), (50224,255), (45869,167), (917,223), (56084,231), (857,239), (56102,191), (61330,181), (60735,133), (16942,507), (21284,501), (33496,429), (33,413), (37934,389), (59661,469), (61403,505), (42714,378), (61446,421), (45575,405), (7532,396), (7533,452), (36430,461), (43612,485), (56080,59), (61447,419), (1239,34), (23190,19), (1233,402), (22942,443), (46975,459), (100,491), (7508,330), (1248,74), (34512,467), (1251,82), (50054,451), (7502,322), (61435,314), (3586,512)] (by decide +kernel)
private theorem r61449 : OptReplay.Span certDb 61449 61450 :=
  OptReplay.advanceRup certDb 61449 [(28597,507), (49446,497), (24071,441), (28493,393), (61,481), (19399,355), (7518,482), (28486,451), (25628,459), (7502,322), (61435,314), (7508,330), (3586,512)] (by decide +kernel)
private theorem r61450 : OptReplay.Span certDb 61450 61451 :=
  OptReplay.advanceRup certDb 61450 [(61023,315), (56793,299), (7500,442), (7492,362), (7488,426), (525,355), (2008,483), (7518,512)] (by decide +kernel)
private theorem r61451 : OptReplay.Span certDb 61451 61452 :=
  OptReplay.advanceRup certDb 61451 [(49446,497), (24071,441), (35701,425), (66,465), (7558,432), (28493,393), (31174,417), (61,481), (1239,34), (7478,290), (61449,379), (61450,331), (7508,458), (19984,467), (25628,483), (55931,475), (46540,395), (7510,338), (7518,354), (1254,90), (7460,266), (56382,307), (36797,371), (45500,51), (25633,115), (7342,118), (7312,54), (1081,103), (57368,512)] (by decide +kernel)
private theorem r61452 : OptReplay.Span certDb 61452 61453 :=
  OptReplay.advanceRup certDb 61452 [(7409,198), (60836,215), (7377,158), (56884,246), (7391,174), (5624,151), (61396,253), (50224,255), (45869,167), (917,223), (56084,231), (857,239), (56102,191), (61330,181), (60735,133), (50337,249), (61445,444), (61448,509), (7442,504), (35701,425), (66,465), (28493,393), (49446,497), (7558,432), (40719,401), (24071,441), (61429,421), (61451,418), (34957,451), (35353,427), (102,483), (25311,443), (7502,322), (7488,298), (41460,395), (7500,314), (56892,267), (7460,512)] (by decide +kernel)
private theorem r61453 : OptReplay.Span certDb 61453 61454 :=
  OptReplay.advanceRup certDb 61453 [(34957,451), (35353,427), (102,483), (25311,443), (7502,322), (7488,298), (41460,395), (7500,314), (56892,267), (7460,512)] (by decide +kernel)
private theorem r61454 : OptReplay.Span certDb 61454 61455 :=
  OptReplay.advanceRup certDb 61454 [(60836,215), (56884,246), (61396,253), (50224,255), (45869,167), (56102,191), (857,239), (60735,133), (917,223), (7442,504), (35701,425), (61,481), (66,465), (28493,393), (31174,417), (49446,497), (7558,432), (40719,401), (24071,441), (61429,421), (61453,419), (28597,507), (1239,34), (7478,290), (61449,379), (61450,331), (7508,458), (19984,467), (24647,491), (25628,483), (23491,443), (55931,475), (23509,403), (46540,395), (37976,426), (7510,338), (46542,450), (7500,314), (7460,266), (56382,307), (50150,493), (711,299), (612,347), (1260,106), (19885,99), (39267,3), (34944,43), (34949,19), (34948,82), (56873,123), (8888,428), (7305,46), (58887,51), (7270,26), (7312,54), (19768,91), (57368,102), (1172,87), (1200,63), (7333,94), (50954,512)] (by decide +kernel)
private theorem r61455 : OptReplay.Span certDb 61455 61456 :=
  OptReplay.advanceRup certDb 61455 [(60410,437), (33496,429), (21284,501), (58087,404), (56715,420), (57352,459), (38361,389), (27,469), (29,413), (34305,493), (16942,507), (20469,485), (57487,460), (39230,75), (41578,445), (35218,403), (38608,453), (48262,491), (21382,410), (1257,98), (57655,115), (23090,467), (1260,106), (57035,58), (56110,27), (24390,91), (35862,123), (7329,82), (18189,512)] (by decide +kernel)
private theorem r61456 : OptReplay.Span certDb 61456 61457 :=
  OptReplay.advanceRup certDb 61456 [(7409,198), (60836,215), (7377,158), (56884,246), (7391,174), (5624,151), (61396,253), (50224,255), (45869,167), (917,223), (56084,231), (857,239), (56102,191), (61330,181), (60735,133), (50337,249), (61452,476), (61454,508), (16942,507), (21284,501), (33496,429), (27,469), (58087,404), (60410,437), (61403,505), (56715,420), (42714,378), (57352,459), (61447,419), (7508,330), (61455,482), (28486,451), (7502,322), (61435,314), (3586,512)] (by decide +kernel)
private theorem r61457 : OptReplay.Span certDb 61457 61458 :=
  OptReplay.advanceRup certDb 61457 [(37925,299), (3481,371), (645,339), (7522,496), (115,481), (58814,489), (7566,512)] (by decide +kernel)
private theorem r61458 : OptReplay.Span certDb 61458 61459 :=
  OptReplay.advanceRup certDb 61458 [(27344,451), (7502,322), (61396,253), (27,469), (58087,404), (60410,437), (61403,505), (7400,432), (42714,378), (61457,331), (7508,458), (57352,421), (56045,411), (45575,428), (50403,512)] (by decide +kernel)
private theorem r61459 : OptReplay.Span certDb 61459 61460 :=
  OptReplay.advanceRup certDb 61459 [(56045,411), (50403,429), (51966,413), (44148,389), (56751,420), (57487,460), (57993,484), (1236,26), (61446,445), (37377,501), (57641,493), (57636,443), (1263,114), (1260,106), (1245,58), (48764,75), (23669,512)] (by decide +kernel)
private theorem r61460 : OptReplay.Span certDb 61460 61461 :=
  OptReplay.advanceRup certDb 61460 [(61442,469), (49995,492), (56561,461), (57015,512)] (by decide +kernel)
private theorem r61461 : OptReplay.Span certDb 61461 61462 :=
  OptReplay.advanceRup certDb 61461 [(61021,397), (7532,512)] (by decide +kernel)
private theorem r61462 : OptReplay.Span certDb 61462 61463 :=
  OptReplay.advanceRup certDb 61462 [(21384,482), (56045,411), (50403,429), (37270,491), (61459,405), (61460,421), (1239,34), (23190,19), (1233,402), (56785,474), (61461,388), (46011,460), (39782,444), (37934,500), (56514,397), (50419,512)] (by decide +kernel)
private theorem r61463 : OptReplay.Span certDb 61463 61464 :=
  OptReplay.advanceRup certDb 61463 [(56514,445), (57012,59), (1245,512)] (by decide +kernel)
private theorem r61464 : OptReplay.Span certDb 61464 61465 :=
  OptReplay.advanceRup certDb 61464 [(49443,465), (2160,409), (34670,393), (7510,338), (7476,282), (7460,266), (3584,512)] (by decide +kernel)
private theorem r61465 : OptReplay.Span certDb 61465 61466 :=
  OptReplay.advanceRup certDb 61465 [(61464,497), (7522,370), (414,339), (3487,291), (7510,464), (7478,416), (2972,409), (27448,512)] (by decide +kernel)
private theorem r61466 : OptReplay.Span certDb 61466 61467 :=
  OptReplay.advanceRup certDb 61466 [(412,355), (414,339), (413,347), (7336,102), (7510,464), (7333,94), (48310,22), (60667,425), (46155,212), (46154,173), (7390,512)] (by decide +kernel)
private theorem r61467 : OptReplay.Span certDb 61467 61468 :=
  OptReplay.advanceRup certDb 61467 [(21384,482), (37270,491), (56045,411), (50403,429), (61462,436), (27583,413), (39861,493), (59661,469), (1236,26), (1260,106), (56651,485), (57636,443), (18505,99), (56076,19), (57993,405), (54513,395), (27416,467), (58088,396), (1251,82), (55859,3), (53454,91), (61465,433), (61466,371), (7522,496), (49443,465), (7558,424), (7510,338), (357,417), (50261,291), (7478,512)] (by decide +kernel)
private theorem r61468 : OptReplay.Span certDb 61468 61469 :=
  OptReplay.advanceRup certDb 61468 [(7391,174), (5624,151), (61467,459), (7508,330), (37925,299), (3481,371), (645,339), (61457,433), (7522,496), (58814,489), (49443,465), (7566,480), (7558,424), (34897,512)] (by decide +kernel)
private theorem r61469 : OptReplay.Span certDb 61469 61470 :=
  OptReplay.advanceRup certDb 61469 [(21384,482), (28597,507), (27344,451), (7502,322), (7409,198), (60836,215), (50224,255), (7377,158), (45869,167), (917,223), (56884,246), (56084,231), (857,239), (56102,191), (61330,181), (7391,174), (5624,151), (60735,133), (61458,477), (61468,379), (7524,504), (61403,468), (59540,397), (21,501), (47528,453), (59661,412), (61442,421), (57210,444), (24957,512)] (by decide +kernel)
private theorem r61470 : OptReplay.Span certDb 61470 61471 :=
  OptReplay.advanceRup certDb 61470 [(27344,451), (7502,322), (682,327), (7409,198), (60836,215), (25388,287), (7377,158), (56884,246), (56084,231), (7391,174), (5624,151), (50224,255), (45869,167), (56102,191), (857,239), (60735,133), (917,223), (61330,181), (61409,127), (61396,253), (635,343), (755,271), (21384,482), (61469,509), (7442,504), (35701,425), (66,465), (28493,393), (31174,417), (49446,497), (7558,432), (40719,401), (7478,290), (24071,441), (7522,370), (61429,421), (44670,259), (568,355), (56026,347), (55991,267), (31812,307), (4043,331), (3487,379), (1239,34), (7452,282), (33400,315), (7460,394), (7508,458), (23671,275), (23801,339), (7500,442), (55921,427), (38363,411), (46595,403), (46540,466), (231,475), (56646,75), (56029,3), (47164,123), (56064,19), (1233,404), (41778,469), (53585,413), (8903,82), (1236,26), (49157,99), (58714,91), (57339,51), (49328,10), (7312,54), (28439,67), (37706,115), (41936,59), (58634,512)] (by decide +kernel)
private theorem r61471 : OptReplay.Span certDb 61471 61472 :=
  OptReplay.advanceRup certDb 61471 [(1234,22), (7369,404), (56761,102), (46165,111), (46155,212), (49480,7), (42192,39), (60661,71), (59699,15), (1261,236), (46154,173), (57078,94), (45965,229), (7390,428), (36035,205), (60742,512)] (by decide +kernel)
private theorem r61472 : OptReplay.Span certDb 61472 61473 :=
  OptReplay.advanceRup certDb 61472 [(47012,213), (45968,172), (43535,157), (60663,512)] (by decide +kernel)
private theorem r61473 : OptReplay.Span certDb 61473 61474 :=
  OptReplay.advanceRup certDb 61473 [(61409,127), (61396,253), (56102,191), (857,239), (917,223), (60836,215), (50224,255), (35701,425), (61,481), (66,465), (28493,393), (31174,417), (7558,432), (40719,401), (61471,148), (61472,165), (7380,420), (61429,508), (61403,468), (61442,512)] (by decide +kernel)
private theorem r61474 : OptReplay.Span certDb 61474 61475 :=
  OptReplay.advanceRup certDb 61474 [(37925,299), (3481,371), (645,339), (61457,433), (7522,496), (58814,489), (49443,465), (7566,480), (7558,424), (34897,512)] (by decide +kernel)
private theorem r61475 : OptReplay.Span certDb 61475 61476 :=
  OptReplay.advanceRup certDb 61475 [(25752,265), (35985,377), (716,313), (358,393), (48281,409), (7460,266), (7539,472), (38346,497), (37477,441), (61356,315), (7500,512)] (by decide +kernel)
private theorem r61476 : OptReplay.Span certDb 61476 61477 :=
  OptReplay.advanceRup certDb 61476 [(61426,449), (42072,321), (61359,278), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (25752,265), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (60836,215), (25388,287), (61413,240), (755,271), (48823,143), (7360,136), (635,343), (7420,208), (40155,184), (21787,153), (7377,158), (56884,246), (45591,294), (38541,334), (56139,367), (843,233), (56084,231), (14068,206), (391,303), (60653,169), (7391,174), (5624,151), (61396,253), (50224,255), (45869,167), (917,223), (857,239), (56102,191), (61330,181), (60735,133), (21791,129), (23899,201), (846,217), (850,145), (39029,177), (853,161), (3332,319), (53458,375), (3297,351), (50337,249), (3322,311), (383,359), (61456,499), (27344,451), (7502,322), (61470,418), (61473,505), (7442,508), (42714,378), (16942,507), (61474,331), (7508,458), (32645,466), (24205,483), (49155,395), (55966,427), (2927,443), (61475,425), (7488,298), (417,363), (56121,315), (3597,275), (7500,440), (24092,481), (7518,354), (3553,267), (29086,306), (24878,512)] (by decide +kernel)
private theorem r61477 : OptReplay.Span certDb 61477 61478 :=
  OptReplay.advanceRup certDb 61477 [(34957,451), (32645,466), (49155,395), (22829,499), (55966,427), (7502,322), (2927,443), (28552,490), (7488,298), (417,363), (56121,315), (3597,275), (7500,440), (56229,496), (24092,481), (23271,393), (25964,512)] (by decide +kernel)
private theorem r61478 : OptReplay.Span certDb 61478 61479 :=
  OptReplay.advanceRup certDb 61478 [(716,313), (7500,440), (34512,467), (54513,395), (35985,377), (40834,289), (25752,265), (31091,369), (25732,337), (52156,465), (29810,417), (31843,266), (7510,338), (7478,290), (56463,283), (32321,512)] (by decide +kernel)
private theorem r61479 : OptReplay.Span certDb 61479 61480 :=
  OptReplay.advanceRup certDb 61479 [(23496,266), (43511,371), (3530,259), (27313,306), (38040,291), (56712,347), (38409,283), (48399,339), (58797,512)] (by decide +kernel)
private theorem r61480 : OptReplay.Span certDb 61480 61481 :=
  OptReplay.advanceRup certDb 61480 [(716,313), (7500,440), (56229,496), (37270,491), (34512,467), (42072,321), (35985,377), (726,281), (25732,337), (27344,451), (21384,482), (7502,322), (56045,411), (61479,363), (61478,274), (24629,339), (3560,347), (7510,464), (31832,409), (45012,290), (7476,282), (45604,512)] (by decide +kernel)
private theorem r61481 : OptReplay.Span certDb 61481 61482 :=
  OptReplay.advanceRup certDb 61481 [(37270,491), (34512,467), (25628,483), (55931,475), (23509,403), (61455,477), (46542,450), (47705,413), (57211,404), (59661,469), (56751,420), (56593,493), (56387,460), (1251,82), (18079,512)] (by decide +kernel)
private theorem r61482 : OptReplay.Span certDb 61482 61483 :=
  OptReplay.advanceRup certDb 61482 [(35985,377), (40834,289), (42072,321), (726,281), (61481,499), (27344,451), (21384,482), (61480,314), (7502,322), (56045,411), (426,283), (3586,331), (39180,291), (7476,408), (7478,416), (50359,512)] (by decide +kernel)
private theorem r61483 : OptReplay.Span certDb 61483 61484 :=
  OptReplay.advanceRup certDb 61483 [(16942,507), (31091,369), (52090,360), (5315,297), (35985,377), (43675,353), (25752,265), (42072,321), (716,313), (61477,419), (37270,491), (61482,442), (23491,499), (39800,427), (26809,475), (19932,403), (27344,451), (53637,411), (37526,512)] (by decide +kernel)
private theorem r61484 : OptReplay.Span certDb 61484 61485 :=
  OptReplay.advanceRup certDb 61484 [(21384,482), (34672,411), (27344,451), (7540,394), (21381,466), (55921,427), (58041,474), (57142,493), (52776,106), (60576,19), (36553,404), (37741,83), (38855,59), (57895,512)] (by decide +kernel)
private theorem r61485 : OptReplay.Span certDb 61485 61486 :=
  OptReplay.advanceRup certDb 61485 [(50403,429), (27344,451), (51966,413), (45575,420), (35687,397), (45682,477), (57487,460), (1236,26), (57162,501), (1263,114), (19941,91), (37706,11), (8880,512)] (by decide +kernel)
private theorem r61486 : OptReplay.Span certDb 61486 61487 :=
  OptReplay.advanceRup certDb 61486 [(49995,492), (56561,461), (56635,512)] (by decide +kernel)
private theorem r61487 : OptReplay.Span certDb 61487 61488 :=
  OptReplay.advanceRup certDb 61487 [(47013,111), (41797,23), (1261,236), (1234,148), (61276,221), (55198,204), (869,512)] (by decide +kernel)
private theorem r61488 : OptReplay.Span certDb 61488 61489 :=
  OptReplay.advanceRup certDb 61488 [(19885,99), (34689,115), (7182,59), (47582,91), (61466,371), (7342,118), (61487,63), (1246,188), (7315,314), (1008,165), (56121,299), (426,283), (3586,331), (3574,339), (7380,416), (58795,512)] (by decide +kernel)
private theorem r61489 : OptReplay.Span certDb 61489 61490 :=
  OptReplay.advanceRup certDb 61489 [(426,283), (3586,331), (39180,291), (49146,512)] (by decide +kernel)
private theorem r61490 : OptReplay.Span certDb 61490 61491 :=
  OptReplay.advanceRup certDb 61490 [(7476,408), (49146,290), (370,401), (54897,266), (36637,489), (23805,275), (14095,512)] (by decide +kernel)
private theorem r61491 : OptReplay.Span certDb 61491 61492 :=
  OptReplay.advanceRup certDb 61491 [(21384,482), (34672,411), (50403,429), (27344,451), (61484,402), (46595,395), (56424,467), (61479,363), (61485,405), (61486,421), (40784,493), (1239,34), (1260,106), (23190,19), (48809,3), (19885,99), (56066,123), (7270,26), (61488,75), (1248,460), (44827,469), (57012,59), (1251,82), (37550,501), (1263,114), (27876,445), (25633,91), (1102,51), (6600,43), (61466,371), (7522,496), (61489,315), (7315,62), (61487,119), (61490,282), (56067,347), (45604,291), (56794,299), (7333,94), (13971,38), (7305,46), (56033,512)] (by decide +kernel)
private theorem r61492 : OptReplay.Span certDb 61492 61493 :=
  OptReplay.advanceRup certDb 61492 [(7391,174), (5624,151), (27344,451), (21384,482), (7502,322), (34672,411), (50403,429), (7390,172), (61491,490), (34250,466), (156,403), (27415,427), (57720,420), (7488,298), (57332,107), (61486,404), (37925,331), (417,363), (51649,291), (7339,110), (51966,413), (7478,416), (46165,23), (50359,409), (1234,148), (7376,156), (47012,213), (60546,87), (1252,512)] (by decide +kernel)
private theorem r61493 : OptReplay.Span certDb 61493 61494 :=
  OptReplay.advanceRup certDb 61493 [(24256,475), (22942,403), (16942,507), (7502,322), (56887,411), (56338,114), (21381,466), (21382,482), (27415,427), (56560,59), (99,491), (7488,298), (38777,19), (21927,453), (37925,331), (56121,315), (51649,291), (1233,404), (7408,196), (7315,62), (7478,416), (51966,413), (53551,141), (3088,433), (41570,473), (50359,409), (46003,244), (7400,436), (7376,156), (44249,221), (60410,477), (7426,512)] (by decide +kernel)
private theorem r61494 : OptReplay.Span certDb 61494 61495 :=
  OptReplay.advanceRup certDb 61494 [(61493,450), (47705,413), (55953,468), (59661,512)] (by decide +kernel)
private theorem r61495 : OptReplay.Span certDb 61495 61496 :=
  OptReplay.advanceRup certDb 61495 [(7391,174), (5624,151), (61492,498), (33496,429), (7390,172), (61494,512)] (by decide +kernel)
private theorem r61496 : OptReplay.Span certDb 61496 61497 :=
  OptReplay.advanceRup certDb 61496 [(48799,481), (50359,409), (27448,465), (7518,354), (7510,338), (3537,512)] (by decide +kernel)
private theorem r61497 : OptReplay.Span certDb 61497 61498 :=
  OptReplay.advanceRup certDb 61497 [(61496,417), (7478,290), (568,355), (50261,339), (7518,480), (7510,464), (2641,512)] (by decide +kernel)
private theorem r61498 : OptReplay.Span certDb 61498 61499 :=
  OptReplay.advanceRup certDb 61498 [(21380,426), (27415,467), (275,433), (24286,496), (2641,481), (56486,489), (34629,393), (7518,354), (50147,512)] (by decide +kernel)
private theorem r61499 : OptReplay.Span certDb 61499 61500 :=
  OptReplay.advanceRup certDb 61499 [(7510,338), (3582,267), (7460,392), (56212,355), (60948,481), (7518,512)] (by decide +kernel)
private theorem r61500 : OptReplay.Span certDb 61500 61501 :=
  OptReplay.advanceRup certDb 61500 [(24286,496), (31832,409), (27448,417), (61498,512)] (by decide +kernel)
private theorem r61501 : OptReplay.Span certDb 61501 61502 :=
  OptReplay.advanceRup certDb 61501 [(21380,426), (27415,467), (61497,323), (61500,465), (7510,338), (61499,291), (423,299), (43324,275), (24023,307), (7478,416), (23673,331), (3088,433), (22778,512)] (by decide +kernel)
private theorem r61502 : OptReplay.Span certDb 61502 61503 :=
  OptReplay.advanceRup certDb 61502 [(362,393), (50359,409), (27448,465), (7460,266), (7476,282), (7510,338), (3584,512)] (by decide +kernel)
private theorem r61503 : OptReplay.Span certDb 61503 61504 :=
  OptReplay.advanceRup certDb 61503 [(21380,426), (27415,467), (61501,482), (28486,451), (56335,411), (7502,322), (61502,417), (7478,290), (56026,347), (3487,371), (45604,283), (50261,339), (45416,440), (7476,408), (7510,464), (42273,512)] (by decide +kernel)
private theorem r61504 : OptReplay.Span certDb 61504 61505 :=
  OptReplay.advanceRup certDb 61504 [(16942,507), (61495,443), (54513,395), (21380,426), (27415,467), (61503,499), (27344,451), (21384,482), (47734,491), (58045,410), (7502,322), (57225,461), (40574,492), (40784,420), (56334,468), (1497,437), (7400,432), (275,465), (3088,417), (7510,338), (7478,290), (50261,512)] (by decide +kernel)
private theorem r61505 : OptReplay.Span certDb 61505 61506 :=
  OptReplay.advanceRup certDb 61505 [(25298,347), (43317,266), (50261,291), (3584,283), (48299,472), (7476,408), (241,512)] (by decide +kernel)
private theorem r61506 : OptReplay.Span certDb 61506 61507 :=
  OptReplay.advanceRup certDb 61506 [(34957,451), (7502,322), (46540,395), (37976,426), (38360,443), (53806,411), (61502,417), (61505,339), (7510,464), (275,433), (24286,496), (2641,481), (56486,489), (34629,393), (37671,267), (7460,512)] (by decide +kernel)
private theorem r61507 : OptReplay.Span certDb 61507 61508 :=
  OptReplay.advanceRup certDb 61507 [(275,433), (24286,496), (31148,473), (45417,440), (7400,436), (45489,156), (56068,429), (60410,477), (7390,172), (7426,220), (61402,512)] (by decide +kernel)
private theorem r61508 : OptReplay.Span certDb 61508 61509 :=
  OptReplay.advanceRup certDb 61508 [(61396,253), (56102,191), (857,239), (917,223), (60836,215), (50224,255), (61332,228), (61402,157), (49548,213), (58110,148), (7376,408), (1252,86), (36637,489), (60333,237), (7434,512)] (by decide +kernel)
private theorem r61509 : OptReplay.Span certDb 61509 61510 :=
  OptReplay.advanceRup certDb 61509 [(7488,298), (417,363), (102,499), (917,223), (7400,436), (36066,496), (56068,429), (27583,413), (60410,477), (19137,440), (7390,172), (1242,42), (59661,469), (39861,493), (1254,90), (35316,35), (61508,221), (1255,94), (7426,472), (61343,87), (56826,401), (2060,489), (49054,82), (41428,394), (1157,67), (54513,442), (58541,512)] (by decide +kernel)
private theorem r61510 : OptReplay.Span certDb 61510 61511 :=
  OptReplay.advanceRup certDb 61510 [(27583,413), (60410,477), (39861,493), (1236,26), (1254,90), (1260,106), (56922,512)] (by decide +kernel)
private theorem r61511 : OptReplay.Span certDb 61511 61512 :=
  OptReplay.advanceRup certDb 61511 [(102,499), (35316,35), (59026,11), (58541,66), (45702,51), (44496,107), (47653,512)] (by decide +kernel)
private theorem r61512 : OptReplay.Span certDb 61512 61513 :=
  OptReplay.advanceRup certDb 61512 [(27415,427), (7488,298), (56121,315), (417,363), (2590,475), (34957,451), (56424,403), (102,499), (16942,507), (45591,294), (38541,334), (3322,311), (56229,441), (7522,370), (44864,347), (7500,442), (32583,267), (3494,307), (34672,411), (48803,394), (50403,429), (1242,42), (61511,91), (1254,476), (49328,10), (58087,404), (1191,75), (55940,27), (57286,512)] (by decide +kernel)
private theorem r61513 : OptReplay.Span certDb 61513 61514 :=
  OptReplay.advanceRup certDb 61513 [(417,363), (296,409), (32260,393), (52757,440), (23727,489), (123,401), (56153,473), (41428,394), (38363,411), (7476,282), (56067,347), (3613,267), (14098,512)] (by decide +kernel)
private theorem r61514 : OptReplay.Span certDb 61514 61515 :=
  OptReplay.advanceRup certDb 61514 [(50224,255), (60836,215), (25388,287), (7377,158), (56884,246), (56084,231), (917,223), (857,239), (56102,191), (391,303), (7391,174), (5624,151), (45869,167), (60735,133), (61330,181), (61396,253), (635,343), (45591,294), (3332,319), (53458,375), (3297,351), (50337,249), (7442,508), (61507,465), (34957,451), (7502,322), (16942,507), (42714,378), (102,499), (61506,466), (27415,427), (56424,403), (2590,475), (7488,298), (3597,275), (61512,496), (61513,433), (7400,436), (61509,416), (56068,429), (27583,413), (60410,477), (41570,473), (7390,172), (39861,493), (7426,220), (61508,512)] (by decide +kernel)
private theorem r61515 : OptReplay.Span certDb 61515 61516 :=
  OptReplay.advanceRup certDb 61515 [(3597,275), (423,339), (417,363), (7570,496), (31843,266), (32583,371), (45392,347), (49466,512)] (by decide +kernel)
private theorem r61516 : OptReplay.Span certDb 61516 61517 :=
  OptReplay.advanceRup certDb 61516 [(41460,395), (242,393), (27481,481), (7460,266), (7518,354), (3553,512)] (by decide +kernel)
private theorem r61517 : OptReplay.Span certDb 61517 61518 :=
  OptReplay.advanceRup certDb 61517 [(7570,496), (37925,331), (51649,291), (3597,275), (417,363), (61515,443), (31843,266), (29810,417), (48299,346), (45392,512)] (by decide +kernel)
private theorem r61518 : OptReplay.Span certDb 61518 61519 :=
  OptReplay.advanceRup certDb 61518 [(37925,331), (51649,291), (3553,355), (45392,347), (7518,480), (48299,416), (116,512)] (by decide +kernel)
private theorem r61519 : OptReplay.Span certDb 61519 61520 :=
  OptReplay.advanceRup certDb 61519 [(61476,456), (61426,449), (42072,321), (61359,278), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (25752,265), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (60836,215), (25388,287), (61413,240), (755,271), (48823,143), (7360,136), (635,343), (7420,208), (40155,184), (21787,153), (7377,158), (56884,246), (45591,294), (38541,334), (56139,367), (843,233), (56084,231), (14068,206), (391,303), (60653,169), (7391,174), (5624,151), (61396,253), (50224,255), (45869,167), (917,223), (857,239), (56102,191), (61330,181), (60735,133), (21791,129), (23899,201), (846,217), (850,145), (39029,177), (853,161), (3332,319), (53458,375), (3297,351), (50337,249), (3322,311), (383,359), (7442,508), (42714,378), (16942,507), (61483,459), (61504,418), (34957,451), (7502,322), (61507,465), (61514,483), (41460,395), (21382,410), (7567,490), (53806,427), (41424,466), (7488,298), (37925,331), (56121,315), (51649,291), (61516,473), (7570,496), (61517,498), (25311,443), (7500,440), (61518,267), (7460,392), (56863,347), (36786,512)] (by decide +kernel)
private theorem r61520 : OptReplay.Span certDb 61520 61521 :=
  OptReplay.advanceRup certDb 61520 [(41460,395), (7518,354), (7460,266), (37809,371), (3553,379), (45392,347), (56892,315), (36763,512)] (by decide +kernel)
private theorem r61521 : OptReplay.Span certDb 61521 61522 :=
  OptReplay.advanceRup certDb 61521 [(102,499), (29148,259), (19551,363), (733,291), (45392,347), (45399,275), (673,331), (56892,315), (5021,339), (25619,307), (58532,507), (57588,282), (58531,442), (7510,466), (29172,355), (24205,459), (2617,403), (2342,491), (234,475), (34672,411), (48803,394), (58734,34), (58713,90), (58577,67), (58620,75), (58597,512)] (by decide +kernel)
private theorem r61522 : OptReplay.Span certDb 61522 61523 :=
  OptReplay.advanceRup certDb 61522 [(54513,442), (2342,491), (46540,466), (2590,475), (49155,459), (46595,403), (38363,411), (31446,507), (102,499), (58716,27), (61511,43), (1236,412), (1242,428), (58936,67), (27583,509), (323,445), (56069,477), (31181,485), (60570,493), (60568,452), (58541,34), (21903,512)] (by decide +kernel)
private theorem r61523 : OptReplay.Span certDb 61523 61524 :=
  OptReplay.advanceRup certDb 61523 [(27317,451), (7502,322), (34995,489), (56516,473), (39227,433), (28493,393), (66,465), (24397,409), (61521,267), (7460,394), (31446,507), (38363,411), (46540,466), (49155,459), (7476,282), (14098,346), (2590,475), (56026,291), (607,331), (610,315), (4871,259), (56668,339), (43485,363), (4868,307), (4872,275), (56384,355), (19995,401), (47651,417), (61522,91), (1254,476), (60410,509), (55962,421), (56069,413), (47487,453), (7380,164), (7408,196), (61472,149), (53551,141), (56543,221), (7369,404), (14024,460), (27357,512)] (by decide +kernel)
private theorem r61524 : OptReplay.Span certDb 61524 61525 :=
  OptReplay.advanceRup certDb 61524 [(61,481), (28493,393), (7488,298), (27317,451), (7502,322), (61520,482), (34995,489), (56516,473), (66,465), (24397,409), (102,499), (61523,378), (417,363), (423,339), (3597,275), (58532,507), (7510,466), (61477,459), (61400,411), (7476,282), (56067,347), (3613,267), (14098,512)] (by decide +kernel)
private theorem r61525 : OptReplay.Span certDb 61525 61526 :=
  OptReplay.advanceRup certDb 61525 [(28597,507), (417,363), (56121,315), (45604,291), (19995,401), (7478,416), (47651,512)] (by decide +kernel)
private theorem r61526 : OptReplay.Span certDb 61526 61527 :=
  OptReplay.advanceRup certDb 61526 [(568,355), (56026,347), (35788,307), (14107,498), (14098,458), (19984,512)] (by decide +kernel)
private theorem r61527 : OptReplay.Span certDb 61527 61528 :=
  OptReplay.advanceRup certDb 61527 [(24397,409), (21380,394), (38363,411), (7476,282), (61525,379), (46595,403), (28597,507), (37976,466), (61401,267), (34995,489), (56516,473), (39227,433), (61,481), (61526,291), (7478,416), (47651,400), (58506,275), (19995,314), (7463,370), (610,347), (707,307), (41977,355), (14098,458), (14107,498), (22579,512)] (by decide +kernel)
private theorem r61528 : OptReplay.Span certDb 61528 61529 :=
  OptReplay.advanceRup certDb 61528 [(34995,489), (56516,473), (39227,433), (28493,393), (61,481), (24397,409), (25752,265), (42072,321), (35985,377), (27317,451), (7488,298), (7502,322), (61524,419), (28597,507), (21380,394), (61401,267), (38363,411), (46595,403), (7476,282), (61527,362), (56912,307), (4387,339), (43485,347), (56711,355), (14098,458), (14107,498), (22579,512)] (by decide +kernel)
private theorem r61529 : OptReplay.Span certDb 61529 61530 :=
  OptReplay.advanceRup certDb 61529 [(66,465), (27415,467), (7510,338), (34995,489), (56516,473), (24397,409), (49165,283), (5021,323), (733,291), (58745,347), (7476,410), (23196,371), (7502,450), (53806,419), (39047,496), (7478,416), (40362,401), (47651,512)] (by decide +kernel)
private theorem r61530 : OptReplay.Span certDb 61530 61531 :=
  OptReplay.advanceRup certDb 61530 [(42072,321), (7502,450), (34957,419), (28486,483), (27344,498), (34995,489), (56516,473), (35985,377), (40834,289), (31091,369), (52090,360), (25752,265), (716,313), (25732,337), (7478,416), (47651,400), (23744,441), (53978,363), (22852,458), (25713,475), (23491,443), (16796,512)] (by decide +kernel)
private theorem r61531 : OptReplay.Span certDb 61531 61532 :=
  OptReplay.advanceRup certDb 61531 [(61519,504), (61,481), (31091,369), (52090,360), (5315,297), (35985,377), (43675,353), (61426,449), (42072,321), (7502,450), (28486,483), (7518,354), (45723,389), (34957,419), (27344,498), (25732,337), (726,281), (40834,289), (61476,456), (716,313), (36309,329), (25752,265), (61359,278), (61374,382), (45591,294), (38541,334), (3322,311), (61383,193), (682,327), (7409,198), (50224,255), (755,271), (60836,215), (48823,143), (7360,136), (61413,240), (853,161), (635,343), (7420,208), (850,145), (40155,184), (21787,153), (21791,129), (23899,201), (25388,287), (7377,158), (56884,246), (56139,367), (843,233), (56084,231), (14068,206), (56102,191), (45869,167), (917,223), (857,239), (61330,181), (391,303), (60653,169), (7391,174), (5624,151), (61396,253), (39029,177), (39227,433), (7400,436), (61528,426), (28493,393), (55921,395), (7460,266), (61529,299), (66,465), (27415,467), (7510,338), (38362,507), (34995,489), (56516,473), (60735,133), (61530,290), (36797,371), (56382,307), (5009,331), (39047,496), (22778,458), (40362,401), (23491,443), (47651,417), (61481,509), (61429,421), (23455,461), (7380,164), (61472,149), (7369,404), (41778,469), (56593,493), (59600,397), (57487,428), (324,445), (43684,501), (342,413), (1251,82), (48943,476), (3119,453), (47016,512)] (by decide +kernel)
private theorem r61532 : OptReplay.Span certDb 61532 61533 :=
  OptReplay.advanceRup certDb 61532 [(27344,498), (34957,419), (23491,443), (61481,509), (37270,491), (45723,389), (45649,410), (55962,421), (50150,493), (56235,445), (56205,484), (1260,106), (23576,501), (17098,469), (1245,58), (58083,397), (27716,115), (44718,512)] (by decide +kernel)
private theorem r61533 : OptReplay.Span certDb 61533 61534 :=
  OptReplay.advanceRup certDb 61533 [(61426,449), (61519,504), (28493,393), (25752,265), (25732,337), (726,281), (716,313), (31091,369), (5315,297), (35985,377), (36309,329), (40834,289), (52090,360), (43675,353), (42072,321), (61359,278), (61374,382), (45591,294), (38541,334), (3322,311), (61383,193), (682,327), (7409,198), (50224,255), (755,271), (60836,215), (48823,143), (7360,136), (61413,240), (853,161), (635,343), (7420,208), (850,145), (40155,184), (21787,153), (21791,129), (23899,201), (25388,287), (7377,158), (56884,246), (56139,367), (843,233), (56084,231), (14068,206), (56102,191), (45869,167), (917,223), (857,239), (61330,181), (391,303), (60653,169), (7391,174), (5624,151), (61396,253), (61476,456), (39029,177), (39227,433), (7400,436), (61528,426), (55921,395), (7460,266), (66,465), (27415,467), (7510,338), (34995,489), (56516,473), (24397,409), (60735,133), (846,217), (3332,319), (53458,375), (3297,351), (50337,249), (7502,450), (28486,483), (34957,419), (45649,410), (61531,346), (4371,363), (22852,458), (37270,491), (3061,403), (61532,477), (7426,220), (61332,228), (45965,172), (61402,157), (49548,213), (7376,412), (1252,86), (58110,148), (342,405), (60333,237), (52101,493), (7434,512)] (by decide +kernel)
private theorem r61534 : OptReplay.Span certDb 61534 61535 :=
  OptReplay.advanceRup certDb 61534 [(61476,456), (61426,449), (42072,321), (61359,278), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (25752,265), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (60836,215), (25388,287), (61413,240), (755,271), (48823,143), (7360,136), (635,343), (7420,208), (40155,184), (21787,153), (7377,158), (56884,246), (45591,294), (38541,334), (56139,367), (843,233), (56084,231), (14068,206), (391,303), (60653,169), (7391,174), (5624,151), (61396,253), (50224,255), (45869,167), (917,223), (857,239), (56102,191), (61330,181), (21791,129), (23899,201), (850,145), (39029,177), (853,161), (3322,311), (61519,504), (24397,409), (66,465), (28493,393), (39227,433), (34995,489), (7400,436), (56516,473), (61528,426), (27415,467), (55921,395), (38362,507), (7510,338), (7460,266), (61529,299), (61533,322), (38303,291), (649,259), (606,347), (56667,283), (23137,371), (7476,410), (14127,496), (53806,419), (31113,512)] (by decide +kernel)
private theorem r61535 : OptReplay.Span certDb 61535 61536 :=
  OptReplay.advanceRup certDb 61535 [(25752,265), (61359,278), (755,271), (42072,321), (682,327), (25732,337), (726,281), (716,313), (31091,369), (35985,377), (5315,297), (36309,329), (40834,289), (52090,360), (43675,353), (61374,382), (61383,193), (7409,198), (60836,215), (48823,143), (7360,136), (635,343), (7420,208), (45591,294), (3332,319), (53458,375), (3297,351), (50224,255), (50337,249), (38541,334), (56139,367), (391,303), (25388,287), (61413,240), (60653,169), (39029,177), (40155,184), (846,217), (843,233), (7391,174), (21787,153), (7377,158), (56884,246), (56084,231), (45869,167), (14068,206), (917,223), (857,239), (56102,191), (5624,151), (60735,133), (61330,181), (61396,253), (61426,449), (61476,456), (61534,424), (35701,505), (48281,409), (295,433), (162,489), (23296,496), (7442,508), (7400,436), (38346,473), (27583,413), (60410,477), (39861,493), (7376,156), (7426,220), (7434,236), (61332,228), (59749,213), (827,245), (49344,512)] (by decide +kernel)
private theorem r61536 : OptReplay.Span certDb 61536 61537 :=
  OptReplay.advanceRup certDb 61536 [(635,343), (7420,208), (843,241), (52177,217), (43897,512)] (by decide +kernel)
private theorem r61537 : OptReplay.Span certDb 61537 61538 :=
  OptReplay.advanceRup certDb 61537 [(635,343), (7420,208), (56888,217), (21791,241), (43897,512)] (by decide +kernel)
private theorem r61538 : OptReplay.Span certDb 61538 61539 :=
  OptReplay.advanceRup certDb 61538 [(47012,213), (60378,228), (5987,512)] (by decide +kernel)
private theorem r61539 : OptReplay.Span certDb 61539 61540 :=
  OptReplay.advanceRup certDb 61539 [(61538,149), (1234,22), (46165,111), (46155,212), (1261,236), (59712,164), (57405,512)] (by decide +kernel)
private theorem r61540 : OptReplay.Span certDb 61540 61541 :=
  OptReplay.advanceRup certDb 61540 [(60836,215), (50224,255), (383,359), (56054,167), (917,223), (888,231), (857,239), (56102,191), (56137,246), (43519,158), (6156,151), (7431,224), (60735,133), (61330,181), (61396,253), (61537,129), (7346,388), (47491,453), (7408,196), (61539,157), (7355,228), (51869,189), (45965,172), (36811,213), (897,205), (900,165), (50215,220), (46155,23), (60747,512)] (by decide +kernel)
private theorem r61541 : OptReplay.Span certDb 61541 61542 :=
  OptReplay.advanceRup certDb 61541 [(50224,255), (60836,215), (61536,233), (635,343), (7420,208), (45591,294), (38541,334), (56139,367), (3332,319), (682,327), (25388,287), (41269,174), (14068,230), (55939,159), (5951,191), (7377,152), (7405,184), (947,217), (5758,241), (43897,512)] (by decide +kernel)
private theorem r61542 : OptReplay.Span certDb 61542 61543 :=
  OptReplay.advanceRup certDb 61542 [(635,343), (7420,208), (947,217), (5758,241), (43897,512)] (by decide +kernel)
private theorem r61543 : OptReplay.Span certDb 61543 61544 :=
  OptReplay.advanceRup certDb 61543 [(51869,189), (36811,213), (897,205), (900,165), (50215,220), (46155,23), (60747,512)] (by decide +kernel)
private theorem r61544 : OptReplay.Span certDb 61544 61545 :=
  OptReplay.advanceRup certDb 61544 [(7355,228), (45965,172), (61543,197), (7408,452), (56085,413), (41716,509), (7376,408), (7442,504), (60816,489), (23415,465), (346,401), (7527,512)] (by decide +kernel)
private theorem r61545 : OptReplay.Span certDb 61545 61546 :=
  OptReplay.advanceRup certDb 61545 [(45711,421), (7400,432), (61544,156), (61539,197), (7408,452), (38501,477), (56085,413), (41716,509), (40786,429), (183,485), (306,405), (262,469), (56070,500), (7548,444), (7442,504), (51915,493), (7562,460), (1953,397), (57984,483), (57734,42), (48921,497), (38893,393), (24844,465), (47543,427), (48277,400), (56211,425), (7488,298), (49395,481), (61520,512)] (by decide +kernel)
private theorem r61546 : OptReplay.Span certDb 61546 61547 :=
  OptReplay.advanceRup certDb 61546 [(39029,241), (42507,217), (43897,512)] (by decide +kernel)
private theorem r61547 : OptReplay.Span certDb 61547 61548 :=
  OptReplay.advanceRup certDb 61547 [(682,327), (7409,198), (50224,255), (60836,215), (755,271), (48823,143), (7360,136), (383,359), (888,231), (7431,224), (61546,177), (56137,246), (56054,167), (43519,158), (6156,151), (56102,191), (857,239), (60735,133), (61537,129), (7346,388), (45723,451), (61396,253), (917,223), (61330,181), (635,343), (45591,294), (3332,319), (53458,375), (3297,351), (50337,249), (61540,437), (7502,322), (61545,512)] (by decide +kernel)
private theorem r61548 : OptReplay.Span certDb 61548 61549 :=
  OptReplay.advanceRup certDb 61548 [(47012,213), (60546,87), (1252,512)] (by decide +kernel)
private theorem r61549 : OptReplay.Span certDb 61549 61550 :=
  OptReplay.advanceRup certDb 61549 [(60735,133), (43519,158), (61539,197), (61548,149), (1234,22), (7354,212), (56761,102), (56022,87), (46165,111), (49480,7), (42192,39), (60661,71), (46154,173), (60612,15), (1261,236), (1240,164), (57078,94), (45965,229), (60738,221), (36035,205), (61346,429), (61197,425), (7390,512)] (by decide +kernel)
private theorem r61550 : OptReplay.Span certDb 61550 61551 :=
  OptReplay.advanceRup certDb 61550 [(47012,149), (46154,23), (1234,512)] (by decide +kernel)
private theorem r61551 : OptReplay.Span certDb 61551 61552 :=
  OptReplay.advanceRup certDb 61551 [(61330,181), (60735,133), (755,271), (48823,143), (7360,136), (61536,233), (635,343), (7420,208), (45591,294), (3332,319), (53458,375), (3297,351), (50337,249), (43897,240), (60653,169), (850,145), (61549,157), (7355,228), (45965,172), (61543,197), (61550,213), (1252,86), (58110,148), (60818,236), (60333,512)] (by decide +kernel)
private theorem r61552 : OptReplay.Span certDb 61552 61553 :=
  OptReplay.advanceRup certDb 61552 [(1252,86), (46155,23), (45968,172), (61343,95), (1234,148), (1255,220), (61472,165), (60546,157), (61276,237), (60747,197), (60818,512)] (by decide +kernel)
private theorem r61553 : OptReplay.Span certDb 61553 61554 :=
  OptReplay.advanceRup certDb 61553 [(755,271), (48823,143), (7360,136), (61546,177), (61542,153), (61537,129), (61330,181), (60735,133), (43519,158), (61536,233), (635,343), (7420,208), (45591,294), (3332,319), (53458,375), (3297,351), (50337,249), (61551,216), (56957,169), (21786,145), (61552,212), (47012,149), (61550,173), (1234,22), (45965,229), (46158,102), (45969,94), (46165,111), (7355,156), (1261,236), (61539,197), (36035,205), (61346,429), (7390,424), (60768,452), (41716,509), (306,405), (7442,504), (7369,400), (59676,512)] (by decide +kernel)
private theorem r61554 : OptReplay.Span certDb 61554 61555 :=
  OptReplay.advanceRup certDb 61554 [(755,271), (48823,143), (7360,136), (635,343), (7369,400), (58953,425), (7390,168), (60653,241), (56928,217), (43897,512)] (by decide +kernel)
private theorem r61555 : OptReplay.Span certDb 61555 61556 :=
  OptReplay.advanceRup certDb 61555 [(635,343), (7420,208), (850,241), (6144,169), (45686,217), (43897,512)] (by decide +kernel)
private theorem r61556 : OptReplay.Span certDb 61556 61557 :=
  OptReplay.advanceRup certDb 61556 [(31091,369), (52090,360), (5315,297), (35985,377), (43675,353), (40834,289), (36309,329), (25752,265), (42072,321), (716,313), (726,281), (25732,337), (61359,278), (755,271), (635,343), (682,327), (61374,382), (383,359), (45591,294), (3297,351), (3332,319), (53458,375), (61383,193), (7409,198), (50224,255), (60836,215), (50337,249), (48823,143), (7360,136), (61535,385), (61536,233), (61541,206), (56054,167), (917,223), (888,231), (857,239), (56102,191), (56137,246), (43519,158), (6156,151), (7431,224), (60735,133), (7405,184), (61330,181), (61396,253), (61537,129), (61409,127), (7346,388), (61542,153), (61546,177), (61547,448), (61553,433), (7400,436), (46090,509), (37476,429), (60772,405), (7442,504), (61555,145), (61552,212), (47012,149), (61550,173), (61554,512)] (by decide +kernel)
private theorem r61557 : OptReplay.Span certDb 61557 61558 :=
  OptReplay.advanceRup certDb 61557 [(55921,395), (37931,419), (60632,410), (53637,512)] (by decide +kernel)
private theorem r61558 : OptReplay.Span certDb 61558 61559 :=
  OptReplay.advanceRup certDb 61558 [(27415,467), (45723,451), (61557,474), (50193,469), (1251,82), (38362,507), (21381,402), (45022,482), (53806,419), (48761,477), (47022,58), (3061,459), (47039,492), (56070,500), (27863,512)] (by decide +kernel)
private theorem r61559 : OptReplay.Span certDb 61559 61560 :=
  OptReplay.advanceRup certDb 61559 [(733,291), (60428,315), (39994,512)] (by decide +kernel)
private theorem r61560 : OptReplay.Span certDb 61560 61561 :=
  OptReplay.advanceRup certDb 61560 [(1242,42), (1126,107), (55923,115), (59026,91), (44209,67), (55959,19), (47142,35), (49098,82), (1233,402), (1181,51), (46595,395), (56097,467), (42091,491), (21380,418), (46569,482), (46572,512)] (by decide +kernel)
private theorem r61561 : OptReplay.Span certDb 61561 61562 :=
  OptReplay.advanceRup certDb 61561 [(56481,237), (56117,141), (59754,512)] (by decide +kernel)
private theorem r61562 : OptReplay.Span certDb 61562 61563 :=
  OptReplay.advanceRup certDb 61562 [(41460,482), (46595,403), (46540,466), (54513,442), (49155,459), (102,499), (1233,18), (2590,475), (49005,35), (60573,123), (58541,66), (58543,115), (56130,75), (1263,500), (58542,512)] (by decide +kernel)
private theorem r61563 : OptReplay.Span certDb 61563 61564 :=
  OptReplay.advanceRup certDb 61563 [(652,339), (4888,347), (5164,331), (45742,370), (21313,315), (56854,363), (49413,512)] (by decide +kernel)
private theorem r61564 : OptReplay.Span certDb 61564 61565 :=
  OptReplay.advanceRup certDb 61564 [(61355,299), (56044,489), (312,441), (19429,323), (55991,371), (3582,339), (27312,307), (44594,363), (57576,355), (49413,314), (25218,512)] (by decide +kernel)
private theorem r61565 : OptReplay.Span certDb 61565 61566 :=
  OptReplay.advanceRup certDb 61565 [(50380,322), (53606,306), (53676,512)] (by decide +kernel)
private theorem r61566 : OptReplay.Span certDb 61566 61567 :=
  OptReplay.advanceRup certDb 61566 [(35985,377), (7524,378), (27317,451), (55988,283), (61565,267), (58993,322), (25399,274), (58506,512)] (by decide +kernel)
private theorem r61567 : OptReplay.Span certDb 61567 61568 :=
  OptReplay.advanceRup certDb 61567 [(58993,322), (23496,363), (32578,274), (58506,512)] (by decide +kernel)
private theorem r61568 : OptReplay.Span certDb 61568 61569 :=
  OptReplay.advanceRup certDb 61568 [(54884,157), (61561,229), (1258,230), (1237,158), (55939,512)] (by decide +kernel)
private theorem r61569 : OptReplay.Span certDb 61569 61570 :=
  OptReplay.advanceRup certDb 61569 [(60836,215), (60516,87), (1252,212), (45746,71), (50224,255), (49957,119), (49480,103), (49401,79), (49956,63), (34843,39), (49400,110), (30409,223), (57909,158), (7425,246), (45869,167), (46158,207), (58915,512)] (by decide +kernel)
private theorem r61570 : OptReplay.Span certDb 61570 61571 :=
  OptReplay.advanceRup certDb 61570 [(50224,255), (60516,87), (61569,23), (1234,150), (861,239), (988,191), (7399,174), (48807,39), (6193,167), (6153,207), (55023,158), (58029,512)] (by decide +kernel)
private theorem r61571 : OptReplay.Span certDb 61571 61572 :=
  OptReplay.advanceRup certDb 61571 [(38362,507), (55921,395), (27415,467), (32645,419), (3061,411), (46269,409), (7476,512)] (by decide +kernel)
private theorem r61572 : OptReplay.Span certDb 61572 61573 :=
  OptReplay.advanceRup certDb 61572 [(51991,385), (49451,512)] (by decide +kernel)
private theorem r61573 : OptReplay.Span certDb 61573 61574 :=
  OptReplay.advanceRup certDb 61573 [(121,497), (27696,385), (2951,409), (276,425), (25953,489), (7528,480), (7559,440), (2652,512)] (by decide +kernel)
private theorem r61574 : OptReplay.Span certDb 61574 61575 :=
  OptReplay.advanceRup certDb 61574 [(34957,451), (55966,459), (35353,499), (7502,322), (7508,330), (7522,370), (3481,512)] (by decide +kernel)
private theorem r61575 : OptReplay.Span certDb 61575 61576 :=
  OptReplay.advanceRup certDb 61575 [(27415,467), (7510,338), (424,259), (414,371), (423,299), (38362,507), (55921,395), (38926,472), (7522,498), (31043,393), (35353,419), (7460,266), (31112,290), (3582,512)] (by decide +kernel)
private theorem r61576 : OptReplay.Span certDb 61576 61577 :=
  OptReplay.advanceRup certDb 61576 [(27415,467), (7510,338), (55921,395), (423,299), (424,259), (61575,496), (40362,385), (31200,473), (27318,393), (22748,409), (7460,266), (49341,425), (3584,283), (14086,418), (7476,410), (53806,512)] (by decide +kernel)
private theorem r61577 : OptReplay.Span certDb 61577 61578 :=
  OptReplay.advanceRup certDb 61577 [(34957,451), (53806,411), (7502,322), (7476,282), (56667,512)] (by decide +kernel)
private theorem r61578 : OptReplay.Span certDb 61578 61579 :=
  OptReplay.advanceRup certDb 61578 [(45649,451), (7476,282), (7502,322), (56667,512)] (by decide +kernel)
private theorem r61579 : OptReplay.Span certDb 61579 61580 :=
  OptReplay.advanceRup certDb 61579 [(1252,86), (35467,111), (60352,237), (57148,239), (1261,512)] (by decide +kernel)
private theorem r61580 : OptReplay.Span certDb 61580 61581 :=
  OptReplay.advanceRup certDb 61580 [(653,275), (649,323), (7502,450), (28486,483), (7518,354), (56608,307), (29403,363), (56278,371), (7463,512)] (by decide +kernel)
private theorem r61581 : OptReplay.Span certDb 61581 61582 :=
  OptReplay.advanceRup certDb 61581 [(4052,371), (610,347), (14127,512)] (by decide +kernel)
private theorem r61582 : OptReplay.Span certDb 61582 61583 :=
  OptReplay.advanceRup certDb 61582 [(427,379), (40829,282), (5231,315), (7524,504), (52934,363), (1653,489), (14116,512)] (by decide +kernel)
private theorem r61583 : OptReplay.Span certDb 61583 61584 :=
  OptReplay.advanceRup certDb 61583 [(123,497), (346,409), (7522,498), (7476,410), (2046,512)] (by decide +kernel)
private theorem r61584 : OptReplay.Span certDb 61584 61585 :=
  OptReplay.advanceRup certDb 61584 [(48709,19), (55859,83), (1233,402), (48480,106), (19967,459), (57160,512)] (by decide +kernel)
private theorem r61585 : OptReplay.Span certDb 61585 61586 :=
  OptReplay.advanceRup certDb 61585 [(3574,315), (41369,363), (14116,512)] (by decide +kernel)
private theorem r61586 : OptReplay.Span certDb 61586 61587 :=
  OptReplay.advanceRup certDb 61586 [(45575,420), (57487,460), (56050,397), (41778,469), (20469,477), (2271,493), (1254,90), (37603,512)] (by decide +kernel)
private theorem r61587 : OptReplay.Span certDb 61587 61588 :=
  OptReplay.advanceRup certDb 61587 [(55017,244), (49939,141), (56455,165), (13993,512)] (by decide +kernel)
private theorem r61588 : OptReplay.Span certDb 61588 61589 :=
  OptReplay.advanceRup certDb 61588 [(54884,157), (61587,236), (53689,141), (57126,165), (13993,512)] (by decide +kernel)
private theorem r61589 : OptReplay.Span certDb 61589 61590 :=
  OptReplay.advanceRup certDb 61589 [(37808,3), (57150,107), (58759,493), (1260,512)] (by decide +kernel)
private theorem r61590 : OptReplay.Span certDb 61590 61591 :=
  OptReplay.advanceRup certDb 61590 [(31048,394), (38363,411), (46595,403), (7470,272), (24980,281), (21389,304), (35985,257), (24055,297), (21386,512)] (by decide +kernel)
private theorem r61591 : OptReplay.Span certDb 61591 61592 :=
  OptReplay.advanceRup certDb 61591 [(652,339), (52772,291), (51184,267), (42036,275), (4361,355), (61590,426), (27415,467), (7510,336), (19323,272), (36069,305), (40664,512)] (by decide +kernel)
private theorem r61592 : OptReplay.Span certDb 61592 61593 :=
  OptReplay.advanceRup certDb 61592 [(35985,257), (55970,361), (24055,297), (7520,490), (21386,426), (49397,512)] (by decide +kernel)
private theorem r61593 : OptReplay.Span certDb 61593 61594 :=
  OptReplay.advanceRup certDb 61593 [(21378,256), (26552,337), (7510,466), (27415,427), (27317,451), (48788,265), (32449,345), (26553,267), (7460,394), (41460,482), (46595,403), (36074,368), (14087,272), (34306,312), (3626,512)] (by decide +kernel)
private theorem r61594 : OptReplay.Span certDb 61594 61595 :=
  OptReplay.advanceRup certDb 61594 [(21378,256), (26552,337), (35985,305), (49485,361), (32449,345), (34914,353), (48788,265), (7510,466), (21379,306), (7520,490), (671,331), (61593,378), (30253,266), (26663,322), (45392,347), (61520,482), (7516,474), (2334,512)] (by decide +kernel)
private theorem r61595 : OptReplay.Span certDb 61595 61596 :=
  OptReplay.advanceRup certDb 61595 [(21378,256), (29419,321), (21868,507), (27415,427), (53134,296), (32225,345), (27317,451), (677,265), (4109,353), (59015,402), (61520,482), (56424,512)] (by decide +kernel)
private theorem r61596 : OptReplay.Span certDb 61596 61597 :=
  OptReplay.advanceRup certDb 61596 [(56790,322), (45399,275), (733,291), (53719,306), (4883,347), (21378,256), (61595,467), (7510,336), (56848,265), (56846,353), (39970,506), (25964,459), (22389,512)] (by decide +kernel)
private theorem r61597 : OptReplay.Span certDb 61597 61598 :=
  OptReplay.advanceRup certDb 61597 [(733,291), (53719,306), (4883,347), (56790,322), (21378,256), (20215,368), (49931,312), (61596,491), (7520,360), (38966,265), (4092,289), (44062,345), (489,353), (4473,337), (7478,418), (7516,474), (61520,482), (7510,466), (2590,512)] (by decide +kernel)
private theorem r61598 : OptReplay.Span certDb 61598 61599 :=
  OptReplay.advanceRup certDb 61598 [(162,489), (47083,393), (295,433), (276,465), (241,473), (198,481), (36884,448), (58947,505), (44134,385), (21378,256), (29419,321), (61594,377), (3066,441), (3092,417), (733,291), (53719,306), (4883,347), (3494,371), (61597,304), (36069,337), (24055,297), (7510,466), (45416,427), (21868,507), (14116,512)] (by decide +kernel)
private theorem r61599 : OptReplay.Span certDb 61599 61600 :=
  OptReplay.advanceRup certDb 61599 [(56121,315), (276,465), (47083,393), (162,489), (36069,337), (24055,297), (39847,265), (55979,321), (36309,273), (7510,466), (7460,394), (21868,507), (27415,427), (22749,451), (46595,403), (14116,440), (3083,401), (3066,449), (7470,274), (7502,322), (3597,512)] (by decide +kernel)
private theorem r61600 : OptReplay.Span certDb 61600 61601 :=
  OptReplay.advanceRup certDb 61600 [(295,433), (61599,305), (21379,306), (671,331), (30253,512)] (by decide +kernel)
private theorem r61601 : OptReplay.Span certDb 61601 61602 :=
  OptReplay.advanceRup certDb 61601 [(41919,361), (4915,345), (4719,353), (45026,512)] (by decide +kernel)
private theorem r61602 : OptReplay.Span certDb 61602 61603 :=
  OptReplay.advanceRup certDb 61602 [(27415,427), (27317,451), (21868,507), (276,465), (162,489), (3083,401), (3066,449), (26688,473), (337,417), (7527,384), (56147,481), (21388,256), (60439,281), (20215,368), (7476,410), (27421,418), (61601,273), (7470,402), (18457,344), (56424,483), (32222,512)] (by decide +kernel)
private theorem r61603 : OptReplay.Span certDb 61603 61604 :=
  OptReplay.advanceRup certDb 61603 [(677,265), (27415,427), (27317,451), (21868,507), (46595,395), (56424,483), (19967,459), (59030,443), (18296,475), (21380,418), (21382,410), (7500,312), (33575,321), (55883,273), (24982,281), (30931,345), (58344,385), (7516,472), (29729,353), (58407,417), (2109,497), (21390,512)] (by decide +kernel)
private theorem r61604 : OptReplay.Span certDb 61604 61605 :=
  OptReplay.advanceRup certDb 61604 [(21378,256), (14087,320), (29419,512)] (by decide +kernel)
private theorem r61605 : OptReplay.Span certDb 61605 61606 :=
  OptReplay.advanceRup certDb 61605 [(58100,497), (23296,512)] (by decide +kernel)
private theorem r61606 : OptReplay.Span certDb 61606 61607 :=
  OptReplay.advanceRup certDb 61606 [(427,259), (423,339), (61600,266), (733,291), (56121,315), (53719,306), (3494,371), (56790,322), (45399,275), (61598,409), (3613,283), (3553,355), (4883,347), (673,331), (276,465), (295,433), (162,489), (21868,507), (27415,427), (61602,441), (27317,451), (7546,400), (14116,296), (61603,403), (61605,385), (21378,256), (61604,272), (50453,512)] (by decide +kernel)
private theorem r61607 : OptReplay.Span certDb 61607 61608 :=
  OptReplay.advanceRup certDb 61607 [(19512,318), (3785,512)] (by decide +kernel)
private theorem r61608 : OptReplay.Span certDb 61608 61609 :=
  OptReplay.advanceRup certDb 61608 [(7339,110), (13985,102), (44557,512)] (by decide +kernel)
private theorem r61609 : OptReplay.Span certDb 61609 61610 :=
  OptReplay.advanceRup certDb 61609 [(48719,11), (56063,71), (7319,66), (43463,123), (55900,51), (7345,126), (28166,512)] (by decide +kernel)
private theorem r61610 : OptReplay.Span certDb 61610 61611 :=
  OptReplay.advanceRup certDb 61610 [(57479,107), (56130,75), (7217,43), (33436,512)] (by decide +kernel)
private theorem r61611 : OptReplay.Span certDb 61611 61612 :=
  OptReplay.advanceRup certDb 61611 [(447,375), (4177,351), (28593,342), (25120,294), (23541,512)] (by decide +kernel)
private theorem r61612 : OptReplay.Span certDb 61612 61613 :=
  OptReplay.advanceRup certDb 61612 [(276,465), (162,489), (27317,451), (3083,441), (61605,385), (7500,312), (21378,256), (61604,272), (23674,368), (50453,297), (3626,377), (14116,512)] (by decide +kernel)
private theorem r61613 : OptReplay.Span certDb 61613 61614 :=
  OptReplay.advanceRup certDb 61613 [(57117,441), (21378,256), (7500,312), (50453,297), (23674,368), (3626,377), (14116,512)] (by decide +kernel)
private theorem r61614 : OptReplay.Span certDb 61614 61615 :=
  OptReplay.advanceRup certDb 61614 [(61601,304), (35985,377), (36309,512)] (by decide +kernel)
private theorem r61615 : OptReplay.Span certDb 61615 61616 :=
  OptReplay.advanceRup certDb 61615 [(27415,427), (27317,451), (21868,507), (56424,483), (19967,459), (18296,475), (7518,352), (39287,345), (34914,377), (29729,297), (7516,472), (14116,440), (56743,401), (26688,512)] (by decide +kernel)
private theorem r61616 : OptReplay.Span certDb 61616 61617 :=
  OptReplay.advanceRup certDb 61616 [(295,433), (47083,393), (47647,505), (7470,274), (39819,306), (56169,267), (52141,512)] (by decide +kernel)
private theorem r61617 : OptReplay.Span certDb 61617 61618 :=
  OptReplay.advanceRup certDb 61617 [(27415,427), (54513,395), (21380,418), (162,489), (21868,507), (3083,441), (56743,473), (7500,312), (23674,368), (32225,345), (7516,474), (2590,483), (7518,352), (34914,377), (29729,297), (14116,512)] (by decide +kernel)
private theorem r61618 : OptReplay.Span certDb 61618 61619 :=
  OptReplay.advanceRup certDb 61618 [(276,465), (295,433), (47083,393), (162,489), (27415,427), (21868,507), (56026,347), (568,355), (54513,395), (61615,403), (61617,401), (47647,505), (61616,272), (49451,417), (39819,306), (61613,258), (58875,512)] (by decide +kernel)
private theorem r61619 : OptReplay.Span certDb 61619 61620 :=
  OptReplay.advanceRup certDb 61619 [(276,465), (27415,427), (27317,451), (21868,507), (568,355), (61616,394), (7470,274), (38363,411), (690,259), (24629,339), (5242,283), (61604,384), (7452,378), (44134,449), (57718,281), (59323,409), (7476,512)] (by decide +kernel)
private theorem r61620 : OptReplay.Span certDb 61620 61621 :=
  OptReplay.advanceRup certDb 61620 [(25203,331), (38303,267), (57080,282), (23801,371), (7463,512)] (by decide +kernel)
private theorem r61621 : OptReplay.Span certDb 61621 61622 :=
  OptReplay.advanceRup certDb 61621 [(56026,347), (44670,371), (17188,307), (31072,512)] (by decide +kernel)
private theorem r61622 : OptReplay.Span certDb 61622 61623 :=
  OptReplay.advanceRup certDb 61622 [(60516,87), (34111,55), (56170,47), (6755,111), (7339,366), (507,335), (4222,311), (34910,512)] (by decide +kernel)
private theorem r61623 : OptReplay.Span certDb 61623 61624 :=
  OptReplay.advanceRup certDb 61623 [(13940,382), (7291,286), (56446,512)] (by decide +kernel)
private theorem r61624 : OptReplay.Span certDb 61624 61625 :=
  OptReplay.advanceRup certDb 61624 [(49957,23), (6755,111), (61622,271), (13950,512)] (by decide +kernel)
private theorem r61625 : OptReplay.Span certDb 61625 61626 :=
  OptReplay.advanceRup certDb 61625 [(46341,78), (61624,63), (20454,512)] (by decide +kernel)
private theorem r61626 : OptReplay.Span certDb 61626 61627 :=
  OptReplay.advanceRup certDb 61626 [(60516,87), (7342,118), (49957,23), (61625,31), (13940,382), (7291,286), (61623,294), (58877,335), (39095,271), (20475,366), (3253,311), (7324,78), (13950,110), (13981,46), (44883,62), (44270,512)] (by decide +kernel)
private theorem r61627 : OptReplay.Span certDb 61627 61628 :=
  OptReplay.advanceRup certDb 61627 [(25203,331), (56026,347), (7512,378), (45604,283), (44869,299), (20473,363), (61621,259), (568,355), (7267,6), (60516,87), (7328,342), (61626,374), (58873,335), (34628,383), (52770,311), (7324,78), (23408,55), (24172,95), (13940,30), (13981,46), (57247,512)] (by decide +kernel)
private theorem r61628 : OptReplay.Span certDb 61628 61629 :=
  OptReplay.advanceRup certDb 61628 [(568,355), (32340,334), (52770,311), (3751,367), (3808,287), (44712,271), (7339,110), (7278,266), (38601,63), (23805,275), (23563,315), (13961,512)] (by decide +kernel)
private theorem r61629 : OptReplay.Span certDb 61629 61630 :=
  OptReplay.advanceRup certDb 61629 [(50421,367), (57047,512)] (by decide +kernel)
private theorem r61630 : OptReplay.Span certDb 61630 61631 :=
  OptReplay.advanceRup certDb 61630 [(34831,39), (60516,87), (45746,71), (40540,311), (7339,110), (13981,46), (32462,94), (7014,512)] (by decide +kernel)
private theorem r61631 : OptReplay.Span certDb 61631 61632 :=
  OptReplay.advanceRup certDb 61631 [(858,207), (19132,201), (7416,512)] (by decide +kernel)
private theorem r61632 : OptReplay.Span certDb 61632 61633 :=
  OptReplay.advanceRup certDb 61632 [(370,409), (7516,472), (14096,456), (39209,512)] (by decide +kernel)
private theorem r61633 : OptReplay.Span certDb 61633 61634 :=
  OptReplay.advanceRup certDb 61633 [(4216,335), (56408,295), (58720,311), (42171,512)] (by decide +kernel)
private theorem r61634 : OptReplay.Span certDb 61634 61635 :=
  OptReplay.advanceRup certDb 61634 [(55959,11), (55955,115), (56442,75), (13950,110), (7324,78), (42031,512)] (by decide +kernel)
private theorem r61635 : OptReplay.Span certDb 61635 61636 :=
  OptReplay.advanceRup certDb 61635 [(55959,11), (61634,59), (7315,62), (38601,111), (20453,79), (13950,114), (7324,74), (50041,512)] (by decide +kernel)
private theorem r61636 : OptReplay.Span certDb 61636 61637 :=
  OptReplay.advanceRup certDb 61636 [(1124,107), (1206,51), (7339,110), (40357,23), (7286,18), (13961,26), (1211,512)] (by decide +kernel)
private theorem r61637 : OptReplay.Span certDb 61637 61638 :=
  OptReplay.advanceRup certDb 61637 [(7286,18), (1211,27), (1209,51), (13961,512)] (by decide +kernel)
private theorem r61638 : OptReplay.Span certDb 61638 61639 :=
  OptReplay.advanceRup certDb 61638 [(61637,22), (61636,43), (56024,111), (7339,106), (13979,122), (1065,512)] (by decide +kernel)
private theorem r61639 : OptReplay.Span certDb 61639 61640 :=
  OptReplay.advanceRup certDb 61639 [(1206,51), (1074,123), (7312,54), (7345,126), (1089,119), (42005,95), (7342,114), (7333,90), (34528,99), (34519,512)] (by decide +kernel)
private theorem r61640 : OptReplay.Span certDb 61640 61641 :=
  OptReplay.advanceRup certDb 61640 [(27380,393), (26481,449), (7460,264), (7502,320), (28492,512)] (by decide +kernel)
private theorem r61641 : OptReplay.Span certDb 61641 61642 :=
  OptReplay.advanceRup certDb 61641 [(60352,212), (827,245), (866,205), (59749,221), (7438,240), (1249,206), (59046,192), (851,161), (849,209), (7380,164), (49279,248), (5974,173), (43276,198), (54237,512)] (by decide +kernel)
private theorem r61642 : OptReplay.Span certDb 61642 61643 :=
  OptReplay.advanceRup certDb 61642 [(7501,446), (1374,511), (37972,495), (7525,380), (25640,399), (404,285), (7465,268), (7474,276), (3433,512)] (by decide +kernel)
private theorem r61643 : OptReplay.Span certDb 61643 61644 :=
  OptReplay.advanceRup certDb 61643 [(25167,365), (4795,341), (4831,261), (1259,104), (1250,80), (24438,373), (32303,113), (1262,512)] (by decide +kernel)
private theorem r61644 : OptReplay.Span certDb 61644 61645 :=
  OptReplay.advanceRup certDb 61644 [(1250,80), (7494,332), (32634,356), (31877,372), (18308,512)] (by decide +kernel)
private theorem r61645 : OptReplay.Span certDb 61645 61646 :=
  OptReplay.advanceRup certDb 61645 [(31057,381), (602,285), (23525,333), (31962,372), (20433,512)] (by decide +kernel)
private theorem r61646 : OptReplay.Span certDb 61646 61647 :=
  OptReplay.advanceRup certDb 61646 [(1250,80), (56402,265), (544,361), (1259,104), (61644,33), (32279,97), (1238,288), (1256,352), (23594,512)] (by decide +kernel)
private theorem r61647 : OptReplay.Span certDb 61647 61648 :=
  OptReplay.advanceRup certDb 61647 [(56402,265), (544,361), (1238,288), (23594,353), (57127,328), (1256,96), (55883,297), (25346,89), (1241,40), (7295,64), (12627,512)] (by decide +kernel)
private theorem r61648 : OptReplay.Span certDb 61648 61649 :=
  OptReplay.advanceRup certDb 61648 [(1259,104), (21853,17), (27162,41), (19071,368), (18585,121), (16947,512)] (by decide +kernel)
private theorem r61649 : OptReplay.Span certDb 61649 61650 :=
  OptReplay.advanceRup certDb 61649 [(544,361), (1259,104), (25990,301), (31057,381), (38368,309), (56402,265), (25284,293), (602,285), (18308,357), (27303,341), (7456,260), (1250,80), (61646,57), (4832,269), (61647,32), (61648,97), (22138,48), (57470,113), (13090,17), (49441,41), (10098,121), (13091,9), (16947,369), (16460,512)] (by decide +kernel)
private theorem r61650 : OptReplay.Span certDb 61650 61651 :=
  OptReplay.advanceRup certDb 61650 [(283,431), (56304,415), (37746,495), (2983,423), (56336,407), (16790,436), (14101,500), (43684,512)] (by decide +kernel)
private theorem r61651 : OptReplay.Span certDb 61651 61652 :=
  OptReplay.advanceRup certDb 61651 [(33874,421), (46743,389), (36866,404), (59654,469), (48943,476), (56838,403), (61650,455), (7505,452), (31037,501), (57337,411), (31654,443), (21383,512)] (by decide +kernel)
private theorem r61652 : OptReplay.Span certDb 61652 61653 :=
  OptReplay.advanceRup certDb 61652 [(635,343), (755,271), (25388,287), (682,327), (7513,468), (7465,396), (7477,412), (7505,452), (2910,512)] (by decide +kernel)
private theorem r61653 : OptReplay.Span certDb 61653 61654 :=
  OptReplay.advanceRup certDb 61653 [(7286,22), (1087,87), (49957,7), (40102,79), (13944,338), (7324,330), (23673,512)] (by decide +kernel)
private theorem r61654 : OptReplay.Span certDb 61654 61655 :=
  OptReplay.advanceRup certDb 61654 [(1206,43), (1209,19), (7305,298), (7286,274), (60458,512)] (by decide +kernel)
private theorem r61655 : OptReplay.Span certDb 61655 61656 :=
  OptReplay.advanceRup certDb 61655 [(7291,282), (60458,299), (4381,347), (43066,14), (5242,323), (38617,338), (34970,63), (37958,331), (44883,79), (7324,512)] (by decide +kernel)
private theorem r61656 : OptReplay.Span certDb 61656 61657 :=
  OptReplay.advanceRup certDb 61656 [(27696,401), (278,449), (7470,272), (7502,320), (41881,512)] (by decide +kernel)
private theorem r61657 : OptReplay.Span certDb 61657 61658 :=
  OptReplay.advanceRup certDb 61657 [(7518,352), (41462,512)] (by decide +kernel)
private theorem r61658 : OptReplay.Span certDb 61658 61659 :=
  OptReplay.advanceRup certDb 61658 [(25990,317), (7474,512)] (by decide +kernel)
private theorem r61659 : OptReplay.Span certDb 61659 61660 :=
  OptReplay.advanceRup certDb 61659 [(1238,32), (18577,57), (13059,65), (8896,512)] (by decide +kernel)
private theorem r61660 : OptReplay.Span certDb 61660 61661 :=
  OptReplay.advanceRup certDb 61660 [(7508,458), (14096,474), (31772,512)] (by decide +kernel)
private theorem r61661 : OptReplay.Span certDb 61661 61662 :=
  OptReplay.advanceRup certDb 61661 [(23296,457), (32096,409), (61660,512)] (by decide +kernel)
private theorem r61662 : OptReplay.Span certDb 61662 61663 :=
  OptReplay.advanceRup certDb 61662 [(61661,496), (58100,401), (34897,481), (7470,402), (7518,482), (2350,512)] (by decide +kernel)
private theorem r61663 : OptReplay.Span certDb 61663 61664 :=
  OptReplay.advanceRup certDb 61663 [(2336,475), (2350,403), (61632,401), (7470,512)] (by decide +kernel)
private theorem r61664 : OptReplay.Span certDb 61664 61665 :=
  OptReplay.advanceRup certDb 61664 [(462,365), (56316,293), (395,381), (31998,300), (1238,32), (31884,333), (27584,356), (18577,57), (13059,65), (20433,317), (3891,325), (8896,512)] (by decide +kernel)
private theorem r61665 : OptReplay.Span certDb 61665 61666 :=
  OptReplay.advanceRup certDb 61665 [(31366,17), (49441,49), (49440,113), (1232,276), (1262,372), (61664,349), (1253,88), (25346,97), (23265,33), (7294,512)] (by decide +kernel)
private theorem r61666 : OptReplay.Span certDb 61666 61667 :=
  OptReplay.advanceRup certDb 61666 [(1253,88), (57409,113), (25346,97), (34648,17), (1262,372), (1232,276), (3957,293), (31904,284), (1238,32), (28601,48), (24021,512)] (by decide +kernel)
private theorem r61667 : OptReplay.Span certDb 61667 61668 :=
  OptReplay.advanceRup certDb 61667 [(32365,57), (31495,65), (8896,512)] (by decide +kernel)
private theorem r61668 : OptReplay.Span certDb 61668 61669 :=
  OptReplay.advanceRup certDb 61668 [(18574,57), (13062,65), (8896,512)] (by decide +kernel)
private theorem r61669 : OptReplay.Span certDb 61669 61670 :=
  OptReplay.advanceRup certDb 61669 [(132,495), (340,415), (82,503), (1381,511), (26685,486), (57373,512)] (by decide +kernel)
private theorem r61670 : OptReplay.Span certDb 61670 61671 :=
  OptReplay.advanceRup certDb 61670 [(82,503), (2983,463), (32358,512)] (by decide +kernel)
private theorem r61671 : OptReplay.Span certDb 61671 61672 :=
  OptReplay.advanceRup certDb 61671 [(52909,361), (499,289), (4155,313), (31091,273), (1259,364), (1238,292), (1244,316), (4328,269), (3869,373), (8879,512)] (by decide +kernel)
private theorem r61672 : OptReplay.Span certDb 61672 61673 :=
  OptReplay.advanceRup certDb 61672 [(650,339), (671,331), (7510,466), (21868,507), (25639,259), (7524,378), (3494,371), (30253,266), (56794,283), (3553,355), (21388,512)] (by decide +kernel)
private theorem r61673 : OptReplay.Span certDb 61673 61674 :=
  OptReplay.advanceRup certDb 61673 [(21868,507), (25639,259), (7524,378), (25294,339), (21391,458), (34747,475), (19967,403), (7516,346), (7470,274), (46262,266), (3568,512)] (by decide +kernel)
private theorem r61674 : OptReplay.Span certDb 61674 61675 :=
  OptReplay.advanceRup certDb 61674 [(27380,401), (34004,449), (21387,512)] (by decide +kernel)
private theorem r61675 : OptReplay.Span certDb 61675 61676 :=
  OptReplay.advanceRup certDb 61675 [(27380,393), (51991,417), (26702,425), (7478,418), (21397,394), (21391,458), (49155,512)] (by decide +kernel)
private theorem r61676 : OptReplay.Span certDb 61676 61677 :=
  OptReplay.advanceRup certDb 61676 [(724,283), (23648,355), (21388,512)] (by decide +kernel)
private theorem r61677 : OptReplay.Span certDb 61677 61678 :=
  OptReplay.advanceRup certDb 61677 [(2446,489), (23194,512)] (by decide +kernel)
private theorem r61678 : OptReplay.Span certDb 61678 61679 :=
  OptReplay.advanceRup certDb 61678 [(1072,123), (19984,499), (1239,34), (57484,11), (35316,91), (52861,106), (38949,26), (57654,512)] (by decide +kernel)
private theorem r61679 : OptReplay.Span certDb 61679 61680 :=
  OptReplay.advanceRup certDb 61679 [(19984,499), (18000,59), (61678,420), (56108,405), (1233,18), (49005,35), (55959,11), (1101,115), (32670,27), (58028,512)] (by decide +kernel)
private theorem r61680 : OptReplay.Span certDb 61680 61681 :=
  OptReplay.advanceRup certDb 61680 [(7267,2), (7453,388), (48709,19), (60669,512)] (by decide +kernel)
private theorem r61681 : OptReplay.Span certDb 61681 61682 :=
  OptReplay.advanceRup certDb 61681 [(56060,127), (1193,63), (20440,111), (7309,512)] (by decide +kernel)
private theorem r61682 : OptReplay.Span certDb 61682 61683 :=
  OptReplay.advanceRup certDb 61682 [(56646,75), (1233,404), (57345,34), (41778,469), (47164,123), (21322,512)] (by decide +kernel)
private theorem r61683 : OptReplay.Span certDb 61683 61684 :=
  OptReplay.advanceRup certDb 61683 [(61676,307), (58796,363), (23548,267), (52778,355), (58169,315), (7491,330), (21388,282), (7492,378), (56837,512)] (by decide +kernel)
private theorem r61684 : OptReplay.Span certDb 61684 61685 :=
  OptReplay.advanceRup certDb 61684 [(61683,275), (7450,290), (57546,314), (40832,378), (44868,512)] (by decide +kernel)
private theorem r61685 : OptReplay.Span certDb 61685 61686 :=
  OptReplay.advanceRup certDb 61685 [(426,283), (22774,355), (21388,512)] (by decide +kernel)
private theorem r61686 : OptReplay.Span certDb 61686 61687 :=
  OptReplay.advanceRup certDb 61686 [(23921,9), (31457,33), (21848,41), (23730,1), (7264,512)] (by decide +kernel)
private theorem r61687 : OptReplay.Span certDb 61687 61688 :=
  OptReplay.advanceRup certDb 61687 [(23137,339), (25078,457), (7508,330), (3481,379), (7524,504), (57263,258), (66,465), (24397,409), (35701,425), (61,481), (46042,512)] (by decide +kernel)
private theorem r61688 : OptReplay.Span certDb 61688 61689 :=
  OptReplay.advanceRup certDb 61688 [(716,305), (692,321), (27344,451), (443,377), (5283,257), (4109,369), (7522,370), (61687,323), (7502,448), (278,465), (200,481), (33529,417), (33507,409), (7550,432), (25788,425), (56440,457), (21391,338), (46042,259), (7508,330), (48329,314), (480,347), (57091,512)] (by decide +kernel)
private theorem r61689 : OptReplay.Span certDb 61689 61690 :=
  OptReplay.advanceRup certDb 61689 [(7524,378), (49298,275), (23673,512)] (by decide +kernel)
private theorem r61690 : OptReplay.Span certDb 61690 61691 :=
  OptReplay.advanceRup certDb 61690 [(7524,378), (7508,330), (61689,339), (21391,298), (37925,323), (3542,355), (48339,283), (21388,512)] (by decide +kernel)
private theorem r61691 : OptReplay.Span certDb 61691 61692 :=
  OptReplay.advanceRup certDb 61691 [(7524,378), (426,315), (20058,363), (56837,323), (48339,299), (7488,426), (27415,467), (39800,443), (23233,491), (16812,512)] (by decide +kernel)
private theorem r61692 : OptReplay.Span certDb 61692 61693 :=
  OptReplay.advanceRup certDb 61692 [(26790,289), (502,273), (7478,418), (7470,402), (49881,512)] (by decide +kernel)
private theorem r61693 : OptReplay.Span certDb 61693 61694 :=
  OptReplay.advanceRup certDb 61693 [(7478,418), (20028,352), (2927,443), (4109,313), (7500,512)] (by decide +kernel)
private theorem r61694 : OptReplay.Span certDb 61694 61695 :=
  OptReplay.advanceRup certDb 61694 [(31091,305), (38017,337), (7489,296), (25293,281), (4109,353), (47652,512)] (by decide +kernel)
private theorem r61695 : OptReplay.Span certDb 61695 61696 :=
  OptReplay.advanceRup certDb 61695 [(1372,463), (49405,512)] (by decide +kernel)
private theorem r61696 : OptReplay.Span certDb 61696 61697 :=
  OptReplay.advanceRup certDb 61696 [(56815,39), (38601,512)] (by decide +kernel)
private theorem r61697 : OptReplay.Span certDb 61697 61698 :=
  OptReplay.advanceRup certDb 61697 [(54499,15), (1135,7), (25084,512)] (by decide +kernel)
private theorem r61698 : OptReplay.Span certDb 61698 61699 :=
  OptReplay.advanceRup certDb 61698 [(4314,261), (516,325), (25167,277), (4972,341), (7455,512)] (by decide +kernel)
private theorem r61699 : OptReplay.Span certDb 61699 61700 :=
  OptReplay.advanceRup certDb 61699 [(516,325), (61698,317), (1244,312), (8896,344), (18934,297), (56925,512)] (by decide +kernel)
private theorem r61700 : OptReplay.Span certDb 61700 61701 :=
  OptReplay.advanceRup certDb 61700 [(24221,421), (48897,512)] (by decide +kernel)
private theorem r61701 : OptReplay.Span certDb 61701 61702 :=
  OptReplay.advanceRup certDb 61701 [(32047,380), (27496,324), (3426,512)] (by decide +kernel)
private theorem r61702 : OptReplay.Span certDb 61702 61703 :=
  OptReplay.advanceRup certDb 61702 [(24189,333), (25675,309), (7494,512)] (by decide +kernel)
private theorem r61703 : OptReplay.Span certDb 61703 61704 :=
  OptReplay.advanceRup certDb 61703 [(46560,95), (1224,23), (56099,71), (54499,119), (29335,7), (55984,127), (7267,258), (7345,378), (59142,512)] (by decide +kernel)
private theorem r61704 : OptReplay.Span certDb 61704 61705 :=
  OptReplay.advanceRup certDb 61704 [(36206,7), (7267,258), (59095,339), (58913,102), (7328,86), (56062,71), (55789,23), (59142,512)] (by decide +kernel)
private theorem r61705 : OptReplay.Span certDb 61705 61706 :=
  OptReplay.advanceRup certDb 61705 [(7267,258), (50068,39), (59097,339), (7296,290), (52772,299), (23561,283), (61621,323), (52204,275), (13939,512)] (by decide +kernel)
private theorem r61706 : OptReplay.Span certDb 61706 61707 :=
  OptReplay.advanceRup certDb 61706 [(46560,95), (61703,31), (61704,379), (7345,126), (36206,7), (7267,258), (38794,87), (56330,38), (42033,103), (27739,363), (7328,338), (56458,283), (653,275), (13940,354), (7463,370), (56278,512)] (by decide +kernel)
private theorem r61707 : OptReplay.Span certDb 61707 61708 :=
  OptReplay.advanceRup certDb 61707 [(61703,31), (46560,95), (36206,7), (7267,258), (61704,379), (7345,126), (61706,23), (50068,39), (61705,70), (7296,290), (47681,103), (34439,87), (52772,299), (572,355), (27756,363), (7328,338), (30144,283), (13940,512)] (by decide +kernel)
private theorem r61708 : OptReplay.Span certDb 61708 61709 :=
  OptReplay.advanceRup certDb 61708 [(1090,39), (7296,290), (50480,23), (46560,95), (7345,126), (1048,87), (60594,47), (31849,7), (61705,70), (7328,338), (7267,258), (56932,79), (56168,331), (7324,512)] (by decide +kernel)
private theorem r61709 : OptReplay.Span certDb 61709 61710 :=
  OptReplay.advanceRup certDb 61709 [(45746,7), (48877,103), (7267,258), (58913,512)] (by decide +kernel)
private theorem r61710 : OptReplay.Span certDb 61710 61711 :=
  OptReplay.advanceRup certDb 61710 [(7296,290), (46560,95), (61621,323), (27731,347), (3604,315), (16595,512)] (by decide +kernel)
private theorem r61711 : OptReplay.Span certDb 61711 61712 :=
  OptReplay.advanceRup certDb 61711 [(6774,83), (1118,67), (61703,31), (61707,118), (1090,39), (50480,23), (7296,290), (61708,378), (31874,274), (56228,330), (61709,71), (61710,259), (7267,6), (60516,87), (56123,103), (7328,338), (38665,355), (37958,283), (13940,512)] (by decide +kernel)
private theorem r61712 : OptReplay.Span certDb 61712 61713 :=
  OptReplay.advanceRup certDb 61712 [(60516,87), (45746,71), (7328,338), (27760,363), (58779,275), (3584,283), (43089,38), (13939,322), (55956,103), (34831,31), (3537,355), (13940,512)] (by decide +kernel)
private theorem r61713 : OptReplay.Span certDb 61713 61714 :=
  OptReplay.advanceRup certDb 61713 [(31628,106), (56065,512)] (by decide +kernel)
private theorem r61714 : OptReplay.Span certDb 61714 61715 :=
  OptReplay.advanceRup certDb 61714 [(49957,23), (61712,512)] (by decide +kernel)
private theorem r61715 : OptReplay.Span certDb 61715 61716 :=
  OptReplay.advanceRup certDb 61715 [(61714,7), (7267,258), (3594,331), (424,339), (7324,78), (7328,86), (37002,512)] (by decide +kernel)
private theorem r61716 : OptReplay.Span certDb 61716 61717 :=
  OptReplay.advanceRup certDb 61716 [(61715,379), (7345,126), (61708,15), (1048,87), (56041,39), (48139,23), (1047,95), (51036,71), (7328,338), (7296,290), (57078,6), (38303,323), (5009,331), (38665,355), (27760,363), (7504,512)] (by decide +kernel)
private theorem r61717 : OptReplay.Span certDb 61717 61718 :=
  OptReplay.advanceRup certDb 61717 [(33529,449), (32157,473), (7502,320), (7516,344), (32268,512)] (by decide +kernel)
private theorem r61718 : OptReplay.Span certDb 61718 61719 :=
  OptReplay.advanceRup certDb 61718 [(27344,451), (55972,321), (438,337), (56390,265), (431,369), (7502,448), (34893,512)] (by decide +kernel)
private theorem r61719 : OptReplay.Span certDb 61719 61720 :=
  OptReplay.advanceRup certDb 61719 [(49401,23), (61712,512)] (by decide +kernel)
private theorem r61720 : OptReplay.Span certDb 61720 61721 :=
  OptReplay.advanceRup certDb 61720 [(61716,119), (61719,7), (7267,258), (53606,306), (50380,322), (424,339), (49160,94), (7328,86), (1145,512)] (by decide +kernel)
private theorem r61721 : OptReplay.Span certDb 61721 61722 :=
  OptReplay.advanceRup certDb 61721 [(61720,79), (7324,330), (3573,339), (3594,259), (7328,86), (7267,6), (60516,512)] (by decide +kernel)
private theorem r61722 : OptReplay.Span certDb 61722 61723 :=
  OptReplay.advanceRup certDb 61722 [(61721,267), (7278,14), (46560,95), (61711,107), (61703,31), (61707,118), (56698,23), (61709,71), (1090,39), (1080,111), (7296,290), (7300,62), (7339,362), (31874,274), (6565,47), (417,299), (44269,355), (3529,259), (35846,339), (58801,6), (38617,283), (58791,512)] (by decide +kernel)
private theorem r61723 : OptReplay.Span certDb 61723 61724 :=
  OptReplay.advanceRup certDb 61723 [(7278,14), (61708,119), (61707,512)] (by decide +kernel)
private theorem r61724 : OptReplay.Span certDb 61724 61725 :=
  OptReplay.advanceRup certDb 61724 [(27344,451), (61557,427), (26027,473), (7516,344), (61718,377), (29415,449), (7524,504), (7502,320), (39227,433), (31210,305), (21379,512)] (by decide +kernel)
private theorem r61725 : OptReplay.Span certDb 61725 61726 :=
  OptReplay.advanceRup certDb 61725 [(27344,451), (61557,427), (7516,344), (61718,377), (618,321), (26033,257), (616,337), (7524,504), (7502,448), (7448,272), (41573,489), (26481,401), (24467,512)] (by decide +kernel)
private theorem r61726 : OptReplay.Span certDb 61726 61727 :=
  OptReplay.advanceRup certDb 61726 [(26481,401), (33529,417), (2112,497), (35905,409), (7470,272), (7522,368), (33571,345), (14096,264), (502,512)] (by decide +kernel)
private theorem r61727 : OptReplay.Span certDb 61727 61728 :=
  OptReplay.advanceRup certDb 61727 [(56275,453), (23334,493), (93,469), (180,485), (53796,512)] (by decide +kernel)
private theorem r61728 : OptReplay.Span certDb 61728 61729 :=
  OptReplay.advanceRup certDb 61728 [(48928,444), (49289,477), (27344,451), (61557,427), (52913,42), (7567,490), (21384,418), (41460,395), (60772,405), (55978,429), (61727,443), (58047,402), (32663,512)] (by decide +kernel)
private theorem r61729 : OptReplay.Span certDb 61729 61730 :=
  OptReplay.advanceRup certDb 61729 [(37179,402), (57680,512)] (by decide +kernel)
private theorem r61730 : OptReplay.Span certDb 61730 61731 :=
  OptReplay.advanceRup certDb 61730 [(24102,23), (23457,119), (7286,274), (13971,290), (42143,512)] (by decide +kernel)
private theorem r61731 : OptReplay.Span certDb 61731 61732 :=
  OptReplay.advanceRup certDb 61731 [(27344,451), (21381,466), (27415,427), (26481,401), (2842,393), (2112,497), (19378,425), (7470,272), (7522,368), (7488,296), (34719,512)] (by decide +kernel)
private theorem r61732 : OptReplay.Span certDb 61732 61733 :=
  OptReplay.advanceRup certDb 61732 [(27344,451), (7522,496), (34893,264), (58050,312), (56149,337), (56402,512)] (by decide +kernel)
private theorem r61733 : OptReplay.Span certDb 61733 61734 :=
  OptReplay.advanceRup certDb 61733 [(23618,354), (4029,331), (4011,259), (7324,78), (7267,6), (49401,512)] (by decide +kernel)
private theorem r61734 : OptReplay.Span certDb 61734 61735 :=
  OptReplay.advanceRup certDb 61734 [(46560,95), (56006,39), (33951,31), (25129,7), (59699,23), (46436,87), (60612,103), (7286,274), (7336,354), (22544,512)] (by decide +kernel)
private theorem r61735 : OptReplay.Span certDb 61735 61736 :=
  OptReplay.advanceRup certDb 61735 [(57484,43), (38415,107), (48762,512)] (by decide +kernel)
private theorem r61736 : OptReplay.Span certDb 61736 61737 :=
  OptReplay.advanceRup certDb 61736 [(43107,83), (44651,123), (57582,512)] (by decide +kernel)
private theorem r61737 : OptReplay.Span certDb 61737 61738 :=
  OptReplay.advanceRup certDb 61737 [(1254,474), (8880,410), (47039,512)] (by decide +kernel)
private theorem r61738 : OptReplay.Span certDb 61738 61739 :=
  OptReplay.advanceRup certDb 61738 [(6910,39), (59699,512)] (by decide +kernel)
private theorem r61739 : OptReplay.Span certDb 61739 61740 :=
  OptReplay.advanceRup certDb 61739 [(657,273), (5053,297), (5054,265), (56241,369), (52808,489), (45530,512)] (by decide +kernel)
private theorem r61740 : OptReplay.Span certDb 61740 61741 :=
  OptReplay.advanceRup certDb 61740 [(7339,110), (13983,126), (56020,512)] (by decide +kernel)
private theorem r61741 : OptReplay.Span certDb 61741 61742 :=
  OptReplay.advanceRup certDb 61741 [(55958,11), (1182,83), (51125,122), (58923,512)] (by decide +kernel)
private theorem r61742 : OptReplay.Span certDb 61742 61743 :=
  OptReplay.advanceRup certDb 61742 [(36870,459), (46595,395), (56280,411), (100,491), (46308,467), (21382,482), (7541,474), (1236,26), (47643,43), (1251,82), (28387,122), (53899,512)] (by decide +kernel)
private theorem r61743 : OptReplay.Span certDb 61743 61744 :=
  OptReplay.advanceRup certDb 61743 [(7516,344), (14110,312), (4120,369), (20216,512)] (by decide +kernel)
private theorem r61744 : OptReplay.Span certDb 61744 61745 :=
  OptReplay.advanceRup certDb 61744 [(44151,482), (31609,123), (33875,82), (23629,512)] (by decide +kernel)
private theorem r61745 : OptReplay.Span certDb 61745 61746 :=
  OptReplay.advanceRup certDb 61745 [(48928,444), (57680,459), (60912,507), (45723,451), (7571,466), (61728,482), (56424,512)] (by decide +kernel)
private theorem r61746 : OptReplay.Span certDb 61746 61747 :=
  OptReplay.advanceRup certDb 61746 [(53795,490), (2366,512)] (by decide +kernel)
private theorem r61747 : OptReplay.Span certDb 61747 61748 :=
  OptReplay.advanceRup certDb 61747 [(31609,123), (56224,421), (24452,35), (25150,11), (26675,107), (55942,83), (49126,42), (1239,418), (56283,90), (48344,427), (21322,459), (61562,395), (61744,512)] (by decide +kernel)
private theorem r61748 : OptReplay.Span certDb 61748 61749 :=
  OptReplay.advanceRup certDb 61748 [(678,329), (40616,305), (21391,512)] (by decide +kernel)
private theorem r61749 : OptReplay.Span certDb 61749 61750 :=
  OptReplay.advanceRup certDb 61749 [(7524,504), (42724,489), (23415,512)] (by decide +kernel)
private theorem r61750 : OptReplay.Span certDb 61750 61751 :=
  OptReplay.advanceRup certDb 61750 [(56549,417), (25231,505), (7478,288), (7524,376), (3726,512)] (by decide +kernel)
private theorem r61751 : OptReplay.Span certDb 61751 61752 :=
  OptReplay.advanceRup certDb 61751 [(93,469), (55978,429), (288,413), (180,485), (24452,35), (53427,397), (43684,405), (45723,451), (31258,477), (56224,421), (1239,418), (53814,90), (48928,444), (60912,507), (50221,493), (61742,499), (61745,474), (50191,512)] (by decide +kernel)
private theorem r61752 : OptReplay.Span certDb 61752 61753 :=
  OptReplay.advanceRup certDb 61752 [(12207,113), (13847,33), (13834,49), (22828,97), (7294,512)] (by decide +kernel)
private theorem r61753 : OptReplay.Span certDb 61753 61754 :=
  OptReplay.advanceRup certDb 61753 [(57117,416), (337,512)] (by decide +kernel)
private theorem r61754 : OptReplay.Span certDb 61754 61755 :=
  OptReplay.advanceRup certDb 61754 [(42620,417), (21379,432), (33818,504), (1638,497), (59676,401), (7522,368), (21390,352), (33571,345), (7470,272), (27376,512)] (by decide +kernel)
private theorem r61755 : OptReplay.Span certDb 61755 61756 :=
  OptReplay.advanceRup certDb 61755 [(678,281), (39847,305), (7476,408), (21379,432), (45127,449), (56638,505), (56407,512)] (by decide +kernel)
private theorem r61756 : OptReplay.Span certDb 61756 61757 :=
  OptReplay.advanceRup certDb 61756 [(50892,321), (37518,376), (56876,512)] (by decide +kernel)
private theorem r61757 : OptReplay.Span certDb 61757 61758 :=
  OptReplay.advanceRup certDb 61757 [(61756,304), (56074,361), (40616,337), (7520,488), (7510,464), (35658,512)] (by decide +kernel)
private theorem r61758 : OptReplay.Span certDb 61758 61759 :=
  OptReplay.advanceRup certDb 61758 [(61757,281), (7476,408), (45127,449), (56407,504), (38893,512)] (by decide +kernel)
private theorem r61759 : OptReplay.Span certDb 61759 61760 :=
  OptReplay.advanceRup certDb 61759 [(10566,97), (10941,33), (10930,49), (9656,113), (7294,512)] (by decide +kernel)
private theorem r61760 : OptReplay.Span certDb 61760 61761 :=
  OptReplay.advanceRup certDb 61760 [(60912,507), (180,485), (56224,421), (31258,477), (50221,493), (288,413), (93,469), (56275,453), (55978,429), (43684,405), (24026,115), (31609,123), (61747,19), (1233,402), (57680,459), (61742,499), (57582,82), (38742,26), (60603,442), (27307,91), (41936,11), (23043,512)] (by decide +kernel)
private theorem r61761 : OptReplay.Span certDb 61761 61762 :=
  OptReplay.advanceRup certDb 61761 [(57601,459), (47646,483), (26540,512)] (by decide +kernel)
private theorem r61762 : OptReplay.Span certDb 61762 61763 :=
  OptReplay.advanceRup certDb 61762 [(61621,291), (649,339), (56371,331), (7296,38), (7328,86), (7324,78), (6878,103), (38550,512)] (by decide +kernel)
private theorem r61763 : OptReplay.Span certDb 61763 61764 :=
  OptReplay.advanceRup certDb 61763 [(200,449), (56147,425), (7408,192), (7390,168), (34925,512)] (by decide +kernel)
private theorem r61764 : OptReplay.Span certDb 61764 61765 :=
  OptReplay.advanceRup certDb 61764 [(883,145), (882,185), (41281,512)] (by decide +kernel)
private theorem r61765 : OptReplay.Span certDb 61765 61766 :=
  OptReplay.advanceRup certDb 61765 [(662,273), (51142,401), (7470,512)] (by decide +kernel)
private theorem r61766 : OptReplay.Span certDb 61766 61767 :=
  OptReplay.advanceRup certDb 61766 [(58099,193), (39807,512)] (by decide +kernel)
private theorem r61767 : OptReplay.Span certDb 61767 61768 :=
  OptReplay.advanceRup certDb 61767 [(34892,321), (21890,297), (753,273), (446,377), (45027,401), (7470,512)] (by decide +kernel)
private theorem r61768 : OptReplay.Span certDb 61768 61769 :=
  OptReplay.advanceRup certDb 61768 [(7442,248), (44779,145), (46813,201), (7369,400), (57294,161), (51991,417), (7380,512)] (by decide +kernel)
private theorem r61769 : OptReplay.Span certDb 61769 61770 :=
  OptReplay.advanceRup certDb 61769 [(43175,376), (61,481), (56034,353), (7518,512)] (by decide +kernel)
private theorem r61770 : OptReplay.Span certDb 61770 61771 :=
  OptReplay.advanceRup certDb 61770 [(972,177), (53495,161), (41271,304), (7381,288), (60457,360), (56816,512)] (by decide +kernel)
private theorem r61771 : OptReplay.Span certDb 61771 61772 :=
  OptReplay.advanceRup certDb 61771 [(26552,377), (661,297), (61765,449), (7488,424), (30569,473), (40589,512)] (by decide +kernel)
private theorem r61772 : OptReplay.Span certDb 61772 61773 :=
  OptReplay.advanceRup certDb 61772 [(47582,91), (1192,11), (61737,512)] (by decide +kernel)
private theorem r61773 : OptReplay.Span certDb 61773 61774 :=
  OptReplay.advanceRup certDb 61773 [(690,275), (569,355), (7286,22), (7336,102), (41797,119), (35813,87), (28826,512)] (by decide +kernel)
private theorem r61774 : OptReplay.Span certDb 61774 61775 :=
  OptReplay.advanceRup certDb 61774 [(57271,86), (44248,31), (13971,38), (34844,512)] (by decide +kernel)
private theorem r61775 : OptReplay.Span certDb 61775 61776 :=
  OptReplay.advanceRup certDb 61775 [(572,355), (7336,102), (61621,323), (45535,283), (4399,363), (37923,307), (13987,110), (44587,55), (37795,31), (13959,512)] (by decide +kernel)
private theorem r61776 : OptReplay.Span certDb 61776 61777 :=
  OptReplay.advanceRup certDb 61776 [(13959,282), (7312,50), (25076,267), (61735,11), (7278,512)] (by decide +kernel)
private theorem r61777 : OptReplay.Span certDb 61777 61778 :=
  OptReplay.advanceRup certDb 61777 [(46573,55), (56123,15), (34721,127), (56039,95), (1135,31), (1106,111), (61776,306), (5238,323), (4420,363), (34365,512)] (by decide +kernel)
private theorem r61778 : OptReplay.Span certDb 61778 61779 :=
  OptReplay.advanceRup certDb 61778 [(45723,451), (61735,11), (61736,91), (61737,512)] (by decide +kernel)
private theorem r61779 : OptReplay.Span certDb 61779 61780 :=
  OptReplay.advanceRup certDb 61779 [(23648,298), (20394,512)] (by decide +kernel)
private theorem r61780 : OptReplay.Span certDb 61780 61781 :=
  OptReplay.advanceRup certDb 61780 [(446,377), (661,297), (5061,313), (49274,369), (5065,305), (49931,329), (7490,360), (7522,496), (7508,456), (50056,401), (59400,512)] (by decide +kernel)
private theorem r61781 : OptReplay.Span certDb 61781 61782 :=
  OptReplay.advanceRup certDb 61781 [(34378,392), (22418,432), (7510,464), (45170,320), (31086,401), (47649,457), (56197,441), (47032,512)] (by decide +kernel)
private theorem r61782 : OptReplay.Span certDb 61782 61783 :=
  OptReplay.advanceRup certDb 61782 [(3597,379), (7524,376), (58337,432), (446,281), (56407,409), (7476,512)] (by decide +kernel)
private theorem r61783 : OptReplay.Span certDb 61783 61784 :=
  OptReplay.advanceRup certDb 61783 [(446,281), (35985,305), (26552,337), (7476,408), (21379,432), (7510,464), (2971,512)] (by decide +kernel)
private theorem r61784 : OptReplay.Span certDb 61784 61785 :=
  OptReplay.advanceRup certDb 61784 [(7476,408), (45187,512)] (by decide +kernel)
private theorem r61785 : OptReplay.Span certDb 61785 61786 :=
  OptReplay.advanceRup certDb 61785 [(61781,336), (61780,512)] (by decide +kernel)
private theorem r61786 : OptReplay.Span certDb 61786 61787 :=
  OptReplay.advanceRup certDb 61786 [(49253,265), (7460,392), (61783,377), (61784,280), (61785,449), (25231,489), (7527,464), (7520,360), (47649,457), (56501,329), (7508,512)] (by decide +kernel)
private theorem r61787 : OptReplay.Span certDb 61787 61788 :=
  OptReplay.advanceRup certDb 61787 [(23548,267), (58522,401), (58169,315), (49426,363), (3597,379), (24629,339), (49253,265), (7460,392), (61782,504), (60507,425), (61783,377), (61784,280), (61786,384), (66,465), (28493,448), (7510,336), (33731,457), (38852,497), (54903,512)] (by decide +kernel)
private theorem r61788 : OptReplay.Span certDb 61788 61789 :=
  OptReplay.advanceRup certDb 61788 [(27217,463), (22817,512)] (by decide +kernel)
private theorem r61789 : OptReplay.Span certDb 61789 61790 :=
  OptReplay.advanceRup certDb 61789 [(2228,495), (21739,512)] (by decide +kernel)
private theorem r61790 : OptReplay.Span certDb 61790 61791 :=
  OptReplay.advanceRup certDb 61790 [(299,447), (7499,436), (7549,414), (56068,509), (1382,511), (7525,512)] (by decide +kernel)
private theorem r61791 : OptReplay.Span certDb 61791 61792 :=
  OptReplay.advanceRup certDb 61791 [(40120,413), (7477,284), (31810,381), (37727,301), (7493,428), (1949,501), (7523,372), (57124,365), (34638,512)] (by decide +kernel)
private theorem r61792 : OptReplay.Span certDb 61792 61793 :=
  OptReplay.advanceRup certDb 61792 [(49966,317), (26835,292), (56356,512)] (by decide +kernel)
private theorem r61793 : OptReplay.Span certDb 61793 61794 :=
  OptReplay.advanceRup certDb 61793 [(26247,460), (1401,509), (43684,512)] (by decide +kernel)
private theorem r61794 : OptReplay.Span certDb 61794 61795 :=
  OptReplay.advanceRup certDb 61794 [(56595,284), (4340,512)] (by decide +kernel)
private theorem r61795 : OptReplay.Span certDb 61795 61796 :=
  OptReplay.advanceRup certDb 61795 [(38967,351), (509,327), (56818,295), (511,319), (7487,512)] (by decide +kernel)
private theorem r61796 : OptReplay.Span certDb 61796 61797 :=
  OptReplay.advanceRup certDb 61796 [(56068,509), (321,445), (38332,412), (27574,512)] (by decide +kernel)
private theorem r61797 : OptReplay.Span certDb 61797 61798 :=
  OptReplay.advanceRup certDb 61797 [(1088,119), (41848,30), (42188,512)] (by decide +kernel)
private theorem r61798 : OptReplay.Span certDb 61798 61799 :=
  OptReplay.advanceRup certDb 61798 [(56006,15), (1168,79), (61797,71), (27462,23), (56098,207), (1201,63), (1088,119), (1212,47), (1132,103), (54504,150), (56005,7), (42406,95), (36157,127), (33367,247), (49275,255), (50442,215), (7425,222), (54400,230), (1249,204), (856,239), (56133,191), (42832,512)] (by decide +kernel)
private theorem r61799 : OptReplay.Span certDb 61799 61800 :=
  OptReplay.advanceRup certDb 61799 [(61797,71), (1168,79), (7319,322), (690,259), (49438,355), (53156,299), (29858,266), (13985,330), (56173,512)] (by decide +kernel)
private theorem r61800 : OptReplay.Span certDb 61800 61801 :=
  OptReplay.advanceRup certDb 61800 [(44120,259), (41787,378), (56173,267), (22752,322), (49317,512)] (by decide +kernel)
private theorem r61801 : OptReplay.Span certDb 61801 61802 :=
  OptReplay.advanceRup certDb 61801 [(1234,150), (33120,221), (44671,173), (33176,181), (21632,167), (50319,512)] (by decide +kernel)
private theorem r61802 : OptReplay.Span certDb 61802 61803 :=
  OptReplay.advanceRup certDb 61802 [(1258,230), (33748,188), (61801,246), (39829,172), (33448,512)] (by decide +kernel)
private theorem r61803 : OptReplay.Span certDb 61803 61804 :=
  OptReplay.advanceRup certDb 61803 [(1264,246), (48443,212), (33126,512)] (by decide +kernel)
private theorem r61804 : OptReplay.Span certDb 61804 61805 :=
  OptReplay.advanceRup certDb 61804 [(60516,7), (20453,63), (37002,119), (1234,150), (61803,244), (49959,143), (56031,103), (1258,230), (33748,188), (52308,253), (61802,223), (7368,158), (34070,512)] (by decide +kernel)
private theorem r61805 : OptReplay.Span certDb 61805 61806 :=
  OptReplay.advanceRup certDb 61805 [(1234,150), (37002,119), (60516,7), (20453,63), (61803,244), (61804,228), (56106,253), (897,197), (37368,165), (899,157), (5660,213), (33109,221), (7354,132), (56454,173), (50033,140), (56117,512)] (by decide +kernel)
private theorem r61806 : OptReplay.Span certDb 61806 61807 :=
  OptReplay.advanceRup certDb 61806 [(49959,143), (814,239), (44857,191), (56084,159), (5581,199), (48584,280), (7405,312), (5061,512)] (by decide +kernel)
private theorem r61807 : OptReplay.Span certDb 61807 61808 :=
  OptReplay.advanceRup certDb 61807 [(970,129), (969,145), (41299,256), (7369,400), (58506,512)] (by decide +kernel)
private theorem r61808 : OptReplay.Span certDb 61808 61809 :=
  OptReplay.advanceRup certDb 61808 [(54400,230), (856,239), (56884,159), (56133,191), (52194,512)] (by decide +kernel)
private theorem r61809 : OptReplay.Span certDb 61809 61810 :=
  OptReplay.advanceRup certDb 61809 [(61808,246), (5604,512)] (by decide +kernel)
private theorem r61810 : OptReplay.Span certDb 61810 61811 :=
  OptReplay.advanceRup certDb 61810 [(52631,215), (1234,150), (861,239), (988,191), (61809,223), (1246,188), (1255,220), (56105,253), (931,197), (33923,245), (58610,213), (8889,172), (7354,132), (53195,512)] (by decide +kernel)
private theorem r61811 : OptReplay.Span certDb 61811 61812 :=
  OptReplay.advanceRup certDb 61811 [(60516,7), (7267,2), (37808,67), (21536,11), (7319,70), (7278,14), (38791,512)] (by decide +kernel)
private theorem r61812 : OptReplay.Span certDb 61812 61813 :=
  OptReplay.advanceRup certDb 61812 [(46560,95), (58791,382), (25741,39), (7333,350), (13973,318), (25949,512)] (by decide +kernel)
private theorem r61813 : OptReplay.Span certDb 61813 61814 :=
  OptReplay.advanceRup certDb 61813 [(4869,347), (53156,299), (724,283), (7333,350), (36206,118), (25949,319), (56847,271), (384,343), (56433,62), (47545,38), (48540,47), (58808,303), (7305,512)] (by decide +kernel)
private theorem r61814 : OptReplay.Span certDb 61814 61815 :=
  OptReplay.advanceRup certDb 61814 [(724,283), (49438,355), (7452,378), (53156,299), (29858,266), (5238,291), (486,371), (61813,94), (38304,39), (56039,103), (7336,358), (56072,375), (7342,118), (49957,23), (6531,47), (7305,302), (37343,271), (16546,294), (3295,351), (23541,512)] (by decide +kernel)
private theorem r61815 : OptReplay.Span certDb 61815 61816 :=
  OptReplay.advanceRup certDb 61815 [(724,283), (38484,127), (486,371), (56039,103), (35841,30), (7336,358), (7014,47), (37284,119), (55989,63), (31823,302), (7342,374), (7315,318), (3783,512)] (by decide +kernel)
private theorem r61816 : OptReplay.Span certDb 61816 61817 :=
  OptReplay.advanceRup certDb 61816 [(13973,318), (16546,294), (590,512)] (by decide +kernel)
private theorem r61817 : OptReplay.Span certDb 61817 61818 :=
  OptReplay.advanceRup certDb 61817 [(60516,87), (37054,103), (34831,31), (35841,512)] (by decide +kernel)
private theorem r61818 : OptReplay.Span certDb 61818 61819 :=
  OptReplay.advanceRup certDb 61818 [(7333,350), (7305,302), (61816,270), (58790,512)] (by decide +kernel)
private theorem r61819 : OptReplay.Span certDb 61819 61820 :=
  OptReplay.advanceRup certDb 61819 [(42993,123), (1181,43), (1100,115), (1177,75), (1182,19), (43107,91), (60516,87), (53156,299), (29858,266), (46256,315), (58796,363), (4869,347), (49438,355), (5238,291), (724,283), (486,371), (651,339), (57097,106), (1208,59), (49157,99), (38415,11), (61812,15), (61814,383), (38484,127), (61815,95), (56058,78), (36206,118), (42552,23), (43594,55), (61817,39), (61818,46), (57247,31), (56329,103), (13940,512)] (by decide +kernel)
private theorem r61820 : OptReplay.Span certDb 61820 61821 :=
  OptReplay.advanceRup certDb 61820 [(49438,355), (724,283), (38484,127), (53156,299), (58796,363), (4869,347), (5238,291), (7333,350), (56058,78), (36206,118), (42552,23), (59023,111), (43594,55), (61817,39), (7339,366), (7296,294), (54004,311), (32022,342), (4200,303), (7305,46), (57247,31), (56329,103), (13940,512)] (by decide +kernel)
private theorem r61821 : OptReplay.Span certDb 61821 61822 :=
  OptReplay.advanceRup certDb 61821 [(60516,87), (53156,299), (58796,363), (5238,291), (61800,331), (49438,355), (724,283), (38484,127), (61820,94), (56039,103), (35841,30), (26036,110), (1148,79), (31823,302), (25996,366), (7324,334), (55963,512)] (by decide +kernel)
private theorem r61822 : OptReplay.Span certDb 61822 61823 :=
  OptReplay.advanceRup certDb 61822 [(60516,87), (7014,47), (26036,110), (1148,79), (7305,302), (25996,366), (7324,334), (55963,512)] (by decide +kernel)
private theorem r61823 : OptReplay.Span certDb 61823 61824 :=
  OptReplay.advanceRup certDb 61823 [(61800,331), (724,283), (486,371), (38304,39), (7296,294), (61822,31), (7291,286), (40455,375), (3341,303), (33723,351), (7342,118), (24539,512)] (by decide +kernel)
private theorem r61824 : OptReplay.Span certDb 61824 61825 :=
  OptReplay.advanceRup certDb 61824 [(60516,87), (53156,299), (29858,266), (46256,315), (58796,363), (724,283), (49438,355), (7452,378), (4869,347), (5238,291), (43107,91), (1177,75), (1100,115), (1181,43), (42993,123), (61819,27), (7280,10), (38415,107), (43352,35), (61821,382), (61823,95), (7333,350), (36206,118), (33723,287), (18225,367), (56433,62), (7291,30), (7339,110), (61696,512)] (by decide +kernel)
private theorem r61825 : OptReplay.Span certDb 61825 61826 :=
  OptReplay.advanceRup certDb 61825 [(1135,103), (34916,111), (7336,358), (7339,366), (4174,512)] (by decide +kernel)
private theorem r61826 : OptReplay.Span certDb 61826 61827 :=
  OptReplay.advanceRup certDb 61826 [(51122,122), (38415,107), (43352,35), (54436,91), (41855,99), (21536,3), (39795,27), (7333,350), (58663,383), (61825,31), (7291,286), (4756,263), (4508,359), (44128,279), (7336,102), (26605,303), (56089,47), (7305,512)] (by decide +kernel)
private theorem r61827 : OptReplay.Span certDb 61827 61828 :=
  OptReplay.advanceRup certDb 61827 [(56123,15), (56089,47), (23547,111), (7305,302), (7339,366), (4200,512)] (by decide +kernel)
private theorem r61828 : OptReplay.Span certDb 61828 61829 :=
  OptReplay.advanceRup certDb 61828 [(1190,75), (37271,512)] (by decide +kernel)
private theorem r61829 : OptReplay.Span certDb 61829 61830 :=
  OptReplay.advanceRup certDb 61829 [(60516,87), (43352,35), (7328,342), (41855,99), (61826,94), (38304,39), (56039,103), (7296,294), (7336,358), (4521,335), (4508,351), (7324,78), (23541,303), (49401,23), (49647,47), (7305,512)] (by decide +kernel)
private theorem r61830 : OptReplay.Span certDb 61830 61831 :=
  OptReplay.advanceRup certDb 61830 [(7305,46), (24539,119), (55951,23), (7342,374), (23484,79), (3807,335), (7324,512)] (by decide +kernel)
private theorem r61831 : OptReplay.Span certDb 61831 61832 :=
  OptReplay.advanceRup certDb 61831 [(24342,263), (56036,383), (13940,512)] (by decide +kernel)
private theorem r61832 : OptReplay.Span certDb 61832 61833 :=
  OptReplay.advanceRup certDb 61832 [(56039,103), (61831,303), (7305,46), (61830,350), (6531,119), (49969,375), (7342,512)] (by decide +kernel)
private theorem r61833 : OptReplay.Span certDb 61833 61834 :=
  OptReplay.advanceRup certDb 61833 [(51163,67), (1100,115), (1182,19), (451,359), (457,311), (7336,98), (38400,10), (49157,27), (38415,107), (7291,286), (55887,383), (46588,327), (32022,367), (13985,512)] (by decide +kernel)
private theorem r61834 : OptReplay.Span certDb 61834 61835 :=
  OptReplay.advanceRup certDb 61834 [(56039,103), (38304,39), (1100,115), (43107,91), (7305,46), (24539,119), (55951,23), (7014,31), (7342,374), (23484,79), (7324,334), (61833,295), (7296,34), (1141,99), (43352,11), (7336,358), (13952,270), (46466,263), (28561,512)] (by decide +kernel)
private theorem r61835 : OptReplay.Span certDb 61835 61836 :=
  OptReplay.advanceRup certDb 61835 [(4869,347), (43107,91), (7333,94), (56039,103), (690,259), (29858,266), (46256,315), (58796,363), (42993,123), (51163,67), (1100,115), (55859,3), (7270,26), (7336,358), (1208,59), (24336,263), (41916,311), (61815,382), (61824,326), (36699,512)] (by decide +kernel)
private theorem r61836 : OptReplay.Span certDb 61836 61837 :=
  OptReplay.advanceRup certDb 61836 [(5238,291), (61800,331), (690,259), (7452,378), (58796,363), (29858,266), (4869,347), (486,371), (42993,123), (51163,67), (1100,115), (1182,19), (43107,91), (55859,3), (7333,94), (38304,39), (61834,302), (61835,98), (38400,10), (1141,35), (38415,107), (7296,294), (32175,263), (56353,367), (61824,326), (7339,110), (52897,383), (59023,79), (20443,335), (7324,512)] (by decide +kernel)
private theorem r61837 : OptReplay.Span certDb 61837 61838 :=
  OptReplay.advanceRup certDb 61837 [(589,327), (23621,287), (61822,31), (7291,512)] (by decide +kernel)
private theorem r61838 : OptReplay.Span certDb 61838 61839 :=
  OptReplay.advanceRup certDb 61838 [(1100,115), (1182,19), (38400,10), (56749,508), (56343,429), (51163,67), (43107,91), (38415,107), (49157,27), (38742,445), (1141,35), (1181,43), (1242,426), (27415,467), (35842,459), (1248,460), (44827,469), (48762,389), (38171,437), (61461,420), (28425,501), (1263,498), (31439,492), (51915,453), (38172,413), (1236,410), (57225,483), (47611,477), (53806,419), (48262,491), (31654,443), (42993,123), (44215,450), (56821,397), (16942,507), (38304,39), (50051,291), (7296,294), (55985,127), (46560,15), (486,371), (651,339), (55859,3), (60516,87), (61837,351), (61836,323), (56308,267), (22752,379), (7450,258), (13992,374), (52896,366), (51524,512)] (by decide +kernel)
private theorem r61839 : OptReplay.Span certDb 61839 61840 :=
  OptReplay.advanceRup certDb 61839 [(486,371), (56756,379), (26553,267), (32465,346), (48466,512)] (by decide +kernel)
private theorem r61840 : OptReplay.Span certDb 61840 61841 :=
  OptReplay.advanceRup certDb 61840 [(651,339), (52141,323), (7278,270), (22752,379), (47696,512)] (by decide +kernel)
private theorem r61841 : OptReplay.Span certDb 61841 61842 :=
  OptReplay.advanceRup certDb 61841 [(55859,3), (42993,123), (7270,26), (1208,59), (56039,103), (7336,358), (51163,67), (1181,43), (1100,115), (61824,326), (61815,382), (35487,278), (47952,512)] (by decide +kernel)
private theorem r61842 : OptReplay.Span certDb 61842 61843 :=
  OptReplay.advanceRup certDb 61842 [(50051,291), (61839,299), (42993,123), (51163,67), (1181,43), (1100,115), (43107,91), (55859,3), (60516,87), (45746,71), (46560,15), (56039,103), (55985,127), (61838,99), (56739,11), (7270,26), (7336,358), (1208,59), (61840,266), (24540,259), (46256,315), (56308,322), (4874,347), (535,363), (61836,350), (61841,262), (4512,335), (4517,319), (24431,327), (7324,78), (7315,62), (48801,111), (49401,23), (16618,366), (49647,47), (4192,303), (7305,512)] (by decide +kernel)
private theorem r61843 : OptReplay.Span certDb 61843 61844 :=
  OptReplay.advanceRup certDb 61843 [(43107,91), (7333,350), (55859,3), (42993,123), (7270,26), (1208,59), (1181,43), (56739,11), (7268,34), (36206,118), (56433,62), (56058,78), (51163,67), (1100,115), (1177,75), (60516,87), (45746,71), (4512,335), (4517,319), (24431,327), (383,383), (34756,103), (48801,111), (38534,127), (16629,374), (16618,366), (51212,512)] (by decide +kernel)
private theorem r61844 : OptReplay.Span certDb 61844 61845 :=
  OptReplay.advanceRup certDb 61844 [(43107,91), (56308,322), (4874,347), (7333,350), (535,363), (24540,259), (50051,291), (724,283), (486,371), (651,339), (42993,123), (51163,67), (1100,115), (55859,3), (60516,87), (61843,263), (61824,326), (35487,278), (47952,383), (31861,375), (38484,127), (16629,512)] (by decide +kernel)
private theorem r61845 : OptReplay.Span certDb 61845 61846 :=
  OptReplay.advanceRup certDb 61845 [(43107,91), (56308,322), (4874,347), (7333,350), (24540,259), (51163,67), (55859,3), (61844,342), (584,327), (4174,367), (61824,262), (40019,311), (56488,512)] (by decide +kernel)
private theorem r61846 : OptReplay.Span certDb 61846 61847 :=
  OptReplay.advanceRup certDb 61846 [(55859,3), (42993,123), (7270,26), (1208,59), (56739,11), (36206,118), (56433,62), (56058,78), (50051,291), (61839,299), (486,371), (651,339), (51163,67), (1181,43), (1100,115), (43107,91), (60516,87), (24540,259), (56308,322), (4874,347), (7333,350), (61845,359), (7336,102), (56123,15), (56089,47), (34721,127), (55956,39), (7305,302), (25941,383), (58790,271), (56690,279), (26605,343), (26604,319), (16629,374), (34756,326), (31869,263), (589,295), (16546,512)] (by decide +kernel)
private theorem r61847 : OptReplay.Span certDb 61847 61848 :=
  OptReplay.advanceRup certDb 61847 [(60516,87), (56123,15), (56089,47), (34721,127), (7278,270), (7305,302), (7345,382), (58249,310), (59013,512)] (by decide +kernel)
private theorem r61848 : OptReplay.Span certDb 61848 61849 :=
  OptReplay.advanceRup certDb 61848 [(36206,118), (56433,62), (50051,291), (61839,299), (651,339), (42993,123), (51163,67), (1181,43), (1100,115), (43107,91), (55859,3), (60516,87), (45746,71), (56739,11), (7268,34), (61846,267), (52141,323), (7319,326), (22752,379), (61847,103), (7336,358), (50362,127), (50364,351), (46576,512)] (by decide +kernel)
private theorem r61849 : OptReplay.Span certDb 61849 61850 :=
  OptReplay.advanceRup certDb 61849 [(60516,87), (45746,71), (24430,295), (24431,263), (7296,38), (49255,47), (55941,127), (7305,302), (61817,382), (36668,512)] (by decide +kernel)
private theorem r61850 : OptReplay.Span certDb 61850 61851 :=
  OptReplay.advanceRup certDb 61850 [(60516,87), (52897,295), (25941,351), (7296,38), (49406,335), (13992,374), (25741,15), (34831,31), (56473,271), (16581,512)] (by decide +kernel)
private theorem r61851 : OptReplay.Span certDb 61851 61852 :=
  OptReplay.advanceRup certDb 61851 [(36206,118), (56433,62), (7345,382), (61850,303), (7305,46), (48540,39), (37852,55), (52898,512)] (by decide +kernel)
private theorem r61852 : OptReplay.Span certDb 61852 61853 :=
  OptReplay.advanceRup certDb 61852 [(42552,23), (36206,118), (50051,291), (61839,299), (724,283), (651,339), (45746,71), (56308,267), (7319,326), (22752,379), (61849,359), (61851,126), (56081,55), (34721,103), (50068,39), (56114,31), (60594,47), (7296,294), (52898,383), (7305,302), (32175,263), (13940,512)] (by decide +kernel)
private theorem r61853 : OptReplay.Span certDb 61853 61854 :=
  OptReplay.advanceRup certDb 61853 [(60516,87), (45746,71), (589,295), (7296,38), (49255,47), (44452,111), (7305,302), (7339,366), (4206,512)] (by decide +kernel)
private theorem r61854 : OptReplay.Span certDb 61854 61855 :=
  OptReplay.advanceRup certDb 61854 [(23539,287), (32175,295), (7291,30), (7296,38), (34831,512)] (by decide +kernel)
private theorem r61855 : OptReplay.Span certDb 61855 61856 :=
  OptReplay.advanceRup certDb 61855 [(1100,115), (1182,19), (38400,10), (38415,107), (49157,27), (1141,35), (36206,118), (56433,62), (724,283), (51163,67), (1181,43), (43107,91), (55859,3), (690,259), (53156,299), (4869,347), (58796,363), (7333,350), (61853,327), (61824,262), (61854,303), (7305,46), (48540,39), (56170,31), (7296,294), (7291,286), (23621,342), (4756,512)] (by decide +kernel)
private theorem r61856 : OptReplay.Span certDb 61856 61857 :=
  OptReplay.advanceRup certDb 61856 [(60516,87), (589,351), (681,263), (34052,31), (58246,127), (7291,286), (7345,382), (13992,374), (49930,512)] (by decide +kernel)
private theorem r61857 : OptReplay.Span certDb 61857 61858 :=
  OptReplay.advanceRup certDb 61857 [(60516,87), (44452,111), (55941,127), (34831,31), (7339,366), (7291,286), (52892,512)] (by decide +kernel)
private theorem r61858 : OptReplay.Span certDb 61858 61859 :=
  OptReplay.advanceRup certDb 61858 [(724,283), (651,339), (55859,3), (45746,71), (5307,259), (4419,363), (48466,354), (61857,39), (7296,294), (24430,359), (589,351), (61856,302), (41989,271), (52897,383), (7345,126), (20443,335), (49954,118), (31849,15), (40003,23), (40008,95), (56114,31), (49472,111), (58119,512)] (by decide +kernel)
private theorem r61859 : OptReplay.Span certDb 61859 61860 :=
  OptReplay.advanceRup certDb 61859 [(1100,115), (1182,19), (38400,10), (38415,107), (49157,27), (1141,35), (50051,291), (724,283), (42993,123), (51163,67), (1181,43), (1177,75), (43107,91), (55859,3), (45746,71), (56308,267), (7319,326), (22752,379), (7464,346), (61858,299), (23648,355), (61852,94), (38304,39), (55985,127), (61842,342), (7296,294), (7345,382), (40661,512)] (by decide +kernel)
private theorem r61860 : OptReplay.Span certDb 61860 61861 :=
  OptReplay.advanceRup certDb 61860 [(61853,351), (61830,302), (719,311), (3816,375), (57133,512)] (by decide +kernel)
private theorem r61861 : OptReplay.Span certDb 61861 61862 :=
  OptReplay.advanceRup certDb 61861 [(50051,291), (724,283), (486,371), (42993,123), (51163,67), (1181,43), (1100,115), (1177,75), (1182,19), (43107,91), (55859,3), (38400,10), (1141,35), (38415,107), (61859,322), (690,259), (49438,355), (53156,299), (29858,266), (58796,363), (61855,94), (7452,378), (38304,39), (61842,342), (7296,294), (61860,327), (61824,262), (61822,31), (56435,286), (61832,512)] (by decide +kernel)
private theorem r61862 : OptReplay.Span certDb 61862 61863 :=
  OptReplay.advanceRup certDb 61862 [(690,259), (51163,67), (55859,3), (24430,327), (554,263), (61824,512)] (by decide +kernel)
private theorem r61863 : OptReplay.Span certDb 61863 61864 :=
  OptReplay.advanceRup certDb 61863 [(61861,99), (49438,355), (61848,94), (56039,103), (7336,358), (724,283), (1177,75), (61842,342), (53156,299), (58796,363), (690,259), (51163,67), (1181,43), (55859,3), (45746,71), (61824,262), (4182,367), (4523,335), (24342,303), (16618,110), (7324,78), (7305,46), (1109,512)] (by decide +kernel)
private theorem r61864 : OptReplay.Span certDb 61864 61865 :=
  OptReplay.advanceRup certDb 61864 [(55859,3), (42993,123), (61861,99), (7270,26), (1208,59), (724,283), (486,371), (1181,43), (1100,115), (1177,75), (43107,91), (690,259), (49438,355), (53156,299), (4869,347), (29858,266), (58796,363), (61848,94), (46256,315), (56039,103), (61842,342), (7336,358), (61863,326), (631,263), (60511,311), (61815,382), (23500,512)] (by decide +kernel)
private theorem r61865 : OptReplay.Span certDb 61865 61866 :=
  OptReplay.advanceRup certDb 61865 [(50051,291), (61864,323), (22752,379), (45746,71), (51163,67), (7319,326), (56308,267), (55859,3), (1181,43), (42993,123), (61861,99), (56739,11), (7268,34), (651,339), (1100,115), (43107,91), (60516,87), (61839,299), (61848,94), (61847,103), (46560,15), (55985,127), (7336,358), (61840,512)] (by decide +kernel)
private theorem r61866 : OptReplay.Span certDb 61866 61867 :=
  OptReplay.advanceRup certDb 61866 [(60516,87), (50364,351), (547,335), (46576,126), (7324,78), (49954,118), (50361,62), (50362,512)] (by decide +kernel)
private theorem r61867 : OptReplay.Span certDb 61867 61868 :=
  OptReplay.advanceRup certDb 61867 [(45746,71), (31849,15), (40003,23), (50068,39), (49472,111), (7278,270), (20394,334), (665,303), (587,351), (46590,343), (5085,279), (56661,310), (5074,319), (44426,383), (7515,374), (19516,512)] (by decide +kernel)
private theorem r61868 : OptReplay.Span certDb 61868 61869 :=
  OptReplay.advanceRup certDb 61868 [(38692,351), (36025,375), (13992,512)] (by decide +kernel)
private theorem r61869 : OptReplay.Span certDb 61869 61870 :=
  OptReplay.advanceRup certDb 61869 [(651,339), (42993,123), (51163,67), (1181,43), (1100,115), (1177,75), (43107,91), (55859,3), (60516,87), (45746,71), (50051,291), (61861,99), (56739,11), (7270,26), (1208,59), (61864,323), (56308,267), (7319,326), (22752,379), (61865,354), (23648,298), (22839,315), (61866,359), (61867,127), (7345,382), (61868,335), (20394,110), (44452,39), (25742,15), (7278,270), (48248,351), (58249,310), (13992,374), (34107,303), (40423,263), (13938,512)] (by decide +kernel)
private theorem r61870 : OptReplay.Span certDb 61870 61871 :=
  OptReplay.advanceRup certDb 61870 [(45746,71), (7336,102), (49955,118), (56123,15), (56089,47), (34721,127), (56039,95), (49480,23), (48289,78), (1106,111), (7278,270), (7305,302), (34365,334), (665,512)] (by decide +kernel)
private theorem r61871 : OptReplay.Span certDb 61871 61872 :=
  OptReplay.advanceRup certDb 61871 [(45746,71), (51163,67), (61869,330), (56173,267), (52141,323), (7319,326), (44120,259), (41787,378), (35825,355), (46317,315), (56733,363), (671,299), (53628,347), (724,283), (486,371), (42993,123), (1181,43), (1100,115), (1177,75), (43107,91), (55859,3), (56739,11), (7270,26), (1208,59), (61870,358), (60511,311), (24431,263), (36699,383), (61815,95), (58791,15), (56058,78), (7333,350), (7278,270), (59023,111), (39873,278), (46257,512)] (by decide +kernel)
private theorem r61872 : OptReplay.Span certDb 61872 61873 :=
  OptReplay.advanceRup certDb 61872 [(56733,363), (671,299), (45746,71), (24430,295), (60511,311), (24431,263), (504,367), (36699,383), (7339,110), (59023,79), (56058,94), (56039,103), (52850,30), (7014,47), (37284,119), (55989,63), (7342,374), (13969,350), (31861,512)] (by decide +kernel)
private theorem r61873 : OptReplay.Span certDb 61873 61874 :=
  OptReplay.advanceRup certDb 61873 [(589,295), (56039,103), (25742,15), (44438,127), (724,283), (486,371), (7486,374), (56487,263), (51110,367), (35841,30), (44128,279), (7014,47), (37284,119), (13954,512)] (by decide +kernel)
private theorem r61874 : OptReplay.Span certDb 61874 61875 :=
  OptReplay.advanceRup certDb 61874 [(38692,335), (724,283), (61873,310), (57845,366), (56474,287), (4206,303), (7291,30), (38019,512)] (by decide +kernel)
private theorem r61875 : OptReplay.Span certDb 61875 61876 :=
  OptReplay.advanceRup certDb 61875 [(45746,71), (52141,323), (7319,326), (486,371), (651,339), (60516,87), (588,319), (60549,271), (61874,382), (47952,279), (25941,303), (52868,512)] (by decide +kernel)
private theorem r61876 : OptReplay.Span certDb 61876 61877 :=
  OptReplay.advanceRup certDb 61876 [(7305,46), (57146,375), (6531,119), (7342,512)] (by decide +kernel)
private theorem r61877 : OptReplay.Span certDb 61877 61878 :=
  OptReplay.advanceRup certDb 61877 [(56058,94), (56039,103), (45746,71), (61876,302), (52897,295), (40051,279), (13969,62), (7486,374), (55989,31), (23559,119), (50276,367), (13954,512)] (by decide +kernel)
private theorem r61878 : OptReplay.Span certDb 61878 61879 :=
  OptReplay.advanceRup certDb 61878 [(56058,94), (45746,71), (61877,310), (38708,270), (60551,366), (26669,375), (512,303), (7342,118), (7305,46), (6531,512)] (by decide +kernel)
private theorem r61879 : OptReplay.Span certDb 61879 61880 :=
  OptReplay.advanceRup certDb 61879 [(23632,263), (35841,30), (38019,302), (55989,63), (57237,295), (13969,512)] (by decide +kernel)
private theorem r61880 : OptReplay.Span certDb 61880 61881 :=
  OptReplay.advanceRup certDb 61880 [(45746,71), (7014,47), (37284,119), (55989,63), (7342,374), (13954,278), (13969,294), (32080,512)] (by decide +kernel)
private theorem r61881 : OptReplay.Span certDb 61881 61882 :=
  OptReplay.advanceRup certDb 61881 [(25742,15), (44438,127), (486,371), (724,283), (44120,259), (41787,378), (53628,347), (46317,315), (35825,355), (56173,267), (52141,323), (45746,71), (7319,326), (61872,359), (61800,290), (56733,363), (671,299), (56058,94), (56039,103), (61875,351), (61878,383), (61879,367), (61880,31), (7291,286), (52850,262), (57034,54), (39045,374), (60560,118), (6489,63), (52853,512)] (by decide +kernel)
private theorem r61882 : OptReplay.Span certDb 61882 61883 :=
  OptReplay.advanceRup certDb 61882 [(42031,31), (1106,103), (6473,119), (7342,374), (7299,54), (50276,367), (38084,279), (24116,512)] (by decide +kernel)
private theorem r61883 : OptReplay.Span certDb 61883 61884 :=
  OptReplay.advanceRup certDb 61883 [(486,371), (724,283), (44120,259), (41787,378), (53628,347), (46317,315), (35825,355), (56173,267), (52141,323), (45746,71), (7319,326), (61872,359), (671,299), (44452,39), (61881,78), (1109,47), (42031,31), (7305,302), (7291,286), (61882,95), (7333,350), (25941,383), (36223,374), (59023,262), (31869,512)] (by decide +kernel)
private theorem r61884 : OptReplay.Span certDb 61884 61885 :=
  OptReplay.advanceRup certDb 61884 [(505,335), (36206,118), (7333,350), (56433,62), (4206,303), (48295,287), (7305,46), (13956,14), (6565,512)] (by decide +kernel)
private theorem r61885 : OptReplay.Span certDb 61885 61886 :=
  OptReplay.advanceRup certDb 61885 [(42993,123), (51163,67), (1181,43), (1100,115), (1177,75), (1182,19), (43107,91), (55859,3), (45746,71), (724,283), (61869,330), (44120,259), (41787,378), (53628,347), (56173,267), (671,299), (56733,363), (61800,290), (46317,315), (52141,323), (7319,326), (61871,98), (38400,10), (1141,35), (49157,27), (38415,107), (61883,111), (49400,78), (7339,366), (61884,94), (56039,103), (55985,127), (1148,31), (7291,286), (3251,383), (48295,351), (61879,512)] (by decide +kernel)
private theorem r61886 : OptReplay.Span certDb 61886 61887 :=
  OptReplay.advanceRup certDb 61886 [(50442,215), (51527,247), (33742,239), (40422,167), (5949,191), (17595,237), (1261,512)] (by decide +kernel)
private theorem r61887 : OptReplay.Span certDb 61887 61888 :=
  OptReplay.advanceRup certDb 61887 [(641,301), (402,381), (57056,365), (38368,512)] (by decide +kernel)
private theorem r61888 : OptReplay.Span certDb 61888 61889 :=
  OptReplay.advanceRup certDb 61888 [(32251,399), (27626,479), (7544,494), (49990,512)] (by decide +kernel)
private theorem r61889 : OptReplay.Span certDb 61889 61890 :=
  OptReplay.advanceRup certDb 61889 [(37745,495), (78,399), (2707,431), (7535,390), (20448,512)] (by decide +kernel)
private theorem r61890 : OptReplay.Span certDb 61890 61891 :=
  OptReplay.advanceRup certDb 61890 [(595,341), (515,365), (49442,381), (18308,373), (32047,316), (7466,268), (25118,512)] (by decide +kernel)
private theorem r61891 : OptReplay.Span certDb 61891 61892 :=
  OptReplay.advanceRup certDb 61891 [(22496,391), (56194,471), (7536,512)] (by decide +kernel)
private theorem r61892 : OptReplay.Span certDb 61892 61893 :=
  OptReplay.advanceRup certDb 61892 [(2701,423), (56336,512)] (by decide +kernel)
private theorem r61893 : OptReplay.Span certDb 61893 61894 :=
  OptReplay.advanceRup certDb 61893 [(463,365), (396,381), (56372,285), (7506,332), (7456,260), (4980,512)] (by decide +kernel)
private theorem r61894 : OptReplay.Span certDb 61894 61895 :=
  OptReplay.advanceRup certDb 61894 [(7465,398), (7467,284), (23659,447), (703,317), (7501,512)] (by decide +kernel)
private theorem r61895 : OptReplay.Span certDb 61895 61896 :=
  OptReplay.advanceRup certDb 61895 [(302,391), (252,471), (7453,260), (7513,340), (644,512)] (by decide +kernel)
private theorem r61896 : OptReplay.Span certDb 61896 61897 :=
  OptReplay.advanceRup certDb 61896 [(747,285), (31275,269), (7517,478), (7467,332), (2688,439), (5128,309), (7499,512)] (by decide +kernel)
private theorem r61897 : OptReplay.Span certDb 61897 61898 :=
  OptReplay.advanceRup certDb 61897 [(79,503), (24513,495), (56146,415), (27904,463), (21736,423), (14102,332), (14111,372), (17688,512)] (by decide +kernel)
private theorem r61898 : OptReplay.Span certDb 61898 61899 :=
  OptReplay.advanceRup certDb 61898 [(52047,511), (57036,463), (56185,415), (14102,512)] (by decide +kernel)
private theorem r61899 : OptReplay.Span certDb 61899 61900 :=
  OptReplay.advanceRup certDb 61899 [(31275,269), (7465,398), (61896,348), (4842,293), (4831,317), (747,285), (61897,439), (7499,308), (472,373), (4619,357), (5128,333), (7519,486), (61898,423), (14111,502), (1853,415), (31943,463), (14102,512)] (by decide +kernel)
private theorem r61900 : OptReplay.Span certDb 61900 61901 :=
  OptReplay.advanceRup certDb 61900 [(302,391), (61669,431), (7535,512)] (by decide +kernel)
private theorem r61901 : OptReplay.Span certDb 61901 61902 :=
  OptReplay.advanceRup certDb 61901 [(14102,414), (38206,471), (18229,423), (14111,502), (61889,455), (7536,390), (1815,431), (22915,512)] (by decide +kernel)
private theorem r61902 : OptReplay.Span certDb 61902 61903 :=
  OptReplay.advanceRup certDb 61902 [(61901,462), (24409,494), (2701,423), (2698,447), (34651,503), (14111,512)] (by decide +kernel)
private theorem r61903 : OptReplay.Span certDb 61903 61904 :=
  OptReplay.advanceRup certDb 61903 [(7346,384), (44144,512)] (by decide +kernel)
private theorem r61904 : OptReplay.Span certDb 61904 61905 :=
  OptReplay.advanceRup certDb 61904 [(47012,149), (56106,253), (5974,173), (8889,512)] (by decide +kernel)
private theorem r61905 : OptReplay.Span certDb 61905 61906 :=
  OptReplay.advanceRup certDb 61905 [(56730,95), (7333,90), (37905,75), (43107,51), (23408,512)] (by decide +kernel)
private theorem r61906 : OptReplay.Span certDb 61906 61907 :=
  OptReplay.advanceRup certDb 61906 [(1263,498), (31440,419), (57785,491), (56209,443), (61481,459), (1260,492), (20128,461), (1248,512)] (by decide +kernel)
private theorem r61907 : OptReplay.Span certDb 61907 61908 :=
  OptReplay.advanceRup certDb 61907 [(34914,257), (44222,305), (51302,433), (21379,512)] (by decide +kernel)
private theorem r61908 : OptReplay.Span certDb 61908 61909 :=
  OptReplay.advanceRup certDb 61908 [(4216,343), (586,351), (3766,375), (7515,512)] (by decide +kernel)
private theorem r61909 : OptReplay.Span certDb 61909 61910 :=
  OptReplay.advanceRup certDb 61909 [(7427,216), (946,137), (806,153), (41282,224), (16667,200), (5998,512)] (by decide +kernel)
private theorem r61910 : OptReplay.Span certDb 61910 61911 :=
  OptReplay.advanceRup certDb 61910 [(32022,310), (7515,374), (56301,512)] (by decide +kernel)
private theorem r61911 : OptReplay.Span certDb 61911 61912 :=
  OptReplay.advanceRup certDb 61911 [(1234,22), (39588,63), (56250,118), (50323,512)] (by decide +kernel)
private theorem r61912 : OptReplay.Span certDb 61912 61913 :=
  OptReplay.advanceRup certDb 61912 [(40357,111), (60352,237), (1261,512)] (by decide +kernel)
private theorem r61913 : OptReplay.Span certDb 61913 61914 :=
  OptReplay.advanceRup certDb 61913 [(1261,110), (56577,87), (56815,39), (6477,95), (7272,70), (39703,512)] (by decide +kernel)
private theorem r61914 : OptReplay.Span certDb 61914 61915 :=
  OptReplay.advanceRup certDb 61914 [(47012,213), (61912,23), (48814,7), (61913,236), (49343,157), (866,205), (44253,221), (43666,512)] (by decide +kernel)
private theorem r61915 : OptReplay.Span certDb 61915 61916 :=
  OptReplay.advanceRup certDb 61915 [(47012,213), (61912,23), (61914,119), (7281,110), (7299,38), (52168,87), (22804,512)] (by decide +kernel)
private theorem r61916 : OptReplay.Span certDb 61916 61917 :=
  OptReplay.advanceRup certDb 61916 [(49928,175), (915,207), (60836,199), (51243,230), (45484,30), (61911,148), (47012,213), (52785,15), (61915,229), (32913,118), (60378,157), (8895,180), (56055,237), (61091,165), (1261,110), (56577,87), (1240,38), (56815,512)] (by decide +kernel)
private theorem r61917 : OptReplay.Span certDb 61917 61918 :=
  OptReplay.advanceRup certDb 61917 [(915,207), (60836,199), (51243,230), (45484,30), (49928,175), (61911,148), (61916,54), (57750,119), (56448,512)] (by decide +kernel)
private theorem r61918 : OptReplay.Span certDb 61918 61919 :=
  OptReplay.advanceRup certDb 61918 [(49476,39), (37795,111), (56030,79), (1240,164), (1261,236), (1249,204), (49046,118), (34056,94), (6500,512)] (by decide +kernel)
private theorem r61919 : OptReplay.Span certDb 61919 61920 :=
  OptReplay.advanceRup certDb 61919 [(45711,389), (45496,445), (89,485), (24221,477), (7404,440), (59145,465), (14030,408), (7419,468), (56539,456), (57007,461), (36907,512)] (by decide +kernel)
private theorem r61920 : OptReplay.Span certDb 61920 61921 :=
  OptReplay.advanceRup certDb 61920 [(27224,477), (49071,489), (7434,492), (87,397), (24325,388), (1873,512)] (by decide +kernel)
private theorem r61921 : OptReplay.Span certDb 61921 61922 :=
  OptReplay.advanceRup certDb 61921 [(7380,416), (61920,512)] (by decide +kernel)
private theorem r61922 : OptReplay.Span certDb 61922 61923 :=
  OptReplay.advanceRup certDb 61922 [(22389,507), (61690,512)] (by decide +kernel)
private theorem r61923 : OptReplay.Span certDb 61923 61924 :=
  OptReplay.advanceRup certDb 61923 [(59145,444), (56486,489), (49443,456), (58799,409), (7434,492), (7376,412), (23575,461), (2263,485), (14071,512)] (by decide +kernel)
private theorem r61924 : OptReplay.Span certDb 61924 61925 :=
  OptReplay.advanceRup certDb 61924 [(47012,149), (49548,221), (1234,22), (55137,94), (54796,119), (56420,71), (58009,512)] (by decide +kernel)
private theorem r61925 : OptReplay.Span certDb 61925 61926 :=
  OptReplay.advanceRup certDb 61925 [(1225,7), (55967,87), (57135,39), (7271,512)] (by decide +kernel)
private theorem r61926 : OptReplay.Span certDb 61926 61927 :=
  OptReplay.advanceRup certDb 61926 [(40341,197), (56907,512)] (by decide +kernel)
private theorem r61927 : OptReplay.Span certDb 61927 61928 :=
  OptReplay.advanceRup certDb 61927 [(60378,157), (61926,512)] (by decide +kernel)
private theorem r61928 : OptReplay.Span certDb 61928 61929 :=
  OptReplay.advanceRup certDb 61928 [(818,215), (1234,148), (47012,213), (1252,86), (60516,7), (819,167), (56004,207), (55997,191), (56480,231), (36328,239), (47517,31), (61548,157), (61927,228), (43566,220), (60333,237), (57731,63), (56059,127), (7288,54), (28791,103), (7273,512)] (by decide +kernel)
private theorem r61929 : OptReplay.Span certDb 61929 61930 :=
  OptReplay.advanceRup certDb 61929 [(56799,220), (54325,512)] (by decide +kernel)
private theorem r61930 : OptReplay.Span certDb 61930 61931 :=
  OptReplay.advanceRup certDb 61930 [(41778,405), (59661,509), (36866,512)] (by decide +kernel)
private theorem r61931 : OptReplay.Span certDb 61931 61932 :=
  OptReplay.advanceRup certDb 61931 [(24151,497), (34600,393), (14022,512)] (by decide +kernel)
private theorem r61932 : OptReplay.Span certDb 61932 61933 :=
  OptReplay.advanceRup certDb 61932 [(2130,465), (56937,512)] (by decide +kernel)
private theorem r61933 : OptReplay.Span certDb 61933 61934 :=
  OptReplay.advanceRup certDb 61933 [(85,493), (41729,444), (1891,477), (1906,405), (7426,472), (14022,392), (248,512)] (by decide +kernel)
private theorem r61934 : OptReplay.Span certDb 61934 61935 :=
  OptReplay.advanceRup certDb 61934 [(7426,472), (41594,401), (44676,512)] (by decide +kernel)
private theorem r61935 : OptReplay.Span certDb 61935 61936 :=
  OptReplay.advanceRup certDb 61935 [(34439,71), (38355,111), (36157,55), (60541,512)] (by decide +kernel)
private theorem r61936 : OptReplay.Span certDb 61936 61937 :=
  OptReplay.advanceRup certDb 61936 [(40106,119), (56022,87), (58918,38), (56332,71), (49952,47), (27738,111), (56006,55), (1261,236), (40053,512)] (by decide +kernel)
private theorem r61937 : OptReplay.Span certDb 61937 61938 :=
  OptReplay.advanceRup certDb 61937 [(7415,460), (34599,417), (1950,421), (7380,512)] (by decide +kernel)
private theorem r61938 : OptReplay.Span certDb 61938 61939 :=
  OptReplay.advanceRup certDb 61938 [(7346,384), (370,401), (7369,404), (41778,469), (13995,448), (33529,417), (35905,473), (7380,420), (7426,476), (24221,512)] (by decide +kernel)
private theorem r61939 : OptReplay.Span certDb 61939 61940 :=
  OptReplay.advanceRup certDb 61939 [(370,401), (32157,473), (7369,404), (7426,476), (55947,512)] (by decide +kernel)
private theorem r61940 : OptReplay.Span certDb 61940 61941 :=
  OptReplay.advanceRup certDb 61940 [(45711,421), (47352,405), (7380,416), (7369,400), (61939,385), (2144,457), (3150,449), (121,465), (58297,425), (52078,512)] (by decide +kernel)
private theorem r61941 : OptReplay.Span certDb 61941 61942 :=
  OptReplay.advanceRup certDb 61941 [(7369,404), (41778,469), (46489,421), (13995,448), (7380,416), (33529,512)] (by decide +kernel)
private theorem r61942 : OptReplay.Span certDb 61942 61943 :=
  OptReplay.advanceRup certDb 61942 [(7346,384), (61941,400), (370,409), (123,433), (56540,417), (56826,473), (7380,420), (7426,476), (46489,405), (224,445), (14030,512)] (by decide +kernel)
private theorem r61943 : OptReplay.Span certDb 61943 61944 :=
  OptReplay.advanceRup certDb 61943 [(61937,456), (2446,489), (39209,473), (7434,492), (7426,476), (1868,512)] (by decide +kernel)
private theorem r61944 : OptReplay.Span certDb 61944 61945 :=
  OptReplay.advanceRup certDb 61944 [(7346,384), (61938,501), (370,401), (7438,496), (7369,404), (31827,489), (41778,469), (7434,492), (13995,448), (33529,417), (35905,473), (7380,420), (7426,476), (56220,512)] (by decide +kernel)
private theorem r61945 : OptReplay.Span certDb 61945 61946 :=
  OptReplay.advanceRup certDb 61945 [(7369,404), (13995,468), (41778,512)] (by decide +kernel)
private theorem r61946 : OptReplay.Span certDb 61946 61947 :=
  OptReplay.advanceRup certDb 61946 [(41935,493), (45496,445), (7434,488), (14062,424), (2417,481), (56755,512)] (by decide +kernel)
private theorem r61947 : OptReplay.Span certDb 61947 61948 :=
  OptReplay.advanceRup certDb 61947 [(840,149), (58918,118), (57367,103), (40102,79), (1079,111), (1258,228), (51345,197), (56117,133), (7354,512)] (by decide +kernel)
private theorem r61948 : OptReplay.Span certDb 61948 61949 :=
  OptReplay.advanceRup certDb 61948 [(56117,133), (56106,253), (7354,196), (53551,512)] (by decide +kernel)
private theorem r61949 : OptReplay.Span certDb 61949 61950 :=
  OptReplay.advanceRup certDb 61949 [(2271,485), (35903,441), (7430,480), (28581,512)] (by decide +kernel)
private theorem r61950 : OptReplay.Span certDb 61950 61951 :=
  OptReplay.advanceRup certDb 61950 [(7380,420), (61949,493), (7434,488), (2432,393), (56640,425), (7526,512)] (by decide +kernel)
private theorem r61951 : OptReplay.Span certDb 61951 61952 :=
  OptReplay.advanceRup certDb 61951 [(56742,501), (23690,421), (14037,512)] (by decide +kernel)
private theorem r61952 : OptReplay.Span certDb 61952 61953 :=
  OptReplay.advanceRup certDb 61952 [(32710,408), (2961,393), (44742,481), (244,473), (56310,488), (32086,433), (7430,484), (7426,476), (61951,461), (14024,412), (55995,501), (46489,421), (14037,512)] (by decide +kernel)
private theorem r61953 : OptReplay.Span certDb 61953 61954 :=
  OptReplay.advanceRup certDb 61953 [(7369,404), (61945,448), (41778,469), (7419,464), (44144,385), (61952,417), (7380,420), (61950,236), (46489,413), (40157,429), (57151,157), (7376,408), (57487,460), (2644,481), (2962,393), (7430,484), (43646,433), (23690,477), (7550,496), (7426,472), (117,512)] (by decide +kernel)
private theorem r61954 : OptReplay.Span certDb 61954 61955 :=
  OptReplay.advanceRup certDb 61954 [(49286,385), (27311,497), (279,433), (60642,481), (7550,512)] (by decide +kernel)
private theorem r61955 : OptReplay.Span certDb 61955 61956 :=
  OptReplay.advanceRup certDb 61955 [(35907,461), (22433,485), (14071,512)] (by decide +kernel)
private theorem r61956 : OptReplay.Span certDb 61956 61957 :=
  OptReplay.advanceRup certDb 61956 [(606,347), (43145,91), (7333,512)] (by decide +kernel)
private theorem r61957 : OptReplay.Span certDb 61957 61958 :=
  OptReplay.advanceRup certDb 61957 [(27317,426), (27415,467), (34957,419), (28486,483), (27344,498), (23485,507), (43492,91), (1254,474), (45022,403), (25713,459), (24256,443), (1233,18), (44216,83), (55959,43), (48719,99), (43201,107), (25150,59), (1251,468), (50468,67), (50591,512)] (by decide +kernel)
private theorem r61958 : OptReplay.Span certDb 61958 61959 :=
  OptReplay.advanceRup certDb 61958 [(7278,266), (614,347), (55991,371), (36661,307), (7512,338), (7345,122), (7312,50), (43091,75), (58923,34), (47164,512)] (by decide +kernel)
private theorem r61959 : OptReplay.Span certDb 61959 61960 :=
  OptReplay.advanceRup certDb 61959 [(57328,159), (5792,231), (41279,512)] (by decide +kernel)
private theorem r61960 : OptReplay.Span certDb 61960 61961 :=
  OptReplay.advanceRup certDb 61960 [(5522,225), (61124,161), (6200,177), (48824,136), (48895,512)] (by decide +kernel)
private theorem r61961 : OptReplay.Span certDb 61961 61962 :=
  OptReplay.advanceRup certDb 61961 [(56932,46), (1147,95), (41630,512)] (by decide +kernel)
private theorem r61962 : OptReplay.Span certDb 61962 61963 :=
  OptReplay.advanceRup certDb 61962 [(1264,118), (1249,78), (37002,87), (61961,71), (55439,23), (7272,512)] (by decide +kernel)
private theorem r61963 : OptReplay.Span certDb 61963 61964 :=
  OptReplay.advanceRup certDb 61963 [(52152,306), (25619,512)] (by decide +kernel)
private theorem r61964 : OptReplay.Span certDb 61964 61965 :=
  OptReplay.advanceRup certDb 61964 [(4874,347), (56169,291), (488,371), (7333,90), (7296,34), (52146,512)] (by decide +kernel)
private theorem r61965 : OptReplay.Span certDb 61965 61966 :=
  OptReplay.advanceRup certDb 61965 [(48709,19), (7286,274), (4874,347), (56169,291), (56173,331), (7333,90), (7296,34), (7324,74), (1163,59), (56617,512)] (by decide +kernel)
private theorem r61966 : OptReplay.Span certDb 61966 61967 :=
  OptReplay.advanceRup certDb 61966 [(54499,31), (60612,86), (32667,62), (52719,245), (43580,156), (37002,79), (1046,127), (1081,55), (1080,111), (1090,39), (929,205), (57478,181), (48742,246), (33195,512)] (by decide +kernel)
private theorem r61967 : OptReplay.Span certDb 61967 61968 :=
  OptReplay.advanceRup certDb 61967 [(32681,123), (49168,11), (25633,91), (56565,43), (23392,512)] (by decide +kernel)
private theorem r61968 : OptReplay.Span certDb 61968 61969 :=
  OptReplay.advanceRup certDb 61968 [(59712,164), (33596,239), (39407,191), (17618,512)] (by decide +kernel)
private theorem r61969 : OptReplay.Span certDb 61969 61970 :=
  OptReplay.advanceRup certDb 61969 [(1030,169), (1044,145), (21598,193), (47469,249), (41753,449), (7408,512)] (by decide +kernel)
private theorem r61970 : OptReplay.Span certDb 61970 61971 :=
  OptReplay.advanceRup certDb 61970 [(26481,385), (346,409), (56675,504), (34685,417), (52066,512)] (by decide +kernel)
private theorem r61971 : OptReplay.Span certDb 61971 61972 :=
  OptReplay.advanceRup certDb 61971 [(7390,424), (58953,449), (7408,452), (56027,469), (56557,512)] (by decide +kernel)
private theorem r61972 : OptReplay.Span certDb 61972 61973 :=
  OptReplay.advanceRup certDb 61972 [(871,197), (874,149), (7354,212), (7346,384), (5866,181), (1748,433), (7400,512)] (by decide +kernel)
private theorem r61973 : OptReplay.Span certDb 61973 61974 :=
  OptReplay.advanceRup certDb 61973 [(968,209), (6178,193), (7349,512)] (by decide +kernel)
private theorem r61974 : OptReplay.Span certDb 61974 61975 :=
  OptReplay.advanceRup certDb 61974 [(35907,413), (218,453), (7376,408), (7408,448), (1737,512)] (by decide +kernel)
private theorem r61975 : OptReplay.Span certDb 61975 61976 :=
  OptReplay.advanceRup certDb 61975 [(1737,409), (58953,425), (277,465), (57140,481), (53064,512)] (by decide +kernel)
private theorem r61976 : OptReplay.Span certDb 61976 61977 :=
  OptReplay.advanceRup certDb 61976 [(6187,145), (61973,512)] (by decide +kernel)
private theorem r61977 : OptReplay.Span certDb 61977 61978 :=
  OptReplay.advanceRup certDb 61977 [(43641,216), (21786,512)] (by decide +kernel)
private theorem r61978 : OptReplay.Span certDb 61978 61979 :=
  OptReplay.advanceRup certDb 61978 [(21381,466), (1233,18), (27415,427), (52781,43), (1242,512)] (by decide +kernel)
private theorem r61979 : OptReplay.Span certDb 61979 61980 :=
  OptReplay.advanceRup certDb 61979 [(4869,347), (7296,34), (52120,102), (35316,91), (48310,95), (7333,512)] (by decide +kernel)
private theorem r61980 : OptReplay.Span certDb 61980 61981 :=
  OptReplay.advanceRup certDb 61980 [(55945,99), (7336,102), (48310,95), (56329,79), (7324,74), (50043,114), (56441,512)] (by decide +kernel)
private theorem r61981 : OptReplay.Span certDb 61981 61982 :=
  OptReplay.advanceRup certDb 61981 [(61980,35), (7296,38), (48540,63), (34845,103), (49464,79), (7315,58), (7336,98), (7324,74), (27854,82), (1178,512)] (by decide +kernel)
private theorem r61982 : OptReplay.Span certDb 61982 61983 :=
  OptReplay.advanceRup certDb 61982 [(50041,115), (52781,98), (6939,59), (7342,118), (28625,27), (7315,62), (7291,30), (50000,512)] (by decide +kernel)
private theorem r61983 : OptReplay.Span certDb 61983 61984 :=
  OptReplay.advanceRup certDb 61983 [(1124,107), (31686,67), (23629,10), (42666,115), (40774,27), (47142,35), (7342,118), (7291,30), (7296,38), (34831,7), (39264,512)] (by decide +kernel)
private theorem r61984 : OptReplay.Span certDb 61984 61985 :=
  OptReplay.advanceRup certDb 61984 [(1211,27), (55955,115), (7291,30), (7342,118), (34831,7), (39264,512)] (by decide +kernel)
private theorem r61985 : OptReplay.Span certDb 61985 61986 :=
  OptReplay.advanceRup certDb 61985 [(50043,114), (56441,512)] (by decide +kernel)
private theorem r61986 : OptReplay.Span certDb 61986 61987 :=
  OptReplay.advanceRup certDb 61986 [(41803,106), (56065,512)] (by decide +kernel)
private theorem r61987 : OptReplay.Span certDb 61987 61988 :=
  OptReplay.advanceRup certDb 61987 [(23558,63), (33494,512)] (by decide +kernel)
private theorem r61988 : OptReplay.Span certDb 61988 61989 :=
  OptReplay.advanceRup certDb 61988 [(22804,86), (6481,512)] (by decide +kernel)
private theorem r61989 : OptReplay.Span certDb 61989 61990 :=
  OptReplay.advanceRup certDb 61989 [(56033,95), (47544,126), (60594,512)] (by decide +kernel)
private theorem r61990 : OptReplay.Span certDb 61990 61991 :=
  OptReplay.advanceRup certDb 61990 [(1090,15), (1088,55), (47637,95), (56041,127), (54495,87), (47636,6), (7282,78), (56815,111), (34365,512)] (by decide +kernel)
private theorem r61991 : OptReplay.Span certDb 61991 61992 :=
  OptReplay.advanceRup certDb 61991 [(3555,379), (488,371), (51597,347), (4642,339), (7512,512)] (by decide +kernel)
private theorem r61992 : OptReplay.Span certDb 61992 61993 :=
  OptReplay.advanceRup certDb 61992 [(7416,328), (59038,344), (616,512)] (by decide +kernel)
private theorem r61993 : OptReplay.Span certDb 61993 61994 :=
  OptReplay.advanceRup certDb 61993 [(35876,151), (857,199), (41285,512)] (by decide +kernel)
private theorem r61994 : OptReplay.Span certDb 61994 61995 :=
  OptReplay.advanceRup certDb 61994 [(54838,145), (5907,185), (967,177), (7371,512)] (by decide +kernel)
private theorem r61995 : OptReplay.Span certDb 61995 61996 :=
  OptReplay.advanceRup certDb 61995 [(1015,145), (35183,217), (7370,272), (7427,344), (4904,281), (25243,512)] (by decide +kernel)
private theorem r61996 : OptReplay.Span certDb 61996 61997 :=
  OptReplay.advanceRup certDb 61996 [(54313,129), (1015,145), (994,193), (7349,512)] (by decide +kernel)
private theorem r61997 : OptReplay.Span certDb 61997 61998 :=
  OptReplay.advanceRup certDb 61997 [(27355,506), (278,465), (21868,467), (7510,512)] (by decide +kernel)
private theorem r61998 : OptReplay.Span certDb 61998 61999 :=
  OptReplay.advanceRup certDb 61998 [(21378,384), (61997,449), (7502,450), (23485,507), (27317,426), (31089,465), (27415,467), (7510,512)] (by decide +kernel)
private theorem r61999 : OptReplay.Span certDb 61999 62000 :=
  OptReplay.advanceRup certDb 61999 [(21378,384), (7452,378), (57046,274), (56228,330), (61998,338), (5039,267), (23347,315), (26741,451), (26740,441), (7502,448), (7500,442), (27355,506), (34023,425), (22399,402), (32053,409), (332,411), (7476,512)] (by decide +kernel)
private theorem r62000 : OptReplay.Span certDb 62000 62001 :=
  OptReplay.advanceRup certDb 62000 [(34250,466), (25946,451), (48865,500), (156,403), (45403,75), (56300,98), (26751,42), (59028,512)] (by decide +kernel)
private theorem r62001 : OptReplay.Span certDb 62001 62002 :=
  OptReplay.advanceRup certDb 62001 [(56114,31), (51538,79), (37031,512)] (by decide +kernel)
private theorem r62002 : OptReplay.Span certDb 62002 62003 :=
  OptReplay.advanceRup certDb 62002 [(55859,3), (40774,27), (35840,123), (7270,512)] (by decide +kernel)
private theorem r62003 : OptReplay.Span certDb 62003 62004 :=
  OptReplay.advanceRup certDb 62003 [(54563,255), (1015,145), (1012,177), (35183,217), (810,249), (7370,272), (41271,304), (7427,344), (7443,376), (49042,297), (58528,256), (55970,361), (60457,512)] (by decide +kernel)
private theorem r62004 : OptReplay.Span certDb 62004 62005 :=
  OptReplay.advanceRup certDb 62004 [(60457,273), (56612,512)] (by decide +kernel)
private theorem r62005 : OptReplay.Span certDb 62005 62006 :=
  OptReplay.advanceRup certDb 62005 [(56101,267), (56352,291), (13938,512)] (by decide +kernel)
private theorem r62006 : OptReplay.Span certDb 62006 62007 :=
  OptReplay.advanceRup certDb 62006 [(7267,6), (45746,71), (7319,66), (16551,18), (43463,512)] (by decide +kernel)
private theorem r62007 : OptReplay.Span certDb 62007 62008 :=
  OptReplay.advanceRup certDb 62007 [(7267,6), (45746,71), (7319,322), (45399,267), (52141,307), (24548,15), (34052,31), (7312,54), (13938,38), (33582,512)] (by decide +kernel)
private theorem r62008 : OptReplay.Span certDb 62008 62009 :=
  OptReplay.advanceRup certDb 62008 [(7267,6), (45746,71), (55987,91), (42993,51), (41887,19), (49862,35), (31433,67), (7319,322), (62007,275), (7286,22), (42096,370), (42192,39), (49956,63), (37884,266), (4052,315), (42645,347), (16596,512)] (by decide +kernel)
private theorem r62009 : OptReplay.Span certDb 62009 62010 :=
  OptReplay.advanceRup certDb 62009 [(7267,6), (60516,87), (45746,71), (54470,339), (62006,322), (45399,275), (45392,347), (51057,103), (7336,354), (29172,378), (3553,512)] (by decide +kernel)
private theorem r62010 : OptReplay.Span certDb 62010 62011 :=
  OptReplay.advanceRup certDb 62010 [(46560,15), (38304,39), (13938,512)] (by decide +kernel)
private theorem r62011 : OptReplay.Span certDb 62011 62012 :=
  OptReplay.advanceRup certDb 62011 [(43463,67), (55958,34), (7319,322), (43352,51), (56913,307), (7312,512)] (by decide +kernel)
private theorem r62012 : OptReplay.Span certDb 62012 62013 :=
  OptReplay.advanceRup certDb 62012 [(1010,169), (1013,145), (24629,339), (44778,129), (5550,201), (54703,192), (41299,256), (7346,384), (7416,328), (6136,209), (6015,225), (58506,401), (753,281), (662,337), (26490,321), (41919,361), (24653,265), (49477,457), (4719,353), (61945,448), (7460,392), (56512,441), (43638,167), (278,465), (2455,489), (7500,312), (58103,369), (7510,466), (38759,512)] (by decide +kernel)
private theorem r62013 : OptReplay.Span certDb 62013 62014 :=
  OptReplay.advanceRup certDb 62013 [(6020,225), (5549,201), (14073,512)] (by decide +kernel)
private theorem r62014 : OptReplay.Span certDb 62014 62015 :=
  OptReplay.advanceRup certDb 62014 [(61218,192), (49959,143), (26490,321), (923,191), (6049,167), (5807,239), (6044,199), (7405,312), (56320,368), (62013,169), (58103,128), (803,225), (46813,201), (14073,512)] (by decide +kernel)
private theorem r62015 : OptReplay.Span certDb 62015 62016 :=
  OptReplay.advanceRup certDb 62015 [(3775,359), (23567,271), (24653,265), (49959,143), (7360,136), (61218,192), (41919,361), (26490,321), (753,281), (58873,335), (24881,279), (50299,303), (54609,319), (62014,159), (41281,144), (61960,169), (44779,129), (6181,201), (41673,225), (50222,207), (41269,174), (54400,230), (7416,328), (4719,353), (43638,167), (58103,369), (56320,313), (7405,190), (5951,199), (862,239), (52879,512)] (by decide +kernel)
private theorem r62016 : OptReplay.Span certDb 62016 62017 :=
  OptReplay.advanceRup certDb 62016 [(24653,265), (34306,369), (7405,184), (14026,144), (1013,512)] (by decide +kernel)
private theorem r62017 : OptReplay.Span certDb 62017 62018 :=
  OptReplay.advanceRup certDb 62017 [(7405,184), (34212,160), (1011,512)] (by decide +kernel)
private theorem r62018 : OptReplay.Span certDb 62018 62019 :=
  OptReplay.advanceRup certDb 62018 [(6184,201), (52992,225), (43638,512)] (by decide +kernel)
private theorem r62019 : OptReplay.Span certDb 62019 62020 :=
  OptReplay.advanceRup certDb 62019 [(753,281), (41919,304), (34693,344), (56924,289), (50039,329), (544,313), (7381,160), (943,217), (994,185), (7405,190), (56002,207), (923,159), (7416,200), (14017,136), (6184,512)] (by decide +kernel)
private theorem r62020 : OptReplay.Span certDb 62020 62021 :=
  OptReplay.advanceRup certDb 62020 [(7405,190), (920,199), (37182,239), (56052,230), (52879,145), (44964,512)] (by decide +kernel)
private theorem r62021 : OptReplay.Span certDb 62021 62022 :=
  OptReplay.advanceRup certDb 62021 [(60457,305), (26490,321), (753,281), (62020,312), (56320,368), (4116,353), (4173,289), (7381,160), (909,225), (59690,233), (6202,145), (7431,230), (7435,238), (41281,158), (5779,512)] (by decide +kernel)
private theorem r62022 : OptReplay.Span certDb 62022 62023 :=
  OptReplay.advanceRup certDb 62022 [(632,311), (44865,335), (56348,319), (24653,265), (57033,359), (584,351), (55980,279), (4218,367), (56354,295), (62019,361), (60457,305), (41271,176), (62021,184), (1013,145), (1011,161), (882,233), (7381,288), (7435,238), (4173,369), (36328,247), (37408,143), (14026,512)] (by decide +kernel)
private theorem r62023 : OptReplay.Span certDb 62023 62024 :=
  OptReplay.advanceRup certDb 62023 [(60457,305), (41271,176), (40626,248), (53553,136), (21807,241), (1011,161), (1012,153), (753,281), (25120,287), (7486,358), (58105,230), (7377,158), (31190,367), (5930,215), (45797,150), (48909,512)] (by decide +kernel)
private theorem r62024 : OptReplay.Span certDb 62024 62025 :=
  OptReplay.advanceRup certDb 62024 [(45797,150), (6044,199), (5779,239), (14073,512)] (by decide +kernel)
private theorem r62025 : OptReplay.Span certDb 62025 62026 :=
  OptReplay.advanceRup certDb 62025 [(3626,313), (34306,512)] (by decide +kernel)
private theorem r62026 : OptReplay.Span certDb 62026 62027 :=
  OptReplay.advanceRup certDb 62026 [(7416,328), (4719,353), (26490,321), (662,337), (50375,215), (14081,376), (62025,369), (7439,246), (7479,288), (814,239), (5604,199), (42597,512)] (by decide +kernel)
private theorem r62027 : OptReplay.Span certDb 62027 62028 :=
  OptReplay.advanceRup certDb 62027 [(632,311), (60457,305), (41271,176), (62022,327), (18446,375), (52054,255), (24342,263), (44865,335), (56348,319), (26490,321), (942,217), (6015,225), (40626,248), (5550,201), (53553,136), (21807,241), (62023,294), (56354,366), (59017,286), (4200,351), (61611,359), (50222,207), (7416,328), (4719,353), (7431,230), (62024,159), (62026,151), (55897,199), (36751,239), (14073,512)] (by decide +kernel)
private theorem r62028 : OptReplay.Span certDb 62028 62029 :=
  OptReplay.advanceRup certDb 62028 [(34930,441), (49088,445), (7404,512)] (by decide +kernel)
private theorem r62029 : OptReplay.Span certDb 62029 62030 :=
  OptReplay.advanceRup certDb 62029 [(58907,441), (14116,488), (1662,505), (32086,449), (7524,378), (21860,425), (3597,299), (7488,512)] (by decide +kernel)
private theorem r62030 : OptReplay.Span certDb 62030 62031 :=
  OptReplay.advanceRup certDb 62030 [(50068,39), (40008,95), (1046,103), (49472,111), (60594,47), (1258,228), (36747,62), (35259,70), (41471,512)] (by decide +kernel)
private theorem r62031 : OptReplay.Span certDb 62031 62032 :=
  OptReplay.advanceRup certDb 62031 [(35071,107), (56079,43), (46480,91), (44216,83), (1105,115), (25150,59), (43463,67), (49271,500), (57706,512)] (by decide +kernel)
private theorem r62032 : OptReplay.Span certDb 62032 62033 :=
  OptReplay.advanceRup certDb 62032 [(36328,247), (45870,214), (50724,95), (56658,175), (45797,231), (923,191), (1234,148), (47012,213), (1264,244), (828,237), (5696,173), (58073,221), (1243,46), (32983,102), (52168,111), (23484,79), (56062,71), (54446,512)] (by decide +kernel)
private theorem r62033 : OptReplay.Span certDb 62033 62034 :=
  OptReplay.advanceRup certDb 62033 [(36328,247), (45870,214), (50724,95), (1234,148), (60546,157), (56658,175), (45797,231), (923,191), (47012,213), (62032,118), (62030,127), (37002,79), (57690,111), (54415,236), (59651,38), (60333,229), (1090,15), (52149,103), (1258,512)] (by decide +kernel)
private theorem r62034 : OptReplay.Span certDb 62034 62035 :=
  OptReplay.advanceRup certDb 62034 [(36328,247), (923,191), (1234,148), (62033,205), (51584,172), (51585,228), (1249,78), (43566,220), (37002,119), (1168,55), (1264,244), (51596,512)] (by decide +kernel)
private theorem r62035 : OptReplay.Span certDb 62035 62036 :=
  OptReplay.advanceRup certDb 62035 [(32183,369), (31714,512)] (by decide +kernel)
private theorem r62036 : OptReplay.Span certDb 62036 62037 :=
  OptReplay.advanceRup certDb 62036 [(44651,91), (56873,35), (7333,346), (7296,290), (56026,512)] (by decide +kernel)
private theorem r62037 : OptReplay.Span certDb 62037 62038 :=
  OptReplay.advanceRup certDb 62037 [(662,273), (661,297), (60585,512)] (by decide +kernel)
private theorem r62038 : OptReplay.Span certDb 62038 62039 :=
  OptReplay.advanceRup certDb 62038 [(662,273), (661,297), (43639,512)] (by decide +kernel)
private theorem r62039 : OptReplay.Span certDb 62039 62040 :=
  OptReplay.advanceRup certDb 62039 [(854,145), (21798,201), (7370,272), (7416,328), (30660,512)] (by decide +kernel)
private theorem r62040 : OptReplay.Span certDb 62040 62041 :=
  OptReplay.advanceRup certDb 62040 [(800,185), (881,201), (7405,312), (7416,328), (55883,512)] (by decide +kernel)
private theorem r62041 : OptReplay.Span certDb 62041 62042 :=
  OptReplay.advanceRup certDb 62041 [(45001,255), (56123,7), (60612,86), (52785,31), (56105,253), (51573,244), (46436,62), (828,237), (5680,189), (44232,54), (51608,512)] (by decide +kernel)
private theorem r62042 : OptReplay.Span certDb 62042 62043 :=
  OptReplay.advanceRup certDb 62042 [(56800,63), (35813,79), (36784,39), (7315,58), (7324,74), (7296,34), (7183,512)] (by decide +kernel)
private theorem r62043 : OptReplay.Span certDb 62043 62044 :=
  OptReplay.advanceRup certDb 62043 [(7324,74), (35810,39), (34681,35), (7296,512)] (by decide +kernel)
private theorem r62044 : OptReplay.Span certDb 62044 62045 :=
  OptReplay.advanceRup certDb 62044 [(53860,506), (53866,512)] (by decide +kernel)
private theorem r62045 : OptReplay.Span certDb 62045 62046 :=
  OptReplay.advanceRup certDb 62045 [(55859,3), (23629,43), (7268,512)] (by decide +kernel)
private theorem r62046 : OptReplay.Span certDb 62046 62047 :=
  OptReplay.advanceRup certDb 62046 [(587,335), (593,287), (13956,512)] (by decide +kernel)
private theorem r62047 : OptReplay.Span certDb 62047 62048 :=
  OptReplay.advanceRup certDb 62047 [(934,221), (5989,229), (56732,141), (7426,472), (7430,480), (7359,392), (40732,512)] (by decide +kernel)
private theorem r62048 : OptReplay.Span certDb 62048 62049 :=
  OptReplay.advanceRup certDb 62048 [(43535,149), (958,205), (5866,189), (57273,141), (5476,253), (962,173), (57478,221), (903,229), (1249,78), (1246,62), (54989,23), (54993,512)] (by decide +kernel)
private theorem r62049 : OptReplay.Span certDb 62049 62050 :=
  OptReplay.advanceRup certDb 62049 [(56806,141), (57126,228), (43677,188), (52172,512)] (by decide +kernel)
private theorem r62050 : OptReplay.Span certDb 62050 62051 :=
  OptReplay.advanceRup certDb 62050 [(874,149), (5651,245), (871,197), (53163,133), (7354,512)] (by decide +kernel)
private theorem r62051 : OptReplay.Span certDb 62051 62052 :=
  OptReplay.advanceRup certDb 62051 [(7374,180), (7354,196), (56645,512)] (by decide +kernel)
private theorem r62052 : OptReplay.Span certDb 62052 62053 :=
  OptReplay.advanceRup certDb 62052 [(62049,213), (62050,189), (7374,180), (62051,132), (55714,221), (52093,512)] (by decide +kernel)
private theorem r62053 : OptReplay.Span certDb 62053 62054 :=
  OptReplay.advanceRup certDb 62053 [(200,481), (35905,409), (13997,512)] (by decide +kernel)
private theorem r62054 : OptReplay.Span certDb 62054 62055 :=
  OptReplay.advanceRup certDb 62054 [(49345,389), (56276,445), (24503,493), (7404,440), (23576,437), (2963,433), (7400,512)] (by decide +kernel)
private theorem r62055 : OptReplay.Span certDb 62055 62056 :=
  OptReplay.advanceRup certDb 62055 [(59486,401), (46537,433), (56909,409), (23597,441), (7546,512)] (by decide +kernel)
private theorem r62056 : OptReplay.Span certDb 62056 62057 :=
  OptReplay.advanceRup certDb 62056 [(42015,129), (907,177), (17539,137), (939,217), (7348,168), (57407,512)] (by decide +kernel)
private theorem r62057 : OptReplay.Span certDb 62057 62058 :=
  OptReplay.advanceRup certDb 62057 [(7526,424), (7359,396), (59817,512)] (by decide +kernel)
private theorem r62058 : OptReplay.Span certDb 62058 62059 :=
  OptReplay.advanceRup certDb 62058 [(837,245), (58064,512)] (by decide +kernel)
private theorem r62059 : OptReplay.Span certDb 62059 62060 :=
  OptReplay.advanceRup certDb 62059 [(52992,249), (56773,512)] (by decide +kernel)
private theorem r62060 : OptReplay.Span certDb 62060 62061 :=
  OptReplay.advanceRup certDb 62060 [(5668,173), (56857,512)] (by decide +kernel)
private theorem r62061 : OptReplay.Span certDb 62061 62062 :=
  OptReplay.advanceRup certDb 62061 [(46560,95), (48877,71), (7300,512)] (by decide +kernel)
private theorem r62062 : OptReplay.Span certDb 62062 62063 :=
  OptReplay.advanceRup certDb 62062 [(38485,91), (62045,59), (7333,350), (7315,318), (590,512)] (by decide +kernel)
private theorem r62063 : OptReplay.Span certDb 62063 62064 :=
  OptReplay.advanceRup certDb 62063 [(22665,107), (22634,474), (1260,492), (85,485), (1257,482), (32168,507), (52776,467), (37976,512)] (by decide +kernel)
private theorem r62064 : OptReplay.Span certDb 62064 62065 :=
  OptReplay.advanceRup certDb 62064 [(719,311), (3816,375), (18295,279), (57133,327), (13944,512)] (by decide +kernel)
private theorem r62065 : OptReplay.Span certDb 62065 62066 :=
  OptReplay.advanceRup certDb 62065 [(7278,14), (7464,330), (56006,55), (671,307), (7312,512)] (by decide +kernel)
private theorem r62066 : OptReplay.Span certDb 62066 62067 :=
  OptReplay.advanceRup certDb 62066 [(21378,256), (7346,128), (48788,377), (28492,321), (7443,248), (7409,192), (812,153), (803,225), (46831,201), (51560,136), (56159,233), (39846,512)] (by decide +kernel)
private theorem r62067 : OptReplay.Span certDb 62067 62068 :=
  OptReplay.advanceRup certDb 62067 [(55859,83), (48709,19), (37808,67), (48414,99), (44651,123), (54436,11), (50478,51), (7320,74), (7307,58), (7312,306), (45403,501), (53156,275), (7438,496), (48454,400), (58100,425), (123,433), (34717,481), (7390,428), (7430,484), (14037,420), (33874,512)] (by decide +kernel)
private theorem r62068 : OptReplay.Span certDb 62068 62069 :=
  OptReplay.advanceRup certDb 62068 [(28492,321), (25752,305), (41271,176), (38966,361), (52879,145), (55859,83), (48709,19), (24653,273), (754,281), (7471,312), (48788,377), (14073,200), (46790,336), (6184,161), (56848,329), (50174,369), (7439,246), (33770,204), (54458,245), (980,181), (62067,91), (7333,346), (59088,114), (45392,267), (56026,291), (56913,307), (56863,379), (7312,50), (21379,432), (21536,11), (52150,275), (48454,400), (123,497), (23194,488), (37590,418), (7438,500), (22672,512)] (by decide +kernel)
private theorem r62069 : OptReplay.Span certDb 62069 62070 :=
  OptReplay.advanceRup certDb 62069 [(56062,71), (37808,67), (7319,322), (56031,31), (55967,23), (7288,62), (48310,95), (60516,7), (25752,305), (41271,176), (24653,273), (754,281), (7471,312), (38966,361), (28492,321), (48788,377), (34416,126), (45642,191), (42039,239), (56059,236), (58959,173), (50074,221), (48852,143), (19043,229), (42040,149), (1243,174), (1255,222), (55027,255), (1234,150), (49928,215), (56938,230), (50088,159), (7443,248), (1237,156), (48790,164), (50085,167), (50089,199), (7409,192), (43276,241), (48464,136), (62013,169), (62068,224), (907,201), (59904,217), (14081,336), (56848,329), (7416,206), (50174,369), (56004,247), (7439,512)] (by decide +kernel)
private theorem r62070 : OptReplay.Span certDb 62070 62071 :=
  OptReplay.advanceRup certDb 62070 [(26668,375), (19459,359), (7486,294), (42320,263), (25752,305), (24653,273), (754,281), (7471,312), (48788,377), (32381,286), (28437,351), (14081,336), (56848,329), (7416,206), (50174,369), (56004,247), (7439,512)] (by decide +kernel)
private theorem r62071 : OptReplay.Span certDb 62071 62072 :=
  OptReplay.advanceRup certDb 62071 [(26668,375), (738,297), (754,281), (25752,305), (48788,377), (62070,334), (16956,351), (4215,343), (14081,336), (22132,287), (56848,329), (7377,158), (55856,512)] (by decide +kernel)
private theorem r62072 : OptReplay.Span certDb 62072 62073 :=
  OptReplay.advanceRup certDb 62072 [(52059,175), (49275,206), (7391,168), (57301,159), (5557,153), (7377,512)] (by decide +kernel)
private theorem r62073 : OptReplay.Span certDb 62073 62074 :=
  OptReplay.advanceRup certDb 62073 [(56870,136), (45609,512)] (by decide +kernel)
private theorem r62074 : OptReplay.Span certDb 62074 62075 :=
  OptReplay.advanceRup certDb 62074 [(742,289), (7381,160), (50098,193), (49183,137), (59691,512)] (by decide +kernel)
private theorem r62075 : OptReplay.Span certDb 62075 62076 :=
  OptReplay.advanceRup certDb 62075 [(59691,136), (51530,512)] (by decide +kernel)
private theorem r62076 : OptReplay.Span certDb 62076 62077 :=
  OptReplay.advanceRup certDb 62076 [(35738,207), (56497,512)] (by decide +kernel)
private theorem r62077 : OptReplay.Span certDb 62077 62078 :=
  OptReplay.advanceRup certDb 62077 [(38966,361), (738,297), (48788,377), (4253,367), (699,319), (32175,263), (56354,343), (7435,238), (5820,151), (54563,255), (14065,184), (54703,192), (6136,209), (44778,129), (55472,512)] (by decide +kernel)
private theorem r62078 : OptReplay.Span certDb 62078 62079 :=
  OptReplay.advanceRup certDb 62078 [(38966,361), (26668,367), (32080,382), (3840,319), (24881,343), (7435,238), (53458,263), (55472,150), (5820,512)] (by decide +kernel)
private theorem r62079 : OptReplay.Span certDb 62079 62080 :=
  OptReplay.advanceRup certDb 62079 [(7391,168), (811,129), (5557,153), (1010,185), (918,223), (7435,238), (5820,151), (54563,255), (14065,318), (56498,351), (49486,224), (7427,216), (59904,512)] (by decide +kernel)
private theorem r62080 : OptReplay.Span certDb 62080 62081 :=
  OptReplay.advanceRup certDb 62080 [(890,231), (25752,305), (24653,273), (754,281), (7471,312), (38966,361), (738,297), (28492,321), (48788,377), (41267,166), (56137,199), (56128,175), (62077,303), (7391,168), (971,209), (5557,153), (811,129), (45005,241), (62078,375), (7439,368), (50174,328), (496,345), (56150,337), (25357,353), (62079,366), (509,327), (19459,359), (7409,192), (7431,224), (5522,512)] (by decide +kernel)
private theorem r62081 : OptReplay.Span certDb 62081 62082 :=
  OptReplay.advanceRup certDb 62081 [(4253,303), (19459,359), (25752,305), (24653,273), (754,281), (7471,312), (38966,361), (50174,328), (496,345), (56150,337), (25357,353), (58104,209), (7431,224), (7420,342), (59904,217), (3245,383), (7427,350), (18400,512)] (by decide +kernel)
private theorem r62082 : OptReplay.Span certDb 62082 62083 :=
  OptReplay.advanceRup certDb 62082 [(4253,303), (28437,287), (58685,263), (22181,512)] (by decide +kernel)
private theorem r62083 : OptReplay.Span certDb 62083 62084 :=
  OptReplay.advanceRup certDb 62083 [(890,231), (918,223), (742,289), (38966,361), (738,297), (25752,305), (48788,377), (62080,246), (40725,215), (45880,239), (5625,167), (7435,366), (26668,375), (4253,303), (19459,359), (62081,369), (20215,329), (50247,345), (62082,351), (7427,216), (5535,161), (59904,225), (797,241), (41278,310), (44107,262), (42173,512)] (by decide +kernel)
private theorem r62084 : OptReplay.Span certDb 62084 62085 :=
  OptReplay.advanceRup certDb 62084 [(23569,287), (39037,335), (7469,512)] (by decide +kernel)
private theorem r62085 : OptReplay.Span certDb 62085 62086 :=
  OptReplay.advanceRup certDb 62085 [(7278,10), (35768,512)] (by decide +kernel)
private theorem r62086 : OptReplay.Span certDb 62086 62087 :=
  OptReplay.advanceRup certDb 62086 [(565,331), (44207,339), (4682,283), (45392,347), (45399,275), (3553,379), (57588,512)] (by decide +kernel)
private theorem r62087 : OptReplay.Span certDb 62087 62088 :=
  OptReplay.advanceRup certDb 62087 [(22634,474), (22672,419), (26809,443), (41450,445), (1245,512)] (by decide +kernel)
private theorem r62088 : OptReplay.Span certDb 62088 62089 :=
  OptReplay.advanceRup certDb 62088 [(635,263), (633,311), (38059,271), (384,383), (7457,294), (18400,512)] (by decide +kernel)
private theorem r62089 : OptReplay.Span certDb 62089 62090 :=
  OptReplay.advanceRup certDb 62089 [(45392,267), (56913,307), (56863,379), (7278,14), (7312,54), (7345,126), (34861,62), (56504,102), (47092,512)] (by decide +kernel)
private theorem r62090 : OptReplay.Span certDb 62090 62091 :=
  OptReplay.advanceRup certDb 62090 [(55967,23), (46560,15), (48310,103), (1145,79), (37117,63), (54504,512)] (by decide +kernel)
private theorem r62091 : OptReplay.Span certDb 62091 62092 :=
  OptReplay.advanceRup certDb 62091 [(633,311), (56913,307), (7312,54), (45392,267), (607,331), (62089,382), (7278,14), (3245,367), (34861,62), (45066,31), (56504,102), (44587,111), (13952,282), (7339,362), (43485,512)] (by decide +kernel)
private theorem r62092 : OptReplay.Span certDb 62092 62093 :=
  OptReplay.advanceRup certDb 62092 [(62088,351), (55980,327), (633,311), (7305,298), (62090,95), (7333,346), (56026,291), (56913,307), (25435,79), (7312,54), (62091,270), (58030,111), (30098,31), (33285,39), (38370,295), (7296,512)] (by decide +kernel)
private theorem r62093 : OptReplay.Span certDb 62093 62094 :=
  OptReplay.advanceRup certDb 62093 [(62088,351), (55980,327), (633,311), (45392,267), (56913,307), (25435,79), (56863,379), (7312,54), (62091,270), (36157,127), (48275,383), (7345,512)] (by decide +kernel)
private theorem r62094 : OptReplay.Span certDb 62094 62095 :=
  OptReplay.advanceRup certDb 62094 [(7368,222), (819,167), (36328,239), (49275,255), (7409,320), (48446,512)] (by decide +kernel)
private theorem r62095 : OptReplay.Span certDb 62095 62096 :=
  OptReplay.advanceRup certDb 62095 [(41778,405), (41902,428), (24511,477), (23508,420), (325,445), (36796,485), (7426,472), (37249,499), (31200,497), (7522,512)] (by decide +kernel)
private theorem r62096 : OptReplay.Span certDb 62096 62097 :=
  OptReplay.advanceRup certDb 62096 [(41778,405), (7369,400), (21563,459), (100,491), (22942,443), (40577,445), (7508,456), (7520,488), (58963,449), (46864,385), (1650,465), (16644,512)] (by decide +kernel)
private theorem r62097 : OptReplay.Span certDb 62097 62098 :=
  OptReplay.advanceRup certDb 62097 [(1251,468), (46595,395), (48478,453), (48762,389), (62095,419), (21380,426), (1239,420), (7478,416), (34571,412), (62096,499), (7522,496), (31200,473), (54,481), (7426,476), (7430,484), (2255,512)] (by decide +kernel)
private theorem r62098 : OptReplay.Span certDb 62098 62099 :=
  OptReplay.advanceRup certDb 62098 [(87,397), (48479,512)] (by decide +kernel)
private theorem r62099 : OptReplay.Span certDb 62099 62100 :=
  OptReplay.advanceRup certDb 62099 [(121,465), (116,481), (14079,476), (7430,484), (2255,512)] (by decide +kernel)
private theorem r62100 : OptReplay.Span certDb 62100 62101 :=
  OptReplay.advanceRup certDb 62100 [(46595,395), (21380,426), (7478,416), (62099,497), (7522,498), (21563,459), (100,491), (7508,456), (7520,488), (25953,512)] (by decide +kernel)
private theorem r62101 : OptReplay.Span certDb 62101 62102 :=
  OptReplay.advanceRup certDb 62101 [(59233,467), (1251,468), (41778,405), (48762,389), (24325,420), (34571,412), (62100,418), (34957,451), (41902,428), (24511,477), (325,445), (7426,472), (14079,464), (27830,491), (28579,512)] (by decide +kernel)
private theorem r62102 : OptReplay.Span certDb 62102 62103 :=
  OptReplay.advanceRup certDb 62102 [(7416,200), (59233,467), (1251,468), (41778,405), (49275,255), (31172,377), (41326,321), (7443,248), (7409,192), (56161,129), (48448,136), (939,217), (47385,209), (53884,176), (46790,336), (5551,185), (21798,241), (21601,145), (907,225), (23662,369), (7405,312), (7369,400), (48450,289), (4473,361), (62097,505), (62101,396), (55954,477), (56119,429), (55928,509), (7426,472), (14079,464), (32782,459), (31148,457), (7508,512)] (by decide +kernel)
private theorem r62103 : OptReplay.Span certDb 62103 62104 :=
  OptReplay.advanceRup certDb 62103 [(62094,192), (56688,512)] (by decide +kernel)
private theorem r62104 : OptReplay.Span certDb 62104 62105 :=
  OptReplay.advanceRup certDb 62104 [(49275,255), (48459,321), (38842,240), (53880,512)] (by decide +kernel)
private theorem r62105 : OptReplay.Span certDb 62105 62106 :=
  OptReplay.advanceRup certDb 62105 [(34004,393), (7359,396), (55928,509), (7442,512)] (by decide +kernel)
private theorem r62106 : OptReplay.Span certDb 62106 62107 :=
  OptReplay.advanceRup certDb 62106 [(7368,222), (36328,239), (59233,467), (1251,468), (41778,405), (48478,453), (7416,200), (62102,257), (21378,384), (41299,128), (62103,184), (49173,137), (7360,264), (62104,193), (7409,320), (7408,448), (278,465), (26481,401), (7510,336), (7369,144), (52805,281), (48511,217), (14017,512)] (by decide +kernel)
private theorem r62107 : OptReplay.Span certDb 62107 62108 :=
  OptReplay.advanceRup certDb 62107 [(49173,137), (7360,264), (62104,193), (29417,321), (7409,512)] (by decide +kernel)
private theorem r62108 : OptReplay.Span certDb 62108 62109 :=
  OptReplay.advanceRup certDb 62108 [(7368,222), (36328,239), (21378,384), (41299,128), (62107,185), (7405,312), (62094,192), (62103,201), (33575,321), (45412,361), (910,225), (14073,512)] (by decide +kernel)
private theorem r62109 : OptReplay.Span certDb 62109 62110 :=
  OptReplay.advanceRup certDb 62109 [(36328,239), (53872,201), (53873,248), (910,225), (53906,241), (41930,217), (14073,360), (58897,337), (49485,377), (14081,512)] (by decide +kernel)
private theorem r62110 : OptReplay.Span certDb 62110 62111 :=
  OptReplay.advanceRup certDb 62110 [(23674,368), (49485,377), (38966,265), (4473,337), (56199,289), (4086,305), (7443,248), (13994,168), (41271,176), (58889,512)] (by decide +kernel)
private theorem r62111 : OptReplay.Span certDb 62111 62112 :=
  OptReplay.advanceRup certDb 62111 [(55980,327), (7409,192), (4215,335), (3245,383), (19459,359), (62088,351), (635,263), (633,311), (14073,224), (909,161), (50938,169), (7348,136), (36842,241), (40360,217), (48449,264), (62070,512)] (by decide +kernel)
private theorem r62112 : OptReplay.Span certDb 62112 62113 :=
  OptReplay.advanceRup certDb 62112 [(29419,321), (48788,377), (25752,305), (56848,337), (48464,136), (41271,176), (46790,512)] (by decide +kernel)
private theorem r62113 : OptReplay.Span certDb 62113 62114 :=
  OptReplay.advanceRup certDb 62113 [(55980,327), (29419,321), (7409,192), (819,167), (36328,239), (4215,335), (3245,383), (19459,359), (62088,351), (635,263), (633,311), (23674,368), (62109,129), (62110,361), (62111,200), (62112,265), (7360,136), (46985,169), (17539,176), (13994,288), (48450,512)] (by decide +kernel)
private theorem r62114 : OptReplay.Span certDb 62114 62115 :=
  OptReplay.advanceRup certDb 62114 [(49959,143), (7368,222), (4215,335), (3245,383), (19459,359), (1246,188), (59233,467), (1251,468), (41778,405), (48478,453), (49275,255), (62088,351), (635,263), (55980,327), (633,311), (36328,239), (819,167), (32999,213), (33418,181), (51869,197), (62106,328), (62108,256), (29419,321), (7409,192), (62113,313), (7405,184), (56653,265), (48447,248), (7360,136), (809,169), (54695,176), (21598,129), (5551,201), (13994,288), (6015,225), (42597,512)] (by decide +kernel)
private theorem r62115 : OptReplay.Span certDb 62115 62116 :=
  OptReplay.advanceRup certDb 62115 [(36496,369), (7405,184), (56653,265), (7439,240), (7360,136), (21807,512)] (by decide +kernel)
private theorem r62116 : OptReplay.Span certDb 62116 62117 :=
  OptReplay.advanceRup certDb 62116 [(942,217), (39424,169), (21807,241), (13994,288), (31915,337), (3625,377), (14081,512)] (by decide +kernel)
private theorem r62117 : OptReplay.Span certDb 62117 62118 :=
  OptReplay.advanceRup certDb 62117 [(47456,506), (1653,489), (46094,491), (7520,512)] (by decide +kernel)
private theorem r62118 : OptReplay.Span certDb 62118 62119 :=
  OptReplay.advanceRup certDb 62118 [(121,497), (7520,488), (22894,408), (2420,473), (46270,450), (39047,512)] (by decide +kernel)
private theorem r62119 : OptReplay.Span certDb 62119 62120 :=
  OptReplay.advanceRup certDb 62119 [(47452,281), (13994,288), (31915,337), (3625,377), (7510,464), (14081,216), (35116,145), (7369,400), (121,497), (62118,490), (34245,507), (23233,459), (100,499), (14127,472), (32572,411), (2821,409), (7476,512)] (by decide +kernel)
private theorem r62120 : OptReplay.Span certDb 62120 62121 :=
  OptReplay.advanceRup certDb 62120 [(31915,337), (3625,377), (58889,512)] (by decide +kernel)
private theorem r62121 : OptReplay.Span certDb 62121 62122 :=
  OptReplay.advanceRup certDb 62121 [(7510,464), (58889,376), (25226,345), (444,281), (48463,425), (34725,473), (7516,474), (7426,476), (35193,420), (25424,461), (56347,485), (34804,411), (7430,480), (7476,408), (56676,512)] (by decide +kernel)
private theorem r62122 : OptReplay.Span certDb 62122 62123 :=
  OptReplay.advanceRup certDb 62122 [(7516,474), (7426,476), (35193,420), (25424,461), (56347,485), (34804,411), (7430,480), (7476,408), (56676,512)] (by decide +kernel)
private theorem r62123 : OptReplay.Span certDb 62123 62124 :=
  OptReplay.advanceRup certDb 62123 [(48463,425), (34725,512)] (by decide +kernel)
private theorem r62124 : OptReplay.Span certDb 62124 62125 :=
  OptReplay.advanceRup certDb 62124 [(23348,416), (2856,512)] (by decide +kernel)
private theorem r62125 : OptReplay.Span certDb 62125 62126 :=
  OptReplay.advanceRup certDb 62125 [(7369,400), (244,449), (2428,489), (50412,504), (16644,384), (56516,512)] (by decide +kernel)
private theorem r62126 : OptReplay.Span certDb 62126 62127 :=
  OptReplay.advanceRup certDb 62126 [(7369,400), (59233,467), (62124,409), (7476,410), (62125,417), (7478,418), (41424,491), (34466,498), (2057,512)] (by decide +kernel)
private theorem r62127 : OptReplay.Span certDb 62127 62128 :=
  OptReplay.advanceRup certDb 62127 [(1251,468), (41778,405), (7478,418), (41902,428), (24511,477), (1254,474), (14079,504), (58203,488), (27843,512)] (by decide +kernel)
private theorem r62128 : OptReplay.Span certDb 62128 62129 :=
  OptReplay.advanceRup certDb 62128 [(53884,176), (23674,368), (59233,467), (1251,468), (41778,405), (48762,389), (62119,168), (971,209), (6091,217), (6200,145), (7369,400), (62120,289), (62121,336), (616,345), (24149,281), (36069,305), (62122,472), (62123,465), (62126,424), (56743,480), (62127,416), (244,449), (357,385), (16644,512)] (by decide +kernel)
private theorem r62129 : OptReplay.Span certDb 62129 62130 :=
  OptReplay.advanceRup certDb 62129 [(62110,361), (23674,368), (7409,192), (59233,467), (1251,468), (41778,405), (48762,389), (7360,136), (53876,248), (48449,225), (53884,176), (62128,240), (852,145), (797,217), (49349,169), (7369,400), (58103,273), (47452,281), (13994,288), (22549,345), (62122,472), (31915,337), (3625,377), (7510,464), (62118,490), (2821,409), (34245,507), (23233,459), (100,499), (7476,410), (32572,512)] (by decide +kernel)
private theorem r62130 : OptReplay.Span certDb 62130 62131 :=
  OptReplay.advanceRup certDb 62130 [(121,497), (62118,490), (34245,507), (23233,459), (100,499), (14127,472), (32572,411), (2821,409), (7476,512)] (by decide +kernel)
private theorem r62131 : OptReplay.Span certDb 62131 62132 :=
  OptReplay.advanceRup certDb 62131 [(55980,327), (7409,192), (3245,383), (49959,143), (59233,467), (1251,468), (41778,405), (62088,351), (635,263), (633,311), (62115,312), (62110,361), (62129,264), (48788,377), (25752,305), (754,281), (56848,337), (7443,248), (34231,209), (41271,176), (7510,464), (58889,169), (53553,136), (46790,201), (62130,401), (7369,144), (1021,153), (852,241), (5536,217), (62071,512)] (by decide +kernel)
private theorem r62132 : OptReplay.Span certDb 62132 62133 :=
  OptReplay.advanceRup certDb 62132 [(6181,177), (21601,137), (41271,304), (7360,264), (58928,337), (31370,512)] (by decide +kernel)
private theorem r62133 : OptReplay.Span certDb 62133 62134 :=
  OptReplay.advanceRup certDb 62133 [(23662,369), (52200,512)] (by decide +kernel)
private theorem r62134 : OptReplay.Span certDb 62134 62135 :=
  OptReplay.advanceRup certDb 62134 [(49275,255), (7416,200), (31172,377), (939,217), (7443,248), (5549,169), (56679,153), (62133,337), (49330,265), (14081,240), (7360,136), (21798,177), (45614,512)] (by decide +kernel)
private theorem r62135 : OptReplay.Span certDb 62135 62136 :=
  OptReplay.advanceRup certDb 62135 [(7510,464), (14081,376), (25226,345), (444,281), (3625,289), (62122,472), (62123,512)] (by decide +kernel)
private theorem r62136 : OptReplay.Span certDb 62136 62137 :=
  OptReplay.advanceRup certDb 62136 [(58752,418), (41424,512)] (by decide +kernel)
private theorem r62137 : OptReplay.Span certDb 62137 62138 :=
  OptReplay.advanceRup certDb 62137 [(7376,412), (7476,410), (332,443), (62136,491), (7520,488), (34570,477), (2428,417), (1254,474), (7478,418), (2809,512)] (by decide +kernel)
private theorem r62138 : OptReplay.Span certDb 62138 62139 :=
  OptReplay.advanceRup certDb 62138 [(4215,335), (3245,383), (49959,143), (59233,467), (1251,468), (41778,405), (48762,389), (49275,255), (62088,351), (55980,327), (633,311), (41326,321), (7409,192), (62134,328), (62115,312), (62131,128), (23674,368), (53872,201), (53873,248), (997,145), (910,225), (970,209), (53906,241), (811,169), (812,153), (41930,217), (7369,400), (62071,265), (62135,336), (616,345), (31926,289), (36069,305), (4473,361), (5061,281), (62122,472), (62123,465), (62137,408), (2856,417), (56536,480), (62127,512)] (by decide +kernel)
private theorem r62139 : OptReplay.Span certDb 62139 62140 :=
  OptReplay.advanceRup certDb 62139 [(41299,128), (21378,384), (1044,145), (1042,153), (49186,185), (7369,400), (7371,176), (27696,465), (23959,201), (53912,241), (7510,336), (7416,328), (7439,368), (41724,512)] (by decide +kernel)
private theorem r62140 : OptReplay.Span certDb 62140 62141 :=
  OptReplay.advanceRup certDb 62140 [(29417,321), (24065,369), (53880,241), (7439,512)] (by decide +kernel)
private theorem r62141 : OptReplay.Span certDb 62141 62142 :=
  OptReplay.advanceRup certDb 62141 [(56688,184), (38842,512)] (by decide +kernel)
private theorem r62142 : OptReplay.Span certDb 62142 62143 :=
  OptReplay.advanceRup certDb 62142 [(7439,368), (62141,193), (7409,320), (7408,448), (4136,337), (278,465), (7510,512)] (by decide +kernel)
private theorem r62143 : OptReplay.Span certDb 62143 62144 :=
  OptReplay.advanceRup certDb 62143 [(278,465), (26481,401), (7510,336), (7369,144), (5054,289), (4136,369), (42015,225), (852,177), (14049,512)] (by decide +kernel)
private theorem r62144 : OptReplay.Span certDb 62144 62145 :=
  OptReplay.advanceRup certDb 62144 [(49275,255), (62088,351), (635,263), (55980,327), (633,311), (7305,298), (60516,7), (55967,23), (7267,2), (37808,67), (48709,19), (55859,83), (23487,11), (56049,74), (48414,91), (39203,51), (1068,123), (38302,107), (38400,114), (1138,27), (23222,58), (57123,492), (1096,35), (57979,402), (48478,453), (59233,467), (1251,468), (41778,405), (62092,150), (49959,143), (62093,347), (7333,94), (46560,15), (48310,103), (52837,55), (40008,127), (1145,79), (37117,63), (50442,215), (7312,306), (1249,204), (33393,221), (671,331), (723,291), (707,315), (56912,363), (53156,275), (650,339), (36593,191), (32882,149), (13961,286), (23638,355), (55888,157), (1246,188), (34772,319), (56720,366), (743,271), (32885,229), (19459,359), (3245,383), (4215,335), (7278,266), (33453,159), (40782,253), (7345,378), (36068,371), (7368,222), (3613,283), (61809,199), (62098,501), (62114,247), (1264,244), (50329,238), (5806,167), (8895,180), (5699,197), (835,213), (62138,257), (21378,384), (41299,128), (62139,137), (7360,264), (62140,329), (7416,200), (62142,240), (53880,320), (62143,449), (7408,192), (910,225), (56931,177), (51560,249), (939,217), (41271,304), (7443,376), (14017,280), (40616,337), (55895,296), (3732,512)] (by decide +kernel)
private theorem r62145 : OptReplay.Span certDb 62145 62146 :=
  OptReplay.advanceRup certDb 62145 [(49928,175), (56723,166), (5929,231), (7391,296), (7431,352), (52959,512)] (by decide +kernel)
private theorem r62146 : OptReplay.Span certDb 62146 62147 :=
  OptReplay.advanceRup certDb 62146 [(633,311), (41271,304), (27347,264), (55970,361), (62088,351), (635,263), (922,167), (37182,239), (923,159), (55997,247), (7435,366), (19459,359), (61795,271), (14017,280), (40616,337), (55895,296), (3732,512)] (by decide +kernel)
private theorem r62147 : OptReplay.Span certDb 62147 62148 :=
  OptReplay.advanceRup certDb 62147 [(58273,15), (42192,39), (7271,512)] (by decide +kernel)
private theorem r62148 : OptReplay.Span certDb 62148 62149 :=
  OptReplay.advanceRup certDb 62148 [(707,315), (56912,363), (56913,347), (7333,94), (1055,31), (55965,63), (57244,111), (13979,512)] (by decide +kernel)
private theorem r62149 : OptReplay.Span certDb 62149 62150 :=
  OptReplay.advanceRup certDb 62149 [(26036,110), (57369,512)] (by decide +kernel)
private theorem r62150 : OptReplay.Span certDb 62150 62151 :=
  OptReplay.advanceRup certDb 62150 [(7345,378), (37925,331), (51649,291), (13938,266), (3553,355), (3613,283), (13940,512)] (by decide +kernel)
private theorem r62151 : OptReplay.Span certDb 62151 62152 :=
  OptReplay.advanceRup certDb 62151 [(7267,6), (36206,94), (49955,103), (17282,15), (49954,127), (38304,39), (62149,31), (62150,122), (1061,115), (41890,91), (7342,370), (23103,267), (62010,290), (56167,339), (3487,379), (13992,512)] (by decide +kernel)
private theorem r62152 : OptReplay.Span certDb 62152 62153 :=
  OptReplay.advanceRup certDb 62152 [(7305,298), (7272,22), (62147,126), (62148,307), (7312,54), (42005,95), (45736,15), (23622,63), (47092,103), (37698,31), (23555,111), (7282,78), (38780,239), (1261,236), (48772,245), (7414,230), (54453,215), (58733,512)] (by decide +kernel)
private theorem r62153 : OptReplay.Span certDb 62153 62154 :=
  OptReplay.advanceRup certDb 62153 [(633,311), (23292,383), (55980,327), (36206,94), (49955,103), (17282,15), (49954,127), (38304,39), (62149,31), (7345,378), (7299,54), (37925,331), (51649,291), (56121,315), (7296,294), (38370,271), (7469,286), (7278,266), (34772,319), (45392,347), (3613,283), (16596,62), (13952,78), (56730,512)] (by decide +kernel)
private theorem r62154 : OptReplay.Span certDb 62154 62155 :=
  OptReplay.advanceRup certDb 62154 [(62144,87), (62088,351), (635,263), (633,311), (7305,298), (23292,383), (62151,2), (37808,67), (23487,11), (48414,91), (39203,51), (1068,123), (59088,114), (1096,35), (62153,7), (7272,22), (62147,126), (62148,307), (7312,54), (42005,95), (45736,15), (7333,346), (45392,267), (56026,291), (16556,294), (7278,270), (38370,512)] (by decide +kernel)
private theorem r62155 : OptReplay.Span certDb 62155 62156 :=
  OptReplay.advanceRup certDb 62155 [(24881,375), (62154,334), (45736,15), (4945,271), (7278,512)] (by decide +kernel)
private theorem r62156 : OptReplay.Span certDb 62156 62157 :=
  OptReplay.advanceRup certDb 62156 [(606,339), (41794,370), (3963,512)] (by decide +kernel)
private theorem r62157 : OptReplay.Span certDb 62157 62158 :=
  OptReplay.advanceRup certDb 62157 [(49275,255), (51373,214), (7389,166), (49928,175), (817,231), (825,143), (48477,512)] (by decide +kernel)
private theorem r62158 : OptReplay.Span certDb 62158 62159 :=
  OptReplay.advanceRup certDb 62158 [(36069,329), (53914,264), (14017,280), (40616,512)] (by decide +kernel)
private theorem r62159 : OptReplay.Span certDb 62159 62160 :=
  OptReplay.advanceRup certDb 62159 [(21778,185), (21601,193), (62094,512)] (by decide +kernel)
private theorem r62160 : OptReplay.Span certDb 62160 62161 :=
  OptReplay.advanceRup certDb 62160 [(41271,304), (53914,264), (62158,337), (39847,329), (41275,296), (25755,376), (14017,280), (3732,512)] (by decide +kernel)
private theorem r62161 : OptReplay.Span certDb 62161 62162 :=
  OptReplay.advanceRup certDb 62161 [(41271,304), (7330,126), (51036,14), (60594,47), (61681,39), (58918,23), (62157,222), (45793,150), (5610,159), (51575,149), (820,143), (818,215), (49275,255), (62108,256), (29419,321), (39847,265), (35985,377), (53886,249), (7443,512)] (by decide +kernel)
private theorem r62162 : OptReplay.Span certDb 62162 62163 :=
  OptReplay.advanceRup certDb 62162 [(41271,304), (7330,126), (60594,47), (61681,39), (58918,23), (49275,255), (41326,321), (31172,377), (25752,265), (7443,248), (53886,512)] (by decide +kernel)
private theorem r62163 : OptReplay.Span certDb 62163 62164 :=
  OptReplay.advanceRup certDb 62163 [(7330,126), (51036,14), (60594,47), (61681,39), (58918,23), (1264,246), (62157,222), (45793,150), (5610,159), (51575,149), (820,143), (818,215), (53916,239), (41271,304), (62161,329), (7416,200), (62162,257), (21378,384), (41299,128), (62103,184), (49173,137), (53914,264), (62104,193), (7408,448), (26481,401), (278,465), (7369,144), (7510,336), (48511,217), (62158,512)] (by decide +kernel)
private theorem r62164 : OptReplay.Span certDb 62164 62165 :=
  OptReplay.advanceRup certDb 62164 [(62157,222), (820,143), (818,215), (21378,384), (41299,128), (62108,329), (7416,200), (23959,137), (983,169), (907,225), (56931,193), (46813,249), (62103,184), (7408,448), (62105,504), (1013,145), (41741,512)] (by decide +kernel)
private theorem r62165 : OptReplay.Span certDb 62165 62166 :=
  OptReplay.advanceRup certDb 62165 [(35985,377), (25752,265), (23959,129), (46790,336), (983,169), (13994,288), (5063,512)] (by decide +kernel)
private theorem r62166 : OptReplay.Span certDb 62166 62167 :=
  OptReplay.advanceRup certDb 62166 [(820,143), (819,167), (818,215), (4215,335), (3245,383), (511,319), (62088,351), (635,263), (24881,375), (49275,255), (25752,265), (35985,377), (7360,136), (7443,248), (62165,201), (7416,328), (62113,313), (36069,337), (56696,289), (7405,184), (58889,169), (13994,128), (44778,512)] (by decide +kernel)
private theorem r62167 : OptReplay.Span certDb 62167 62168 :=
  OptReplay.advanceRup certDb 62167 [(633,311), (55980,327), (635,263), (62088,351), (511,319), (3245,383), (4215,335), (62157,222), (62166,305), (49275,255), (41326,321), (7409,192), (820,143), (818,215), (24881,375), (62113,313), (36496,369), (7405,184), (49931,376), (39050,272), (43012,241), (6015,225), (942,217), (40626,248), (62026,200), (5550,512)] (by decide +kernel)
private theorem r62168 : OptReplay.Span certDb 62168 62169 :=
  OptReplay.advanceRup certDb 62168 [(7330,126), (60594,47), (7305,298), (62088,351), (635,263), (55980,327), (633,311), (49275,255), (4871,259), (45392,267), (56026,291), (56913,307), (610,315), (606,339), (7312,54), (47092,103), (37698,31), (58527,111), (62155,70), (61681,39), (51036,14), (58918,23), (7296,294), (38370,271), (4530,359), (62156,363), (7339,366), (511,319), (3245,383), (4215,335), (59017,286), (13979,62), (56063,79), (1249,204), (44780,191), (53915,199), (52678,245), (1264,246), (62157,222), (53916,239), (45793,150), (818,215), (5610,159), (820,143), (1261,236), (1252,212), (51575,149), (19107,229), (869,173), (868,197), (870,141), (56765,253), (62163,176), (62164,256), (41326,321), (7409,192), (62166,305), (21379,432), (62167,329), (7416,200), (31172,377), (56931,129), (6181,145), (7443,248), (7369,400), (48448,136), (123,497), (21798,241), (7438,512)] (by decide +kernel)
private theorem r62169 : OptReplay.Span certDb 62169 62170 :=
  OptReplay.advanceRup certDb 62169 [(27344,498), (27317,426), (37351,475), (100,491), (22942,443), (39200,420), (1254,476), (34571,412), (34570,512)] (by decide +kernel)
private theorem r62170 : OptReplay.Span certDb 62170 62171 :=
  OptReplay.advanceRup certDb 62170 [(635,263), (7457,294), (4530,359), (62088,351), (55980,327), (633,311), (49275,255), (23292,383), (7469,286), (7507,366), (34772,319), (62167,329), (41326,321), (7416,200), (7409,192), (56931,512)] (by decide +kernel)
private theorem r62171 : OptReplay.Span certDb 62171 62172 :=
  OptReplay.advanceRup certDb 62171 [(56720,287), (7339,362), (7291,282), (4382,275), (56384,355), (28470,512)] (by decide +kernel)
private theorem r62172 : OptReplay.Span certDb 62172 62173 :=
  OptReplay.advanceRup certDb 62172 [(633,311), (62170,177), (41271,304), (50133,137), (25752,265), (53914,512)] (by decide +kernel)
private theorem r62173 : OptReplay.Span certDb 62173 62174 :=
  OptReplay.advanceRup certDb 62173 [(818,215), (41285,150), (5610,159), (820,143), (36328,239), (55997,191), (635,263), (7457,294), (4530,359), (4215,335), (3245,383), (511,319), (62088,351), (55980,327), (633,311), (24881,375), (49275,255), (41326,321), (7409,192), (7502,448), (62172,129), (7346,384), (61640,401), (7369,144), (53998,241), (995,185), (7438,496), (7405,312), (38852,393), (62113,329), (7460,264), (7416,200), (48464,136), (62159,512)] (by decide +kernel)
private theorem r62174 : OptReplay.Span certDb 62174 62175 :=
  OptReplay.advanceRup certDb 62174 [(49275,255), (48459,321), (997,145), (7502,448), (7369,400), (26481,512)] (by decide +kernel)
private theorem r62175 : OptReplay.Span certDb 62175 62176 :=
  OptReplay.advanceRup certDb 62175 [(62174,193), (62094,184), (7408,448), (49173,137), (62107,329), (26481,401), (7416,200), (7369,144), (48511,217), (974,209), (48520,169), (1013,177), (62160,512)] (by decide +kernel)
private theorem r62176 : OptReplay.Span certDb 62176 62177 :=
  OptReplay.advanceRup certDb 62176 [(974,209), (1044,137), (1013,177), (21599,217), (6187,169), (62160,512)] (by decide +kernel)
private theorem r62177 : OptReplay.Span certDb 62177 62178 :=
  OptReplay.advanceRup certDb 62177 [(41299,128), (940,153), (805,249), (5997,225), (6095,169), (7443,376), (14055,312), (41283,352), (3673,512)] (by decide +kernel)
private theorem r62178 : OptReplay.Span certDb 62178 62179 :=
  OptReplay.advanceRup certDb 62178 [(41299,128), (49275,255), (7409,320), (62094,184), (7408,448), (48455,345), (48456,264), (29417,329), (36684,361), (7416,200), (62176,145), (7369,400), (277,465), (7510,336), (5054,289), (52805,281), (62177,217), (14017,136), (53882,177), (1033,161), (41271,304), (16691,312), (23737,512)] (by decide +kernel)
private theorem r62179 : OptReplay.Span certDb 62179 62180 :=
  OptReplay.advanceRup certDb 62179 [(910,225), (21598,185), (34420,201), (7405,312), (7416,328), (14073,360), (45412,512)] (by decide +kernel)
private theorem r62180 : OptReplay.Span certDb 62180 62181 :=
  OptReplay.advanceRup certDb 62180 [(818,215), (41285,150), (5610,159), (820,143), (819,167), (36328,239), (55997,191), (635,263), (7457,294), (4530,359), (4215,335), (3245,383), (511,319), (62088,351), (55980,327), (633,311), (49275,255), (62173,257), (41299,128), (62175,385), (21378,258), (652,339), (62178,192), (48459,321), (910,225), (62179,137), (53914,264), (62104,185), (48465,200), (62103,512)] (by decide +kernel)
private theorem r62181 : OptReplay.Span certDb 62181 62182 :=
  OptReplay.advanceRup certDb 62181 [(51184,259), (733,291), (56101,363), (673,331), (42645,371), (58745,339), (56417,283), (56790,379), (42096,274), (13952,78), (4879,315), (6316,63), (13979,512)] (by decide +kernel)
private theorem r62182 : OptReplay.Span certDb 62182 62183 :=
  OptReplay.advanceRup certDb 62182 [(818,215), (36328,239), (819,167), (41285,150), (1252,212), (56897,230), (1261,236), (1240,164), (47012,149), (57405,197), (62052,156), (62180,244), (54458,512)] (by decide +kernel)
private theorem r62183 : OptReplay.Span certDb 62183 62184 :=
  OptReplay.advanceRup certDb 62183 [(635,263), (7457,294), (4530,359), (55980,327), (633,311), (24881,375), (49275,255), (41299,128), (62139,137), (21378,384), (7360,264), (62140,329), (7416,200), (62142,240), (53880,320), (62143,449), (7408,192), (910,225), (51560,249), (56931,177), (879,233), (939,217), (62146,377), (7443,512)] (by decide +kernel)
private theorem r62184 : OptReplay.Span certDb 62184 62185 :=
  OptReplay.advanceRup certDb 62184 [(62134,328), (29419,321), (49275,255), (53872,201), (53906,241), (910,225), (53873,248), (14073,360), (42597,289), (7439,368), (41930,217), (49485,377), (22555,337), (14081,512)] (by decide +kernel)
private theorem r62185 : OptReplay.Span certDb 62185 62186 :=
  OptReplay.advanceRup certDb 62185 [(49275,255), (62134,328), (29419,321), (7502,448), (62184,129), (7346,384), (61640,401), (278,465), (7369,144), (7510,336), (26552,377), (56848,265), (38038,289), (7443,248), (13994,168), (61960,512)] (by decide +kernel)
private theorem r62186 : OptReplay.Span certDb 62186 62187 :=
  OptReplay.advanceRup certDb 62186 [(6089,217), (39210,512)] (by decide +kernel)
private theorem r62187 : OptReplay.Span certDb 62187 62188 :=
  OptReplay.advanceRup certDb 62187 [(49275,255), (62185,193), (7409,320), (42072,305), (27489,377), (658,337), (36624,368), (38747,280), (29419,329), (41271,176), (7443,248), (58889,169), (47452,128), (7416,200), (46813,512)] (by decide +kernel)
private theorem r62188 : OptReplay.Span certDb 62188 62189 :=
  OptReplay.advanceRup certDb 62188 [(56931,193), (23959,137), (62186,145), (7409,320), (7408,448), (7360,264), (7369,400), (4136,337), (277,465), (7510,512)] (by decide +kernel)
private theorem r62189 : OptReplay.Span certDb 62189 62190 :=
  OptReplay.advanceRup certDb 62189 [(7416,200), (49275,255), (62188,177), (41271,304), (497,337), (31091,273), (7510,464), (7448,320), (53838,209), (41275,296), (4164,265), (7360,136), (53881,512)] (by decide +kernel)
private theorem r62190 : OptReplay.Span certDb 62190 62191 :=
  OptReplay.advanceRup certDb 62190 [(41271,304), (7416,200), (7510,464), (53838,209), (41275,296), (725,289), (14049,224), (42015,145), (910,193), (7369,400), (7408,448), (277,512)] (by decide +kernel)
private theorem r62191 : OptReplay.Span certDb 62191 62192 :=
  OptReplay.advanceRup certDb 62191 [(41271,304), (56391,289), (14049,224), (42015,145), (914,153), (877,233), (7371,184), (52941,217), (23761,137), (14017,512)] (by decide +kernel)
private theorem r62192 : OptReplay.Span certDb 62192 62193 :=
  OptReplay.advanceRup certDb 62192 [(7416,200), (41271,304), (62190,336), (62191,280), (40616,265), (5052,321), (7360,136), (7409,192), (50133,512)] (by decide +kernel)
private theorem r62193 : OptReplay.Span certDb 62193 62194 :=
  OptReplay.advanceRup certDb 62193 [(7416,200), (62189,369), (7439,240), (62192,176), (56931,193), (62186,145), (34262,280), (7409,320), (7408,448), (7369,400), (50318,337), (277,465), (7510,512)] (by decide +kernel)
private theorem r62194 : OptReplay.Span certDb 62194 62195 :=
  OptReplay.advanceRup certDb 62194 [(635,263), (41299,128), (923,159), (7457,294), (4530,359), (62088,351), (55980,327), (633,311), (24881,375), (49275,255), (7416,200), (62193,168), (983,177), (46985,137), (880,233), (811,249), (56654,193), (47055,240), (7443,376), (7409,320), (56642,217), (5733,225), (62146,512)] (by decide +kernel)
private theorem r62195 : OptReplay.Span certDb 62195 62196 :=
  OptReplay.advanceRup certDb 62195 [(58026,321), (34420,193), (7409,512)] (by decide +kernel)
private theorem r62196 : OptReplay.Span certDb 62196 62197 :=
  OptReplay.advanceRup certDb 62196 [(7369,400), (125,497), (7409,192), (7502,448), (910,225), (41741,505), (277,465), (42024,512)] (by decide +kernel)
private theorem r62197 : OptReplay.Span certDb 62197 62198 :=
  OptReplay.advanceRup certDb 62197 [(635,263), (7457,294), (4530,359), (41778,405), (62088,351), (55980,327), (633,311), (24881,375), (49275,255), (62187,257), (41299,128), (62183,258), (37929,315), (13979,362), (42036,275), (62194,328), (62140,265), (7360,136), (7460,392), (1030,169), (1044,145), (7369,400), (62195,201), (62196,320), (32084,337), (7510,464), (277,449), (59486,417), (2823,473), (19915,457), (7408,192), (7551,440), (7415,460), (58090,508), (44827,512)] (by decide +kernel)
private theorem r62198 : OptReplay.Span certDb 62198 62199 :=
  OptReplay.advanceRup certDb 62198 [(62197,338), (28490,315), (4369,363), (13979,512)] (by decide +kernel)
private theorem r62199 : OptReplay.Span certDb 62199 62200 :=
  OptReplay.advanceRup certDb 62199 [(4215,335), (3245,383), (7330,126), (60594,47), (61681,39), (58918,23), (51036,14), (47681,103), (36206,7), (58925,111), (34277,31), (41778,405), (7305,298), (53888,199), (58262,133), (62182,247), (1264,244), (52693,205), (1249,78), (51588,150), (6316,63), (49959,143), (50375,215), (34460,236), (1252,212), (48773,239), (58938,167), (828,149), (39858,164), (777,253), (57970,189), (827,229), (57405,197), (832,221), (5691,173), (1246,190), (62198,512)] (by decide +kernel)
private theorem r62200 : OptReplay.Span certDb 62200 62201 :=
  OptReplay.advanceRup certDb 62200 [(49275,255), (49959,143), (50442,215), (7368,158), (41269,174), (51373,198), (56128,167), (58029,512)] (by decide +kernel)
private theorem r62201 : OptReplay.Span certDb 62201 62202 :=
  OptReplay.advanceRup certDb 62201 [(57617,191), (62157,512)] (by decide +kernel)
private theorem r62202 : OptReplay.Span certDb 62202 62203 :=
  OptReplay.advanceRup certDb 62202 [(28490,315), (4369,363), (13979,512)] (by decide +kernel)
private theorem r62203 : OptReplay.Span certDb 62203 62204 :=
  OptReplay.advanceRup certDb 62203 [(49275,255), (48469,265), (910,225), (7360,136), (7431,352), (34420,201), (574,329), (7416,512)] (by decide +kernel)
private theorem r62204 : OptReplay.Span certDb 62204 62205 :=
  OptReplay.advanceRup certDb 62204 [(49275,255), (41299,256), (7346,384), (42638,377), (34027,448), (278,465), (7443,248), (7510,336), (661,297), (658,321), (53861,265), (7391,168), (7409,192), (7460,392), (809,185), (61124,161), (5549,201), (807,209), (49961,512)] (by decide +kernel)
private theorem r62205 : OptReplay.Span certDb 62205 62206 :=
  OptReplay.advanceRup certDb 62205 [(60836,199), (49928,175), (49275,255), (7409,192), (48469,265), (58919,377), (910,225), (7360,136), (7443,248), (58881,296), (7431,352), (56771,217), (50116,256), (52212,273), (59695,345), (7427,512)] (by decide +kernel)
private theorem r62206 : OptReplay.Span certDb 62206 62207 :=
  OptReplay.advanceRup certDb 62206 [(47470,249), (56888,225), (848,241), (7443,376), (54391,512)] (by decide +kernel)
private theorem r62207 : OptReplay.Span certDb 62207 62208 :=
  OptReplay.advanceRup certDb 62207 [(49928,175), (54391,240), (7431,352), (56642,169), (22758,297), (7391,512)] (by decide +kernel)
private theorem r62208 : OptReplay.Span certDb 62208 62209 :=
  OptReplay.advanceRup certDb 62208 [(48511,145), (877,233), (52941,512)] (by decide +kernel)
private theorem r62209 : OptReplay.Span certDb 62209 62210 :=
  OptReplay.advanceRup certDb 62209 [(60836,199), (49928,175), (49275,255), (41292,166), (5785,231), (62204,128), (62205,320), (62203,193), (48455,345), (7427,216), (62206,137), (7360,264), (57966,200), (62208,225), (7431,352), (62207,377), (40797,297), (58881,512)] (by decide +kernel)
private theorem r62210 : OptReplay.Span certDb 62210 62211 :=
  OptReplay.advanceRup certDb 62210 [(4215,335), (3245,383), (511,319), (7330,126), (60594,47), (61681,39), (58918,23), (51036,14), (47681,103), (36206,7), (58925,111), (34277,31), (62088,351), (7333,346), (7305,298), (635,263), (55980,327), (633,311), (24881,375), (7457,294), (4530,359), (62181,267), (62199,223), (1255,220), (36480,253), (62200,151), (1234,148), (47012,213), (1252,214), (49928,175), (60836,199), (51528,133), (58006,238), (57341,157), (1243,172), (1237,158), (7355,228), (58774,197), (62201,247), (1264,244), (50243,189), (52693,205), (831,165), (59671,190), (51603,63), (62202,339), (62209,142), (1240,166), (56683,512)] (by decide +kernel)
private theorem r62211 : OptReplay.Span certDb 62211 62212 :=
  OptReplay.advanceRup certDb 62211 [(7330,126), (60594,47), (62088,351), (635,263), (55980,327), (36206,7), (55859,83), (48709,19), (37808,67), (55927,43), (23487,11), (56049,74), (48414,91), (39203,51), (1068,123), (38302,107), (7305,298), (38400,114), (1138,27), (57123,492), (23222,58), (7333,346), (48762,389), (1096,35), (48478,453), (57979,402), (46595,395), (59233,467), (1251,468), (41778,405), (62098,501), (62168,323), (7319,70), (58925,111), (34277,31), (62169,451), (62171,366), (62210,270), (61795,512)] (by decide +kernel)
private theorem r62212 : OptReplay.Span certDb 62212 62213 :=
  OptReplay.advanceRup certDb 62212 [(815,247), (56115,191), (51578,244), (39517,512)] (by decide +kernel)
private theorem r62213 : OptReplay.Span certDb 62213 62214 :=
  OptReplay.advanceRup certDb 62213 [(45798,344), (7416,328), (618,512)] (by decide +kernel)
private theorem r62214 : OptReplay.Span certDb 62214 62215 :=
  OptReplay.advanceRup certDb 62214 [(53890,256), (41271,304), (42072,512)] (by decide +kernel)
private theorem r62215 : OptReplay.Span certDb 62215 62216 :=
  OptReplay.advanceRup certDb 62215 [(38852,393), (38704,433), (7460,264), (21379,304), (25752,512)] (by decide +kernel)
private theorem r62216 : OptReplay.Span certDb 62216 62217 :=
  OptReplay.advanceRup certDb 62216 [(41299,256), (55996,281), (39287,353), (41304,512)] (by decide +kernel)
private theorem r62217 : OptReplay.Span certDb 62217 62218 :=
  OptReplay.advanceRup certDb 62217 [(48721,160), (5761,512)] (by decide +kernel)
private theorem r62218 : OptReplay.Span certDb 62218 62219 :=
  OptReplay.advanceRup certDb 62218 [(28504,322), (4387,512)] (by decide +kernel)
private theorem r62219 : OptReplay.Span certDb 62219 62220 :=
  OptReplay.advanceRup certDb 62219 [(42072,305), (27489,377), (36624,368), (38747,280), (693,289), (29419,329), (41271,176), (7443,248), (46813,201), (57294,161), (7416,206), (56774,241), (40472,230), (7381,166), (40421,512)] (by decide +kernel)
private theorem r62220 : OptReplay.Span certDb 62220 62221 :=
  OptReplay.advanceRup certDb 62220 [(33874,421), (23508,493), (55930,477), (56478,437), (260,461), (59660,413), (1260,106), (23261,74), (23651,114), (57888,512)] (by decide +kernel)
private theorem r62221 : OptReplay.Span certDb 62221 62222 :=
  OptReplay.advanceRup certDb 62221 [(55930,477), (62220,59), (1254,474), (48288,512)] (by decide +kernel)
private theorem r62222 : OptReplay.Span certDb 62222 62223 :=
  OptReplay.advanceRup certDb 62222 [(25628,499), (44179,27), (2608,443), (1065,107), (1260,492), (40349,420), (34501,115), (7342,118), (1263,500), (50451,437), (41631,79), (55975,509), (28635,429), (7324,74), (32714,419), (32705,512)] (by decide +kernel)
private theorem r62223 : OptReplay.Span certDb 62223 62224 :=
  OptReplay.advanceRup certDb 62223 [(7342,118), (13992,126), (56114,512)] (by decide +kernel)
private theorem r62224 : OptReplay.Span certDb 62224 62225 :=
  OptReplay.advanceRup certDb 62224 [(166,425), (58,505), (14118,512)] (by decide +kernel)
private theorem r62225 : OptReplay.Span certDb 62225 62226 :=
  OptReplay.advanceRup certDb 62225 [(7342,118), (13992,126), (60594,94), (1047,512)] (by decide +kernel)
private theorem r62226 : OptReplay.Span certDb 62226 62227 :=
  OptReplay.advanceRup certDb 62226 [(7270,2), (7291,30), (37808,67), (52785,15), (7319,70), (51036,512)] (by decide +kernel)
private theorem r62227 : OptReplay.Span certDb 62227 62228 :=
  OptReplay.advanceRup certDb 62227 [(57282,107), (47679,512)] (by decide +kernel)
private theorem r62228 : OptReplay.Span certDb 62228 62229 :=
  OptReplay.advanceRup certDb 62228 [(37808,67), (58941,35), (7319,70), (7296,38), (61681,512)] (by decide +kernel)
private theorem r62229 : OptReplay.Span certDb 62229 62230 :=
  OptReplay.advanceRup certDb 62229 [(49126,19), (7329,114), (62227,10), (37706,512)] (by decide +kernel)
private theorem r62230 : OptReplay.Span certDb 62230 62231 :=
  OptReplay.advanceRup certDb 62230 [(649,259), (5017,283), (7452,512)] (by decide +kernel)
private theorem r62231 : OptReplay.Span certDb 62231 62232 :=
  OptReplay.advanceRup certDb 62231 [(7504,322), (7492,314), (610,347), (62230,339), (7512,370), (7491,306), (4051,512)] (by decide +kernel)
private theorem r62232 : OptReplay.Span certDb 62232 62233 :=
  OptReplay.advanceRup certDb 62232 [(7267,6), (62010,512)] (by decide +kernel)
private theorem r62233 : OptReplay.Span certDb 62233 62234 :=
  OptReplay.advanceRup certDb 62233 [(49126,19), (58936,67), (7269,2), (7306,50), (57943,58), (27307,27), (35335,512)] (by decide +kernel)
private theorem r62234 : OptReplay.Span certDb 62234 62235 :=
  OptReplay.advanceRup certDb 62234 [(7267,6), (58246,512)] (by decide +kernel)
private theorem r62235 : OptReplay.Span certDb 62235 62236 :=
  OptReplay.advanceRup certDb 62235 [(46542,418), (1257,484), (21382,506), (55966,427), (62221,429), (1242,512)] (by decide +kernel)
private theorem r62236 : OptReplay.Span certDb 62236 62237 :=
  OptReplay.advanceRup certDb 62236 [(35800,107), (55925,35), (7339,110), (7296,38), (56881,30), (34823,512)] (by decide +kernel)
private theorem r62237 : OptReplay.Span certDb 62237 62238 :=
  OptReplay.advanceRup certDb 62237 [(7333,94), (62232,2), (37808,67), (55859,83), (62236,123), (7345,126), (1047,119), (1055,31), (42005,55), (57244,111), (7312,50), (7339,106), (56096,35), (58739,512)] (by decide +kernel)
private theorem r62238 : OptReplay.Span certDb 62238 62239 :=
  OptReplay.advanceRup certDb 62238 [(56302,34), (56535,51), (20467,107), (55925,3), (7312,54), (7339,110), (7267,6), (62232,95), (60559,512)] (by decide +kernel)
private theorem r62239 : OptReplay.Span certDb 62239 62240 :=
  OptReplay.advanceRup certDb 62239 [(46560,15), (62236,3), (50768,38), (49169,22), (35810,78), (56447,55), (6716,111), (7312,50), (7339,106), (35076,512)] (by decide +kernel)
private theorem r62240 : OptReplay.Span certDb 62240 62241 :=
  OptReplay.advanceRup certDb 62240 [(44646,347), (32090,370), (62239,123), (7345,126), (1047,119), (1055,31), (55965,63), (57244,111), (13979,512)] (by decide +kernel)
private theorem r62241 : OptReplay.Span certDb 62241 62242 :=
  OptReplay.advanceRup certDb 62241 [(58936,67), (56535,51), (20467,107), (7312,54), (7339,110), (58876,71), (60559,7), (23555,23), (7272,512)] (by decide +kernel)
private theorem r62242 : OptReplay.Span certDb 62242 62243 :=
  OptReplay.advanceRup certDb 62242 [(56033,39), (7296,34), (62236,3), (56077,115), (7267,6), (7342,118), (6531,512)] (by decide +kernel)
private theorem r62243 : OptReplay.Span certDb 62243 62244 :=
  OptReplay.advanceRup certDb 62243 [(7305,46), (56033,39), (7296,34), (62242,123), (31823,31), (7291,26), (58941,3), (7267,6), (13940,102), (56089,512)] (by decide +kernel)
private theorem r62244 : OptReplay.Span certDb 62244 62245 :=
  OptReplay.advanceRup certDb 62244 [(44179,27), (62236,3), (7267,6), (62232,266), (38304,39), (53719,306), (3613,283), (7296,34), (3494,371), (7291,30), (56077,115), (62242,47), (7342,118), (37284,512)] (by decide +kernel)
private theorem r62245 : OptReplay.Span certDb 62245 62246 :=
  OptReplay.advanceRup certDb 62245 [(48414,3), (56129,11), (41890,123), (49118,512)] (by decide +kernel)
private theorem r62246 : OptReplay.Span certDb 62246 62247 :=
  OptReplay.advanceRup certDb 62246 [(1067,27), (1061,115), (7291,30), (62223,512)] (by decide +kernel)
private theorem r62247 : OptReplay.Span certDb 62247 62248 :=
  OptReplay.advanceRup certDb 62247 [(7450,266), (414,371), (25298,347), (3584,283), (62243,95), (7333,512)] (by decide +kernel)
private theorem r62248 : OptReplay.Span certDb 62248 62249 :=
  OptReplay.advanceRup certDb 62248 [(650,307), (56668,347), (56667,267), (62237,512)] (by decide +kernel)
private theorem r62249 : OptReplay.Span certDb 62249 62250 :=
  OptReplay.advanceRup certDb 62249 [(55943,127), (38397,15), (7345,378), (45604,323), (3508,347), (3582,267), (7319,70), (13956,94), (1147,512)] (by decide +kernel)
private theorem r62250 : OptReplay.Span certDb 62250 62251 :=
  OptReplay.advanceRup certDb 62250 [(61620,274), (24629,512)] (by decide +kernel)
private theorem r62251 : OptReplay.Span certDb 62251 62252 :=
  OptReplay.advanceRup certDb 62251 [(7305,298), (22783,282), (29295,307), (56668,347), (24629,275), (56667,267), (5017,315), (423,379), (58728,7), (7345,126), (16556,14), (7272,22), (51160,512)] (by decide +kernel)
private theorem r62252 : OptReplay.Span certDb 62252 62253 :=
  OptReplay.advanceRup certDb 62252 [(49101,19), (57345,512)] (by decide +kernel)
private theorem r62253 : OptReplay.Span certDb 62253 62254 :=
  OptReplay.advanceRup certDb 62253 [(56412,99), (7280,26), (57137,512)] (by decide +kernel)
private theorem r62254 : OptReplay.Span certDb 62254 62255 :=
  OptReplay.advanceRup certDb 62254 [(42189,71), (49464,47), (49401,23), (55941,127), (38304,95), (44452,111), (56005,55), (25741,15), (34831,31), (55956,103), (34137,512)] (by decide +kernel)
private theorem r62255 : OptReplay.Span certDb 62255 62256 :=
  OptReplay.advanceRup certDb 62255 [(29655,306), (3981,371), (37926,323), (7342,114), (7319,66), (37129,512)] (by decide +kernel)
private theorem r62256 : OptReplay.Span certDb 62256 62257 :=
  OptReplay.advanceRup certDb 62256 [(46308,467), (46542,418), (32645,506), (55966,427), (56280,499), (55994,475), (1254,476), (28611,444), (49289,501), (20104,461), (1263,114), (54221,493), (58048,469), (25944,83), (1251,512)] (by decide +kernel)
private theorem r62257 : OptReplay.Span certDb 62257 62258 :=
  OptReplay.advanceRup certDb 62257 [(55966,427), (46308,467), (46595,395), (1254,476), (58042,498), (46975,484), (57207,405), (40606,512)] (by decide +kernel)
private theorem r62258 : OptReplay.Span certDb 62258 62259 :=
  OptReplay.advanceRup certDb 62258 [(46308,467), (46542,418), (55966,427), (32645,506), (62256,411), (62257,474), (53817,389), (55931,499), (56927,107), (48288,58), (54068,512)] (by decide +kernel)
private theorem r62259 : OptReplay.Span certDb 62259 62260 :=
  OptReplay.advanceRup certDb 62259 [(55943,127), (49647,95), (7345,378), (7333,346), (3508,512)] (by decide +kernel)
private theorem r62260 : OptReplay.Span certDb 62260 62261 :=
  OptReplay.advanceRup certDb 62260 [(40848,95), (56081,55), (7333,346), (7312,306), (56705,512)] (by decide +kernel)
private theorem r62261 : OptReplay.Span certDb 62261 62262 :=
  OptReplay.advanceRup certDb 62261 [(44179,123), (56122,19), (1206,59), (56886,99), (1181,83), (7269,66), (61589,512)] (by decide +kernel)
private theorem r62262 : OptReplay.Span certDb 62262 62263 :=
  OptReplay.advanceRup certDb 62262 [(55985,127), (56730,55), (6714,111), (52875,512)] (by decide +kernel)
private theorem r62263 : OptReplay.Span certDb 62263 62264 :=
  OptReplay.advanceRup certDb 62263 [(7345,126), (47092,55), (47681,71), (7312,306), (7319,322), (56210,512)] (by decide +kernel)
private theorem r62264 : OptReplay.Span certDb 62264 62265 :=
  OptReplay.advanceRup certDb 62264 [(45604,323), (3508,347), (38040,307), (7319,70), (7333,94), (7312,54), (46555,512)] (by decide +kernel)
private theorem r62265 : OptReplay.Span certDb 62265 62266 :=
  OptReplay.advanceRup certDb 62265 [(1147,71), (42005,55), (7319,322), (7312,306), (56210,512)] (by decide +kernel)
private theorem r62266 : OptReplay.Span certDb 62266 62267 :=
  OptReplay.advanceRup certDb 62266 [(56079,11), (44179,27), (7280,512)] (by decide +kernel)
private theorem r62267 : OptReplay.Span certDb 62267 62268 :=
  OptReplay.advanceRup certDb 62267 [(7452,282), (7345,126), (34760,267), (40848,95), (7450,298), (7333,346), (28470,322), (43485,512)] (by decide +kernel)
private theorem r62268 : OptReplay.Span certDb 62268 62269 :=
  OptReplay.advanceRup certDb 62268 [(1214,35), (56709,107), (7296,38), (7339,110), (44452,512)] (by decide +kernel)
private theorem r62269 : OptReplay.Span certDb 62269 62270 :=
  OptReplay.advanceRup certDb 62269 [(13985,102), (35810,23), (37054,512)] (by decide +kernel)
private theorem r62270 : OptReplay.Span certDb 62270 62271 :=
  OptReplay.advanceRup certDb 62270 [(56886,99), (59085,512)] (by decide +kernel)
private theorem r62271 : OptReplay.Span certDb 62271 62272 :=
  OptReplay.advanceRup certDb 62271 [(1147,95), (1128,103), (57201,31), (13940,512)] (by decide +kernel)
private theorem r62272 : OptReplay.Span certDb 62272 62273 :=
  OptReplay.advanceRup certDb 62272 [(622,345), (23531,337), (574,329), (47319,377), (48256,305), (18310,281), (7511,368), (34686,512)] (by decide +kernel)
private theorem r62273 : OptReplay.Span certDb 62273 62274 :=
  OptReplay.advanceRup certDb 62273 [(55797,409), (55796,505), (7528,512)] (by decide +kernel)
private theorem r62274 : OptReplay.Span certDb 62274 62275 :=
  OptReplay.advanceRup certDb 62274 [(1148,31), (41374,103), (13940,512)] (by decide +kernel)
private theorem r62275 : OptReplay.Span certDb 62275 62276 :=
  OptReplay.advanceRup certDb 62275 [(28574,345), (32084,329), (5054,265), (57587,512)] (by decide +kernel)
private theorem r62276 : OptReplay.Span certDb 62276 62277 :=
  OptReplay.advanceRup certDb 62276 [(44646,347), (7333,94), (649,339), (7345,126), (7512,370), (40008,22), (1047,119), (57244,111), (24550,50), (7339,106), (56709,512)] (by decide +kernel)
private theorem r62277 : OptReplay.Span certDb 62277 62278 :=
  OptReplay.advanceRup certDb 62277 [(1157,83), (44496,107), (45702,51), (1161,59), (1251,468), (1260,492), (1245,444), (57818,512)] (by decide +kernel)
private theorem r62278 : OptReplay.Span certDb 62278 62279 :=
  OptReplay.advanceRup certDb 62278 [(32303,81), (7326,470), (24479,0), (76,479), (56268,399), (11526,9), (32384,89), (13948,512)] (by decide +kernel)
private theorem r62279 : OptReplay.Span certDb 62279 62280 :=
  OptReplay.advanceRup certDb 62279 [(1259,104), (7523,502), (1262,112), (62278,25), (1235,284), (7290,414), (706,277), (602,349), (703,309), (31810,381), (7499,438), (7514,340), (340,407), (34603,17), (16487,512)] (by decide +kernel)
private theorem r62280 : OptReplay.Span certDb 62280 62281 :=
  OptReplay.advanceRup certDb 62280 [(7470,272), (7499,438), (82,407), (81,423), (79,471), (16487,276), (7293,32), (7326,80), (3895,357), (32634,512)] (by decide +kernel)
private theorem r62281 : OptReplay.Span certDb 62281 62282 :=
  OptReplay.advanceRup certDb 62281 [(34592,17), (7470,272), (62280,308), (472,277), (56822,357), (469,341), (471,293), (16487,406), (61649,349), (1250,80), (1238,32), (84,399), (23963,97), (18574,9), (32365,89), (18282,49), (7465,268), (19312,325), (22820,512)] (by decide +kernel)
private theorem r62282 : OptReplay.Span certDb 62282 62283 :=
  OptReplay.advanceRup certDb 62282 [(24438,260), (28062,341), (3895,357), (61643,349), (3357,381), (56401,293), (31275,269), (1250,80), (1238,32), (32538,512)] (by decide +kernel)
private theorem r62283 : OptReplay.Span certDb 62283 62284 :=
  OptReplay.advanceRup certDb 62283 [(1259,104), (34592,17), (7470,272), (7499,438), (62282,277), (16487,406), (61649,349), (255,471), (7326,80), (18574,9), (32303,113), (32365,89), (16460,268), (16517,478), (3942,325), (38310,399), (61892,463), (7505,454), (61900,422), (32358,512)] (by decide +kernel)
private theorem r62284 : OptReplay.Span certDb 62284 62285 :=
  OptReplay.advanceRup certDb 62284 [(1259,104), (7470,272), (34592,17), (62281,503), (62283,308), (472,277), (56822,357), (469,341), (471,293), (61649,349), (1250,80), (1238,32), (32279,97), (18574,9), (32303,113), (32365,89), (18282,49), (16460,268), (19312,325), (22820,512)] (by decide +kernel)
private theorem r62285 : OptReplay.Span certDb 62285 62286 :=
  OptReplay.advanceRup certDb 62285 [(1259,104), (62279,372), (62284,25), (1235,284), (7290,414), (706,277), (703,309), (56438,293), (34638,341), (7499,438), (1238,32), (1250,80), (340,407), (32719,17), (16487,512)] (by decide +kernel)
private theorem r62286 : OptReplay.Span certDb 62286 62287 :=
  OptReplay.advanceRup certDb 62286 [(7523,502), (1262,112), (2,479), (0,495), (25159,471), (7338,104), (7326,80), (62278,25), (57412,89), (1235,284), (16517,348), (602,512)] (by decide +kernel)
private theorem r62287 : OptReplay.Span certDb 62287 62288 :=
  OptReplay.advanceRup certDb 62287 [(7470,272), (7501,316), (7314,56), (62285,364), (521,301), (398,381), (7525,510), (62286,372), (38349,357), (463,269), (3869,293), (57124,285), (7454,260), (1238,32), (26835,341), (1235,24), (24132,332), (1250,80), (4309,309), (32634,512)] (by decide +kernel)
private theorem r62288 : OptReplay.Span certDb 62288 62289 :=
  OptReplay.advanceRup certDb 62288 [(315,431), (13976,510), (38465,391), (56261,512)] (by decide +kernel)
private theorem r62289 : OptReplay.Span certDb 62289 62290 :=
  OptReplay.advanceRup certDb 62289 [(701,301), (642,341), (56437,381), (31998,349), (7514,512)] (by decide +kernel)
private theorem r62290 : OptReplay.Span certDb 62290 62291 :=
  OptReplay.advanceRup certDb 62290 [(62289,277), (7466,268), (16487,406), (4827,349), (24296,462), (56262,390), (16517,478), (38513,512)] (by decide +kernel)
private theorem r62291 : OptReplay.Span certDb 62291 62292 :=
  OptReplay.advanceRup certDb 62291 [(2,511), (2718,431), (13976,512)] (by decide +kernel)
private theorem r62292 : OptReplay.Span certDb 62292 62293 :=
  OptReplay.advanceRup certDb 62292 [(62291,479), (13948,398), (49965,511), (349,431), (13976,512)] (by decide +kernel)
private theorem r62293 : OptReplay.Span certDb 62293 62294 :=
  OptReplay.advanceRup certDb 62293 [(34701,32), (37479,9), (24468,1), (57502,121), (49440,41), (25988,89), (27437,17), (62288,439), (7499,308), (62290,317), (62292,391), (56262,407), (41305,260), (16487,276), (26313,512)] (by decide +kernel)
private theorem r62294 : OptReplay.Span certDb 62294 62295 :=
  OptReplay.advanceRup certDb 62294 [(7326,470), (1250,340), (79,439), (80,407), (1826,423), (7499,308), (56905,495), (642,277), (14101,512)] (by decide +kernel)
private theorem r62295 : OptReplay.Span certDb 62295 62296 :=
  OptReplay.advanceRup certDb 62295 [(7523,502), (1262,112), (62294,80), (27437,17), (62293,25), (1235,284), (7290,414), (317,439), (320,407), (7499,308), (16487,276), (722,512)] (by decide +kernel)
private theorem r62296 : OptReplay.Span certDb 62296 62297 :=
  OptReplay.advanceRup certDb 62296 [(27437,17), (37479,9), (57502,121), (49440,41), (57409,89), (16487,406), (62292,391), (56262,512)] (by decide +kernel)
private theorem r62297 : OptReplay.Span certDb 62297 62298 :=
  OptReplay.advanceRup certDb 62297 [(24296,462), (56262,390), (3161,423), (38513,479), (14112,512)] (by decide +kernel)
private theorem r62298 : OptReplay.Span certDb 62298 62299 :=
  OptReplay.advanceRup certDb 62298 [(62297,407), (16487,16), (14101,494), (34648,89), (1756,479), (16517,512)] (by decide +kernel)
private theorem r62299 : OptReplay.Span certDb 62299 62300 :=
  OptReplay.advanceRup certDb 62299 [(472,277), (395,381), (38368,300), (38369,512)] (by decide +kernel)
private theorem r62300 : OptReplay.Span certDb 62300 62301 :=
  OptReplay.advanceRup certDb 62300 [(27437,17), (32541,97), (24468,1), (16487,406), (16521,486), (41305,390), (56358,430), (37909,512)] (by decide +kernel)
private theorem r62301 : OptReplay.Span certDb 62301 62302 :=
  OptReplay.advanceRup certDb 62301 [(1252,212), (47012,149), (22389,507), (21382,410), (57398,403), (41423,418), (28426,427), (52913,389), (58652,3), (1242,428), (1248,460), (56012,397), (55978,437), (49101,19), (1233,404), (1949,501), (41984,445), (1245,58), (7268,10), (41936,27), (40120,413), (28340,115), (8885,50), (38415,107), (45306,475), (56112,347), (28038,509), (56861,83), (49159,99), (7336,102), (647,299), (7305,46), (56089,7), (7333,94), (46560,15), (5009,267), (23347,315), (48329,371), (7342,118), (25084,63), (48310,22), (1079,111), (41631,79), (6500,31), (7267,262), (739,271), (49479,362), (4384,275), (7502,448), (21378,384), (56512,441), (278,465), (26481,401), (7518,352), (646,307), (54513,395), (7470,272), (34902,425), (32053,409), (7488,296), (5058,337), (25293,281), (4109,369), (40113,265), (7460,392), (2842,473), (2455,489), (31435,421), (33529,417), (443,377), (716,305), (41271,176), (7443,248), (46775,161), (7380,164), (55883,329), (56877,289), (40474,327), (48823,143), (7360,136), (61218,192), (54702,185), (7404,188), (933,221), (56011,493), (1005,181), (53616,133), (21379,432), (38704,497), (260,469), (50330,209), (46790,201), (7416,206), (40422,167), (41292,174), (858,239), (1261,236), (5651,245), (53828,145), (7438,240), (797,217), (43276,198), (917,223), (6153,151), (57337,453), (34845,39), (61633,319), (62287,446), (1259,104), (62295,372), (62299,349), (471,293), (7485,324), (3943,261), (472,277), (56822,357), (7456,380), (3346,333), (38456,301), (7454,268), (320,415), (134,495), (27433,455), (318,439), (61689,504), (61641,229), (844,225), (888,231), (62298,503), (62300,113), (1238,32), (469,341), (56137,246), (41281,158), (795,233), (56157,153), (48919,205), (47538,197), (51520,141), (57354,156), (40418,191), (5461,253), (1008,173), (58889,169), (56367,344), (48290,282), (3511,379), (38055,55), (48139,127), (51481,71), (1263,498), (45656,122), (57933,66), (24097,476), (57017,484), (34229,286), (21381,466), (16517,478), (55977,423), (28725,511), (2700,463), (25155,486), (2684,471), (7564,430), (23659,399), (37909,391), (41305,0), (32603,57), (10108,121), (12668,97), (13104,9), (13100,41), (13063,65), (13092,49), (41235,512)] (by decide +kernel)
private theorem r62302 : OptReplay.Span certDb 62302 62303 :=
  OptReplay.advanceRup certDb 62302 [(31427,1), (25989,97), (41305,390), (16521,486), (56358,430), (37909,512)] (by decide +kernel)
private theorem r62303 : OptReplay.Span certDb 62303 62304 :=
  OptReplay.advanceRup certDb 62303 [(1252,212), (47012,149), (22389,507), (21382,410), (57398,403), (41423,418), (28426,427), (52913,389), (58652,3), (1242,428), (1248,460), (56012,397), (55978,437), (49101,19), (1233,404), (1949,501), (41984,445), (1245,58), (7268,10), (41936,27), (40120,413), (28340,115), (8885,50), (38415,107), (45306,475), (56112,347), (28038,509), (56861,83), (49159,99), (7336,102), (647,299), (7305,46), (56089,7), (7333,94), (46560,15), (5009,267), (23347,315), (48329,371), (7342,118), (25084,63), (48310,22), (1079,111), (41631,79), (6500,31), (7267,262), (739,271), (49479,362), (4384,275), (7502,448), (21378,384), (56512,441), (278,465), (26481,401), (7518,352), (646,307), (54513,395), (7470,272), (34902,425), (32053,409), (7488,296), (5058,337), (25293,281), (4109,369), (40113,265), (7460,392), (2842,473), (2455,489), (31435,421), (33529,417), (443,377), (716,305), (41271,176), (7443,248), (46775,161), (7380,164), (55883,329), (56877,289), (40474,327), (48823,143), (7360,136), (61218,192), (54702,185), (7404,188), (933,221), (56011,493), (1005,181), (53616,133), (21379,432), (38704,497), (260,469), (50330,209), (46790,201), (7416,206), (40422,167), (41292,174), (858,239), (1261,236), (5651,245), (53828,145), (7438,240), (797,217), (43276,198), (917,223), (6153,151), (57337,453), (34845,39), (61633,319), (62287,446), (1259,104), (62295,372), (62299,349), (471,293), (7485,324), (3943,261), (472,277), (62298,503), (1238,32), (56822,357), (888,231), (844,225), (61689,504), (61641,229), (318,439), (62302,89), (16517,478), (28725,511), (2700,463), (2684,471), (7525,380), (7564,430), (3360,285), (37909,391), (62301,16), (41305,0), (13103,512)] (by decide +kernel)
private theorem r62304 : OptReplay.Span certDb 62304 62305 :=
  OptReplay.advanceRup certDb 62304 [(1252,212), (47012,149), (22389,507), (21382,410), (57398,403), (41423,418), (28426,427), (52913,389), (58652,3), (1242,428), (1248,460), (56012,397), (55978,437), (49101,19), (1233,404), (1949,501), (41984,445), (1245,58), (7268,10), (41936,27), (40120,413), (28340,115), (8885,50), (38415,107), (45306,475), (56112,347), (28038,509), (56861,83), (49159,99), (7336,102), (647,299), (7305,46), (56089,7), (7333,94), (46560,15), (5009,267), (23347,315), (48329,371), (7342,118), (25084,63), (48310,22), (1079,111), (41631,79), (6500,31), (7267,262), (739,271), (49479,362), (4384,275), (7502,448), (21378,384), (56512,441), (278,465), (26481,401), (7518,352), (646,307), (54513,395), (7470,272), (34902,425), (32053,409), (7488,296), (5058,337), (25293,281), (4109,369), (40113,265), (7460,392), (2842,473), (2455,489), (31435,421), (33529,417), (443,377), (716,305), (41271,176), (7443,248), (46775,161), (7380,164), (55883,329), (56877,289), (40474,327), (48823,143), (7360,136), (61218,192), (54702,185), (7404,188), (933,221), (56011,493), (1005,181), (53616,133), (21379,432), (38704,497), (260,469), (50330,209), (46790,201), (7416,206), (40422,167), (41292,174), (858,239), (1261,236), (5651,245), (53828,145), (7438,240), (797,217), (43276,198), (917,223), (6153,151), (57337,453), (34845,39), (61633,319), (62287,446), (1259,104), (62295,372), (62299,349), (471,293), (1238,32), (472,277), (56822,357), (888,231), (844,225), (61689,504), (61641,229), (7485,324), (3943,261), (62303,407), (16487,16), (14101,494), (34648,89), (31366,41), (21853,97), (10106,121), (13103,1), (31780,511), (16517,478), (13976,430), (16521,486), (41305,390), (38336,438), (2523,512)] (by decide +kernel)
private theorem r62305 : OptReplay.Span certDb 62305 62306 :=
  OptReplay.advanceRup certDb 62305 [(701,301), (471,293), (3943,261), (3942,269), (7454,512)] (by decide +kernel)
private theorem r62306 : OptReplay.Span certDb 62306 62307 :=
  OptReplay.advanceRup certDb 62306 [(1252,212), (47012,149), (22389,507), (21382,410), (57398,403), (41423,418), (28426,427), (52913,389), (58652,3), (1242,428), (1248,460), (56012,397), (55978,437), (49101,19), (1233,404), (1949,501), (41984,445), (1245,58), (7268,10), (41936,27), (40120,413), (28340,115), (8885,50), (38415,107), (45306,475), (56112,347), (28038,509), (56861,83), (49159,99), (7336,102), (647,299), (7305,46), (56089,7), (7333,94), (46560,15), (5009,267), (23347,315), (48329,371), (7342,118), (25084,63), (48310,22), (1079,111), (41631,79), (6500,31), (7267,262), (739,271), (49479,362), (4384,275), (7502,448), (21378,384), (56512,441), (278,465), (26481,401), (7518,352), (646,307), (54513,395), (7470,272), (34902,425), (32053,409), (7488,296), (5058,337), (25293,281), (4109,369), (40113,265), (7460,392), (2842,473), (2455,489), (31435,421), (33529,417), (443,377), (716,305), (41271,176), (7443,248), (46775,161), (7380,164), (55883,329), (56877,289), (40474,327), (48823,143), (7360,136), (61218,192), (54702,185), (7404,188), (933,221), (56011,493), (1005,181), (53616,133), (21379,432), (38704,497), (260,469), (50330,209), (46790,201), (7416,206), (40422,167), (41292,174), (858,239), (1261,236), (5651,245), (53828,145), (7438,240), (797,217), (43276,198), (917,223), (6153,151), (57337,453), (34845,39), (61633,319), (62287,446), (1259,104), (62295,372), (472,277), (62304,316), (62305,325), (7505,454), (27433,407), (27730,495), (14101,512)] (by decide +kernel)
private theorem r62307 : OptReplay.Span certDb 62307 62308 :=
  OptReplay.advanceRup certDb 62307 [(318,407), (14101,494), (31780,511), (27730,455), (2236,399), (7525,380), (7505,324), (7465,268), (24114,293), (49409,512)] (by decide +kernel)
private theorem r62308 : OptReplay.Span certDb 62308 62309 :=
  OptReplay.advanceRup certDb 62308 [(57049,381), (7485,324), (7525,510), (639,341), (25191,471), (28725,479), (16838,512)] (by decide +kernel)
private theorem r62309 : OptReplay.Span certDb 62309 62310 :=
  OptReplay.advanceRup certDb 62309 [(62308,292), (56401,380), (56356,261), (473,269), (3353,325), (7465,398), (7505,454), (3153,391), (210,479), (299,423), (41305,0), (16517,88), (7293,32), (31427,512)] (by decide +kernel)
private theorem r62310 : OptReplay.Span certDb 62310 62311 :=
  OptReplay.advanceRup certDb 62310 [(22389,507), (21382,410), (41423,418), (28426,427), (1242,428), (1248,460), (56012,397), (28038,509), (41984,445), (57398,403), (49101,19), (1233,404), (57337,453), (1949,501), (58652,3), (1245,58), (7268,10), (41936,27), (55978,437), (40120,413), (8885,50), (56861,83), (49159,99), (7336,102), (647,299), (7305,46), (56089,7), (7267,262), (40474,327), (739,271), (1252,212), (47012,149), (28340,115), (38415,107), (45306,475), (56112,347), (34845,39), (7333,94), (46560,15), (5009,267), (23347,315), (48329,371), (7342,118), (25084,63), (48310,22), (1079,111), (41631,79), (6500,31), (61633,319), (49479,362), (4384,275), (7502,448), (21378,384), (56512,441), (33529,417), (278,465), (26481,401), (7518,352), (646,307), (54513,395), (7470,272), (34902,425), (32053,409), (7488,296), (5058,337), (40113,265), (25293,281), (55883,329), (4109,369), (56877,289), (7460,392), (2842,473), (2455,489), (31435,421), (443,377), (716,305), (41271,176), (7443,248), (46775,161), (7380,164), (48823,143), (7360,136), (61218,192), (54702,185), (7404,188), (933,221), (21379,432), (38704,497), (260,469), (50330,209), (46790,201), (7416,206), (40422,167), (41292,174), (858,239), (1261,236), (5651,245), (53828,145), (7438,240), (797,217), (43276,198), (917,223), (6153,151), (62287,446), (52913,389), (56011,493), (1005,181), (53616,133), (1259,104), (62295,372), (62306,309), (7499,438), (62307,276), (317,415), (315,431), (318,407), (56137,246), (888,231), (41281,158), (795,233), (56157,153), (844,225), (48919,205), (47538,197), (51520,141), (61689,504), (61641,229), (57354,156), (40418,191), (5461,253), (1008,173), (58889,169), (56367,344), (48290,282), (3511,379), (38055,55), (48139,127), (51481,71), (1263,498), (45656,122), (57933,66), (24097,476), (57017,484), (34229,286), (21381,466), (62309,348), (3914,285), (395,381), (27533,293), (61642,463), (17688,333), (7525,510), (7495,300), (1238,32), (25191,471), (31780,495), (18302,391), (1331,487), (28725,479), (27584,356), (27524,261), (7544,398), (41305,0), (7536,454), (3891,325), (32150,269), (32603,57), (10108,121), (12668,97), (13104,9), (13100,41), (13103,17), (31427,89), (24468,113), (13063,65), (13092,49), (299,423), (57372,341), (41258,512)] (by decide +kernel)
private theorem r62311 : OptReplay.Span certDb 62311 62312 :=
  OptReplay.advanceRup certDb 62311 [(57049,381), (14112,478), (7525,510), (2,512)] (by decide +kernel)
private theorem r62312 : OptReplay.Span certDb 62312 62313 :=
  OptReplay.advanceRup certDb 62312 [(21482,510), (49965,512)] (by decide +kernel)
private theorem r62313 : OptReplay.Span certDb 62313 62314 :=
  OptReplay.advanceRup certDb 62313 [(81,423), (62312,399), (7465,268), (26216,455), (31275,261), (473,293), (56605,333), (7505,324), (62311,348), (28623,300), (4821,512)] (by decide +kernel)
private theorem r62314 : OptReplay.Span certDb 62314 62315 :=
  OptReplay.advanceRup certDb 62314 [(1252,212), (47012,149), (22389,507), (21382,410), (57398,403), (41423,418), (28426,427), (52913,389), (58652,3), (1242,428), (1248,460), (56012,397), (55978,437), (49101,19), (1233,404), (1949,501), (41984,445), (1245,58), (7268,10), (41936,27), (40120,413), (28340,115), (8885,50), (38415,107), (45306,475), (56112,347), (28038,509), (56861,83), (49159,99), (7336,102), (647,299), (7305,46), (56089,7), (7333,94), (46560,15), (5009,267), (23347,315), (48329,371), (7342,118), (25084,63), (48310,22), (1079,111), (41631,79), (6500,31), (7267,262), (739,271), (49479,362), (4384,275), (7502,448), (21378,384), (56512,441), (278,465), (26481,401), (7518,352), (646,307), (54513,395), (7470,272), (34902,425), (32053,409), (7488,296), (5058,337), (25293,281), (4109,369), (40113,265), (7460,392), (2842,473), (2455,489), (31435,421), (33529,417), (443,377), (716,305), (41271,176), (7443,248), (46775,161), (7380,164), (55883,329), (56877,289), (40474,327), (48823,143), (7360,136), (61218,192), (54702,185), (7404,188), (933,221), (56011,493), (1005,181), (53616,133), (21379,432), (38704,497), (260,469), (50330,209), (46790,201), (7416,206), (40422,167), (41292,174), (858,239), (1261,236), (5651,245), (53828,145), (7438,240), (797,217), (43276,198), (917,223), (6153,151), (57337,453), (34845,39), (61633,319), (62287,446), (1259,104), (62295,372), (62306,309), (7499,438), (62307,276), (62313,503), (62310,316), (49404,325), (24438,260), (3950,293), (7505,454), (4831,349), (210,479), (299,423), (14112,512)] (by decide +kernel)
private theorem r62315 : OptReplay.Span certDb 62315 62316 :=
  OptReplay.advanceRup certDb 62315 [(7326,470), (1250,340), (469,309), (396,381), (7499,438), (7525,510), (25191,512)] (by decide +kernel)
private theorem r62316 : OptReplay.Span certDb 62316 62317 :=
  OptReplay.advanceRup certDb 62316 [(1252,212), (47012,149), (22389,507), (21382,410), (57398,403), (41423,418), (28426,427), (1242,428), (1248,460), (56012,397), (41984,445), (55978,437), (28038,509), (49101,19), (1233,404), (57337,453), (1949,501), (1245,58), (58652,3), (7268,10), (41936,27), (40120,413), (28340,115), (8885,50), (38415,107), (45306,475), (56112,347), (56861,83), (49159,99), (7336,102), (647,299), (7305,46), (34845,39), (7333,94), (46560,15), (5009,267), (23347,315), (48329,371), (7342,118), (56089,7), (25084,63), (48310,22), (1079,111), (41631,79), (6500,31), (7267,262), (40474,327), (739,271), (61633,319), (49479,362), (4384,275), (7502,448), (21378,384), (56512,441), (33529,417), (278,465), (26481,401), (7518,352), (646,307), (54513,395), (7470,272), (34902,425), (32053,409), (7488,296), (5058,337), (40113,265), (25293,281), (55883,329), (4109,369), (56877,289), (7460,392), (2842,473), (2455,489), (31435,421), (443,377), (716,305), (41271,176), (7443,248), (46775,161), (7380,164), (48823,143), (7360,136), (61218,192), (54702,185), (7404,188), (933,221), (21379,432), (38704,497), (260,469), (50330,209), (46790,201), (7416,206), (40422,167), (41292,174), (858,239), (1261,236), (5651,245), (53828,145), (7438,240), (797,217), (43276,198), (917,223), (6153,151), (62287,446), (56011,493), (1005,181), (53616,133), (52913,389), (1259,104), (62295,372), (62315,80), (62314,25), (1235,284), (7290,414), (317,439), (15,511), (7499,308), (7525,380), (3360,512)] (by decide +kernel)
private theorem r62317 : OptReplay.Span certDb 62317 62318 :=
  OptReplay.advanceRup certDb 62317 [(462,277), (38349,357), (463,269), (55986,381), (62315,80), (7465,398), (7525,510), (1375,463), (31780,495), (28725,479), (15,415), (31879,407), (7338,104), (7290,24), (16487,16), (34648,89), (16517,348), (32103,293), (3856,285), (1238,32), (7456,260), (21853,97), (3907,325), (16521,486), (7505,454), (1331,439), (56281,512)] (by decide +kernel)
private theorem r62318 : OptReplay.Span certDb 62318 62319 :=
  OptReplay.advanceRup certDb 62318 [(37479,9), (57409,89), (57502,121), (49440,41), (62296,276), (62292,391), (3389,381), (56261,511), (7525,512)] (by decide +kernel)
private theorem r62319 : OptReplay.Span certDb 62319 62320 :=
  OptReplay.advanceRup certDb 62319 [(32541,97), (18307,17), (62318,105), (7338,494), (71,487), (134,407), (16521,356), (16487,276), (4272,512)] (by decide +kernel)
private theorem r62320 : OptReplay.Span certDb 62320 62321 :=
  OptReplay.advanceRup certDb 62320 [(18307,17), (62319,309), (7499,438), (318,407), (62312,399), (16487,276), (7465,268), (55964,512)] (by decide +kernel)
private theorem r62321 : OptReplay.Span certDb 62321 62322 :=
  OptReplay.advanceRup certDb 62321 [(1235,284), (7290,414), (317,439), (15,511), (1853,399), (7499,308), (7525,380), (7465,268), (56195,293), (56399,512)] (by decide +kernel)
private theorem r62322 : OptReplay.Span certDb 62322 62323 :=
  OptReplay.advanceRup certDb 62322 [(22389,507), (21382,410), (57398,403), (41423,418), (28426,427), (1242,428), (1248,460), (41984,445), (1245,58), (28038,509), (58652,3), (7268,10), (41936,27), (55978,437), (49101,19), (1233,404), (40120,413), (8885,50), (56861,83), (49159,99), (7336,102), (56112,347), (7333,94), (48310,22), (28340,115), (5009,267), (23347,315), (48329,371), (7342,118), (49479,362), (4384,275), (7502,448), (21378,384), (26481,401), (7470,272), (647,299), (7518,352), (646,307), (54513,395), (34902,425), (7488,296), (55883,329), (5058,337), (443,377), (716,305), (41271,176), (7305,46), (56089,7), (7267,262), (739,271), (48823,143), (40113,265), (7360,136), (46790,201), (7416,206), (40422,167), (41292,174), (858,239), (7443,248), (61218,192), (1949,501), (21379,432), (38704,497), (31435,421), (33529,417), (46775,161), (7380,164), (56512,441), (4109,369), (56877,289), (40474,327), (54702,185), (7404,188), (1079,111), (1261,236), (5651,245), (7438,240), (43276,198), (6153,151), (917,223), (888,231), (797,217), (844,225), (7460,392), (2842,473), (260,469), (933,221), (50330,209), (53828,145), (32053,409), (61689,504), (41631,79), (61641,229), (2455,489), (25293,281), (278,465), (61633,319), (6500,31), (38055,55), (46560,15), (25084,63), (34845,39), (38415,107), (45306,475), (57337,453), (56012,397), (1252,212), (47012,149), (62287,446), (62316,364), (62317,373), (7523,502), (1262,112), (62321,24), (62320,81), (7326,470), (1250,340), (79,439), (76,479), (80,407), (1825,431), (1826,423), (7499,308), (7293,32), (56905,495), (642,277), (7338,104), (16487,16), (57606,49), (23414,89), (31366,41), (31456,121), (57602,9), (16603,462), (13976,510), (13948,398), (36505,512)] (by decide +kernel)
private theorem r62323 : OptReplay.Span certDb 62323 62324 :=
  OptReplay.advanceRup certDb 62323 [(471,293), (3943,261), (56452,269), (7454,512)] (by decide +kernel)
private theorem r62324 : OptReplay.Span certDb 62324 62325 :=
  OptReplay.advanceRup certDb 62324 [(472,277), (38456,301), (62323,325), (7505,454), (27433,407), (27730,495), (14101,512)] (by decide +kernel)
private theorem r62325 : OptReplay.Span certDb 62325 62326 :=
  OptReplay.advanceRup certDb 62325 [(34585,285), (62324,309), (7499,438), (318,407), (62307,276), (37972,495), (27904,390), (62313,503), (7544,398), (3153,512)] (by decide +kernel)
private theorem r62326 : OptReplay.Span certDb 62326 62327 :=
  OptReplay.advanceRup certDb 62326 [(28723,301), (34771,317), (7495,380), (557,357), (7523,502), (31877,349), (26337,293), (62297,407), (14101,494), (16487,16), (71,487), (26383,97), (16521,512)] (by decide +kernel)
private theorem r62327 : OptReplay.Span certDb 62327 62328 :=
  OptReplay.advanceRup certDb 62327 [(61633,319), (557,357), (34771,317), (62326,276), (5108,325), (7505,454), (18805,269), (31253,512)] (by decide +kernel)
private theorem r62328 : OptReplay.Span certDb 62328 62329 :=
  OptReplay.advanceRup certDb 62328 [(61633,319), (40474,327), (1259,104), (62325,373), (7523,502), (1262,112), (62294,80), (62327,309), (7499,438), (27904,390), (1374,511), (62312,399), (2985,455), (7525,380), (7465,268), (7505,324), (56829,512)] (by decide +kernel)
private theorem r62329 : OptReplay.Span certDb 62329 62330 :=
  OptReplay.advanceRup certDb 62329 [(40474,327), (62328,364), (516,325), (7505,454), (56315,390), (24482,502), (2985,439), (1273,511), (7499,308), (7525,380), (3381,512)] (by decide +kernel)
private theorem r62330 : OptReplay.Span certDb 62330 62331 :=
  OptReplay.advanceRup certDb 62330 [(55976,341), (34771,372), (62305,325), (4809,349), (38475,269), (3455,381), (7505,454), (7465,398), (1837,503), (22559,471), (209,479), (16838,512)] (by decide +kernel)
private theorem r62331 : OptReplay.Span certDb 62331 62332 :=
  OptReplay.advanceRup certDb 62331 [(1259,104), (596,349), (683,293), (32737,357), (56452,269), (1238,32), (16521,96), (26030,113), (18558,17), (12721,9), (16460,512)] (by decide +kernel)
private theorem r62332 : OptReplay.Span certDb 62332 62333 :=
  OptReplay.advanceRup certDb 62332 [(171,487), (62331,325), (7505,454), (37746,495), (2983,423), (14101,406), (56336,512)] (by decide +kernel)
private theorem r62333 : OptReplay.Span certDb 62333 62334 :=
  OptReplay.advanceRup certDb 62333 [(56243,341), (49404,325), (24438,260), (3950,293), (23586,269), (7505,454), (4831,349), (7465,398), (2983,423), (209,479), (14112,512)] (by decide +kernel)
private theorem r62334 : OptReplay.Span certDb 62334 62335 :=
  OptReplay.advanceRup certDb 62334 [(7499,438), (7501,316), (62333,277), (62332,81), (7326,470), (1250,340), (25518,415), (255,407), (23518,285), (16790,512)] (by decide +kernel)
private theorem r62335 : OptReplay.Span certDb 62335 62336 :=
  OptReplay.advanceRup certDb 62335 [(7523,502), (1262,112), (17675,349), (34651,495), (81,423), (79,471), (24409,479), (7293,32), (7326,80), (16517,88), (23240,512)] (by decide +kernel)
private theorem r62336 : OptReplay.Span certDb 62336 62337 :=
  OptReplay.advanceRup certDb 62336 [(21378,384), (7502,448), (54513,395), (5009,267), (22389,507), (21382,410), (57398,403), (41423,418), (28426,427), (1242,428), (1248,460), (41984,445), (1245,58), (28038,509), (58652,3), (7268,10), (41936,27), (55978,437), (49101,19), (1233,404), (40120,413), (8885,50), (56861,83), (49159,99), (7336,102), (56112,347), (7333,94), (48310,22), (28340,115), (23347,315), (48329,371), (7342,118), (49479,362), (4384,275), (26481,401), (7470,272), (647,299), (7518,352), (646,307), (34902,425), (7488,296), (40113,265), (7460,392), (2842,473), (7305,46), (56089,7), (7267,262), (739,271), (48823,143), (7360,136), (443,377), (32053,409), (61689,504), (4109,369), (56877,289), (55883,329), (25293,281), (5058,337), (716,305), (21379,432), (38704,497), (41271,176), (278,465), (33529,417), (56512,441), (61633,319), (40474,327), (6500,31), (41631,79), (1079,111), (46560,15), (25084,63), (34845,39), (38415,107), (45306,475), (1949,501), (57337,453), (56012,397), (260,469), (31435,421), (1252,212), (47012,149), (7443,248), (50330,209), (46790,201), (46775,161), (61218,192), (7416,206), (7380,164), (54702,185), (40422,167), (7404,188), (41292,174), (933,221), (858,239), (1261,236), (5651,245), (61641,229), (7438,240), (53828,145), (43276,198), (844,225), (797,217), (888,231), (917,223), (6153,151), (62322,73), (1247,332), (7323,462), (34589,24), (62329,447), (7501,316), (7314,56), (62330,309), (7499,438), (62335,372), (62333,277), (62334,364), (56377,381), (516,325), (463,269), (57124,285), (7525,510), (7505,454), (7465,398), (1372,415), (2993,407), (16790,512)] (by decide +kernel)
private theorem r62337 : OptReplay.Span certDb 62337 62338 :=
  OptReplay.advanceRup certDb 62337 [(22389,507), (21382,410), (41423,418), (28426,427), (1242,428), (1248,460), (41984,445), (1245,58), (28038,509), (57398,403), (58652,3), (7268,10), (41936,27), (55978,437), (49101,19), (1233,404), (40120,413), (8885,50), (56861,83), (49159,99), (7336,102), (56112,347), (7333,94), (48310,22), (28340,115), (5009,267), (23347,315), (48329,371), (7342,118), (49479,362), (4384,275), (647,299), (7305,46), (56089,7), (7267,262), (739,271), (40474,327), (646,307), (7502,448), (7518,352), (54513,395), (1252,212), (48823,143), (21378,384), (26481,401), (7470,272), (716,305), (34902,425), (41271,176), (7488,296), (40113,265), (4109,369), (7360,136), (62336,254), (52059,175), (50224,199), (40537,191), (58911,247), (35462,158), (7409,192), (7439,240), (56916,239), (50131,248), (43276,512)] (by decide +kernel)
private theorem r62338 : OptReplay.Span certDb 62338 62339 :=
  OptReplay.advanceRup certDb 62338 [(22389,507), (21382,410), (41423,418), (28426,427), (1242,428), (1248,460), (41984,445), (1245,58), (28038,509), (57398,403), (58652,3), (7268,10), (41936,27), (55978,437), (49101,19), (1233,404), (40120,413), (8885,50), (56861,83), (49159,99), (7336,102), (28340,115), (38415,107), (45306,475), (7502,448), (7518,352), (54513,395), (5009,267), (647,299), (646,307), (56112,347), (23347,315), (7333,94), (48329,371), (48310,22), (7342,118), (49479,362), (3511,379), (4384,275), (62337,256), (34378,392), (34914,377), (582,281), (53903,265), (34472,504), (62035,337), (52824,512)] (by decide +kernel)
private theorem r62339 : OptReplay.Span certDb 62339 62340 :=
  OptReplay.advanceRup certDb 62339 [(25700,283), (4373,347), (24265,307), (61998,433), (21379,512)] (by decide +kernel)
private theorem r62340 : OptReplay.Span certDb 62340 62341 :=
  OptReplay.advanceRup certDb 62340 [(7336,102), (49480,7), (61738,15), (7271,46), (56877,289), (48300,305), (443,377), (1252,212), (48823,143), (5058,337), (40113,265), (7360,136), (46790,201), (61218,192), (7416,206), (54702,185), (40422,167), (7404,188), (62339,363), (49479,119), (38292,94), (52127,198), (50900,247), (56137,512)] (by decide +kernel)
private theorem r62341 : OptReplay.Span certDb 62341 62342 :=
  OptReplay.advanceRup certDb 62341 [(917,223), (6153,151), (7427,216), (7370,144), (5536,512)] (by decide +kernel)
private theorem r62342 : OptReplay.Span certDb 62342 62343 :=
  OptReplay.advanceRup certDb 62342 [(48823,143), (40422,167), (41292,174), (858,239), (62341,199), (7409,192), (56899,247), (43276,241), (7439,512)] (by decide +kernel)
private theorem r62343 : OptReplay.Span certDb 62343 62344 :=
  OptReplay.advanceRup certDb 62343 [(1252,212), (35810,39), (62340,273), (59695,345), (62342,207), (1249,204), (7416,200), (58932,167), (5550,185), (1240,164), (7404,188), (6117,512)] (by decide +kernel)
private theorem r62344 : OptReplay.Span certDb 62344 62345 :=
  OptReplay.advanceRup certDb 62344 [(21378,384), (7451,274), (7336,102), (443,377), (48300,305), (7443,248), (41271,176), (62343,23), (48310,95), (7333,346), (4381,363), (56705,307), (612,315), (20188,283), (48466,299), (21379,432), (7492,378), (43135,512)] (by decide +kernel)
private theorem r62345 : OptReplay.Span certDb 62345 62346 :=
  OptReplay.advanceRup certDb 62345 [(41271,176), (888,231), (917,223), (7427,216), (797,241), (59904,225), (5535,161), (41278,512)] (by decide +kernel)
private theorem r62346 : OptReplay.Span certDb 62346 62347 :=
  OptReplay.advanceRup certDb 62346 [(48823,143), (40422,167), (41292,174), (858,239), (62345,199), (7409,192), (56899,247), (43276,241), (7439,512)] (by decide +kernel)
private theorem r62347 : OptReplay.Span certDb 62347 62348 :=
  OptReplay.advanceRup certDb 62347 [(35810,39), (1252,212), (716,305), (59694,345), (41271,176), (7489,336), (57096,377), (5059,289), (7443,248), (62346,207), (1249,204), (7416,200), (58932,167), (5550,185), (1240,164), (7404,188), (6117,512)] (by decide +kernel)
private theorem r62348 : OptReplay.Span certDb 62348 62349 :=
  OptReplay.advanceRup certDb 62348 [(472,277), (1232,16), (62299,349), (1259,104), (471,293), (54817,345), (1253,88), (62342,177), (34648,81), (41271,304), (7326,470), (714,289), (1238,32), (21292,41), (1241,300), (3952,269), (38456,284), (3471,381), (7465,398), (7525,510), (31276,423), (28725,479), (14112,512)] (by decide +kernel)
private theorem r62349 : OptReplay.Span certDb 62349 62350 :=
  OptReplay.advanceRup certDb 62349 [(35810,39), (1252,212), (47012,149), (62348,207), (1249,204), (7416,200), (58932,167), (1240,164), (6117,189), (7404,184), (810,153), (5550,177), (14034,512)] (by decide +kernel)
private theorem r62350 : OptReplay.Span certDb 62350 62351 :=
  OptReplay.advanceRup certDb 62350 [(62299,349), (1259,104), (471,293), (472,277), (62347,273), (7448,336), (7461,264), (1232,16), (62349,249), (7443,376), (57235,289), (55974,345), (1238,32), (1253,88), (21292,41), (34648,81), (1241,300), (7326,470), (3952,269), (38456,284), (3471,381), (7465,398), (7525,510), (31276,423), (28725,479), (14112,512)] (by decide +kernel)
private theorem r62351 : OptReplay.Span certDb 62351 62352 :=
  OptReplay.advanceRup certDb 62351 [(21378,384), (26481,401), (278,465), (7451,274), (7336,102), (22389,507), (62344,297), (62350,23), (48310,95), (7333,346), (4381,363), (614,267), (56705,307), (612,315), (20188,283), (48466,299), (22779,424), (34902,273), (34023,433), (7448,336), (7461,264), (47499,489), (21379,304), (61907,377), (29598,512)] (by decide +kernel)
private theorem r62352 : OptReplay.Span certDb 62352 62353 :=
  OptReplay.advanceRup certDb 62352 [(471,293), (472,277), (21378,384), (278,465), (1259,104), (62299,349), (62351,328), (33560,377), (32640,345), (29729,297), (57240,273), (40824,289), (1253,88), (1232,16), (1238,32), (34648,81), (21292,41), (7326,470), (1241,300), (3952,269), (38456,284), (3471,381), (7465,398), (7525,510), (31276,423), (28725,479), (14112,512)] (by decide +kernel)
private theorem r62353 : OptReplay.Span certDb 62353 62354 :=
  OptReplay.advanceRup certDb 62353 [(62344,328), (32640,345), (29729,512)] (by decide +kernel)
private theorem r62354 : OptReplay.Span certDb 62354 62355 :=
  OptReplay.advanceRup certDb 62354 [(716,305), (59694,345), (62347,23), (57096,377), (48310,95), (7333,346), (4381,363), (56705,307), (612,315), (48466,299), (59029,433), (21379,512)] (by decide +kernel)
private theorem r62355 : OptReplay.Span certDb 62355 62356 :=
  OptReplay.advanceRup certDb 62355 [(54817,345), (62342,177), (41271,304), (714,289), (715,281), (1235,24), (31497,57), (13820,65), (8896,316), (34616,332), (4309,512)] (by decide +kernel)
private theorem r62356 : OptReplay.Span certDb 62356 62357 :=
  OptReplay.advanceRup certDb 62356 [(1252,212), (47012,149), (35810,39), (7293,32), (62355,207), (1249,204), (7416,200), (58932,167), (1240,164), (6117,189), (7404,184), (810,153), (5550,177), (14034,512)] (by decide +kernel)
private theorem r62357 : OptReplay.Span certDb 62357 62358 :=
  OptReplay.advanceRup certDb 62357 [(21848,113), (26481,401), (278,465), (33529,417), (7443,248), (62356,23), (48310,95), (37054,39), (7333,346), (56058,7), (32408,70), (7293,32), (4381,363), (612,315), (60612,15), (51036,127), (27361,89), (33530,505), (13991,512)] (by decide +kernel)
private theorem r62358 : OptReplay.Span certDb 62358 62359 :=
  OptReplay.advanceRup certDb 62358 [(32633,285), (38456,301), (1241,40), (472,277), (56822,357), (55986,381), (7456,260), (3943,325), (469,341), (471,293), (21378,384), (278,465), (62354,273), (7448,336), (7461,264), (1232,16), (62357,376), (57235,289), (56876,281), (55974,345), (1238,32), (1235,24), (31497,57), (13820,65), (8896,316), (34616,332), (4309,512)] (by decide +kernel)
private theorem r62359 : OptReplay.Span certDb 62359 62360 :=
  OptReplay.advanceRup certDb 62359 [(469,341), (472,277), (56822,357), (471,293), (21378,384), (278,465), (7451,274), (7336,102), (22389,507), (62352,364), (463,269), (55986,381), (32633,285), (7465,398), (7525,510), (7456,260), (38456,301), (49965,503), (31780,495), (28725,479), (3943,325), (7505,454), (299,423), (1328,487), (34652,471), (7326,80), (62353,297), (1241,40), (62358,328), (33560,377), (56499,281), (32640,345), (57240,273), (40824,289), (1235,24), (1232,16), (1238,32), (31497,57), (13820,65), (8896,316), (34616,332), (4309,512)] (by decide +kernel)
private theorem r62360 : OptReplay.Span certDb 62360 62361 :=
  OptReplay.advanceRup certDb 62360 [(1128,71), (1106,111), (13987,362), (528,299), (4373,347), (476,371), (7305,46), (7333,94), (7342,118), (41631,512)] (by decide +kernel)
private theorem r62361 : OptReplay.Span certDb 62361 62362 :=
  OptReplay.advanceRup certDb 62361 [(35810,39), (1252,212), (54817,207), (54753,185), (1249,204), (58932,167), (7404,188), (1240,164), (6117,512)] (by decide +kernel)
private theorem r62362 : OptReplay.Span certDb 62362 62363 :=
  OptReplay.advanceRup certDb 62362 [(35810,39), (1252,212), (62342,207), (1249,204), (7416,200), (58932,167), (5550,185), (1240,164), (7404,188), (6117,512)] (by decide +kernel)
private theorem r62363 : OptReplay.Span certDb 62363 62364 :=
  OptReplay.advanceRup certDb 62363 [(4837,269), (4820,325), (31253,455), (7505,512)] (by decide +kernel)
private theorem r62364 : OptReplay.Span certDb 62364 62365 :=
  OptReplay.advanceRup certDb 62364 [(278,465), (4381,363), (612,315), (48466,299), (59029,433), (14116,488), (47499,512)] (by decide +kernel)
private theorem r62365 : OptReplay.Span certDb 62365 62366 :=
  OptReplay.advanceRup certDb 62365 [(26481,401), (278,465), (22389,507), (62364,347), (7333,94), (48310,22), (62361,345), (7516,472), (2112,497), (2842,393), (35905,409), (19378,425), (21388,282), (22779,298), (48339,512)] (by decide +kernel)
private theorem r62366 : OptReplay.Span certDb 62366 62367 :=
  OptReplay.advanceRup certDb 62366 [(1232,16), (27437,81), (7326,470), (80,407), (1826,423), (14101,494), (56905,512)] (by decide +kernel)
private theorem r62367 : OptReplay.Span certDb 62367 62368 :=
  OptReplay.advanceRup certDb 62367 [(7523,502), (1259,104), (62366,276), (642,341), (62289,317), (722,285), (62363,349), (1235,24), (1253,88), (7514,380), (34698,41), (3472,301), (1241,512)] (by decide +kernel)
private theorem r62368 : OptReplay.Span certDb 62368 62369 :=
  OptReplay.advanceRup certDb 62368 [(18307,25), (21848,41), (1235,284), (1241,300), (56573,512)] (by decide +kernel)
private theorem r62369 : OptReplay.Span certDb 62369 62370 :=
  OptReplay.advanceRup certDb 62369 [(31910,57), (32126,65), (23414,89), (31366,41), (1253,348), (1241,300), (521,317), (56389,325), (8896,512)] (by decide +kernel)
private theorem r62370 : OptReplay.Span certDb 62370 62371 :=
  OptReplay.advanceRup certDb 62370 [(23615,325), (523,269), (7505,454), (31253,512)] (by decide +kernel)
private theorem r62371 : OptReplay.Span certDb 62371 62372 :=
  OptReplay.advanceRup certDb 62371 [(1262,112), (62370,301), (1241,40), (20225,89), (31927,57), (12313,65), (17139,121), (1253,348), (8896,324), (3372,381), (595,341), (8902,512)] (by decide +kernel)
private theorem r62372 : OptReplay.Span certDb 62372 62373 :=
  OptReplay.advanceRup certDb 62372 [(52044,325), (398,381), (7505,454), (7525,510), (1270,512)] (by decide +kernel)
private theorem r62373 : OptReplay.Span certDb 62373 62374 :=
  OptReplay.advanceRup certDb 62373 [(1235,24), (62371,512)] (by decide +kernel)
private theorem r62374 : OptReplay.Span certDb 62374 62375 :=
  OptReplay.advanceRup certDb 62374 [(4320,325), (25656,381), (7505,454), (7525,510), (1270,512)] (by decide +kernel)
private theorem r62375 : OptReplay.Span certDb 62375 62376 :=
  OptReplay.advanceRup certDb 62375 [(642,341), (3389,381), (62363,349), (7514,512)] (by decide +kernel)
private theorem r62376 : OptReplay.Span certDb 62376 62377 :=
  OptReplay.advanceRup certDb 62376 [(40474,327), (62353,297), (21378,384), (278,465), (33529,417), (61633,319), (62359,373), (7523,502), (1262,112), (62367,364), (62372,317), (62374,285), (62375,277), (1232,16), (62368,81), (7326,470), (62373,33), (1826,423), (7293,512)] (by decide +kernel)
private theorem r62377 : OptReplay.Span certDb 62377 62378 :=
  OptReplay.advanceRup certDb 62377 [(32603,57), (13063,65), (8896,512)] (by decide +kernel)
private theorem r62378 : OptReplay.Span certDb 62378 62379 :=
  OptReplay.advanceRup certDb 62378 [(58918,118), (57367,512)] (by decide +kernel)
private theorem r62379 : OptReplay.Span certDb 62379 62380 :=
  OptReplay.advanceRup certDb 62379 [(21378,384), (1235,24), (61665,41), (1241,300), (31884,333), (3957,293), (31904,348), (27584,356), (27524,261), (32087,381), (1238,32), (3891,325), (7525,510), (62377,1), (18302,391), (41305,132), (13933,392), (54884,157), (61561,229), (53642,432), (61094,512)] (by decide +kernel)
private theorem r62380 : OptReplay.Span certDb 62380 62381 :=
  OptReplay.advanceRup certDb 62380 [(315,431), (62379,284), (3914,349), (31900,293), (62308,512)] (by decide +kernel)
private theorem r62381 : OptReplay.Span certDb 62381 62382 :=
  OptReplay.advanceRup certDb 62381 [(62380,316), (706,285), (24438,260), (1235,24), (4831,349), (61665,41), (61666,301), (1241,512)] (by decide +kernel)
private theorem r62382 : OptReplay.Span certDb 62382 62383 :=
  OptReplay.advanceRup certDb 62382 [(1259,104), (62307,276), (62313,503), (62381,81), (7326,470), (25191,511), (2868,455), (7525,380), (7505,324), (3353,512)] (by decide +kernel)
private theorem r62383 : OptReplay.Span certDb 62383 62384 :=
  OptReplay.advanceRup certDb 62383 [(1253,88), (14112,292), (27361,41), (31942,301), (1241,512)] (by decide +kernel)
private theorem r62384 : OptReplay.Span certDb 62384 62385 :=
  OptReplay.advanceRup certDb 62384 [(318,407), (62382,364), (462,277), (463,269), (55986,381), (1232,16), (7465,398), (7525,510), (3153,391), (28725,479), (25191,471), (7326,80), (7536,454), (299,423), (7293,32), (62383,348), (3856,285), (61645,317), (7474,512)] (by decide +kernel)
private theorem r62385 : OptReplay.Span certDb 62385 62386 :=
  OptReplay.advanceRup certDb 62385 [(41299,262), (40474,327), (62353,297), (21378,384), (278,465), (33529,417), (61633,319), (58652,3), (1252,212), (62376,309), (7499,438), (315,431), (62384,373), (7523,502), (62312,399), (81,423), (7465,268), (26216,455), (7535,390), (7505,324), (38465,511), (56829,381), (7525,512)] (by decide +kernel)
private theorem r62386 : OptReplay.Span certDb 62386 62387 :=
  OptReplay.advanceRup certDb 62386 [(34585,285), (62325,364), (31702,348), (23525,308), (17688,316), (4809,512)] (by decide +kernel)
private theorem r62387 : OptReplay.Span certDb 62387 62388 :=
  OptReplay.advanceRup certDb 62387 [(7505,454), (18805,269), (31253,512)] (by decide +kernel)
private theorem r62388 : OptReplay.Span certDb 62388 62389 :=
  OptReplay.advanceRup certDb 62388 [(28723,301), (34771,317), (557,357), (7495,380), (62387,324), (5108,277), (596,349), (26337,293), (31389,512)] (by decide +kernel)
private theorem r62389 : OptReplay.Span certDb 62389 62390 :=
  OptReplay.advanceRup certDb 62389 [(62388,364), (516,325), (3381,381), (7505,454), (7525,510), (1270,512)] (by decide +kernel)
private theorem r62390 : OptReplay.Span certDb 62390 62391 :=
  OptReplay.advanceRup certDb 62390 [(41299,262), (40474,327), (21378,384), (56512,441), (22389,507), (7336,102), (7451,274), (278,465), (62353,297), (62354,273), (7448,336), (44222,305), (41271,176), (55974,345), (62362,249), (61738,15), (49480,7), (35810,39), (7461,264), (56876,281), (57235,289), (61633,319), (62385,73), (1247,332), (7323,462), (34585,285), (1235,24), (62386,373), (7523,502), (62389,309), (7499,438), (27904,390), (1374,511), (62312,399), (2985,455), (7525,380), (7465,268), (7505,324), (56829,512)] (by decide +kernel)
private theorem r62391 : OptReplay.Span certDb 62391 62392 :=
  OptReplay.advanceRup certDb 62391 [(472,277), (469,341), (701,301), (703,285), (62305,325), (1232,16), (1241,40), (1235,24), (7455,260), (31366,105), (24132,332), (1259,364), (4309,512)] (by decide +kernel)
private theorem r62392 : OptReplay.Span certDb 62392 62393 :=
  OptReplay.advanceRup certDb 62392 [(26696,71), (1114,111), (41797,119), (13987,362), (7342,370), (476,512)] (by decide +kernel)
private theorem r62393 : OptReplay.Span certDb 62393 62394 :=
  OptReplay.advanceRup certDb 62393 [(34592,17), (1232,276), (49404,325), (24438,260), (3895,357), (3950,293), (7506,332), (1238,32), (5133,301), (18577,41), (1241,512)] (by decide +kernel)
private theorem r62394 : OptReplay.Span certDb 62394 62395 :=
  OptReplay.advanceRup certDb 62394 [(1259,104), (62393,25), (1235,284), (706,277), (602,349), (56438,293), (1232,16), (1253,88), (1238,32), (21291,512)] (by decide +kernel)
private theorem r62395 : OptReplay.Span certDb 62395 62396 :=
  OptReplay.advanceRup certDb 62395 [(62391,309), (62394,364), (462,277), (55986,381), (57124,285), (61645,349), (1235,24), (31702,512)] (by decide +kernel)
private theorem r62396 : OptReplay.Span certDb 62396 62397 :=
  OptReplay.advanceRup certDb 62396 [(701,301), (703,285), (62289,277), (1241,40), (1235,24), (1232,16), (31366,512)] (by decide +kernel)
private theorem r62397 : OptReplay.Span certDb 62397 62398 :=
  OptReplay.advanceRup certDb 62397 [(1259,104), (62396,309), (7499,438), (79,471), (81,423), (7326,80), (7293,32), (25554,512)] (by decide +kernel)
private theorem r62398 : OptReplay.Span certDb 62398 62399 :=
  OptReplay.advanceRup certDb 62398 [(62395,373), (7523,502), (1262,112), (62397,364), (398,381), (25167,277), (7525,510), (1232,16), (25159,471), (34602,81), (7326,512)] (by decide +kernel)
private theorem r62399 : OptReplay.Span certDb 62399 62400 :=
  OptReplay.advanceRup certDb 62399 [(1235,24), (61651,324), (31797,89), (596,349), (1253,512)] (by decide +kernel)
private theorem r62400 : OptReplay.Span certDb 62400 62401 :=
  OptReplay.advanceRup certDb 62400 [(7501,316), (1259,104), (62399,284), (602,349), (56438,293), (670,269), (1253,88), (1238,32), (7465,398), (31797,25), (32270,81), (22559,471), (7326,512)] (by decide +kernel)
private theorem r62401 : OptReplay.Span certDb 62401 62402 :=
  OptReplay.advanceRup certDb 62401 [(7501,316), (62333,277), (1232,16), (62400,364), (55986,381), (57124,285), (23525,349), (1235,24), (31702,512)] (by decide +kernel)
private theorem r62402 : OptReplay.Span certDb 62402 62403 :=
  OptReplay.advanceRup certDb 62402 [(22389,507), (7336,102), (7451,274), (41299,262), (40474,327), (21378,384), (56512,441), (278,465), (62353,297), (62354,273), (55974,345), (7461,264), (56876,281), (57235,289), (33529,417), (61633,319), (1248,460), (28038,509), (55978,437), (56012,397), (260,469), (35810,39), (62378,94), (62390,447), (7501,316), (62392,63), (7314,56), (62398,73), (1247,332), (7323,462), (62330,309), (7499,438), (283,431), (62401,373), (7523,502), (34651,495), (81,423), (21495,454), (2985,391), (1837,399), (7535,512)] (by decide +kernel)
private theorem r62403 : OptReplay.Span certDb 62403 62404 :=
  OptReplay.advanceRup certDb 62403 [(41299,262), (40474,327), (21378,384), (56512,441), (62353,297), (278,465), (7451,274), (7336,102), (22389,507), (62354,273), (7448,336), (62365,376), (44222,305), (62402,23), (48310,95), (7333,346), (56705,307), (20188,283), (48466,299), (21379,432), (51302,512)] (by decide +kernel)
private theorem r62404 : OptReplay.Span certDb 62404 62405 :=
  OptReplay.advanceRup certDb 62404 [(21378,384), (26481,401), (56512,441), (41299,262), (40474,327), (7451,274), (22389,507), (62353,297), (62403,328), (33560,377), (32640,345), (62364,347), (7516,472), (2112,497), (2842,393), (35905,409), (19378,425), (21388,282), (7488,298), (48339,512)] (by decide +kernel)
private theorem r62405 : OptReplay.Span certDb 62405 62406 :=
  OptReplay.advanceRup certDb 62405 [(48823,143), (35810,39), (49480,7), (58911,247), (49479,119), (59701,55), (7439,240), (1264,244), (33087,157), (851,161), (56455,165), (7380,512)] (by decide +kernel)
private theorem r62406 : OptReplay.Span certDb 62406 62407 :=
  OptReplay.advanceRup certDb 62406 [(21378,384), (48310,95), (37054,39), (7333,346), (56058,7), (32408,70), (50525,371), (56705,307), (20188,283), (53877,46), (62225,378), (21379,432), (43135,512)] (by decide +kernel)
private theorem r62407 : OptReplay.Span certDb 62407 62408 :=
  OptReplay.advanceRup certDb 62407 [(54563,150), (52059,175), (21378,384), (33529,417), (7336,102), (1252,212), (22389,507), (41271,176), (54694,185), (7404,188), (62406,22), (62405,362), (528,299), (25700,283), (4373,347), (24265,307), (62339,336), (51302,433), (21379,512)] (by decide +kernel)
private theorem r62408 : OptReplay.Span certDb 62408 62409 :=
  OptReplay.advanceRup certDb 62408 [(21378,384), (7451,274), (7336,102), (62407,304), (50195,264), (48300,297), (25755,336), (62365,512)] (by decide +kernel)
private theorem r62409 : OptReplay.Span certDb 62409 62410 :=
  OptReplay.advanceRup certDb 62409 [(59693,336), (50058,512)] (by decide +kernel)
private theorem r62410 : OptReplay.Span certDb 62410 62411 :=
  OptReplay.advanceRup certDb 62410 [(21378,384), (56512,441), (41299,262), (40474,327), (1248,460), (31435,421), (62404,254), (52059,175), (50224,199), (56075,223), (7409,192), (62409,377), (62408,328), (575,305), (32640,345), (41271,176), (29729,297), (7427,216), (7391,168), (6091,512)] (by decide +kernel)
private theorem r62411 : OptReplay.Span certDb 62411 62412 :=
  OptReplay.advanceRup certDb 62411 [(7451,274), (7336,102), (41299,262), (21378,384), (739,271), (56512,441), (62410,368), (45761,377), (39202,305), (4109,297), (44772,329), (7489,336), (62365,512)] (by decide +kernel)
private theorem r62412 : OptReplay.Span certDb 62412 62413 :=
  OptReplay.advanceRup certDb 62412 [(56039,7), (48310,22), (7267,262), (62362,326), (40474,512)] (by decide +kernel)
private theorem r62413 : OptReplay.Span certDb 62413 62414 :=
  OptReplay.advanceRup certDb 62413 [(4381,363), (56705,307), (612,315), (48466,299), (30442,488), (21379,432), (7488,424), (59029,464), (2450,417), (56640,512)] (by decide +kernel)
private theorem r62414 : OptReplay.Span certDb 62414 62415 :=
  OptReplay.advanceRup certDb 62414 [(7443,248), (62412,512)] (by decide +kernel)
private theorem r62415 : OptReplay.Span certDb 62415 62416 :=
  OptReplay.advanceRup certDb 62415 [(54597,200), (983,512)] (by decide +kernel)
private theorem r62416 : OptReplay.Span certDb 62416 62417 :=
  OptReplay.advanceRup certDb 62416 [(39862,264), (738,297), (56320,273), (23674,329), (41271,176), (62413,347), (7333,94), (56039,7), (7267,262), (40474,327), (61633,319), (62414,254), (52059,175), (49275,206), (50224,199), (54563,150), (7391,168), (7409,192), (54694,185), (62415,512)] (by decide +kernel)
private theorem r62417 : OptReplay.Span certDb 62417 62418 :=
  OptReplay.advanceRup certDb 62417 [(7511,336), (62416,440), (35117,489), (56512,385), (62273,465), (25342,512)] (by decide +kernel)
private theorem r62418 : OptReplay.Span certDb 62418 62419 :=
  OptReplay.advanceRup certDb 62418 [(26481,401), (62364,347), (7516,472), (2112,497), (2842,393), (19378,425), (7460,266), (7488,298), (733,512)] (by decide +kernel)
private theorem r62419 : OptReplay.Span certDb 62419 62420 :=
  OptReplay.advanceRup certDb 62419 [(54884,157), (53163,244), (56455,512)] (by decide +kernel)
private theorem r62420 : OptReplay.Span certDb 62420 62421 :=
  OptReplay.advanceRup certDb 62420 [(56310,488), (2961,393), (2959,425), (244,473), (40164,433), (7460,266), (52950,512)] (by decide +kernel)
private theorem r62421 : OptReplay.Span certDb 62421 62422 :=
  OptReplay.advanceRup certDb 62421 [(1020,169), (7391,174), (52059,255), (7443,248), (46775,512)] (by decide +kernel)
private theorem r62422 : OptReplay.Span certDb 62422 62423 :=
  OptReplay.advanceRup certDb 62422 [(4116,273), (7346,132), (14087,464), (62419,165), (62420,417), (7380,512)] (by decide +kernel)
private theorem r62423 : OptReplay.Span certDb 62423 62424 :=
  OptReplay.advanceRup certDb 62423 [(7502,448), (22389,507), (21382,410), (41423,418), (28426,427), (1242,428), (1248,460), (41984,445), (1245,58), (28038,509), (55978,437), (31435,421), (58652,3), (52913,389), (57398,403), (21381,466), (7518,352), (54513,395), (1252,212), (49101,19), (7268,10), (1233,404), (41936,27), (24097,476), (57337,453), (40120,413), (1949,501), (57017,484), (8885,50), (28340,115), (38415,107), (56861,83), (49159,99), (45306,475), (7336,102), (62338,339), (7451,274), (62360,79), (62411,256), (34914,377), (582,281), (4697,345), (24287,305), (41271,176), (62417,368), (50174,328), (4103,337), (4109,297), (56151,265), (62421,161), (62422,384), (56512,441), (62418,512)] (by decide +kernel)
private theorem r62424 : OptReplay.Span certDb 62424 62425 :=
  OptReplay.advanceRup certDb 62424 [(40474,327), (739,271), (60527,338), (7319,70), (5009,267), (48877,15), (7278,512)] (by decide +kernel)
private theorem r62425 : OptReplay.Span certDb 62425 62426 :=
  OptReplay.advanceRup certDb 62425 [(22389,507), (21382,410), (41423,418), (28426,427), (1242,428), (1248,460), (41984,445), (1245,58), (28038,509), (56011,493), (58652,3), (57398,403), (21381,466), (62423,34), (47164,123), (56064,19), (19839,115), (41985,498), (16475,106), (7329,82), (103,475), (19885,99), (56784,67), (38952,26), (7336,102), (41936,11), (62424,263), (7267,6), (34721,127), (56089,47), (56039,95), (7345,378), (7305,298), (7333,346), (3557,512)] (by decide +kernel)
private theorem r62426 : OptReplay.Span certDb 62426 62427 :=
  OptReplay.advanceRup certDb 62426 [(21378,384), (61684,408), (27355,433), (371,393), (47499,489), (21379,304), (7460,264), (29598,512)] (by decide +kernel)
private theorem r62427 : OptReplay.Span certDb 62427 62428 :=
  OptReplay.advanceRup certDb 62427 [(21378,384), (22389,507), (56512,441), (62426,376), (59693,336), (61907,512)] (by decide +kernel)
private theorem r62428 : OptReplay.Span certDb 62428 62429 :=
  OptReplay.advanceRup certDb 62428 [(21378,384), (22389,507), (61684,408), (371,393), (48281,425), (7460,264), (7488,296), (43360,305), (4924,345), (29729,329), (50286,512)] (by decide +kernel)
private theorem r62429 : OptReplay.Span certDb 62429 62430 :=
  OptReplay.advanceRup certDb 62429 [(22389,507), (21382,410), (41423,418), (28426,427), (1242,428), (1248,460), (41984,445), (1245,58), (55978,437), (57398,403), (7518,352), (54513,395), (41299,262), (739,271), (7278,10), (25150,19), (41936,27), (1233,404), (40120,413), (8885,50), (28340,115), (38415,107), (43352,35), (45306,475), (62427,449), (62428,376), (50087,305), (25226,345), (443,297), (444,281), (33560,329), (21379,432), (7488,424), (21860,409), (34740,393), (16775,512)] (by decide +kernel)
private theorem r62430 : OptReplay.Span certDb 62430 62431 :=
  OptReplay.advanceRup certDb 62430 [(582,281), (738,265), (29729,329), (7462,512)] (by decide +kernel)
private theorem r62431 : OptReplay.Span certDb 62431 62432 :=
  OptReplay.advanceRup certDb 62431 [(22389,507), (21382,410), (41423,418), (28426,427), (7518,352), (54513,395), (607,347), (527,363), (645,339), (36525,315), (5146,267), (4043,371), (56974,274), (7333,94), (56754,307), (32120,378), (57169,299), (5242,283), (46560,15), (62429,256), (34914,377), (582,281), (4697,345), (24287,305), (21379,432), (62430,297), (7488,424), (62029,409), (279,465), (46431,449), (7566,488), (34740,393), (45730,472), (7460,264), (56151,329), (25347,336), (16775,474), (58885,498), (25186,512)] (by decide +kernel)
private theorem r62432 : OptReplay.Span certDb 62432 62433 :=
  OptReplay.advanceRup certDb 62432 [(62431,323), (34229,286), (22389,507), (21382,410), (41423,418), (28426,427), (1242,428), (1248,460), (41984,445), (1245,58), (58652,3), (62425,374), (19279,327), (3751,263), (7267,6), (45746,71), (7319,66), (56093,99), (7336,102), (56089,47), (51057,346), (7305,298), (25780,512)] (by decide +kernel)
private theorem r62433 : OptReplay.Span certDb 62433 62434 :=
  OptReplay.advanceRup certDb 62433 [(34229,286), (62432,367), (7497,318), (23569,512)] (by decide +kernel)
private theorem r62434 : OptReplay.Span certDb 62434 62435 :=
  OptReplay.advanceRup certDb 62434 [(7267,6), (45746,71), (1245,58), (7319,66), (31686,83), (56784,107), (56093,99), (52198,19), (16475,122), (7336,102), (56089,47), (49480,23), (7305,298), (7286,274), (62006,338), (37880,283), (22783,512)] (by decide +kernel)
private theorem r62435 : OptReplay.Span certDb 62435 62436 :=
  OptReplay.advanceRup certDb 62435 [(22389,507), (21382,410), (41423,418), (28426,427), (52913,389), (1242,428), (57398,403), (21381,466), (1248,460), (58652,3), (56011,493), (41984,445), (28038,509), (1245,58), (62433,350), (589,327), (45590,263), (592,271), (7267,6), (62434,322), (5146,267), (4043,371), (44869,299), (7305,46), (56089,103), (60595,15), (7336,98), (7278,10), (41855,82), (26751,19), (56110,27), (34492,498), (38611,115), (56861,51), (1233,404), (37588,477), (24097,512)] (by decide +kernel)
private theorem r62436 : OptReplay.Span certDb 62436 62437 :=
  OptReplay.advanceRup certDb 62436 [(1192,27), (7333,94), (26481,401), (56369,379), (7470,272), (45279,3), (716,305), (34902,425), (52553,115), (21379,432), (7488,296), (7342,118), (38704,497), (4109,369), (41631,79), (23559,63), (7522,498), (7315,58), (57873,512)] (by decide +kernel)
private theorem r62437 : OptReplay.Span certDb 62437 62438 :=
  OptReplay.advanceRup certDb 62437 [(21388,408), (27355,433), (371,393), (47499,489), (21379,304), (7460,264), (29598,512)] (by decide +kernel)
private theorem r62438 : OptReplay.Span certDb 62438 62439 :=
  OptReplay.advanceRup certDb 62438 [(21378,384), (5009,267), (647,299), (646,307), (56112,347), (23347,315), (7305,46), (7333,94), (48329,371), (46560,15), (7278,10), (62436,274), (4384,363), (37958,283), (62437,376), (50087,305), (443,297), (21379,432), (7488,424), (34023,512)] (by decide +kernel)
private theorem r62439 : OptReplay.Span certDb 62439 62440 :=
  OptReplay.advanceRup certDb 62439 [(56489,3), (34476,512)] (by decide +kernel)
private theorem r62440 : OptReplay.Span certDb 62440 62441 :=
  OptReplay.advanceRup certDb 62440 [(535,363), (56169,307), (56463,283), (21379,432), (27355,512)] (by decide +kernel)
private theorem r62441 : OptReplay.Span certDb 62441 62442 :=
  OptReplay.advanceRup certDb 62441 [(60612,6), (56123,512)] (by decide +kernel)
private theorem r62442 : OptReplay.Span certDb 62442 62443 :=
  OptReplay.advanceRup certDb 62442 [(48300,305), (34023,433), (35701,505), (358,393), (44744,473), (47499,489), (21379,306), (7524,378), (7460,264), (34937,344), (4924,512)] (by decide +kernel)
private theorem r62443 : OptReplay.Span certDb 62443 62444 :=
  OptReplay.advanceRup certDb 62443 [(32640,345), (29729,512)] (by decide +kernel)
private theorem r62444 : OptReplay.Span certDb 62444 62445 :=
  OptReplay.advanceRup certDb 62444 [(278,465), (22389,507), (32053,409), (21388,282), (48339,299), (22779,512)] (by decide +kernel)
private theorem r62445 : OptReplay.Span certDb 62445 62446 :=
  OptReplay.advanceRup certDb 62445 [(1121,107), (1257,484), (62439,59), (7307,122), (1245,444), (56459,115), (1904,501), (1263,512)] (by decide +kernel)
private theorem r62446 : OptReplay.Span certDb 62446 62447 :=
  OptReplay.advanceRup certDb 62446 [(7451,274), (21378,384), (22389,507), (21382,410), (41423,418), (28426,427), (1242,428), (57398,403), (21381,466), (7518,352), (54513,395), (48300,305), (62440,267), (62443,329), (62444,424), (34023,433), (62442,499), (21379,306), (58047,474), (56705,347), (7333,94), (46560,15), (7278,10), (62445,98), (41855,82), (34682,35), (57872,512)] (by decide +kernel)
private theorem r62447 : OptReplay.Span certDb 62447 62448 :=
  OptReplay.advanceRup certDb 62447 [(33529,417), (34023,433), (21379,306), (7550,496), (24265,363), (708,315), (49414,512)] (by decide +kernel)
private theorem r62448 : OptReplay.Span certDb 62448 62449 :=
  OptReplay.advanceRup certDb 62448 [(7488,298), (32053,409), (37880,283), (21388,512)] (by decide +kernel)
private theorem r62449 : OptReplay.Span certDb 62449 62450 :=
  OptReplay.advanceRup certDb 62449 [(535,363), (23563,315), (34058,512)] (by decide +kernel)
private theorem r62450 : OptReplay.Span certDb 62450 62451 :=
  OptReplay.advanceRup certDb 62450 [(7451,274), (21378,384), (33529,417), (22389,507), (21382,410), (41423,418), (28426,427), (1242,428), (57398,403), (21381,466), (62446,297), (62364,347), (7333,94), (46560,15), (62448,424), (34023,433), (62447,304), (44744,473), (7550,496), (52878,345), (7516,474), (25186,499), (62449,267), (7278,10), (62445,98), (41855,82), (34682,35), (57872,512)] (by decide +kernel)
private theorem r62451 : OptReplay.Span certDb 62451 62452 :=
  OptReplay.advanceRup certDb 62451 [(7488,298), (32053,409), (37880,283), (25780,347), (16775,392), (7516,472), (2842,512)] (by decide +kernel)
private theorem r62452 : OptReplay.Span certDb 62452 62453 :=
  OptReplay.advanceRup certDb 62452 [(1242,428), (54513,395), (7278,10), (62445,498), (103,475), (62451,424), (34023,433), (44744,473), (21379,306), (7516,346), (56705,512)] (by decide +kernel)
private theorem r62453 : OptReplay.Span certDb 62453 62454 :=
  OptReplay.advanceRup certDb 62453 [(22389,507), (733,299), (535,363), (56169,307), (56463,283), (61907,512)] (by decide +kernel)
private theorem r62454 : OptReplay.Span certDb 62454 62455 :=
  OptReplay.advanceRup certDb 62454 [(7336,102), (62452,14), (62441,512)] (by decide +kernel)
private theorem r62455 : OptReplay.Span certDb 62455 62456 :=
  OptReplay.advanceRup certDb 62455 [(278,465), (7488,298), (7558,432), (62451,474), (56736,371), (38704,497), (25186,499), (7522,512)] (by decide +kernel)
private theorem r62456 : OptReplay.Span certDb 62456 62457 :=
  OptReplay.advanceRup certDb 62456 [(7502,448), (22389,507), (21382,410), (41423,418), (28426,427), (57398,403), (21381,466), (7518,352), (54513,395), (41299,262), (21378,384), (739,271), (58832,366), (61633,319), (56512,441), (62438,339), (7451,274), (62450,376), (50087,305), (59693,336), (25226,345), (45761,369), (443,297), (444,281), (33560,329), (62453,267), (62454,98), (62455,424), (34023,433), (44744,473), (21379,306), (56705,347), (7333,94), (7516,474), (46560,15), (7278,10), (41855,82), (34682,35), (57872,512)] (by decide +kernel)
private theorem r62457 : OptReplay.Span certDb 62457 62458 :=
  OptReplay.advanceRup certDb 62457 [(54513,395), (5009,267), (647,299), (646,307), (23347,315), (7488,424), (21379,432), (279,465), (46431,362), (3511,379), (4384,275), (34378,392), (53903,265), (7462,328), (55876,512)] (by decide +kernel)
private theorem r62458 : OptReplay.Span certDb 62458 62459 :=
  OptReplay.advanceRup certDb 62458 [(4697,345), (62430,297), (24287,305), (582,281), (34914,377), (22389,507), (56512,441), (62364,347), (62447,425), (7488,298), (32053,409), (733,267), (711,315), (56352,363), (33530,505), (32444,393), (7460,264), (56151,329), (50174,369), (62455,512)] (by decide +kernel)
private theorem r62459 : OptReplay.Span certDb 62459 62460 :=
  OptReplay.advanceRup certDb 62459 [(7488,298), (723,307), (711,315), (56352,363), (21379,432), (14116,488), (19138,392), (35658,512)] (by decide +kernel)
private theorem r62460 : OptReplay.Span certDb 62460 62461 :=
  OptReplay.advanceRup certDb 62460 [(7489,336), (62413,347), (25342,464), (62459,424), (279,433), (2959,417), (21379,306), (56640,489), (24265,363), (708,315), (14116,512)] (by decide +kernel)
private theorem r62461 : OptReplay.Span certDb 62461 62462 :=
  OptReplay.advanceRup certDb 62461 [(4697,345), (62430,297), (24287,305), (34914,377), (62460,328), (56151,265), (4719,273), (14087,464), (62459,424), (279,433), (36855,393), (21379,306), (7460,266), (56173,512)] (by decide +kernel)
private theorem r62462 : OptReplay.Span certDb 62462 62463 :=
  OptReplay.advanceRup certDb 62462 [(7502,448), (7518,352), (54513,395), (22389,507), (34914,377), (582,281), (4697,345), (24287,305), (62430,297), (62457,339), (7451,274), (62458,385), (62461,440), (35117,489), (62273,465), (25342,337), (14087,272), (7511,368), (4116,512)] (by decide +kernel)
private theorem r62463 : OptReplay.Span certDb 62463 62464 :=
  OptReplay.advanceRup certDb 62463 [(22389,507), (21382,410), (41423,418), (28426,427), (57398,403), (62462,257), (41299,262), (62456,374), (32340,512)] (by decide +kernel)
private theorem r62464 : OptReplay.Span certDb 62464 62465 :=
  OptReplay.advanceRup certDb 62464 [(57684,283), (44869,299), (21378,384), (62427,449), (62428,376), (50087,305), (25226,345), (45761,369), (443,297), (444,281), (33560,329), (21379,432), (7488,424), (56509,497), (21860,409), (34740,393), (7522,498), (16775,474), (103,512)] (by decide +kernel)
private theorem r62465 : OptReplay.Span certDb 62465 62466 :=
  OptReplay.advanceRup certDb 62465 [(22389,507), (607,347), (527,363), (645,339), (36525,315), (5146,267), (4043,371), (56974,274), (32120,378), (56754,307), (44869,299), (57684,283), (62464,256), (34914,377), (582,281), (4697,345), (24287,305), (62430,297), (21379,432), (7488,424), (62029,409), (279,465), (46431,449), (32466,505), (7566,488), (34740,393), (34794,472), (7460,264), (56151,329), (25347,336), (16775,474), (58885,498), (25186,512)] (by decide +kernel)
private theorem r62466 : OptReplay.Span certDb 62466 62467 :=
  OptReplay.advanceRup certDb 62466 [(22389,507), (21382,410), (7518,352), (54513,395), (57398,403), (41423,418), (21381,466), (28426,427), (62435,74), (62465,323), (62462,257), (62463,350), (41299,262), (45590,512)] (by decide +kernel)
private theorem r62467 : OptReplay.Span certDb 62467 62468 :=
  OptReplay.advanceRup certDb 62467 [(32340,375), (62424,512)] (by decide +kernel)
private theorem r62468 : OptReplay.Span certDb 62468 62469 :=
  OptReplay.advanceRup certDb 62468 [(56089,47), (46573,55), (7305,298), (7312,306), (723,512)] (by decide +kernel)
private theorem r62469 : OptReplay.Span certDb 62469 62470 :=
  OptReplay.advanceRup certDb 62469 [(62466,450), (27344,498), (27317,426), (34957,419), (100,403), (27828,475), (27415,467), (53663,404), (1254,476), (41778,469), (61455,509), (1251,82), (57287,34), (48259,19), (56108,421), (55859,3), (45719,99), (49862,123), (48897,428), (7336,102), (57736,106), (58887,51), (58242,11), (58268,67), (62468,7), (7267,262), (681,327), (62467,322), (13944,338), (645,512)] (by decide +kernel)
private theorem r62470 : OptReplay.Span certDb 62470 62471 :=
  OptReplay.advanceRup certDb 62470 [(22389,507), (21382,410), (7518,352), (54513,395), (27317,451), (37976,466), (62465,323), (57398,403), (62462,512)] (by decide +kernel)
private theorem r62471 : OptReplay.Span certDb 62471 62472 :=
  OptReplay.advanceRup certDb 62471 [(22389,507), (21382,410), (62469,334), (27371,366), (4216,263), (41299,256), (62470,426), (27415,467), (53806,419), (2365,475), (2393,403), (46542,450), (53663,404), (41778,469), (1251,82), (57287,34), (55859,3), (45719,99), (49862,123), (7267,6), (7336,102), (7270,26), (62468,50), (57339,512)] (by decide +kernel)
private theorem r62472 : OptReplay.Span certDb 62472 62473 :=
  OptReplay.advanceRup certDb 62472 [(22389,507), (21382,410), (62471,302), (699,319), (32175,263), (56354,366), (57237,327), (44865,335), (26605,351), (41299,256), (62470,426), (27415,467), (53806,419), (2393,403), (46542,450), (53663,404), (41778,469), (1251,82), (57287,34), (55859,3), (45719,99), (49862,123), (7267,6), (7336,102), (56039,95), (34721,127), (49955,118), (1135,31), (7333,346), (56058,78), (7345,378), (44557,111), (54474,322), (56026,512)] (by decide +kernel)
private theorem r62473 : OptReplay.Span certDb 62473 62474 :=
  OptReplay.advanceRup certDb 62473 [(55930,469), (1248,460), (56011,493), (28038,509), (26533,501), (48914,115), (1263,512)] (by decide +kernel)
private theorem r62474 : OptReplay.Span certDb 62474 62475 :=
  OptReplay.advanceRup certDb 62474 [(7451,274), (21378,384), (22389,507), (48300,305), (62443,329), (62440,267), (62444,424), (34023,433), (358,393), (44744,473), (21379,306), (7460,264), (56705,347), (4924,345), (7516,512)] (by decide +kernel)
private theorem r62475 : OptReplay.Span certDb 62475 62476 :=
  OptReplay.advanceRup certDb 62475 [(7451,274), (21378,384), (22389,507), (62474,297), (62448,424), (62364,347), (62447,304), (34023,433), (52878,345), (44744,473), (7516,512)] (by decide +kernel)
private theorem r62476 : OptReplay.Span certDb 62476 62477 :=
  OptReplay.advanceRup certDb 62476 [(21378,384), (56512,441), (22389,507), (62438,339), (7451,274), (62475,376), (50087,305), (59693,336), (25226,345), (45761,369), (443,297), (444,281), (33560,329), (62453,267), (62455,424), (34023,433), (38851,378), (44744,473), (21379,306), (31822,347), (7516,512)] (by decide +kernel)
private theorem r62477 : OptReplay.Span certDb 62477 62478 :=
  OptReplay.advanceRup certDb 62477 [(21378,384), (5009,267), (647,299), (56112,347), (23347,315), (31574,275), (7516,472), (48329,371), (61731,512)] (by decide +kernel)
private theorem r62478 : OptReplay.Span certDb 62478 62479 :=
  OptReplay.advanceRup certDb 62478 [(34670,497), (358,425), (7522,370), (7488,298), (53542,512)] (by decide +kernel)
private theorem r62479 : OptReplay.Span certDb 62479 62480 :=
  OptReplay.advanceRup certDb 62479 [(41299,262), (21378,384), (56488,351), (739,271), (58832,366), (3751,375), (61633,319), (278,465), (62476,353), (7503,328), (56499,281), (26472,288), (17288,369), (56244,345), (52041,297), (714,305), (31926,337), (58948,265), (62477,339), (7451,274), (62478,393), (19060,505), (7460,266), (55991,371), (53605,472), (7522,496), (2112,512)] (by decide +kernel)
private theorem r62480 : OptReplay.Span certDb 62480 62481 :=
  OptReplay.advanceRup certDb 62480 [(5009,267), (647,299), (646,307), (56112,347), (7488,424), (7516,472), (45449,512)] (by decide +kernel)
private theorem r62481 : OptReplay.Span certDb 62481 62482 :=
  OptReplay.advanceRup certDb 62481 [(7502,448), (22389,507), (34914,377), (4697,345), (62430,297), (62480,339), (7451,274), (62458,385), (62461,440), (35117,489), (62273,465), (25342,337), (14087,272), (7511,368), (4116,512)] (by decide +kernel)
private theorem r62482 : OptReplay.Span certDb 62482 62483 :=
  OptReplay.advanceRup certDb 62482 [(56112,347), (646,307), (7503,328), (738,265), (21890,281), (29814,345), (48300,305), (50453,273), (7460,392), (7516,472), (21379,432), (2842,385), (25636,489), (56613,497), (2836,401), (53807,274), (16765,362), (4384,512)] (by decide +kernel)
private theorem r62483 : OptReplay.Span certDb 62483 62484 :=
  OptReplay.advanceRup certDb 62483 [(7503,328), (23674,368), (21380,418), (5009,267), (647,299), (646,307), (23347,315), (48329,371), (62482,297), (62480,344), (7488,424), (25226,377), (494,337), (56239,265), (56925,273), (4118,305), (7460,392), (21379,432), (33818,504), (32466,362), (59676,401), (4384,275), (7470,512)] (by decide +kernel)
private theorem r62484 : OptReplay.Span certDb 62484 62485 :=
  OptReplay.advanceRup certDb 62484 [(26481,401), (7460,392), (34670,497), (2842,473), (2455,489), (7516,346), (50525,371), (4373,363), (16765,512)] (by decide +kernel)
private theorem r62485 : OptReplay.Span certDb 62485 62486 :=
  OptReplay.advanceRup certDb 62485 [(49101,19), (7268,2), (60527,66), (37808,512)] (by decide +kernel)
private theorem r62486 : OptReplay.Span certDb 62486 62487 :=
  OptReplay.advanceRup certDb 62486 [(58832,366), (4216,335), (681,327), (7336,102), (62439,11), (62485,34), (58576,67), (7319,70), (62467,18), (56082,55), (1209,51), (7312,512)] (by decide +kernel)
private theorem r62487 : OptReplay.Span certDb 62487 62488 :=
  OptReplay.advanceRup certDb 62487 [(681,327), (62486,98), (6939,19), (56093,67), (60527,512)] (by decide +kernel)
private theorem r62488 : OptReplay.Span certDb 62488 62489 :=
  OptReplay.advanceRup certDb 62488 [(55859,83), (1254,476), (56124,123), (1190,27), (33875,508), (24968,461), (40558,397), (29,413), (16463,512)] (by decide +kernel)
private theorem r62489 : OptReplay.Span certDb 62489 62490 :=
  OptReplay.advanceRup certDb 62489 [(7305,46), (56033,39), (7459,286), (48823,143), (7336,102), (62439,11), (56039,7), (48310,22), (7267,2), (37808,67), (48709,19), (34469,319), (60527,326), (7497,366), (62488,51), (7312,54), (47876,127), (1185,79), (1200,63), (46555,71), (1081,119), (44587,111), (1133,31), (46577,158), (52864,151), (52865,512)] (by decide +kernel)
private theorem r62490 : OptReplay.Span certDb 62490 62491 :=
  OptReplay.advanceRup certDb 62490 [(1138,27), (56111,107), (38064,51), (6939,19), (34302,493), (57123,115), (7279,10), (40668,512)] (by decide +kernel)
private theorem r62491 : OptReplay.Span certDb 62491 62492 :=
  OptReplay.advanceRup certDb 62491 [(41299,262), (62479,302), (32175,512)] (by decide +kernel)
private theorem r62492 : OptReplay.Span certDb 62492 62493 :=
  OptReplay.advanceRup certDb 62492 [(7451,274), (739,271), (62487,306), (7278,266), (56173,512)] (by decide +kernel)
private theorem r62493 : OptReplay.Span certDb 62493 62494 :=
  OptReplay.advanceRup certDb 62493 [(62485,34), (58576,67), (7319,70), (60527,18), (45746,7), (48709,3), (7267,512)] (by decide +kernel)
private theorem r62494 : OptReplay.Span certDb 62494 62495 :=
  OptReplay.advanceRup certDb 62494 [(7336,102), (62441,15), (21380,418), (2350,403), (99,499), (1242,428), (25190,475), (1254,476), (56142,58), (62473,74), (62439,11), (40787,421), (55930,469), (28486,451), (22389,507), (7502,448), (62491,256), (62481,353), (62483,339), (7451,274), (62492,263), (62493,326), (589,351), (33856,271), (7278,266), (733,299), (51597,347), (56169,307), (7333,94), (62489,302), (56354,366), (57237,512)] (by decide +kernel)
private theorem r62495 : OptReplay.Span certDb 62495 62496 :=
  OptReplay.advanceRup certDb 62495 [(62472,482), (99,499), (54513,395), (22389,507), (1242,428), (21380,418), (37976,466), (25190,475), (2350,403), (45655,410), (1254,476), (56142,58), (62473,74), (62490,99), (7336,102), (62439,11), (62441,15), (62494,322), (645,339), (5146,267), (4043,371), (7278,270), (44869,299), (33856,327), (41989,303), (739,263), (7305,46), (56089,7), (7267,2), (37808,67), (48709,19), (13944,512)] (by decide +kernel)
private theorem r62496 : OptReplay.Span certDb 62496 62497 :=
  OptReplay.advanceRup certDb 62496 [(43194,67), (43352,51), (7319,70), (7312,54), (46555,512)] (by decide +kernel)
private theorem r62497 : OptReplay.Span certDb 62497 62498 :=
  OptReplay.advanceRup certDb 62497 [(5009,267), (646,307), (56112,347), (7333,94), (46560,15), (7278,10), (62496,35), (1239,420), (48112,445), (31451,397), (17797,477), (56224,501), (1245,58), (1263,114), (23358,51), (6669,67), (7312,54), (7319,70), (46555,512)] (by decide +kernel)
private theorem r62498 : OptReplay.Span certDb 62498 62499 :=
  OptReplay.advanceRup certDb 62498 [(31435,421), (260,469), (1239,34), (1251,82), (47164,123), (49100,19), (57743,67), (60527,512)] (by decide +kernel)
private theorem r62499 : OptReplay.Span certDb 62499 62500 :=
  OptReplay.advanceRup certDb 62499 [(27415,467), (34806,493), (7563,444), (60512,59), (23544,67), (45754,19), (60527,512)] (by decide +kernel)
private theorem r62500 : OptReplay.Span certDb 62500 62501 :=
  OptReplay.advanceRup certDb 62500 [(27415,467), (58175,402), (28486,451), (61557,474), (2348,411), (28426,419), (99,499), (41936,27), (25150,19), (1236,412), (60527,66), (181,485), (60526,469), (31686,83), (56784,107), (6669,115), (53717,512)] (by decide +kernel)
private theorem r62501 : OptReplay.Span certDb 62501 62502 :=
  OptReplay.advanceRup certDb 62501 [(58652,3), (1248,460), (51650,509), (2348,411), (99,499), (62500,11), (23055,26), (60603,83), (62229,122), (44179,512)] (by decide +kernel)
private theorem r62502 : OptReplay.Span certDb 62502 62503 :=
  OptReplay.advanceRup certDb 62502 [(1248,460), (27415,467), (58175,402), (51650,509), (2348,411), (28426,419), (99,499), (22389,507), (56488,351), (739,271), (681,327), (62497,339), (62498,429), (62499,477), (62501,59), (1245,444), (48112,34), (47164,123), (57336,99), (7307,106), (48103,115), (48089,512)] (by decide +kernel)
private theorem r62503 : OptReplay.Span certDb 62503 62504 :=
  OptReplay.advanceRup certDb 62503 [(48329,371), (646,307), (647,299), (45746,71), (58652,3), (99,499), (46560,15), (56039,103), (40848,127), (7336,98), (46548,51), (26751,19), (56110,27), (56093,67), (7306,82), (7312,54), (7280,10), (7319,326), (57989,123), (57980,107), (7345,378), (23673,274), (3583,283), (3511,363), (43594,119), (13940,30), (13954,366), (31823,302), (57237,512)] (by decide +kernel)
private theorem r62504 : OptReplay.Span certDb 62504 62505 :=
  OptReplay.advanceRup certDb 62504 [(56112,347), (647,299), (45746,71), (62503,95), (7333,350), (56058,78), (42552,23), (36206,118), (589,327), (26605,303), (583,335), (1234,150), (7319,66), (7305,46), (56584,111), (56093,99), (56089,103), (38663,512)] (by decide +kernel)
private theorem r62505 : OptReplay.Span certDb 62505 62506 :=
  OptReplay.advanceRup certDb 62505 [(58652,3), (7267,6), (45746,71), (1248,460), (58175,402), (99,499), (22389,507), (5009,267), (647,299), (23347,315), (62504,59), (1245,444), (48112,34), (47164,123), (57336,99), (7307,106), (7336,102), (60607,82), (56089,47), (57743,67), (7305,302), (7319,326), (56354,366), (57237,512)] (by decide +kernel)
private theorem r62506 : OptReplay.Span certDb 62506 62507 :=
  OptReplay.advanceRup certDb 62506 [(6531,119), (7014,31), (7342,370), (13940,282), (56795,512)] (by decide +kernel)
private theorem r62507 : OptReplay.Span certDb 62507 62508 :=
  OptReplay.advanceRup certDb 62507 [(37880,283), (56736,371), (43594,119), (7342,512)] (by decide +kernel)
private theorem r62508 : OptReplay.Span certDb 62508 62509 :=
  OptReplay.advanceRup certDb 62508 [(45746,71), (7312,54), (62507,299), (45028,63), (13981,46), (7300,94), (62506,512)] (by decide +kernel)
private theorem r62509 : OptReplay.Span certDb 62509 62510 :=
  OptReplay.advanceRup certDb 62509 [(58652,3), (7267,6), (62260,127), (32565,375), (62468,103), (52205,39), (62508,306), (671,299), (56705,347), (24265,363), (708,315), (35841,30), (7333,94), (31823,512)] (by decide +kernel)
private theorem r62510 : OptReplay.Span certDb 62510 62511 :=
  OptReplay.advanceRup certDb 62510 [(56354,366), (57237,512)] (by decide +kernel)
private theorem r62511 : OptReplay.Span certDb 62511 62512 :=
  OptReplay.advanceRup certDb 62511 [(99,499), (34806,493), (60514,468), (56673,512)] (by decide +kernel)
private theorem r62512 : OptReplay.Span certDb 62512 62513 :=
  OptReplay.advanceRup certDb 62512 [(1248,460), (31435,421), (260,469), (56012,397), (39811,500), (1239,34), (1251,82), (23374,115), (57809,123), (49100,19), (56861,51), (62509,512)] (by decide +kernel)
private theorem r62513 : OptReplay.Span certDb 62513 62514 :=
  OptReplay.advanceRup certDb 62513 [(278,465), (34023,425), (7510,336), (21391,328), (56846,512)] (by decide +kernel)
private theorem r62514 : OptReplay.Span certDb 62514 62515 :=
  OptReplay.advanceRup certDb 62514 [(62419,165), (52133,167), (1240,512)] (by decide +kernel)
private theorem r62515 : OptReplay.Span certDb 62515 62516 :=
  OptReplay.advanceRup certDb 62515 [(1252,212), (47012,149), (13981,46), (55951,23), (1234,150), (60595,15), (45746,71), (41299,256), (48823,143), (7312,54), (45028,63), (23408,79), (37852,119), (7300,94), (56448,31), (13940,282), (33429,206), (45536,371), (59007,401), (52126,188), (58609,191), (44189,253), (7369,144), (62514,133), (7346,384), (52134,228), (278,465), (62215,497), (37531,173), (7510,336), (33507,409), (7522,368), (54586,345), (42310,305), (25788,425), (50174,328), (56150,265), (41271,176), (7390,168), (7360,136), (35116,217), (56834,512)] (by decide +kernel)
private theorem r62516 : OptReplay.Span certDb 62516 62517 :=
  OptReplay.advanceRup certDb 62516 [(56705,347), (708,315), (61879,95), (7333,512)] (by decide +kernel)
private theorem r62517 : OptReplay.Span certDb 62517 62518 :=
  OptReplay.advanceRup certDb 62517 [(7451,274), (58652,3), (7267,6), (45746,71), (41299,256), (1252,212), (47012,149), (49101,19), (7268,10), (1239,420), (52205,39), (41936,27), (45711,389), (56108,405), (22097,114), (41375,123), (23551,51), (62260,127), (62468,103), (62516,307), (7312,54), (62515,298), (37880,283), (25780,347), (13940,30), (43594,119), (7333,94), (26036,110), (42093,23), (62149,206), (56448,47), (1234,150), (58609,191), (35876,239), (58611,172), (964,133), (7346,384), (278,465), (62215,497), (58752,408), (33507,512)] (by decide +kernel)
private theorem r62518 : OptReplay.Span certDb 62518 62519 :=
  OptReplay.advanceRup certDb 62518 [(47164,123), (23463,500), (23289,115), (57012,107), (49126,19), (32717,444), (7329,82), (38742,26), (37271,512)] (by decide +kernel)
private theorem r62519 : OptReplay.Span certDb 62519 62520 :=
  OptReplay.advanceRup certDb 62519 [(7451,274), (58652,3), (62502,263), (7267,6), (1248,460), (27415,467), (58175,402), (28486,451), (61557,474), (51650,509), (2348,411), (28426,419), (99,499), (54513,395), (62501,326), (37982,319), (589,351), (33856,271), (46588,335), (62510,303), (23990,366), (62511,477), (62512,429), (62518,35), (49101,19), (7268,10), (62517,266), (52205,39), (41936,27), (733,299), (56392,378), (24539,119), (22097,114), (7305,46), (49955,103), (7299,54), (41375,123), (56448,31), (35851,512)] (by decide +kernel)
private theorem r62520 : OptReplay.Span certDb 62520 62521 :=
  OptReplay.advanceRup certDb 62520 [(27415,467), (58175,402), (51650,509), (2348,411), (28426,419), (99,499), (1252,212), (47012,149), (22389,507), (1248,460), (58652,3), (62502,263), (7459,286), (7267,6), (45746,71), (62505,339), (7451,274), (62519,59), (1245,444), (48112,34), (57490,99), (47164,123), (23655,19), (7336,102), (57736,106), (7270,26), (56039,95), (34721,127), (49955,118), (46573,55), (1135,31), (44557,111), (57282,82), (48103,115), (7345,378), (57743,67), (1263,500), (48089,476), (7319,326), (58958,283), (34340,50), (23449,306), (61885,512)] (by decide +kernel)
private theorem r62521 : OptReplay.Span certDb 62521 62522 :=
  OptReplay.advanceRup certDb 62521 [(56094,67), (35711,51), (7319,70), (7312,54), (46555,512)] (by decide +kernel)
private theorem r62522 : OptReplay.Span certDb 62522 62523 :=
  OptReplay.advanceRup certDb 62522 [(6399,99), (47928,512)] (by decide +kernel)
private theorem r62523 : OptReplay.Span certDb 62523 62524 :=
  OptReplay.advanceRup certDb 62523 [(56112,347), (646,307), (5009,267), (28426,419), (56488,351), (739,271), (681,327), (7333,94), (62497,461), (46560,15), (7278,10), (1192,27), (1121,107), (62496,35), (1236,412), (49101,19), (1239,420), (62521,122), (62522,59), (56459,115), (1245,444), (1263,500), (41861,512)] (by decide +kernel)
private theorem r62524 : OptReplay.Span certDb 62524 62525 :=
  OptReplay.advanceRup certDb 62524 [(1075,27), (62522,413), (1236,512)] (by decide +kernel)
private theorem r62525 : OptReplay.Span certDb 62525 62526 :=
  OptReplay.advanceRup certDb 62525 [(46560,15), (646,307), (28426,419), (1239,420), (62524,123), (62521,11), (7268,2), (7278,270), (62045,83), (37808,67), (41989,303), (23657,319), (7319,70), (7497,366), (46559,111), (26696,63), (42663,127), (50456,50), (58922,362), (7345,378), (3511,512)] (by decide +kernel)
private theorem r62526 : OptReplay.Span certDb 62526 62527 :=
  OptReplay.advanceRup certDb 62526 [(7459,286), (23347,315), (646,307), (62525,34), (58576,67), (7319,70), (45746,7), (46555,55), (7267,2), (7312,50), (56096,512)] (by decide +kernel)
private theorem r62527 : OptReplay.Span certDb 62527 62528 :=
  OptReplay.advanceRup certDb 62527 [(58273,6), (60595,512)] (by decide +kernel)
private theorem r62528 : OptReplay.Span certDb 62528 62529 :=
  OptReplay.advanceRup certDb 62528 [(646,307), (647,299), (7345,378), (3511,363), (56094,67), (35711,51), (7319,70), (7312,54), (33519,512)] (by decide +kernel)
private theorem r62529 : OptReplay.Span certDb 62529 62530 :=
  OptReplay.advanceRup certDb 62529 [(23347,315), (56112,347), (647,299), (28426,419), (62526,95), (7333,350), (26605,303), (592,271), (7305,46), (60594,127), (62527,15), (7278,10), (62528,122), (7183,35), (62524,421), (1239,512)] (by decide +kernel)
private theorem r62530 : OptReplay.Span certDb 62530 62531 :=
  OptReplay.advanceRup certDb 62530 [(23347,315), (48329,371), (56112,347), (646,307), (647,299), (28426,419), (62529,326), (37982,319), (589,351), (33856,271), (62510,303), (7333,94), (23990,366), (32565,375), (7305,46), (46560,15), (7278,10), (1121,107), (7183,35), (25150,19), (1239,420), (62524,123), (35711,51), (47876,127), (7312,54), (7345,378), (38055,119), (3511,363), (7342,114), (60525,98), (26022,83), (41855,512)] (by decide +kernel)
private theorem r62531 : OptReplay.Span certDb 62531 62532 :=
  OptReplay.advanceRup certDb 62531 [(7298,66), (37808,3), (48058,11), (7268,512)] (by decide +kernel)
private theorem r62532 : OptReplay.Span certDb 62532 62533 :=
  OptReplay.advanceRup certDb 62532 [(28426,419), (5009,267), (647,299), (56112,347), (23347,315), (48329,371), (62523,263), (62530,59), (1245,444), (62531,34), (56617,3), (58576,67), (56618,115), (7267,6), (45746,71), (7319,326), (37982,319), (589,351), (62510,303), (7333,94), (32565,375), (7305,46), (6531,119), (7342,512)] (by decide +kernel)
private theorem r62533 : OptReplay.Span certDb 62533 62534 :=
  OptReplay.advanceRup certDb 62533 [(28426,419), (49101,19), (1239,420), (62485,10), (60527,66), (62524,123), (56094,512)] (by decide +kernel)
private theorem r62534 : OptReplay.Span certDb 62534 62535 :=
  OptReplay.advanceRup certDb 62534 [(28426,419), (27415,467), (62533,34), (42026,83), (58576,67), (1251,468), (60527,18), (50193,389), (50041,115), (6939,99), (26675,107), (60608,512)] (by decide +kernel)
private theorem r62535 : OptReplay.Span certDb 62535 62536 :=
  OptReplay.advanceRup certDb 62535 [(46560,15), (59088,3), (58904,6), (62507,299), (56039,103), (7305,46), (62506,512)] (by decide +kernel)
private theorem r62536 : OptReplay.Span certDb 62536 62537 :=
  OptReplay.advanceRup certDb 62536 [(1192,27), (48823,143), (46555,71), (56447,39), (42005,127), (62535,114), (52553,2), (23487,99), (7336,102), (56039,7), (48310,22), (1129,79), (46575,63), (1133,31), (1081,119), (44587,111), (46577,158), (52864,151), (52865,512)] (by decide +kernel)
private theorem r62537 : OptReplay.Span certDb 62537 62538 :=
  OptReplay.advanceRup certDb 62537 [(46560,15), (59088,3), (58904,6), (38484,127), (35841,102), (56039,512)] (by decide +kernel)
private theorem r62538 : OptReplay.Span certDb 62538 62539 :=
  OptReplay.advanceRup certDb 62538 [(7451,274), (46560,15), (7278,10), (1192,27), (56094,67), (35711,51), (62536,55), (7312,306), (671,299), (672,283), (56705,347), (24265,363), (708,315), (38019,31), (62537,114), (52553,2), (26022,83), (23487,99), (7336,102), (56039,7), (16562,126), (47899,111), (56231,63), (13979,512)] (by decide +kernel)
private theorem r62539 : OptReplay.Span certDb 62539 62540 :=
  OptReplay.advanceRup certDb 62539 [(62538,95), (7333,346), (56705,307), (612,315), (25780,299), (4373,363), (7305,46), (60594,127), (7330,118), (62527,15), (7278,10), (35711,51), (7312,54), (33519,71), (56331,39), (37852,7), (32408,512)] (by decide +kernel)
private theorem r62540 : OptReplay.Span certDb 62540 62541 :=
  OptReplay.advanceRup certDb 62540 [(1192,27), (35711,51), (7312,54), (38055,119), (1200,63), (7342,114), (13979,110), (52553,2), (44587,103), (23487,99), (7336,512)] (by decide +kernel)
private theorem r62541 : OptReplay.Span certDb 62541 62542 :=
  OptReplay.advanceRup certDb 62541 [(46560,15), (31823,31), (38061,99), (1190,27), (7336,102), (56039,7), (16562,126), (47899,111), (56231,63), (13979,512)] (by decide +kernel)
private theorem r62542 : OptReplay.Span certDb 62542 62543 :=
  OptReplay.advanceRup certDb 62542 [(41299,256), (7451,274), (28426,419), (27415,467), (1252,212), (1239,420), (45711,389), (62524,123), (62539,266), (733,299), (55991,371), (51597,347), (535,363), (23563,315), (56169,307), (56463,283), (7305,46), (7333,94), (31823,31), (56033,39), (46560,15), (62540,11), (7268,2), (62045,83), (37808,67), (62541,51), (7312,54), (47876,127), (46555,71), (38055,119), (1185,79), (1200,63), (13979,110), (44587,103), (23493,6), (56164,23), (33429,206), (52126,188), (58609,191), (62514,133), (7346,384), (278,465), (58752,408), (7510,336), (32053,424), (54586,345), (42310,305), (34023,433), (21379,512)] (by decide +kernel)
private theorem r62543 : OptReplay.Span certDb 62543 62544 :=
  OptReplay.advanceRup certDb 62543 [(62539,122), (7278,14), (6399,99), (62441,103), (7336,512)] (by decide +kernel)
private theorem r62544 : OptReplay.Span certDb 62544 62545 :=
  OptReplay.advanceRup certDb 62544 [(42026,83), (6399,99), (1065,107), (56077,115), (60608,512)] (by decide +kernel)
private theorem r62545 : OptReplay.Span certDb 62545 62546 :=
  OptReplay.advanceRup certDb 62545 [(7451,274), (28426,419), (27415,467), (62534,326), (37982,319), (681,263), (589,351), (33856,271), (32189,286), (62510,303), (23990,366), (32565,375), (62542,34), (7183,11), (42026,83), (7182,27), (1251,468), (50193,389), (62543,266), (733,299), (51597,347), (535,363), (23563,315), (56169,307), (56463,283), (7333,94), (62544,123), (52758,51), (7329,114), (31823,31), (47876,127), (1096,99), (7336,102), (16562,6), (56039,512)] (by decide +kernel)
private theorem r62546 : OptReplay.Span certDb 62546 62547 :=
  OptReplay.advanceRup certDb 62546 [(42777,83), (44775,469), (1251,512)] (by decide +kernel)
private theorem r62547 : OptReplay.Span certDb 62547 62548 :=
  OptReplay.advanceRup certDb 62547 [(27415,467), (58175,402), (28486,451), (61557,474), (51650,509), (2348,411), (28426,419), (99,499), (7502,448), (62520,74), (62532,339), (62545,59), (1245,444), (62531,34), (56617,3), (56618,115), (1263,500), (62546,19), (23652,51), (23235,106), (23222,99), (48810,82), (1121,11), (34002,512)] (by decide +kernel)
private theorem r62548 : OptReplay.Span certDb 62548 62549 :=
  OptReplay.advanceRup certDb 62548 [(7409,192), (278,465), (26481,401), (7510,336), (7369,144), (50058,377), (50870,257), (61683,408), (27355,433), (371,393), (49309,512)] (by decide +kernel)
private theorem r62549 : OptReplay.Span certDb 62549 62550 :=
  OptReplay.advanceRup certDb 62549 [(54817,345), (50058,377), (7427,216), (61683,408), (43175,505), (938,209), (370,401), (48281,425), (7442,248), (61945,144), (7390,168), (61960,512)] (by decide +kernel)
private theorem r62550 : OptReplay.Span certDb 62550 62551 :=
  OptReplay.advanceRup certDb 62550 [(62549,337), (58948,265), (7510,464), (7460,392), (56485,512)] (by decide +kernel)
private theorem r62551 : OptReplay.Span certDb 62551 62552 :=
  OptReplay.advanceRup certDb 62551 [(7312,54), (58652,3), (58567,127), (56331,39), (1252,212), (47012,149), (48823,143), (56488,351), (739,271), (32175,303), (681,327), (58832,366), (3751,375), (61633,319), (7333,94), (7305,46), (33519,71), (13944,6), (24548,15), (4216,335), (24172,79), (31823,31), (38055,119), (1200,63), (56039,103), (55951,23), (1234,150), (33429,206), (52126,188), (58609,191), (44189,253), (47538,197), (62514,133), (7346,384), (52134,228), (37531,173), (61570,199), (52127,166), (7409,192), (56127,175), (40422,254), (56075,223), (52135,231), (62548,449), (7566,488), (62550,256), (58506,401), (50870,145), (7369,512)] (by decide +kernel)
private theorem r62552 : OptReplay.Span certDb 62552 62553 :=
  OptReplay.advanceRup certDb 62552 [(58652,3), (1248,460), (57684,283), (27415,467), (58175,402), (2348,411), (28426,419), (99,499), (22389,507), (49101,19), (1239,420), (7268,10), (45711,389), (56108,405), (31435,429), (31665,468), (56224,501), (41936,27), (1263,114), (60526,67), (41375,123), (56010,107), (23551,51), (7312,54), (62551,263), (7267,6), (58791,15), (46573,103), (43594,119), (13940,30), (36206,94), (13954,366), (56448,47), (31823,302), (55963,335), (13981,512)] (by decide +kernel)
private theorem r62553 : OptReplay.Span certDb 62553 62554 :=
  OptReplay.advanceRup certDb 62553 [(7279,10), (47164,123), (58652,3), (56488,351), (681,327), (56435,286), (7333,94), (13944,6), (24548,15), (50283,512)] (by decide +kernel)
private theorem r62554 : OptReplay.Span certDb 62554 62555 :=
  OptReplay.advanceRup certDb 62554 [(58652,3), (1248,460), (57684,283), (44869,299), (27415,467), (58175,402), (99,499), (22389,507), (62552,34), (47164,123), (23289,115), (57012,107), (49126,19), (7329,82), (37271,27), (7279,10), (57743,67), (56861,51), (7312,54), (62553,263), (7459,286), (7267,6), (58791,15), (43594,119), (50283,95), (36206,512)] (by decide +kernel)
private theorem r62555 : OptReplay.Span certDb 62555 62556 :=
  OptReplay.advanceRup certDb 62555 [(44869,299), (27415,467), (58175,402), (51650,509), (28426,419), (99,499), (54513,395), (22389,507), (1248,460), (58652,3), (62554,59), (1245,444), (48112,34), (57490,99), (47164,123), (23655,19), (7336,102), (7270,26), (57736,106), (62441,15), (62229,82), (48103,115), (57743,67), (1263,500), (48089,476), (34535,50), (38415,11), (7278,270), (41989,303), (58269,6), (7305,46), (56089,512)] (by decide +kernel)
private theorem r62556 : OptReplay.Span certDb 62556 62557 :=
  OptReplay.advanceRup certDb 62556 [(28426,419), (56488,351), (739,271), (32175,303), (58832,366), (3751,375), (7333,94), (7305,46), (46560,15), (7278,10), (7183,35), (62540,122), (1239,420), (62524,512)] (by decide +kernel)
private theorem r62557 : OptReplay.Span certDb 62557 62558 :=
  OptReplay.advanceRup certDb 62557 [(46560,15), (62540,374), (56094,67), (23567,271), (13944,6), (40848,127), (56089,103), (53990,3), (13940,512)] (by decide +kernel)
private theorem r62558 : OptReplay.Span certDb 62558 62559 :=
  OptReplay.advanceRup certDb 62558 [(7305,46), (49101,19), (1252,212), (47012,149), (46560,15), (31823,31), (56033,39), (62557,11), (7268,2), (7278,270), (37808,67), (592,351), (39070,335), (23657,319), (13944,6), (45746,71), (40848,127), (56089,103), (6531,119), (55951,23), (7299,54), (1234,150), (23484,79), (7281,110), (1200,63), (33429,206), (52126,188), (58609,191), (44189,253), (35876,239), (62514,133), (52134,228), (37531,173), (61570,199), (52127,166), (7409,192), (56127,175), (40422,254), (42789,241), (52879,177), (56075,223), (52135,231), (41271,304), (50662,161), (48300,297), (38934,337), (7382,224), (14064,200), (62056,512)] (by decide +kernel)
private theorem r62559 : OptReplay.Span certDb 62559 62560 :=
  OptReplay.advanceRup certDb 62559 [(49101,19), (7305,46), (62558,95), (7333,350), (60594,127), (592,271), (62527,15), (7330,118), (7278,10), (56094,67), (35711,51), (13944,6), (7312,54), (37852,512)] (by decide +kernel)
private theorem r62560 : OptReplay.Span certDb 62560 62561 :=
  OptReplay.advanceRup certDb 62560 [(49101,19), (62559,302), (41989,271), (3816,375), (26605,351), (7333,94), (46560,15), (7278,10), (56094,67), (35711,51), (13944,6), (7312,54), (40848,127), (56039,103), (53990,3), (56747,115), (43594,119), (7342,512)] (by decide +kernel)
private theorem r62561 : OptReplay.Span certDb 62561 62562 :=
  OptReplay.advanceRup certDb 62561 [(62560,326), (37982,319), (589,351), (33856,271), (62510,303), (7333,94), (32565,375), (7305,46), (46560,15), (62540,11), (7278,512)] (by decide +kernel)
private theorem r62562 : OptReplay.Span certDb 62562 62563 :=
  OptReplay.advanceRup certDb 62562 [(58506,401), (62556,263), (28426,419), (1252,212), (47012,149), (1239,420), (56108,405), (62524,123), (7369,144), (62561,512)] (by decide +kernel)
private theorem r62563 : OptReplay.Span certDb 62563 62564 :=
  OptReplay.advanceRup certDb 62563 [(28426,419), (27415,467), (62556,263), (41299,256), (7459,286), (62562,34), (7183,11), (42026,83), (58576,67), (7182,27), (1251,468), (50193,389), (62544,123), (49126,19), (7329,114), (52758,51), (1096,99), (6590,107), (7312,54), (33539,351), (7336,102), (58641,127), (1133,31), (7333,94), (56039,7), (16562,512)] (by decide +kernel)
private theorem r62564 : OptReplay.Span certDb 62564 62565 :=
  OptReplay.advanceRup certDb 62564 [(62472,482), (28486,451), (99,499), (62495,426), (27415,467), (28426,419), (2348,411), (51650,509), (61557,474), (58175,402), (62547,322), (607,347), (527,363), (645,339), (36525,315), (5146,267), (4043,371), (56974,274), (32120,378), (56754,307), (44869,299), (57684,283), (62555,74), (62563,59), (1245,444), (62531,34), (56618,115), (1263,500), (62546,19), (23652,51), (23235,106), (23222,99), (17891,469), (57941,428), (33999,512)] (by decide +kernel)
private theorem r62565 : OptReplay.Span certDb 62565 62566 :=
  OptReplay.advanceRup certDb 62565 [(54513,395), (22389,507), (1242,428), (21380,418), (37976,466), (62470,482), (2350,403), (2336,475), (102,499), (45655,410), (1254,476), (56142,58), (62473,74), (62490,99), (7336,102), (62439,11), (62441,15), (7278,266), (5009,339), (5146,323), (62493,512)] (by decide +kernel)
private theorem r62566 : OptReplay.Span certDb 62566 62567 :=
  OptReplay.advanceRup certDb 62566 [(5009,267), (647,299), (7305,46), (56089,103), (60595,15), (7336,98), (7278,10), (56007,512)] (by decide +kernel)
private theorem r62567 : OptReplay.Span certDb 62567 62568 :=
  OptReplay.advanceRup certDb 62567 [(28426,419), (27415,467), (21382,410), (46542,450), (48262,509), (61558,389), (2393,403), (48114,445), (53663,404), (1245,58), (41778,469), (31686,83), (1251,512)] (by decide +kernel)
private theorem r62568 : OptReplay.Span certDb 62568 62569 :=
  OptReplay.advanceRup certDb 62568 [(45746,71), (1248,460), (28426,419), (22389,507), (7319,66), (62566,339), (62567,482), (2348,411), (51650,509), (62501,59), (1245,444), (48112,34), (47164,123), (43194,11), (54832,51), (23545,115), (45560,83), (7329,512)] (by decide +kernel)
private theorem r62569 : OptReplay.Span certDb 62569 62570 :=
  OptReplay.advanceRup certDb 62569 [(58652,3), (7267,6), (62568,322), (607,347), (527,363), (36525,315), (5146,267), (4043,371), (7333,94), (32120,378), (56754,307), (44869,299), (57684,283), (46560,15), (56039,103), (7305,46), (7278,10), (7336,98), (7014,31), (6531,119), (41855,82), (13940,122), (7342,114), (1063,512)] (by decide +kernel)
private theorem r62570 : OptReplay.Span certDb 62570 62571 :=
  OptReplay.advanceRup certDb 62570 [(28426,419), (27415,467), (22389,507), (21382,410), (46542,450), (21384,498), (2365,475), (2393,403), (48251,512)] (by decide +kernel)
private theorem r62571 : OptReplay.Span certDb 62571 62572 :=
  OptReplay.advanceRup certDb 62571 [(46560,15), (56094,67), (7319,70), (51036,127), (46559,111), (26696,63), (7345,378), (13979,362), (3511,512)] (by decide +kernel)
private theorem r62572 : OptReplay.Span certDb 62572 62573 :=
  OptReplay.advanceRup certDb 62572 [(5009,267), (647,299), (56112,347), (23347,315), (7305,46), (7333,94), (46560,15), (7278,10), (62571,122), (53867,83), (23488,3), (41855,99), (7267,6), (7336,102), (56089,512)] (by decide +kernel)
private theorem r62573 : OptReplay.Span certDb 62573 62574 :=
  OptReplay.advanceRup certDb 62573 [(28426,419), (27415,467), (62572,339), (62493,10), (1121,107), (62570,482), (48762,389), (28486,451), (99,499), (2348,411), (51650,509), (58175,402), (61557,474), (62534,59), (1245,444), (48746,99), (7307,122), (56459,115), (62531,34), (60563,83), (60608,512)] (by decide +kernel)
private theorem r62574 : OptReplay.Span certDb 62574 62575 :=
  OptReplay.advanceRup certDb 62574 [(56033,39), (28426,419), (7183,35), (25150,19), (1239,420), (62524,123), (56094,67), (62536,55), (13944,6), (56089,103), (6531,119), (7299,512)] (by decide +kernel)
private theorem r62575 : OptReplay.Span certDb 62575 62576 :=
  OptReplay.advanceRup certDb 62575 [(62564,310), (56619,366), (4222,271), (719,303), (457,375), (4747,351), (42173,263), (56416,286), (4217,327), (41299,256), (62565,426), (27415,467), (28426,419), (62569,74), (62573,322), (607,347), (645,339), (5146,267), (4043,371), (56974,274), (7333,94), (44869,299), (46560,15), (7305,46), (7278,10), (1121,107), (62570,482), (48762,389), (99,499), (2348,411), (51650,509), (58175,402), (62574,59), (1245,444), (48746,99), (7307,122), (56459,115), (62531,34), (60563,83), (60608,512)] (by decide +kernel)
private theorem r62576 : OptReplay.Span certDb 62576 62577 :=
  OptReplay.advanceRup certDb 62576 [(7502,448), (1254,476), (1242,428), (62473,59), (1248,460), (26533,501), (48865,114), (55930,469), (40787,421), (21449,509), (56457,19), (20397,99), (35907,413), (22389,507), (5009,267), (647,299), (646,307), (56112,347), (23347,315), (7278,10), (7305,46), (7333,94), (7315,62), (37706,27), (26696,71), (44270,111), (1236,410), (34334,362), (38363,395), (34672,483), (4384,275), (7518,352), (62481,257), (21378,384), (26481,401), (7470,272), (716,305), (34902,425), (21379,432), (7488,296), (38704,497), (62443,329), (61688,512)] (by decide +kernel)
private theorem r62577 : OptReplay.Span certDb 62577 62578 :=
  OptReplay.advanceRup certDb 62577 [(34250,466), (25946,451), (7502,448), (26607,475), (1254,476), (27415,427), (1242,428), (1248,460), (26533,501), (48865,114), (56457,19), (40787,421), (45704,499), (156,403), (56488,351), (739,271), (32175,303), (681,327), (58832,366), (56435,286), (61633,319), (62576,339), (7451,274), (60527,66), (23545,35), (1239,418), (2342,483), (41460,395), (7518,352), (62481,257), (21378,384), (56512,441), (62475,376), (50087,305), (59693,336), (25226,345), (45761,369), (443,297), (444,281), (33560,329), (62453,267), (62455,424), (34023,433), (44744,473), (21379,306), (7516,346), (56705,512)] (by decide +kernel)
private theorem r62578 : OptReplay.Span certDb 62578 62579 :=
  OptReplay.advanceRup certDb 62578 [(41460,395), (7518,352), (62481,512)] (by decide +kernel)
private theorem r62579 : OptReplay.Span certDb 62579 62580 :=
  OptReplay.advanceRup certDb 62579 [(156,403), (2342,419), (34672,411), (45574,512)] (by decide +kernel)
private theorem r62580 : OptReplay.Span certDb 62580 62581 :=
  OptReplay.advanceRup certDb 62580 [(26607,475), (1254,476), (34250,466), (27415,427), (1242,428), (55930,469), (40787,421), (45704,499), (25946,451), (156,403), (1248,460), (62473,59), (21449,509), (26533,501), (48865,114), (56457,19), (20397,99), (7336,102), (62441,15), (62579,483), (41460,395), (7518,352), (62465,323), (62481,257), (62577,263), (41299,512)] (by decide +kernel)
private theorem r62581 : OptReplay.Span certDb 62581 62582 :=
  OptReplay.advanceRup certDb 62581 [(7502,448), (41460,395), (62578,257), (62491,512)] (by decide +kernel)
private theorem r62582 : OptReplay.Span certDb 62582 62583 :=
  OptReplay.advanceRup certDb 62582 [(739,271), (681,327), (58832,366), (61633,319), (7319,70), (7278,266), (34982,63), (23563,315), (7315,512)] (by decide +kernel)
private theorem r62583 : OptReplay.Span certDb 62583 62584 :=
  OptReplay.advanceRup certDb 62583 [(26607,475), (1254,476), (34250,466), (27415,427), (1242,428), (40787,421), (45704,499), (25946,451), (156,403), (62581,482), (2342,419), (34672,411), (57332,107), (62579,18), (1239,34), (49462,99), (58437,3), (49126,122), (50041,115), (56130,67), (7336,102), (62031,11), (49457,59), (62441,15), (62582,263), (7267,6), (45746,71), (56039,95), (7319,326), (589,351), (33856,271), (7333,346), (7278,266), (614,512)] (by decide +kernel)
private theorem r62584 : OptReplay.Span certDb 62584 62585 :=
  OptReplay.advanceRup certDb 62584 [(27415,427), (41460,395), (7518,352), (62465,512)] (by decide +kernel)
private theorem r62585 : OptReplay.Span certDb 62585 62586 :=
  OptReplay.advanceRup certDb 62585 [(26607,475), (1254,476), (34250,466), (27415,427), (1242,428), (40787,421), (45704,499), (25946,451), (156,403), (62580,74), (62583,322), (607,347), (527,363), (645,339), (36525,315), (5146,267), (4043,371), (32120,378), (56754,307), (44869,299), (62584,482), (2342,419), (34672,411), (57332,107), (62579,18), (1239,34), (49462,99), (58437,3), (58470,27), (49126,122), (50041,115), (56130,67), (7336,102), (62031,11), (48865,500), (49457,59), (62441,15), (7278,270), (58476,287), (23657,319), (7475,512)] (by decide +kernel)
private theorem r62586 : OptReplay.Span certDb 62586 62587 :=
  OptReplay.advanceRup certDb 62586 [(27415,427), (62578,322), (62584,512)] (by decide +kernel)
private theorem r62587 : OptReplay.Span certDb 62587 62588 :=
  OptReplay.advanceRup certDb 62587 [(62575,442), (26607,475), (156,403), (34250,466), (1254,476), (27415,427), (25946,451), (1242,428), (45704,499), (40787,421), (62585,310), (56619,366), (4222,271), (457,375), (4747,351), (42173,263), (4217,327), (41299,256), (62586,482), (2342,419), (34672,411), (57332,107), (62579,18), (58437,3), (33436,74), (49126,122), (50041,115), (56130,67), (7267,6), (49462,99), (62031,11), (31338,15), (45746,71), (7278,266), (7319,322), (5146,512)] (by decide +kernel)
private theorem r62588 : OptReplay.Span certDb 62588 62589 :=
  OptReplay.advanceRup certDb 62588 [(32331,315), (25780,347), (7482,512)] (by decide +kernel)
private theorem r62589 : OptReplay.Span certDb 62589 62590 :=
  OptReplay.advanceRup certDb 62589 [(62588,299), (7450,266), (57079,314), (32584,371), (25218,512)] (by decide +kernel)
private theorem r62590 : OptReplay.Span certDb 62590 62591 :=
  OptReplay.advanceRup certDb 62590 [(1047,119), (1055,31), (57244,111), (55965,63), (1252,212), (48823,143), (33024,246), (56004,223), (46163,231), (56899,198), (58911,174), (38784,239), (43577,191), (54337,167), (56902,255), (5621,151), (61408,180), (61330,512)] (by decide +kernel)
private theorem r62591 : OptReplay.Span certDb 62591 62592 :=
  OptReplay.advanceRup certDb 62591 [(62589,322), (607,347), (7333,94), (46560,15), (56097,403), (55978,437), (28038,509), (260,469), (58652,3), (645,339), (1252,212), (7450,298), (7278,10), (37925,379), (56663,275), (25150,19), (41936,27), (7286,22), (60670,404), (40120,413), (28340,115), (8885,50), (13992,126), (56861,83), (49159,99), (58567,55), (42663,71), (1047,119), (55965,63), (7336,102), (41374,39), (32527,79), (62590,207), (1249,204), (58932,167), (42466,165), (1240,512)] (by decide +kernel)
private theorem r62592 : OptReplay.Span certDb 62592 62593 :=
  OptReplay.advanceRup certDb 62592 [(7488,296), (22779,328), (62443,512)] (by decide +kernel)
private theorem r62593 : OptReplay.Span certDb 62593 62594 :=
  OptReplay.advanceRup certDb 62593 [(318,439), (62302,89), (7311,48), (16517,478), (10098,121), (28725,511), (7344,512)] (by decide +kernel)
private theorem r62594 : OptReplay.Span certDb 62594 62595 :=
  OptReplay.advanceRup certDb 62594 [(62593,407), (14101,494), (16487,16), (31780,511), (10106,121), (7344,512)] (by decide +kernel)
private theorem r62595 : OptReplay.Span certDb 62595 62596 :=
  OptReplay.advanceRup certDb 62595 [(1235,284), (19010,89), (3360,381), (16517,478), (7525,510), (28725,512)] (by decide +kernel)
private theorem r62596 : OptReplay.Span certDb 62596 62597 :=
  OptReplay.advanceRup certDb 62596 [(62324,284), (668,512)] (by decide +kernel)
private theorem r62597 : OptReplay.Span certDb 62597 62598 :=
  OptReplay.advanceRup certDb 62597 [(472,277), (471,293), (56822,357), (62299,349), (62298,503), (1238,32), (62595,24), (62594,260), (3943,325), (7506,332), (62596,512)] (by decide +kernel)
private theorem r62598 : OptReplay.Span certDb 62598 62599 :=
  OptReplay.advanceRup certDb 62598 [(62309,316), (49404,325), (3950,293), (7505,454), (210,479), (299,423), (14112,512)] (by decide +kernel)
private theorem r62599 : OptReplay.Span certDb 62599 62600 :=
  OptReplay.advanceRup certDb 62599 [(1259,104), (62597,309), (7499,438), (62307,276), (62313,503), (62598,348), (3914,285), (395,381), (27533,293), (7525,510), (31998,300), (1238,32), (18302,391), (28725,479), (31884,333), (27524,261), (41305,0), (31427,89), (13991,112), (1235,24), (24468,512)] (by decide +kernel)
private theorem r62600 : OptReplay.Span certDb 62600 62601 :=
  OptReplay.advanceRup certDb 62600 [(62315,80), (62599,364), (462,277), (463,269), (55986,381), (7465,398), (7525,510), (1375,463), (31780,495), (28725,479), (49965,503), (31879,407), (7338,104), (16487,16), (27437,113), (34648,89), (13991,512)] (by decide +kernel)
private theorem r62601 : OptReplay.Span certDb 62601 62602 :=
  OptReplay.advanceRup certDb 62601 [(318,439), (84,399), (7311,48), (7275,8), (57470,25), (11069,97), (21850,1), (9014,121), (7266,512)] (by decide +kernel)
private theorem r62602 : OptReplay.Span certDb 62602 62603 :=
  OptReplay.advanceRup certDb 62602 [(57502,121), (57667,49), (49440,41), (7311,438), (62288,512)] (by decide +kernel)
private theorem r62603 : OptReplay.Span certDb 62603 62604 :=
  OptReplay.advanceRup certDb 62603 [(1259,104), (62294,80), (27437,17), (62601,407), (16487,276), (62602,25), (1235,284), (722,309), (746,269), (7499,438), (7465,398), (62312,512)] (by decide +kernel)
private theorem r62604 : OptReplay.Span certDb 62604 62605 :=
  OptReplay.advanceRup certDb 62604 [(62601,407), (27437,17), (16487,512)] (by decide +kernel)
private theorem r62605 : OptReplay.Span certDb 62605 62606 :=
  OptReplay.advanceRup certDb 62605 [(62604,81), (7326,470), (79,439), (1826,423), (7499,308), (7311,48), (7293,32), (62374,285), (57606,25), (1235,512)] (by decide +kernel)
private theorem r62606 : OptReplay.Span certDb 62606 62607 :=
  OptReplay.advanceRup certDb 62606 [(62605,105), (7338,494), (134,407), (1756,479), (0,511), (73,399), (16487,16), (21483,439), (7344,120), (7275,8), (7311,48), (32045,512)] (by decide +kernel)
private theorem r62607 : OptReplay.Span certDb 62607 62608 :=
  OptReplay.advanceRup certDb 62607 [(56488,351), (7333,94), (46560,15), (61633,319), (3751,375), (62600,373), (7523,502), (1262,112), (62603,364), (62372,317), (62606,276), (55964,269), (520,325), (31253,455), (7505,512)] (by decide +kernel)
private theorem r62608 : OptReplay.Span certDb 62608 62609 :=
  OptReplay.advanceRup certDb 62608 [(3751,375), (62607,73), (1247,332), (7323,462), (62329,512)] (by decide +kernel)
private theorem r62609 : OptReplay.Span certDb 62609 62610 :=
  OptReplay.advanceRup certDb 62609 [(1259,104), (62284,25), (1235,284), (56438,293), (34638,341), (1238,32), (1250,80), (19010,89), (31504,9), (22754,512)] (by decide +kernel)
private theorem r62610 : OptReplay.Span certDb 62610 62611 :=
  OptReplay.advanceRup certDb 62610 [(7470,272), (62609,364), (38349,357), (55986,381), (57124,285), (3869,293), (7456,260), (1235,24), (26835,341), (1238,32), (24132,332), (1250,80), (32634,308), (4309,512)] (by decide +kernel)
private theorem r62611 : OptReplay.Span certDb 62611 62612 :=
  OptReplay.advanceRup certDb 62611 [(32302,49), (25554,33), (7311,438), (7293,422), (81,512)] (by decide +kernel)
private theorem r62612 : OptReplay.Span certDb 62612 62613 :=
  OptReplay.advanceRup certDb 62612 [(62611,81), (7326,470), (24479,0), (79,439), (56268,399), (7311,48), (7275,8), (11515,512)] (by decide +kernel)
private theorem r62613 : OptReplay.Span certDb 62613 62614 :=
  OptReplay.advanceRup certDb 62613 [(7333,94), (46560,15), (62610,373), (7523,502), (1262,112), (62612,105), (1259,364), (7338,494), (398,381), (0,511), (7525,512)] (by decide +kernel)
private theorem r62614 : OptReplay.Span certDb 62614 62615 :=
  OptReplay.advanceRup certDb 62614 [(17297,293), (1235,284), (34608,341), (602,349), (31810,381), (670,269), (7525,510), (7465,398), (37790,503), (22559,471), (209,479), (16838,512)] (by decide +kernel)
private theorem r62615 : OptReplay.Span certDb 62615 62616 :=
  OptReplay.advanceRup certDb 62615 [(1247,332), (7501,316), (62330,309), (7518,352), (4109,369), (56877,289), (62614,24), (62334,364), (463,269), (55986,381), (57124,285), (23525,349), (7465,398), (7525,510), (21496,341), (37790,503), (22559,471), (209,479), (16838,512)] (by decide +kernel)
private theorem r62616 : OptReplay.Span certDb 62616 62617 :=
  OptReplay.advanceRup certDb 62616 [(48823,143), (7470,272), (40113,265), (7360,136), (25293,281), (5058,337), (7518,352), (4109,369), (56877,289), (443,377), (716,305), (41271,176), (4216,335), (61633,319), (3751,375), (56488,351), (1252,212), (47012,149), (52054,255), (1240,164), (41292,174), (7443,248), (46790,201), (62419,133), (42465,205), (40418,191), (858,239), (61218,192), (46775,161), (1246,188), (1261,236), (933,221), (1005,181), (57354,156), (5989,229), (14037,240), (844,225), (852,145), (797,217), (43276,198), (50222,223), (888,231), (56137,246), (5621,151), (62608,447), (7501,316), (7314,56), (62613,73), (1247,332), (7323,462), (62330,309), (7499,438), (62615,373), (7523,502), (62335,25), (34651,495), (82,407), (79,471), (81,423), (1235,284), (7338,104), (7326,80), (7293,32), (706,277), (32270,17), (16487,512)] (by decide +kernel)
private theorem r62617 : OptReplay.Span certDb 62617 62618 :=
  OptReplay.advanceRup certDb 62617 [(48823,143), (7470,272), (40113,265), (7360,136), (7518,352), (4109,369), (716,305), (41271,176), (7286,22), (1079,111), (56488,351), (7333,94), (23559,63), (1047,127), (4216,335), (3751,375), (1252,212), (62616,166), (56054,199), (56127,175), (40422,254), (57917,247), (7409,192), (40537,191), (7439,240), (50131,248), (35462,158), (43276,238), (56916,512)] (by decide +kernel)
private theorem r62618 : OptReplay.Span certDb 62618 62619 :=
  OptReplay.advanceRup certDb 62618 [(21378,384), (4216,335), (3751,375), (56488,351), (7518,352), (22389,507), (37976,466), (56097,403), (27317,451), (48823,143), (56512,441), (33529,417), (278,465), (26481,401), (7470,272), (716,305), (41271,176), (62592,424), (34023,433), (35701,505), (358,393), (19378,496), (44744,473), (47499,489), (34898,296), (61743,329), (443,377), (5058,337), (40113,265), (7360,136), (62617,207), (7416,200), (49275,255), (46790,512)] (by decide +kernel)
private theorem r62619 : OptReplay.Span certDb 62619 62620 :=
  OptReplay.advanceRup certDb 62619 [(1252,212), (47012,149), (54563,255), (51462,191), (7443,248), (50330,209), (1246,188), (13995,196), (47538,512)] (by decide +kernel)
private theorem r62620 : OptReplay.Span certDb 62620 62621 :=
  OptReplay.advanceRup certDb 62620 [(41290,192), (50131,248), (54694,185), (41281,158), (56916,239), (6156,199), (5626,247), (43276,241), (7439,512)] (by decide +kernel)
private theorem r62621 : OptReplay.Span certDb 62621 62622 :=
  OptReplay.advanceRup certDb 62621 [(47012,149), (51234,196), (1013,185), (47538,189), (7404,512)] (by decide +kernel)
private theorem r62622 : OptReplay.Span certDb 62622 62623 :=
  OptReplay.advanceRup certDb 62622 [(1252,212), (48823,143), (7488,296), (62592,464), (443,377), (48300,305), (4109,369), (62443,329), (27696,401), (2434,441), (41271,176), (56878,281), (7470,272), (5058,337), (40113,265), (7360,136), (62619,150), (62621,145), (62620,207), (49275,255), (7416,200), (46790,512)] (by decide +kernel)
private theorem r62623 : OptReplay.Span certDb 62623 62624 :=
  OptReplay.advanceRup certDb 62623 [(7286,22), (56488,351), (7333,94), (23559,63), (4216,335), (61633,319), (3751,375), (7518,352), (54513,395), (21380,418), (22389,507), (37976,466), (56097,403), (21378,384), (62618,449), (7566,488), (62622,424), (48281,409), (26702,401), (166,441), (23533,497), (21388,376), (45428,512)] (by decide +kernel)
private theorem r62624 : OptReplay.Span certDb 62624 62625 :=
  OptReplay.advanceRup certDb 62624 [(56488,351), (7333,94), (3751,375), (7342,118), (38055,55), (41631,79), (6531,7), (56033,39), (4216,335), (1245,58), (7518,352), (22389,507), (37976,466), (56097,403), (1248,460), (55978,437), (56012,397), (28038,509), (31435,421), (260,469), (58652,3), (25150,19), (60670,404), (7286,22), (61653,66), (1949,501), (40120,413), (26557,453), (51481,71), (56007,99), (56784,107), (61987,31), (28410,475), (62623,256), (4697,345), (62430,297), (7516,472), (7488,424), (56743,401), (7470,272), (4116,369), (56320,512)] (by decide +kernel)
private theorem r62625 : OptReplay.Span certDb 62625 62626 :=
  OptReplay.advanceRup certDb 62625 [(4216,335), (3751,375), (1248,460), (47629,445), (1245,58), (52913,389), (1242,428), (7342,118), (62624,11), (7280,26), (37271,106), (1211,19), (56784,67), (61653,512)] (by decide +kernel)
private theorem r62626 : OptReplay.Span certDb 62626 62627 :=
  OptReplay.advanceRup certDb 62626 [(1245,58), (41375,123), (47560,107), (16475,512)] (by decide +kernel)
private theorem r62627 : OptReplay.Span certDb 62627 62628 :=
  OptReplay.advanceRup certDb 62627 [(22389,507), (58652,3), (1248,460), (1242,428), (28038,509), (56011,493), (47629,445), (62626,115), (1245,58), (52913,389), (37976,466), (62587,291), (62589,322), (36525,315), (645,339), (527,363), (607,347), (56488,351), (739,271), (32175,303), (681,327), (58832,366), (3751,375), (62591,266), (673,299), (32584,371), (674,283), (25126,378), (7305,46), (23676,275), (62625,512)] (by decide +kernel)
private theorem r62628 : OptReplay.Span certDb 62628 62629 :=
  OptReplay.advanceRup certDb 62628 [(37884,266), (55951,47), (673,299), (7305,512)] (by decide +kernel)
private theorem r62629 : OptReplay.Span certDb 62629 62630 :=
  OptReplay.advanceRup certDb 62629 [(33436,106), (49101,34), (56660,512)] (by decide +kernel)
private theorem r62630 : OptReplay.Span certDb 62630 62631 :=
  OptReplay.advanceRup certDb 62630 [(443,377), (4109,369), (40113,265), (7524,504), (14095,488), (33474,473), (41573,512)] (by decide +kernel)
private theorem r62631 : OptReplay.Span certDb 62631 62632 :=
  OptReplay.advanceRup certDb 62631 [(33529,417), (62630,297), (59694,345), (21386,392), (25202,369), (38853,512)] (by decide +kernel)
private theorem r62632 : OptReplay.Span certDb 62632 62633 :=
  OptReplay.advanceRup certDb 62632 [(443,377), (40113,265), (7524,504), (7460,392), (28493,512)] (by decide +kernel)
private theorem r62633 : OptReplay.Span certDb 62633 62634 :=
  OptReplay.advanceRup certDb 62633 [(7518,352), (41460,395), (22389,507), (7470,272), (716,305), (21379,432), (62631,449), (62632,297), (59694,345), (25202,369), (7516,472), (38851,425), (38853,393), (21386,416), (7460,264), (29564,329), (31809,465), (32157,409), (27460,505), (3684,377), (61922,512)] (by decide +kernel)
private theorem r62634 : OptReplay.Span certDb 62634 62635 :=
  OptReplay.advanceRup certDb 62634 [(7518,352), (41460,395), (22389,507), (21378,384), (62633,400), (27380,393), (34599,417), (45601,505), (7460,264), (7524,376), (25791,512)] (by decide +kernel)
private theorem r62635 : OptReplay.Span certDb 62635 62636 :=
  OptReplay.advanceRup certDb 62635 [(7518,352), (41460,395), (62589,322), (36525,315), (645,339), (527,363), (607,347), (22389,507), (7450,298), (56754,307), (37925,379), (62634,256), (34914,377), (4697,345), (7524,504), (62430,297), (7516,472), (50018,401), (56131,441), (14116,488), (1649,393), (7470,272), (7460,264), (24653,512)] (by decide +kernel)
private theorem r62636 : OptReplay.Span certDb 62636 62637 :=
  OptReplay.advanceRup certDb 62636 [(7518,352), (41460,395), (22389,507), (443,377), (4109,369), (62443,329), (61688,496), (40113,265), (21388,408), (14095,488), (31827,512)] (by decide +kernel)
private theorem r62637 : OptReplay.Span certDb 62637 62638 :=
  OptReplay.advanceRup certDb 62637 [(7518,352), (7470,272), (62636,297), (59694,345), (7488,424), (25202,369), (7516,472), (7522,496), (38346,512)] (by decide +kernel)
private theorem r62638 : OptReplay.Span certDb 62638 62639 :=
  OptReplay.advanceRup certDb 62638 [(7518,352), (21378,384), (62637,400), (27696,465), (26702,425), (62592,512)] (by decide +kernel)
private theorem r62639 : OptReplay.Span certDb 62639 62640 :=
  OptReplay.advanceRup certDb 62639 [(7518,352), (62589,322), (36525,315), (645,339), (527,363), (607,347), (22389,507), (62635,266), (673,299), (32584,371), (674,283), (62638,256), (34914,377), (4697,345), (62430,297), (7516,472), (7488,424), (56743,401), (20030,497), (7470,272), (7522,368), (4116,512)] (by decide +kernel)
private theorem r62640 : OptReplay.Span certDb 62640 62641 :=
  OptReplay.advanceRup certDb 62640 [(36525,315), (527,363), (56663,299), (61800,307), (7450,266), (7492,378), (28708,512)] (by decide +kernel)
private theorem r62641 : OptReplay.Span certDb 62641 62642 :=
  OptReplay.advanceRup certDb 62641 [(7267,6), (62628,302), (55961,127), (3816,375), (26605,351), (13992,512)] (by decide +kernel)
private theorem r62642 : OptReplay.Span certDb 62642 62643 :=
  OptReplay.advanceRup certDb 62642 [(56435,286), (62627,310), (4965,512)] (by decide +kernel)
private theorem r62643 : OptReplay.Span certDb 62643 62644 :=
  OptReplay.advanceRup certDb 62643 [(1248,460), (1242,428), (260,469), (28038,509), (22389,507), (37976,466), (62629,19), (60669,389), (25282,445), (56011,493), (62587,291), (62589,322), (62640,275), (7286,22), (58652,3), (645,339), (62626,115), (62642,263), (7267,6), (62641,378), (62628,302), (49957,119), (3481,371), (3816,375), (7342,512)] (by decide +kernel)
private theorem r62644 : OptReplay.Span certDb 62644 62645 :=
  OptReplay.advanceRup certDb 62644 [(22389,507), (37976,466), (56097,403), (62587,291), (62589,322), (62640,275), (62643,442), (26607,475), (45704,499), (62639,512)] (by decide +kernel)
private theorem r62645 : OptReplay.Span certDb 62645 62646 :=
  OptReplay.advanceRup certDb 62645 [(62629,19), (1248,460), (22389,507), (1242,428), (37976,466), (260,469), (31435,421), (28038,509), (60669,389), (60670,404), (25282,445), (24097,476), (62644,482), (99,499), (25190,475), (62579,443), (62473,59), (1245,512)] (by decide +kernel)
private theorem r62646 : OptReplay.Span certDb 62646 62647 :=
  OptReplay.advanceRup certDb 62646 [(27415,467), (34250,443), (28426,419), (7286,22), (58652,3), (21382,410), (46542,450), (62567,67), (48262,509), (61558,389), (2365,475), (2393,403), (53663,404), (7269,82), (23455,437), (1254,476), (48114,445), (56636,493), (56108,421), (40120,413), (48249,11), (36012,115), (1245,58), (34534,99), (7336,102), (49480,7), (52759,326), (7267,262), (681,512)] (by decide +kernel)
private theorem r62647 : OptReplay.Span certDb 62647 62648 :=
  OptReplay.advanceRup certDb 62647 [(62629,19), (58652,3), (56093,99), (56784,107), (34501,115), (37271,27), (20399,35), (22097,512)] (by decide +kernel)
private theorem r62648 : OptReplay.Span certDb 62648 62649 :=
  OptReplay.advanceRup certDb 62648 [(62629,19), (7450,266), (7305,46), (32584,371), (55951,7), (13944,66), (62647,59), (1245,444), (7315,62), (48112,34), (41797,119), (23545,115), (7342,512)] (by decide +kernel)
private theorem r62649 : OptReplay.Span certDb 62649 62650 :=
  OptReplay.advanceRup certDb 62649 [(62629,19), (58652,3), (62647,67), (7269,82), (13944,6), (57989,123), (49478,512)] (by decide +kernel)
private theorem r62650 : OptReplay.Span certDb 62650 62651 :=
  OptReplay.advanceRup certDb 62650 [(62629,19), (62640,275), (7286,22), (36525,315), (645,339), (607,347), (739,271), (32175,303), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (4756,351), (7333,94), (46560,15), (62648,298), (673,267), (37925,379), (7278,10), (62649,59), (1245,444), (7315,62), (50122,115), (35024,127), (13992,512)] (by decide +kernel)
private theorem r62651 : OptReplay.Span certDb 62651 62652 :=
  OptReplay.advanceRup certDb 62651 [(62587,291), (62589,322), (62640,275), (36525,315), (645,339), (607,347), (22389,507), (1248,460), (58652,3), (62629,19), (7286,22), (62645,426), (27415,467), (28426,419), (34250,443), (62646,482), (28486,451), (2348,411), (51650,509), (61557,474), (62650,263), (7267,6), (45746,71), (62628,302), (49956,63), (55951,47), (55961,127), (34843,39), (49957,119), (699,319), (56354,366), (57237,327), (3816,375), (26605,351), (7315,58), (7309,110), (62647,67), (47662,34), (47164,123), (7345,378), (47177,512)] (by decide +kernel)
private theorem r62652 : OptReplay.Span certDb 62652 62653 :=
  OptReplay.advanceRup certDb 62652 [(7286,22), (55951,7), (13944,66), (37808,3), (45049,107), (47679,10), (6662,115), (57873,59), (7342,118), (7315,62), (41797,512)] (by decide +kernel)
private theorem r62653 : OptReplay.Span certDb 62653 62654 :=
  OptReplay.advanceRup certDb 62653 [(22389,507), (37976,466), (59233,403), (27317,451), (58047,498), (1254,476), (1242,428), (48709,3), (49126,122), (50041,115), (56130,67), (26506,501), (59110,107), (57873,59), (35769,444), (42041,512)] (by decide +kernel)
private theorem r62654 : OptReplay.Span certDb 62654 62655 :=
  OptReplay.advanceRup certDb 62654 [(7450,266), (7305,46), (32584,371), (62652,512)] (by decide +kernel)
private theorem r62655 : OptReplay.Span certDb 62655 62656 :=
  OptReplay.advanceRup certDb 62655 [(607,347), (7333,94), (46560,15), (22389,507), (37976,466), (59233,403), (27317,451), (62640,275), (36525,315), (645,339), (58047,498), (62653,19), (62654,298), (673,267), (671,307), (37925,379), (7278,10), (45279,3), (1192,27), (52553,115), (57873,59), (13992,126), (7315,62), (55965,512)] (by decide +kernel)
private theorem r62656 : OptReplay.Span certDb 62656 62657 :=
  OptReplay.advanceRup certDb 62656 [(7518,352), (22389,507), (7470,272), (62636,297), (25202,369), (7488,424), (7522,496), (34898,440), (56547,489), (56512,449), (7566,512)] (by decide +kernel)
private theorem r62657 : OptReplay.Span certDb 62657 62658 :=
  OptReplay.advanceRup certDb 62657 [(7518,352), (21378,384), (62656,400), (27696,465), (26702,425), (62592,512)] (by decide +kernel)
private theorem r62658 : OptReplay.Span certDb 62658 62659 :=
  OptReplay.advanceRup certDb 62658 [(4116,369), (56320,512)] (by decide +kernel)
private theorem r62659 : OptReplay.Span certDb 62659 62660 :=
  OptReplay.advanceRup certDb 62659 [(7518,352), (62589,322), (62640,275), (36525,315), (645,339), (527,363), (22389,507), (7450,266), (32584,371), (674,283), (62657,256), (34914,377), (4697,345), (62430,297), (7488,424), (32466,505), (62658,273), (7470,400), (26702,385), (58375,448), (49413,512)] (by decide +kernel)
private theorem r62660 : OptReplay.Span certDb 62660 62661 :=
  OptReplay.advanceRup certDb 62660 [(22389,507), (37976,466), (59233,403), (1242,428), (62589,322), (607,347), (739,271), (32175,303), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (4965,311), (4756,351), (7333,94), (46560,15), (62655,474), (25186,499), (62659,298), (673,267), (7278,10), (62445,98), (48746,58), (41855,82), (7183,35), (57872,512)] (by decide +kernel)
private theorem r62661 : OptReplay.Span certDb 62661 62662 :=
  OptReplay.advanceRup certDb 62661 [(36525,315), (645,339), (527,363), (34914,377), (4697,345), (62658,273), (62430,297), (7470,400), (49413,449), (58230,378), (7566,488), (37925,299), (56755,425), (7488,512)] (by decide +kernel)
private theorem r62662 : OptReplay.Span certDb 62662 62663 :=
  OptReplay.advanceRup certDb 62662 [(22389,507), (37976,466), (59233,403), (62589,322), (62640,275), (7518,352), (62661,257), (41299,262), (62660,442), (26607,475), (45704,499), (62639,512)] (by decide +kernel)
private theorem r62663 : OptReplay.Span certDb 62663 62664 :=
  OptReplay.advanceRup certDb 62663 [(56969,114), (52759,66), (56874,512)] (by decide +kernel)
private theorem r62664 : OptReplay.Span certDb 62664 62665 :=
  OptReplay.advanceRup certDb 62664 [(22389,507), (7488,296), (62592,464), (62443,329), (61688,496), (49443,512)] (by decide +kernel)
private theorem r62665 : OptReplay.Span certDb 62665 62666 :=
  OptReplay.advanceRup certDb 62665 [(281,465), (35701,505), (22389,507), (443,377), (4109,369), (62443,329), (61688,496), (5058,337), (38346,473), (16833,512)] (by decide +kernel)
private theorem r62666 : OptReplay.Span certDb 62666 62667 :=
  OptReplay.advanceRup certDb 62666 [(62665,297), (59694,345), (25202,369), (7516,472), (7522,496), (38346,512)] (by decide +kernel)
private theorem r62667 : OptReplay.Span certDb 62667 62668 :=
  OptReplay.advanceRup certDb 62667 [(62664,424), (62666,512)] (by decide +kernel)
private theorem r62668 : OptReplay.Span certDb 62668 62669 :=
  OptReplay.advanceRup certDb 62668 [(62667,273), (7470,400), (26702,425), (27696,465), (62592,512)] (by decide +kernel)
private theorem r62669 : OptReplay.Span certDb 62669 62670 :=
  OptReplay.advanceRup certDb 62669 [(21378,384), (62668,353), (7503,328), (56499,281), (26472,288), (17288,369), (56244,345), (52041,297), (7522,496), (7516,472), (7488,424), (38346,512)] (by decide +kernel)
private theorem r62670 : OptReplay.Span certDb 62670 62671 :=
  OptReplay.advanceRup certDb 62670 [(48823,143), (54563,255), (7370,144), (41285,198), (55897,231), (7443,248), (50791,512)] (by decide +kernel)
private theorem r62671 : OptReplay.Span certDb 62671 62672 :=
  OptReplay.advanceRup certDb 62671 [(56137,246), (5621,512)] (by decide +kernel)
private theorem r62672 : OptReplay.Span certDb 62672 62673 :=
  OptReplay.advanceRup certDb 62672 [(443,377), (48310,22), (50932,222), (51243,166), (42061,239), (57384,255), (44141,512)] (by decide +kernel)
private theorem r62673 : OptReplay.Span certDb 62673 62674 :=
  OptReplay.advanceRup certDb 62673 [(48300,305), (21890,281), (6500,31), (62671,199), (7409,192), (62672,230), (890,159), (5949,191), (33742,239), (1237,156), (61764,233), (1246,188), (1261,236), (56732,141), (5690,245), (14022,144), (52879,512)] (by decide +kernel)
private theorem r62674 : OptReplay.Span certDb 62674 62675 :=
  OptReplay.advanceRup certDb 62674 [(48310,22), (7503,328), (27317,451), (48823,143), (7488,296), (40744,136), (443,377), (29814,345), (48300,305), (50453,273), (7516,472), (41271,176), (7470,400), (34725,465), (49131,497), (59015,384), (27380,393), (62670,150), (62673,207), (49275,255), (40326,190), (7443,248), (988,199), (863,239), (61218,192), (58927,512)] (by decide +kernel)
private theorem r62675 : OptReplay.Span certDb 62675 62676 :=
  OptReplay.advanceRup certDb 62675 [(47012,149), (48823,143), (662,337), (61556,305), (24653,265), (62025,377), (56321,345), (41271,176), (7360,136), (58363,401), (7369,144), (854,241), (35116,217), (7427,222), (14081,254), (57384,512)] (by decide +kernel)
private theorem r62676 : OptReplay.Span certDb 62676 62677 :=
  OptReplay.advanceRup certDb 62676 [(62589,322), (62640,275), (37976,466), (59233,403), (62661,353), (7503,328), (23674,368), (7450,266), (32584,371), (1242,428), (1254,476), (62490,99), (7336,102), (62441,15), (62439,11), (36525,315), (645,339), (527,363), (607,347), (1252,212), (739,271), (32175,303), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (7305,46), (4216,335), (4965,311), (4756,351), (56089,7), (7333,94), (48310,22), (62663,18), (50041,115), (40685,27), (1209,51), (1263,500), (7342,118), (52768,111), (57485,493), (23576,437), (25084,63), (8885,412), (55995,405), (62674,424), (62675,273), (7470,400), (58363,344), (56755,489), (25226,377), (4925,297), (7566,448), (49413,512)] (by decide +kernel)
private theorem r62677 : OptReplay.Span certDb 62677 62678 :=
  OptReplay.advanceRup certDb 62677 [(48709,3), (26675,107), (7267,6), (56039,95), (55956,39), (56917,62), (7333,350), (61827,512)] (by decide +kernel)
private theorem r62678 : OptReplay.Span certDb 62678 62679 :=
  OptReplay.advanceRup certDb 62678 [(988,191), (62671,207), (40326,512)] (by decide +kernel)
private theorem r62679 : OptReplay.Span certDb 62679 62680 :=
  OptReplay.advanceRup certDb 62679 [(48823,143), (40422,167), (7443,248), (58889,169), (13994,512)] (by decide +kernel)
private theorem r62680 : OptReplay.Span certDb 62680 62681 :=
  OptReplay.advanceRup certDb 62680 [(48823,143), (52059,175), (56075,223), (40537,191), (50750,230), (34070,159), (35462,512)] (by decide +kernel)
private theorem r62681 : OptReplay.Span certDb 62681 62682 :=
  OptReplay.advanceRup certDb 62681 [(1252,212), (48823,143), (662,337), (24653,265), (716,305), (5283,297), (62025,377), (56321,345), (4173,289), (7488,424), (32466,505), (7516,472), (58363,401), (30569,409), (7528,384), (25788,449), (41271,176), (62619,150), (62680,255), (7443,248), (58889,169), (62679,207), (13994,166), (58932,512)] (by decide +kernel)
private theorem r62682 : OptReplay.Span certDb 62682 62683 :=
  OptReplay.advanceRup certDb 62682 [(52059,175), (56075,223), (40537,191), (7427,216), (35462,158), (941,201), (52049,233), (42507,225), (56916,239), (41600,512)] (by decide +kernel)
private theorem r62683 : OptReplay.Span certDb 62683 62684 :=
  OptReplay.advanceRup certDb 62683 [(7503,328), (62441,15), (1252,212), (48823,143), (7488,296), (40744,136), (443,377), (738,265), (661,337), (737,289), (29814,345), (48300,305), (62670,150), (41271,176), (62678,199), (62682,255), (7443,248), (58889,169), (62679,207), (13994,166), (58932,512)] (by decide +kernel)
private theorem r62684 : OptReplay.Span certDb 62684 62685 :=
  OptReplay.advanceRup certDb 62684 [(1242,428), (62651,74), (22389,507), (37976,466), (59233,403), (62587,291), (62662,482), (25190,475), (1254,476), (45655,410), (56142,58), (62490,99), (7336,102), (62441,15), (62439,11), (27416,418), (54513,395), (49345,389), (55930,469), (40787,421), (99,499), (62589,322), (62640,275), (36525,315), (645,339), (527,363), (607,347), (7450,266), (32584,371), (62669,256), (62661,353), (7503,328), (23674,368), (62676,263), (7459,286), (62677,19), (7286,22), (56969,114), (62663,326), (49480,7), (56747,2), (37982,319), (589,351), (32561,311), (33856,271), (46590,335), (62510,303), (62488,51), (7333,94), (32565,375), (7305,46), (41374,39), (13971,118), (41631,79), (25084,63), (62681,273), (7470,400), (62683,424), (58363,344), (56755,489), (25226,377), (4925,297), (7566,448), (49413,512)] (by decide +kernel)
private theorem r62685 : OptReplay.Span certDb 62685 62686 :=
  OptReplay.advanceRup certDb 62685 [(62587,291), (62651,74), (62662,482), (25190,475), (1254,476), (22389,507), (37976,466), (59233,403), (1242,428), (62589,322), (62640,275), (645,339), (607,347), (45655,410), (56142,58), (62490,99), (7336,102), (62439,11), (62441,15), (62684,298), (673,267), (7278,270), (592,351), (41989,303), (739,263), (4954,327), (7333,94), (62663,18), (62232,2), (48709,512)] (by decide +kernel)
private theorem r62686 : OptReplay.Span certDb 62686 62687 :=
  OptReplay.advanceRup certDb 62686 [(32175,303), (58832,366), (3751,375), (61633,319), (7305,46), (7342,118), (7315,62), (56089,7), (25084,512)] (by decide +kernel)
private theorem r62687 : OptReplay.Span certDb 62687 62688 :=
  OptReplay.advanceRup certDb 62687 [(7450,266), (32584,371), (62686,263), (7267,6), (56039,95), (55956,39), (56917,62), (7333,350), (61827,512)] (by decide +kernel)
private theorem r62688 : OptReplay.Span certDb 62688 62689 :=
  OptReplay.advanceRup certDb 62688 [(62651,74), (62587,291), (62589,322), (36525,315), (527,363), (607,347), (22389,507), (1242,428), (37976,466), (59233,403), (62662,482), (99,499), (25190,475), (1254,476), (40787,421), (62685,442), (62579,18), (2342,419), (34672,411), (57332,107), (48709,3), (49101,34), (49126,122), (50041,115), (56130,67), (49462,99), (62031,11), (7336,102), (49457,59), (62441,15), (62687,298), (673,267), (7278,270), (42037,38), (592,351), (41374,95), (7333,512)] (by decide +kernel)
private theorem r62689 : OptReplay.Span certDb 62689 62690 :=
  OptReplay.advanceRup certDb 62689 [(27415,467), (34250,443), (28426,419), (22389,507), (21382,410), (46542,450), (62570,11), (21384,498), (2393,403), (48375,476), (53663,404), (61455,509), (41778,469), (48259,19), (1251,82), (7286,22), (55859,3), (53869,67), (42337,99), (7336,102), (49480,7), (52759,326), (7267,262), (681,512)] (by decide +kernel)
private theorem r62690 : OptReplay.Span certDb 62690 62691 :=
  OptReplay.advanceRup certDb 62690 [(49101,34), (49126,122), (26675,107), (62544,388), (48762,512)] (by decide +kernel)
private theorem r62691 : OptReplay.Span certDb 62691 62692 :=
  OptReplay.advanceRup certDb 62691 [(62690,19), (7286,22), (55951,7), (13944,66), (37808,3), (45049,107), (56093,99), (34476,11), (47679,512)] (by decide +kernel)
private theorem r62692 : OptReplay.Span certDb 62692 62693 :=
  OptReplay.advanceRup certDb 62692 [(32175,303), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (7305,46), (4756,351), (7333,94), (62691,59), (1245,444), (7315,62), (62531,34), (55989,31), (56618,115), (7342,118), (41631,79), (37031,512)] (by decide +kernel)
private theorem r62693 : OptReplay.Span certDb 62693 62694 :=
  OptReplay.advanceRup certDb 62693 [(62690,19), (7286,22), (62691,47), (7305,302), (54796,119), (699,319), (3816,375), (26605,351), (7342,114), (7333,94), (56874,67), (52759,103), (13944,6), (7336,98), (56731,71), (34843,39), (49956,63), (1096,35), (16596,512)] (by decide +kernel)
private theorem r62694 : OptReplay.Span certDb 62694 62695 :=
  OptReplay.advanceRup certDb 62694 [(7267,2), (7305,46), (56033,39), (1192,27), (23488,123), (21536,51), (31823,31), (16562,126), (33608,512)] (by decide +kernel)
private theorem r62695 : OptReplay.Span certDb 62695 62696 :=
  OptReplay.advanceRup certDb 62695 [(662,337), (24653,265), (753,281), (716,305), (56320,368), (4173,289), (7510,464), (7476,408), (42324,441), (46269,401), (21389,512)] (by decide +kernel)
private theorem r62696 : OptReplay.Span certDb 62696 62697 :=
  OptReplay.advanceRup certDb 62696 [(22389,507), (44179,27), (56077,35), (23552,51), (34514,512)] (by decide +kernel)
private theorem r62697 : OptReplay.Span certDb 62697 62698 :=
  OptReplay.advanceRup certDb 62697 [(7336,102), (55951,7), (1051,127), (40817,50), (16562,26), (1190,512)] (by decide +kernel)
private theorem r62698 : OptReplay.Span certDb 62698 62699 :=
  OptReplay.advanceRup certDb 62698 [(7286,22), (7305,46), (55951,7), (7267,2), (59088,114), (55859,83), (46560,15), (60607,107), (62694,11), (62696,123), (31823,31), (62697,111), (13979,62), (16569,118), (41797,512)] (by decide +kernel)
private theorem r62699 : OptReplay.Span certDb 62699 62700 :=
  OptReplay.advanceRup certDb 62699 [(7478,416), (56539,385), (58907,433), (48827,497), (47676,512)] (by decide +kernel)
private theorem r62700 : OptReplay.Span certDb 62700 62701 :=
  OptReplay.advanceRup certDb 62700 [(582,281), (35212,289), (4697,345), (7476,408), (7478,416), (24287,305), (62699,441), (21389,400), (370,385), (22543,488), (346,433), (22898,464), (47676,496), (121,512)] (by decide +kernel)
private theorem r62701 : OptReplay.Span certDb 62701 62702 :=
  OptReplay.advanceRup certDb 62701 [(33529,449), (27460,505), (7566,488), (2458,441), (21389,280), (45415,337), (49091,497), (47675,432), (7510,464), (31809,512)] (by decide +kernel)
private theorem r62702 : OptReplay.Span certDb 62702 62703 :=
  OptReplay.advanceRup certDb 62702 [(7450,266), (7478,416), (62701,385), (23326,281), (7476,408), (21389,440), (62699,512)] (by decide +kernel)
private theorem r62703 : OptReplay.Span certDb 62703 62704 :=
  OptReplay.advanceRup certDb 62703 [(23674,368), (3625,377), (5285,281), (38043,337), (45388,440), (7476,408), (56538,449), (56539,385), (21404,512)] (by decide +kernel)
private theorem r62704 : OptReplay.Span certDb 62704 62705 :=
  OptReplay.advanceRup certDb 62704 [(62700,353), (7503,328), (62695,273), (22389,507), (62703,289), (7478,416), (62702,304), (25752,265), (35985,377), (715,281), (38934,337), (14086,384), (7476,408), (7510,464), (32157,473), (46531,512)] (by decide +kernel)
private theorem r62705 : OptReplay.Span certDb 62705 62706 :=
  OptReplay.advanceRup certDb 62705 [(7478,416), (23350,433), (34100,464), (21409,496), (121,512)] (by decide +kernel)
private theorem r62706 : OptReplay.Span certDb 62706 62707 :=
  OptReplay.advanceRup certDb 62706 [(3625,377), (5285,281), (38043,337), (7476,408), (7510,464), (56536,473), (121,497), (14127,512)] (by decide +kernel)
private theorem r62707 : OptReplay.Span certDb 62707 62708 :=
  OptReplay.advanceRup certDb 62707 [(22389,507), (62700,353), (7503,328), (23674,368), (62704,400), (62706,289), (7478,416), (62705,304), (34599,385), (25752,265), (14086,512)] (by decide +kernel)
private theorem r62708 : OptReplay.Span certDb 62708 62709 :=
  OptReplay.advanceRup certDb 62708 [(582,281), (35212,289), (4697,345), (7478,416), (24287,305), (337,441), (21389,512)] (by decide +kernel)
private theorem r62709 : OptReplay.Span certDb 62709 62710 :=
  OptReplay.advanceRup certDb 62709 [(7478,416), (337,441), (37385,473), (21389,280), (45415,337), (46580,265), (444,377), (7510,464), (46531,512)] (by decide +kernel)
private theorem r62710 : OptReplay.Span certDb 62710 62711 :=
  OptReplay.advanceRup certDb 62710 [(23674,368), (3625,377), (5285,281), (38043,337), (45388,440), (7476,408), (7510,464), (166,489), (56156,385), (62273,512)] (by decide +kernel)
private theorem r62711 : OptReplay.Span certDb 62711 62712 :=
  OptReplay.advanceRup certDb 62711 [(62695,273), (62708,353), (7503,328), (62710,289), (7478,416), (62709,304), (357,385), (38934,337), (58749,449), (21404,512)] (by decide +kernel)
private theorem r62712 : OptReplay.Span certDb 62712 62713 :=
  OptReplay.advanceRup certDb 62712 [(62711,400), (56755,489), (7566,448), (50023,417), (49174,289), (7478,512)] (by decide +kernel)
private theorem r62713 : OptReplay.Span certDb 62713 62714 :=
  OptReplay.advanceRup certDb 62713 [(34250,443), (62589,322), (62640,275), (36525,315), (645,339), (607,347), (22389,507), (7450,266), (32584,371), (674,283), (62692,263), (41299,256), (62707,424), (62712,512)] (by decide +kernel)
private theorem r62714 : OptReplay.Span certDb 62714 62715 :=
  OptReplay.advanceRup certDb 62714 [(739,271), (58832,366), (3751,375), (56435,286), (61633,319), (4965,311), (4756,351), (7333,94), (46560,15), (7278,10), (1192,27), (45279,3), (52553,115), (13992,126), (58567,55), (55965,63), (7312,50), (7315,58), (56861,83), (49159,99), (34476,512)] (by decide +kernel)
private theorem r62715 : OptReplay.Span certDb 62715 62716 :=
  OptReplay.advanceRup certDb 62715 [(34914,377), (582,281), (4697,345), (7524,504), (24287,305), (23597,441), (21389,512)] (by decide +kernel)
private theorem r62716 : OptReplay.Span certDb 62716 62717 :=
  OptReplay.advanceRup certDb 62716 [(21379,432), (21389,440), (56787,489), (35186,449), (7566,512)] (by decide +kernel)
private theorem r62717 : OptReplay.Span certDb 62717 62718 :=
  OptReplay.advanceRup certDb 62717 [(25752,265), (35985,377), (62004,345), (38934,337), (7460,392), (7510,464), (31367,512)] (by decide +kernel)
private theorem r62718 : OptReplay.Span certDb 62718 62719 :=
  OptReplay.advanceRup certDb 62718 [(7478,416), (62715,353), (62716,280), (7479,368), (31712,512)] (by decide +kernel)
private theorem r62719 : OptReplay.Span certDb 62719 62720 :=
  OptReplay.advanceRup certDb 62719 [(21379,432), (62718,288), (5285,281), (38043,337), (21389,440), (7510,464), (23589,512)] (by decide +kernel)
private theorem r62720 : OptReplay.Span certDb 62720 62721 :=
  OptReplay.advanceRup certDb 62720 [(22389,507), (62587,291), (62589,322), (607,347), (645,339), (36525,315), (62640,275), (62651,74), (62688,426), (27415,467), (55921,395), (28426,419), (34250,443), (62689,482), (28486,451), (99,499), (2348,411), (51650,509), (62713,298), (673,267), (671,307), (37925,379), (62714,263), (41299,256), (62717,305), (21379,432), (62719,400), (280,465), (23350,417), (7510,336), (7478,288), (5061,281), (38043,512)] (by decide +kernel)
private theorem r62721 : OptReplay.Span certDb 62721 62722 :=
  OptReplay.advanceRup certDb 62721 [(56369,379), (41460,395), (21380,418), (22389,507), (37976,466), (62584,323), (52913,389), (1242,428), (27317,451), (58936,67), (1248,460), (62629,19), (260,469), (44651,123), (60670,404), (59972,263), (56838,403), (41299,256), (62586,474), (62462,442), (234,512)] (by decide +kernel)
private theorem r62722 : OptReplay.Span certDb 62722 62723 :=
  OptReplay.advanceRup certDb 62722 [(41460,395), (21380,418), (22389,507), (37976,466), (62584,323), (27317,451), (56431,267), (62721,74), (56040,11), (23543,99), (59233,403), (7336,102), (62441,15), (7278,270), (739,263), (41299,256), (62586,474), (62462,442), (234,512)] (by decide +kernel)
private theorem r62723 : OptReplay.Span certDb 62723 62724 :=
  OptReplay.advanceRup certDb 62723 [(22389,507), (37976,466), (62584,323), (52913,389), (21382,410), (1242,428), (27317,451), (58936,67), (1248,460), (62629,19), (260,469), (56011,493), (56012,397), (47629,445), (44651,123), (60670,404), (57337,453), (56838,403), (1949,501), (8900,106), (57995,11), (27811,35), (41819,83), (43593,99), (7268,2), (7336,102), (52256,115), (62441,15), (48865,443), (62462,257), (41299,262), (739,271), (681,327), (54002,71), (7319,512)] (by decide +kernel)
private theorem r62724 : OptReplay.Span certDb 62724 62725 :=
  OptReplay.advanceRup certDb 62724 [(7336,102), (58936,67), (739,271), (681,327), (62582,58), (7278,266), (26507,19), (5009,339), (56392,378), (51193,512)] (by decide +kernel)
private theorem r62725 : OptReplay.Span certDb 62725 62726 :=
  OptReplay.advanceRup certDb 62725 [(22389,507), (37976,466), (27317,451), (41460,395), (62584,323), (21380,418), (62722,274), (62723,74), (56040,11), (23543,99), (59233,403), (7336,102), (62441,15), (62724,263), (41299,256), (62586,474), (62462,442), (234,512)] (by decide +kernel)
private theorem r62726 : OptReplay.Span certDb 62726 62727 :=
  OptReplay.advanceRup certDb 62726 [(25190,475), (99,499), (22389,507), (37976,466), (1242,428), (1248,460), (62629,19), (260,469), (31435,421), (28038,509), (56011,493), (60669,389), (62579,443), (20125,114), (25282,445), (48914,59), (1245,512)] (by decide +kernel)
private theorem r62727 : OptReplay.Span certDb 62727 62728 :=
  OptReplay.advanceRup certDb 62727 [(7336,102), (58936,67), (32338,282), (25203,323), (56431,267), (56369,379), (672,307), (62724,263), (7278,270), (7459,286), (4954,327), (25330,311), (7319,70), (56082,55), (51036,127), (7312,50), (7345,122), (43000,512)] (by decide +kernel)
private theorem r62728 : OptReplay.Span certDb 62728 62729 :=
  OptReplay.advanceRup certDb 62728 [(27317,451), (7502,448), (62441,15), (37905,83), (56040,11), (22389,507), (37976,466), (56424,403), (1242,428), (54513,395), (45655,410), (62481,353), (62483,339), (62493,326), (40454,271), (62510,303), (7278,266), (733,299), (7305,46), (56089,7), (7267,2), (48709,19), (44651,123), (60669,389), (1233,404), (20167,501), (41778,469), (60741,476), (1263,114), (33875,508), (57011,412), (29,512)] (by decide +kernel)
private theorem r62729 : OptReplay.Span certDb 62729 62730 :=
  OptReplay.advanceRup certDb 62729 [(62725,482), (62726,74), (23543,99), (7336,102), (62441,15), (56040,11), (22389,507), (37976,466), (27317,451), (56424,403), (25190,475), (99,499), (58936,67), (62724,263), (41299,256), (7459,286), (62728,442), (2342,419), (34672,411), (57332,107), (58437,3), (50478,51), (7267,6), (45746,71), (7319,326), (32561,311), (62510,303), (62468,512)] (by decide +kernel)
private theorem r62730 : OptReplay.Span certDb 62730 62731 :=
  OptReplay.advanceRup certDb 62730 [(58936,67), (62725,482), (62726,74), (56040,11), (23543,99), (7336,102), (62441,15), (62727,274), (62729,322), (5146,267), (56663,299), (7278,270), (41989,303), (739,263), (4954,327), (7305,46), (56089,7), (7267,2), (53970,18), (48709,512)] (by decide +kernel)
private theorem r62731 : OptReplay.Span certDb 62731 62732 :=
  OptReplay.advanceRup certDb 62731 [(52913,389), (22389,507), (21382,410), (7518,352), (645,339), (37976,466), (1242,428), (58936,67), (1248,460), (62629,19), (260,469), (56011,493), (47629,445), (44651,123), (60670,404), (57337,453), (56838,403), (1949,501), (62661,257), (57995,11), (41299,262), (43593,99), (681,327), (7336,102), (52759,512)] (by decide +kernel)
private theorem r62732 : OptReplay.Span certDb 62732 62733 :=
  OptReplay.advanceRup certDb 62732 [(36525,315), (645,339), (22389,507), (37976,466), (58936,67), (7518,352), (62731,74), (56040,11), (23543,99), (59233,403), (7336,102), (62661,257), (62441,15), (41299,262), (739,271), (681,327), (7278,266), (52759,18), (673,299), (32584,371), (50041,115), (26507,59), (62686,512)] (by decide +kernel)
private theorem r62733 : OptReplay.Span certDb 62733 62734 :=
  OptReplay.advanceRup certDb 62733 [(62441,15), (56040,11), (58936,67), (739,271), (681,327), (7278,266), (52759,18), (673,299), (32584,371), (50041,115), (26507,59), (62686,512)] (by decide +kernel)
private theorem r62734 : OptReplay.Span certDb 62734 62735 :=
  OptReplay.advanceRup certDb 62734 [(62441,15), (7278,270), (4954,327), (52759,18), (48709,3), (7267,6), (42037,38), (55956,512)] (by decide +kernel)
private theorem r62735 : OptReplay.Span certDb 62735 62736 :=
  OptReplay.advanceRup certDb 62735 [(58936,67), (52759,18), (48709,3), (50041,115), (26507,59), (7267,6), (1263,500), (56039,95), (55956,39), (56089,47), (57030,335), (13973,318), (7305,302), (7507,366), (510,512)] (by decide +kernel)
private theorem r62736 : OptReplay.Span certDb 62736 62737 :=
  OptReplay.advanceRup certDb 62736 [(58936,67), (22389,507), (27317,451), (1242,428), (37976,466), (62730,291), (62589,322), (607,347), (645,339), (36525,315), (62640,275), (62732,482), (99,499), (25190,475), (56424,403), (62726,74), (56040,11), (37905,83), (23543,99), (7336,102), (62733,263), (62734,266), (673,299), (62735,326), (62510,303), (7305,46), (56089,7), (7267,2), (48709,19), (44651,123), (60669,389), (1233,404), (20167,501), (41778,469), (60741,476), (1263,114), (57011,412), (29,509), (31642,512)] (by decide +kernel)
private theorem r62737 : OptReplay.Span certDb 62737 62738 :=
  OptReplay.advanceRup certDb 62737 [(27415,467), (34250,443), (28426,419), (22389,507), (21382,410), (46542,450), (2365,475), (2393,403), (53663,404), (41778,469), (1251,82), (57287,34), (58238,27), (37905,75), (38952,512)] (by decide +kernel)
private theorem r62738 : OptReplay.Span certDb 62738 62739 :=
  OptReplay.advanceRup certDb 62738 [(62629,19), (27415,467), (62737,482), (58175,402), (34250,443), (51650,509), (2348,411), (99,499), (28426,419), (21564,3), (54436,82), (1166,27), (57277,58), (57988,444), (60548,512)] (by decide +kernel)
private theorem r62739 : OptReplay.Span certDb 62739 62740 :=
  OptReplay.advanceRup certDb 62739 [(62629,19), (43593,99), (62727,274), (7336,102), (58936,67), (62724,263), (7459,286), (7267,6), (45746,71), (55956,39), (49955,118), (56917,62), (36313,78), (7319,326), (37982,319), (32561,311), (40454,271), (46590,335), (61777,512)] (by decide +kernel)
private theorem r62740 : OptReplay.Span certDb 62740 62741 :=
  OptReplay.advanceRup certDb 62740 [(27415,467), (34250,443), (62737,482), (51650,509), (2348,411), (99,499), (28426,419), (58936,67), (1248,460), (62629,19), (62738,11), (43593,99), (7336,102), (7320,106), (62441,15), (60604,82), (41819,444), (62727,274), (55859,3), (60563,388), (58818,59), (48525,421), (62739,322), (645,339), (5146,267), (56663,299), (7278,270), (41989,303), (58269,6), (7305,46), (56089,512)] (by decide +kernel)
private theorem r62741 : OptReplay.Span certDb 62741 62742 :=
  OptReplay.advanceRup certDb 62741 [(4954,327), (25330,311), (7319,70), (62493,338), (56082,55), (646,307), (7312,512)] (by decide +kernel)
private theorem r62742 : OptReplay.Span certDb 62742 62743 :=
  OptReplay.advanceRup certDb 62742 [(23543,99), (7336,102), (62441,15), (56040,11), (58936,67), (62724,263), (7459,286), (62741,271), (7278,266), (55991,371), (56850,363), (23563,315), (5009,339), (22751,307), (62493,326), (37982,319), (32561,311), (62510,303), (62468,7), (7312,54), (32565,375), (7267,2), (44587,111), (46575,63), (1081,119), (48709,19), (53963,115), (7342,512)] (by decide +kernel)
private theorem r62743 : OptReplay.Span certDb 62743 62744 :=
  OptReplay.advanceRup certDb 62743 [(62737,482), (2348,411), (99,499), (27415,467), (34250,443), (28426,419), (58936,67), (62740,74), (56040,11), (37905,83), (23543,99), (60604,107), (7336,102), (50478,51), (62441,15), (62727,274), (62742,322), (5146,267), (56663,299), (7278,270), (41989,303), (739,263), (4954,327), (7305,46), (56089,7), (7267,2), (53970,18), (48709,512)] (by decide +kernel)
private theorem r62744 : OptReplay.Span certDb 62744 62745 :=
  OptReplay.advanceRup certDb 62744 [(62737,482), (2348,411), (99,499), (27415,467), (34250,443), (28426,419), (58936,67), (62629,19), (62738,11), (7286,22), (43593,99), (7336,102), (7320,106), (52759,326), (49480,7), (60604,82), (681,263), (7267,2), (55859,512)] (by decide +kernel)
private theorem r62745 : OptReplay.Span certDb 62745 62746 :=
  OptReplay.advanceRup certDb 62745 [(22389,507), (62720,90), (58936,67), (62736,426), (27415,467), (55921,395), (28426,419), (62737,482), (28486,451), (99,499), (2348,411), (62743,291), (62589,322), (607,347), (645,339), (36525,315), (62640,275), (62744,74), (56040,11), (23543,99), (7336,102), (62733,263), (41299,256), (62734,266), (673,299), (32584,371), (674,283), (62707,424), (62712,512)] (by decide +kernel)
private theorem r62746 : OptReplay.Span certDb 62746 62747 :=
  OptReplay.advanceRup certDb 62746 [(32338,282), (56431,267), (672,307), (58969,401), (7470,272), (716,305), (62658,257), (21379,432), (21378,384), (56440,512)] (by decide +kernel)
private theorem r62747 : OptReplay.Span certDb 62747 62748 :=
  OptReplay.advanceRup certDb 62747 [(62629,19), (647,299), (646,307), (56112,347), (23347,315), (55960,371), (4384,363), (37958,283), (7305,46), (7333,94), (46560,15), (62571,122), (56066,107), (8900,66), (62566,7), (56007,99), (28449,50), (7336,102), (48310,22), (49479,119), (50944,63), (7342,114), (7315,58), (23276,512)] (by decide +kernel)
private theorem r62748 : OptReplay.Span certDb 62748 62749 :=
  OptReplay.advanceRup certDb 62748 [(62746,274), (27317,451), (44134,385), (47083,393), (61753,441), (21378,256), (62461,512)] (by decide +kernel)
private theorem r62749 : OptReplay.Span certDb 62749 62750 :=
  OptReplay.advanceRup certDb 62749 [(22389,507), (37976,466), (56097,403), (62726,483), (41460,395), (7518,352), (27317,451), (7502,448), (62746,274), (24984,465), (24979,473), (21380,418), (62629,19), (1233,404), (1242,428), (21382,410), (1248,460), (47629,445), (57337,453), (56011,493), (28038,509), (58652,3), (62747,339), (60527,66), (38357,107), (62748,425), (56864,409), (62592,298), (37880,283), (25780,347), (53740,345), (7516,474), (234,443), (28410,114), (62626,512)] (by decide +kernel)
private theorem r62750 : OptReplay.Span certDb 62750 62751 :=
  OptReplay.advanceRup certDb 62750 [(62629,19), (58652,3), (62749,11), (7280,26), (47679,106), (7278,14), (18505,99), (62441,103), (7336,512)] (by decide +kernel)
private theorem r62751 : OptReplay.Span certDb 62751 62752 :=
  OptReplay.advanceRup certDb 62751 [(24984,465), (22389,507), (733,299), (5009,339), (62592,424), (62748,512)] (by decide +kernel)
private theorem r62752 : OptReplay.Span certDb 62752 62753 :=
  OptReplay.advanceRup certDb 62752 [(22389,507), (37976,466), (56097,403), (62726,483), (41460,395), (7518,352), (27317,451), (7502,448), (62751,267), (739,271), (32175,303), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (4216,335), (4756,351), (62750,512)] (by decide +kernel)
private theorem r62753 : OptReplay.Span certDb 62753 62754 :=
  OptReplay.advanceRup certDb 62753 [(62726,483), (7518,352), (41460,395), (22389,507), (37976,466), (56097,403), (27317,451), (7502,448), (24984,465), (62752,263), (41299,256), (4697,345), (62658,273), (62430,297), (24287,305), (37505,339), (62748,425), (14087,384), (62592,298), (56440,433), (723,307), (21379,512)] (by decide +kernel)
private theorem r62754 : OptReplay.Span certDb 62754 62755 :=
  OptReplay.advanceRup certDb 62754 [(62592,464), (7488,296), (24984,449), (443,377), (62428,512)] (by decide +kernel)
private theorem r62755 : OptReplay.Span certDb 62755 62756 :=
  OptReplay.advanceRup certDb 62755 [(7518,352), (41460,395), (22389,507), (21378,384), (62754,424), (44134,449), (295,433), (36884,409), (21379,304), (25646,512)] (by decide +kernel)
private theorem r62756 : OptReplay.Span certDb 62756 62757 :=
  OptReplay.advanceRup certDb 62756 [(62726,483), (7518,352), (41460,395), (22389,507), (37976,466), (56097,403), (62753,322), (527,363), (645,339), (5146,267), (25203,274), (56663,299), (5242,283), (5238,307), (32405,378), (62755,256), (58506,401), (4697,345), (62658,273), (62430,297), (61616,425), (7488,512)] (by decide +kernel)
private theorem r62757 : OptReplay.Span certDb 62757 62758 :=
  OptReplay.advanceRup certDb 62757 [(24979,473), (29415,345), (7516,512)] (by decide +kernel)
private theorem r62758 : OptReplay.Span certDb 62758 62759 :=
  OptReplay.advanceRup certDb 62758 [(61677,401), (32260,393), (3088,417), (7470,272), (7460,264), (21386,296), (40113,512)] (by decide +kernel)
private theorem r62759 : OptReplay.Span certDb 62759 62760 :=
  OptReplay.advanceRup certDb 62759 [(50087,377), (716,273), (48300,297), (7470,400), (58230,512)] (by decide +kernel)
private theorem r62760 : OptReplay.Span certDb 62760 62761 :=
  OptReplay.advanceRup certDb 62760 [(21378,384), (62758,512)] (by decide +kernel)
private theorem r62761 : OptReplay.Span certDb 62761 62762 :=
  OptReplay.advanceRup certDb 62761 [(62640,275), (36525,315), (645,339), (527,363), (7450,298), (56754,307), (37925,379), (62759,305), (21379,432), (62760,256), (34914,377), (4697,345), (62658,273), (62430,297), (7470,400), (58230,512)] (by decide +kernel)
private theorem r62762 : OptReplay.Span certDb 62762 62763 :=
  OptReplay.advanceRup certDb 62762 [(295,425), (275,465), (62592,512)] (by decide +kernel)
private theorem r62763 : OptReplay.Span certDb 62763 62764 :=
  OptReplay.advanceRup certDb 62763 [(22389,507), (62592,464), (7488,296), (24286,496), (443,377), (49465,512)] (by decide +kernel)
private theorem r62764 : OptReplay.Span certDb 62764 62765 :=
  OptReplay.advanceRup certDb 62764 [(22389,507), (21378,384), (62763,424), (44134,449), (26702,401), (36884,409), (7470,272), (21388,376), (59693,336), (27887,264), (41979,512)] (by decide +kernel)
private theorem r62765 : OptReplay.Span certDb 62765 62766 :=
  OptReplay.advanceRup certDb 62765 [(22389,507), (37976,466), (56097,403), (62726,483), (41460,395), (7518,352), (62756,291), (62589,322), (527,363), (645,339), (36525,315), (62640,275), (62761,266), (673,299), (674,283), (62764,256), (34914,377), (4697,345), (62658,273), (62430,297), (7470,400), (7488,424), (49413,449), (45027,385), (58375,504), (32466,512)] (by decide +kernel)
private theorem r62766 : OptReplay.Span certDb 62766 62767 :=
  OptReplay.advanceRup certDb 62766 [(56440,433), (44134,425), (21379,304), (7488,296), (48300,512)] (by decide +kernel)
private theorem r62767 : OptReplay.Span certDb 62767 62768 :=
  OptReplay.advanceRup certDb 62767 [(647,299), (646,307), (62766,385), (21378,256), (4697,345), (62430,297), (24287,305), (37505,512)] (by decide +kernel)
private theorem r62768 : OptReplay.Span certDb 62768 62769 :=
  OptReplay.advanceRup certDb 62768 [(24984,465), (27317,451), (22389,507), (41460,395), (7518,352), (62746,274), (62767,339), (62748,425), (62592,298), (56864,409), (723,307), (37880,283), (25646,305), (21379,432), (56440,385), (21378,256), (62461,440), (19274,512)] (by decide +kernel)
private theorem r62769 : OptReplay.Span certDb 62769 62770 :=
  OptReplay.advanceRup certDb 62769 [(24979,473), (647,299), (646,307), (56112,347), (62767,353), (62766,385), (7516,344), (7503,328), (21378,256), (4925,297), (20216,368), (4118,305), (37505,512)] (by decide +kernel)
private theorem r62770 : OptReplay.Span certDb 62770 62771 :=
  OptReplay.advanceRup certDb 62770 [(21378,384), (19275,440), (44134,425), (62766,306), (56538,409), (7488,296), (61676,376), (443,512)] (by decide +kernel)
private theorem r62771 : OptReplay.Span certDb 62771 62772 :=
  OptReplay.advanceRup certDb 62771 [(48803,443), (56451,410), (56142,58), (62490,99), (7336,102), (62439,11), (62441,15), (7278,270), (739,263), (4954,327), (62493,512)] (by decide +kernel)
private theorem r62772 : OptReplay.Span certDb 62772 62773 :=
  OptReplay.advanceRup certDb 62772 [(1242,428), (40787,421), (25190,475), (99,499), (22389,507), (37976,466), (62771,394), (38363,411), (54513,442), (2342,419), (57332,107), (62579,18), (1239,34), (49462,99), (49126,122), (50041,115), (56130,67), (7336,102), (62031,11), (62441,15), (49457,59), (7278,270), (62582,263), (4954,327), (62493,512)] (by decide +kernel)
private theorem r62773 : OptReplay.Span certDb 62773 62774 :=
  OptReplay.advanceRup certDb 62773 [(22389,507), (37976,466), (56097,403), (27317,451), (7502,448), (24979,473), (24984,465), (62768,482), (25190,475), (1254,476), (62769,339), (7451,274), (62772,266), (733,299), (55991,371), (51597,347), (56850,363), (22751,307), (56392,378), (62770,256), (7516,344), (62766,385), (4697,353), (25216,289), (4925,297), (23661,337), (62004,305), (31226,368), (56321,273), (49416,512)] (by decide +kernel)
private theorem r62774 : OptReplay.Span certDb 62774 62775 :=
  OptReplay.advanceRup certDb 62774 [(7518,352), (62755,256), (62762,433), (4697,345), (21379,304), (24287,512)] (by decide +kernel)
private theorem r62775 : OptReplay.Span certDb 62775 62776 :=
  OptReplay.advanceRup certDb 62775 [(739,271), (32175,303), (58832,366), (3751,375), (56435,286), (7305,46), (4965,311), (4756,351), (7333,94), (46560,15), (7278,10), (1192,27), (62540,122), (53867,83), (23488,3), (41855,99), (52553,115), (7336,102), (34476,59), (62686,512)] (by decide +kernel)
private theorem r62776 : OptReplay.Span certDb 62776 62777 :=
  OptReplay.advanceRup certDb 62776 [(27317,451), (24979,473), (24984,465), (62766,385), (7516,344), (14087,272), (25342,337), (4697,353), (25216,289), (4925,297), (62004,305), (31226,368), (56321,512)] (by decide +kernel)
private theorem r62777 : OptReplay.Span certDb 62777 62778 :=
  OptReplay.advanceRup certDb 62777 [(62762,433), (4697,345), (21379,304), (24287,512)] (by decide +kernel)
private theorem r62778 : OptReplay.Span certDb 62778 62779 :=
  OptReplay.advanceRup certDb 62778 [(295,425), (49477,264), (7488,296), (738,512)] (by decide +kernel)
private theorem r62779 : OptReplay.Span certDb 62779 62780 :=
  OptReplay.advanceRup certDb 62779 [(62778,433), (21379,304), (62004,345), (48300,297), (45026,425), (7488,512)] (by decide +kernel)
private theorem r62780 : OptReplay.Span certDb 62780 62781 :=
  OptReplay.advanceRup certDb 62780 [(62765,74), (22389,507), (37976,466), (56097,403), (62773,322), (607,347), (527,363), (645,339), (36525,315), (5146,267), (4043,371), (25203,274), (56663,299), (5242,283), (5238,307), (32405,378), (62774,482), (25190,475), (62775,263), (41299,256), (58506,401), (62776,449), (62777,353), (7503,328), (57718,281), (62779,385), (7527,464), (275,433), (276,425), (31148,473), (47649,505), (7488,296), (47609,512)] (by decide +kernel)
private theorem r62781 : OptReplay.Span certDb 62781 62782 :=
  OptReplay.advanceRup certDb 62781 [(41299,262), (62760,394), (62714,508), (38363,411), (50403,512)] (by decide +kernel)
private theorem r62782 : OptReplay.Span certDb 62782 62783 :=
  OptReplay.advanceRup certDb 62782 [(62589,322), (41460,395), (7518,352), (62761,512)] (by decide +kernel)
private theorem r62783 : OptReplay.Span certDb 62783 62784 :=
  OptReplay.advanceRup certDb 62783 [(34914,377), (4697,345), (62658,273), (62430,297), (7470,400), (58230,512)] (by decide +kernel)
private theorem r62784 : OptReplay.Span certDb 62784 62785 :=
  OptReplay.advanceRup certDb 62784 [(61677,401), (39227,505), (7470,272), (7524,376), (62025,512)] (by decide +kernel)
private theorem r62785 : OptReplay.Span certDb 62785 62786 :=
  OptReplay.advanceRup certDb 62785 [(62589,322), (62640,275), (36525,315), (645,339), (527,363), (607,347), (37976,466), (56097,403), (27317,451), (7450,298), (56754,307), (37925,379), (62759,305), (21379,432), (275,465), (62781,256), (62782,482), (25190,475), (62783,353), (7503,328), (23674,368), (62784,385), (41588,473), (61604,272), (7516,344), (56321,512)] (by decide +kernel)
private theorem r62786 : OptReplay.Span certDb 62786 62787 :=
  OptReplay.advanceRup certDb 62786 [(22389,507), (37976,466), (21378,384), (62764,353), (7503,328), (26472,288), (25216,345), (52041,297), (45026,425), (7488,512)] (by decide +kernel)
private theorem r62787 : OptReplay.Span certDb 62787 62788 :=
  OptReplay.advanceRup certDb 62787 [(34914,377), (4697,345), (62658,273), (62430,297), (7470,400), (7488,424), (49413,449), (45027,385), (58375,504), (32466,512)] (by decide +kernel)
private theorem r62788 : OptReplay.Span certDb 62788 62789 :=
  OptReplay.advanceRup certDb 62788 [(29814,345), (5283,273), (7516,472), (7470,400), (39209,512)] (by decide +kernel)
private theorem r62789 : OptReplay.Span certDb 62789 62790 :=
  OptReplay.advanceRup certDb 62789 [(62788,297), (7488,424), (26702,401), (61614,273), (7470,512)] (by decide +kernel)
private theorem r62790 : OptReplay.Span certDb 62790 62791 :=
  OptReplay.advanceRup certDb 62790 [(29814,345), (59015,464), (7516,472), (31148,512)] (by decide +kernel)
private theorem r62791 : OptReplay.Span certDb 62791 62792 :=
  OptReplay.advanceRup certDb 62791 [(22389,507), (37976,466), (1242,428), (27317,451), (56097,403), (62765,74), (62780,291), (62589,322), (607,347), (527,363), (645,339), (36525,315), (62640,275), (62785,266), (673,299), (674,283), (62786,256), (62787,353), (7503,328), (7518,482), (23674,368), (25190,475), (62789,385), (62790,297), (7488,424), (276,465), (162,489), (47083,393), (61753,441), (14087,272), (14116,376), (62025,512)] (by decide +kernel)
private theorem r62792 : OptReplay.Span certDb 62792 62793 :=
  OptReplay.advanceRup certDb 62792 [(62767,353), (62769,474), (7518,482), (2334,512)] (by decide +kernel)
private theorem r62793 : OptReplay.Span certDb 62793 62794 :=
  OptReplay.advanceRup certDb 62793 [(24984,465), (22389,507), (34914,377), (4697,345), (62777,306), (62592,424), (62430,297), (56705,347), (24265,363), (708,315), (162,489), (44134,385), (47083,393), (61753,441), (14116,512)] (by decide +kernel)
private theorem r62794 : OptReplay.Span certDb 62794 62795 :=
  OptReplay.advanceRup certDb 62794 [(62589,290), (99,499), (25190,475), (62726,74), (23543,99), (62742,50), (44650,115), (50478,106), (1263,500), (57022,512)] (by decide +kernel)
private theorem r62795 : OptReplay.Span certDb 62795 62796 :=
  OptReplay.advanceRup certDb 62795 [(1242,428), (27317,451), (22389,507), (7502,448), (62589,290), (62794,483), (41460,395), (21382,410), (52913,389), (62768,402), (21380,418), (100,499), (45022,475), (50136,75), (53603,501), (50212,115), (1263,512)] (by decide +kernel)
private theorem r62796 : OptReplay.Span certDb 62796 62797 :=
  OptReplay.advanceRup certDb 62796 [(36525,315), (645,339), (607,347), (58936,67), (5146,267), (4043,371), (25203,274), (56754,307), (44869,299), (7512,378), (57684,283), (62774,482), (62726,74), (56040,11), (23543,99), (7336,102), (62441,15), (7278,270), (41989,303), (739,263), (4954,327), (7305,46), (56089,7), (7267,2), (53970,18), (48709,512)] (by decide +kernel)
private theorem r62797 : OptReplay.Span certDb 62797 62798 :=
  OptReplay.advanceRup certDb 62797 [(22389,507), (37976,466), (27317,451), (100,499), (156,443), (18296,475), (56424,483), (50358,27), (59233,75), (52913,389), (48926,501), (48924,115), (1263,512)] (by decide +kernel)
private theorem r62798 : OptReplay.Span certDb 62798 62799 :=
  OptReplay.advanceRup certDb 62798 [(22389,507), (37976,466), (27317,451), (7450,266), (674,283), (62786,256), (62787,353), (7503,328), (7518,482), (23674,368), (25190,475), (62789,385), (62790,297), (7488,424), (276,465), (162,489), (47083,393), (61753,441), (14087,272), (14116,376), (62025,512)] (by decide +kernel)
private theorem r62799 : OptReplay.Span certDb 62799 62800 :=
  OptReplay.advanceRup certDb 62799 [(22389,507), (62791,90), (58936,67), (62795,322), (607,347), (527,363), (645,339), (36525,315), (62796,291), (62640,275), (62797,403), (62798,298), (673,267), (62782,482), (62726,74), (56040,11), (23543,99), (7336,102), (62733,263), (62734,512)] (by decide +kernel)
private theorem r62800 : OptReplay.Span certDb 62800 62801 :=
  OptReplay.advanceRup certDb 62800 [(62589,290), (62743,91), (27415,467), (34250,443), (56619,366), (719,303), (457,375), (4747,351), (56416,286), (38459,271), (54569,327), (42173,263), (62573,75), (62569,512)] (by decide +kernel)
private theorem r62801 : OptReplay.Span certDb 62801 62802 :=
  OptReplay.advanceRup certDb 62801 [(5009,267), (646,307), (7312,54), (7278,270), (56082,71), (4954,327), (7319,512)] (by decide +kernel)
private theorem r62802 : OptReplay.Span certDb 62802 62803 :=
  OptReplay.advanceRup certDb 62802 [(27415,467), (34250,443), (28426,419), (22389,507), (62589,290), (62743,91), (62800,311), (62547,483), (21382,410), (46542,450), (21384,498), (2365,475), (2393,403), (53663,404), (1254,476), (41778,469), (61455,509), (1251,82), (57287,34), (48259,19), (56108,421), (55859,3), (49862,123), (45719,99), (57736,106), (48897,428), (7336,102), (58242,11), (58887,51), (62441,15), (58268,67), (62801,339), (60527,326), (681,263), (62510,303), (7267,6), (62468,512)] (by decide +kernel)
private theorem r62803 : OptReplay.Span certDb 62803 62804 :=
  OptReplay.advanceRup certDb 62803 [(27415,467), (34250,443), (28426,419), (22389,507), (21382,410), (46542,450), (21384,498), (2365,475), (2393,403), (53663,404), (1254,476), (41778,469), (61455,509), (1251,82), (57287,34), (48259,19), (55859,3), (49862,123), (45719,99), (57736,106), (7336,102), (58242,11), (62441,15), (58268,67), (7278,270), (41989,303), (58269,6), (7305,46), (56089,512)] (by decide +kernel)
private theorem r62804 : OptReplay.Span certDb 62804 62805 :=
  OptReplay.advanceRup certDb 62804 [(43194,35), (62647,59), (48112,445), (1245,512)] (by decide +kernel)
private theorem r62805 : OptReplay.Span certDb 62805 62806 :=
  OptReplay.advanceRup certDb 62805 [(62629,19), (58652,3), (1248,460), (99,499), (7512,378), (57684,283), (44869,299), (34250,443), (1252,212), (47012,149), (22389,507), (48823,143), (41299,262), (21378,384), (739,271), (32175,303), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (7305,46), (4216,335), (4965,311), (4756,351), (7333,94), (46560,15), (56033,39), (7278,10), (62804,67), (7269,82), (13944,6), (57304,51), (45746,71), (56089,103), (7014,31), (6531,119), (55951,23), (45028,63), (62260,127), (24172,79), (7336,98), (7342,114), (1234,150), (33429,206), (7315,58), (56110,27), (57980,107), (52855,501), (44217,412), (52126,188), (58609,191), (44189,253), (62671,199), (62511,477), (48762,389), (40120,405), (47538,197), (62514,133), (52127,166), (7409,192), (39811,429), (52134,228), (56127,175), (40422,254), (37531,173), (56075,223), (52135,231), (62548,449), (62549,337), (58948,265), (7510,464), (7460,392), (56541,512)] (by decide +kernel)
private theorem r62806 : OptReplay.Span certDb 62806 62807 :=
  OptReplay.advanceRup certDb 62806 [(582,281), (4697,345), (7476,408), (24287,305), (296,433), (21379,512)] (by decide +kernel)
private theorem r62807 : OptReplay.Span certDb 62807 62808 :=
  OptReplay.advanceRup certDb 62807 [(58506,401), (62806,353), (7503,328), (57718,281), (7476,408), (40738,393), (296,433), (52697,505), (39819,512)] (by decide +kernel)
private theorem r62808 : OptReplay.Span certDb 62808 62809 :=
  OptReplay.advanceRup certDb 62808 [(62745,456), (62799,426), (62802,322), (36525,315), (645,339), (527,363), (607,347), (27415,467), (34250,443), (28426,419), (55921,395), (22389,507), (62743,91), (5146,267), (4043,371), (25203,274), (56754,307), (44869,299), (7512,378), (57684,283), (62803,482), (28486,451), (2348,411), (51650,509), (61557,474), (62807,257), (41299,262), (62805,74), (62775,512)] (by decide +kernel)
private theorem r62809 : OptReplay.Span certDb 62809 62810 :=
  OptReplay.advanceRup certDb 62809 [(22389,507), (62689,75), (1248,460), (62629,19), (62646,512)] (by decide +kernel)
private theorem r62810 : OptReplay.Span certDb 62810 62811 :=
  OptReplay.advanceRup certDb 62810 [(7450,298), (37925,379), (62640,275), (645,339), (1248,460), (58652,3), (62629,19), (62650,263), (7286,22), (7267,6), (62641,114), (37884,302), (49480,103), (24538,15), (55961,127), (1225,31), (49401,79), (41989,271), (44865,335), (7336,98), (7278,10), (52851,83), (41855,512)] (by decide +kernel)
private theorem r62811 : OptReplay.Span certDb 62811 62812 :=
  OptReplay.advanceRup certDb 62811 [(36525,315), (645,339), (607,347), (34250,443), (7450,298), (56754,307), (37925,379), (62810,74), (62714,263), (41299,256), (62717,305), (21379,432), (275,465), (7510,336), (5061,281), (38043,289), (7478,416), (3088,385), (3087,393), (41581,473), (14098,328), (7460,264), (56846,353), (19436,512)] (by decide +kernel)
private theorem r62812 : OptReplay.Span certDb 62812 62813 :=
  OptReplay.advanceRup certDb 62812 [(62640,275), (36525,315), (645,339), (1248,460), (58652,3), (62629,19), (62650,263), (7267,6), (7286,22), (62628,302), (55951,47), (49480,103), (1225,31), (49956,63), (719,311), (699,319), (44865,335), (13981,50), (7336,98), (52850,122), (7315,58), (6405,512)] (by decide +kernel)
private theorem r62813 : OptReplay.Span certDb 62813 62814 :=
  OptReplay.advanceRup certDb 62813 [(34914,377), (582,281), (35212,289), (58797,336), (7476,408), (7478,416), (4103,369), (2144,497), (7522,512)] (by decide +kernel)
private theorem r62814 : OptReplay.Span certDb 62814 62815 :=
  OptReplay.advanceRup certDb 62814 [(5061,281), (58798,264), (56581,512)] (by decide +kernel)
private theorem r62815 : OptReplay.Span certDb 62815 62816 :=
  OptReplay.advanceRup certDb 62815 [(62640,275), (36525,315), (645,339), (607,347), (27415,467), (34250,443), (28426,419), (55921,395), (62809,482), (28486,451), (99,499), (2348,411), (51650,509), (61557,474), (62811,266), (673,299), (32584,371), (674,283), (25126,378), (28708,306), (62812,74), (62692,263), (41299,256), (62813,353), (7503,328), (23674,368), (62814,337), (7510,464), (58797,376), (42289,441), (24984,449), (276,425), (31148,473), (48788,265), (446,281), (23302,384), (7551,416), (61502,512)] (by decide +kernel)
private theorem r62816 : OptReplay.Span certDb 62816 62817 :=
  OptReplay.advanceRup certDb 62816 [(62745,456), (62799,426), (27415,467), (55921,395), (28426,419), (62802,322), (607,347), (645,339), (36525,315), (62808,291), (62640,275), (62815,90), (58936,67), (62737,482), (62744,74), (99,499), (2348,411), (56040,11), (23543,99), (7336,102), (62733,263), (41299,256), (62734,266), (673,299), (32584,371), (674,283), (25126,378), (62813,353), (7503,328), (23674,368), (62814,337), (7510,464), (58797,376), (42289,441), (24984,449), (276,425), (31148,473), (48788,265), (446,281), (23302,384), (7551,416), (61502,512)] (by decide +kernel)
private theorem r62817 : OptReplay.Span certDb 62817 62818 :=
  OptReplay.advanceRup certDb 62817 [(739,271), (56435,286), (4756,351), (7333,94), (46560,15), (7278,10), (55959,19), (56079,123), (44209,67), (59972,512)] (by decide +kernel)
private theorem r62818 : OptReplay.Span certDb 62818 62819 :=
  OptReplay.advanceRup certDb 62818 [(22389,507), (37976,466), (56097,403), (27317,451), (62470,442), (62586,474), (26607,512)] (by decide +kernel)
private theorem r62819 : OptReplay.Span certDb 62819 62820 :=
  OptReplay.advanceRup certDb 62819 [(55959,19), (49098,82), (55923,115), (47142,35), (44209,67), (1126,107), (1181,51), (42091,512)] (by decide +kernel)
private theorem r62820 : OptReplay.Span certDb 62820 62821 :=
  OptReplay.advanceRup certDb 62820 [(5009,267), (56112,347), (7278,14), (7333,94), (46560,512)] (by decide +kernel)
private theorem r62821 : OptReplay.Span certDb 62821 62822 :=
  OptReplay.advanceRup certDb 62821 [(62589,290), (62820,339), (21378,384), (27317,451), (7502,448), (22389,507), (7278,14), (46560,95), (7333,346), (56705,307), (612,315), (25780,299), (4373,363), (20188,283), (62437,376), (59693,336), (61907,512)] (by decide +kernel)
private theorem r62822 : OptReplay.Span certDb 62822 62823 :=
  OptReplay.advanceRup certDb 62822 [(27317,451), (7502,448), (62589,290), (22389,507), (41460,395), (7518,352), (62818,257), (41299,262), (21378,384), (739,271), (56435,286), (56512,441), (278,465), (4756,351), (62820,339), (62821,266), (733,299), (55991,371), (56850,363), (23563,315), (22751,307), (62592,424), (34023,433), (21379,304), (47499,489), (50087,377), (50195,264), (29598,512)] (by decide +kernel)
private theorem r62823 : OptReplay.Span certDb 62823 62824 :=
  OptReplay.advanceRup certDb 62823 [(739,271), (56435,286), (62820,350), (4756,512)] (by decide +kernel)
private theorem r62824 : OptReplay.Span certDb 62824 62825 :=
  OptReplay.advanceRup certDb 62824 [(58652,3), (62266,123), (7267,6), (7345,126), (40003,23), (34721,103), (7286,18), (7336,98), (56412,512)] (by decide +kernel)
private theorem r62825 : OptReplay.Span certDb 62825 62826 :=
  OptReplay.advanceRup certDb 62825 [(62589,290), (56369,379), (62824,74), (1120,107), (1178,83), (1189,51), (57259,35), (56748,123), (7345,126), (7329,114), (50041,19), (7286,22), (60610,95), (55961,7), (48139,119), (56330,38), (7333,350), (7267,2), (56332,71), (589,327), (37808,67), (7319,512)] (by decide +kernel)
private theorem r62826 : OptReplay.Span certDb 62826 62827 :=
  OptReplay.advanceRup certDb 62826 [(7459,286), (58652,3), (7280,26), (62266,123), (7267,6), (45746,71), (58791,15), (7278,270), (592,351), (23657,319), (7333,94), (56039,103), (7336,98), (58906,30), (56110,59), (55989,63), (7315,512)] (by decide +kernel)
private theorem r62827 : OptReplay.Span certDb 62827 62828 :=
  OptReplay.advanceRup certDb 62827 [(1254,476), (99,499), (56097,403), (1120,107), (1178,83), (1189,51), (57259,35), (56748,123), (7329,114), (50041,19), (1233,404), (41778,469), (20106,508), (29,413), (60410,437), (41578,445), (18151,26), (32778,59), (56142,411), (1245,442), (2342,419), (49455,512)] (by decide +kernel)
private theorem r62828 : OptReplay.Span certDb 62828 62829 :=
  OptReplay.advanceRup certDb 62828 [(62589,290), (5009,267), (646,307), (56112,347), (23347,315), (62823,263), (48329,371), (62825,274), (62826,282), (37958,512)] (by decide +kernel)
private theorem r62829 : OptReplay.Span certDb 62829 62830 :=
  OptReplay.advanceRup certDb 62829 [(7280,26), (58652,3), (739,271), (58832,366), (56435,286), (61633,319), (7278,14), (4216,335), (4965,311), (4756,351), (46560,95), (62441,103), (7333,346), (7336,98), (56705,307), (612,315), (25780,299), (38061,51), (56110,59), (54493,6), (45028,63), (7315,512)] (by decide +kernel)
private theorem r62830 : OptReplay.Span certDb 62830 62831 :=
  OptReplay.advanceRup certDb 62830 [(46560,95), (62441,103), (25129,55), (7333,350), (56697,62), (7336,98), (54015,311), (583,335), (45028,50), (38061,512)] (by decide +kernel)
private theorem r62831 : OptReplay.Span certDb 62831 62832 :=
  OptReplay.advanceRup certDb 62831 [(58652,3), (62589,290), (62829,263), (7267,6), (7459,286), (7280,26), (62826,282), (48339,299), (38427,307), (62830,15), (7278,270), (592,351), (39070,335), (23657,319), (38459,311), (7333,94), (56039,103), (7336,98), (38061,51), (56110,59), (45028,63), (7315,512)] (by decide +kernel)
private theorem r62832 : OptReplay.Span certDb 62832 62833 :=
  OptReplay.advanceRup certDb 62832 [(58652,3), (62589,290), (62829,263), (7267,6), (45746,71), (7459,286), (7451,274), (62831,314), (32331,299), (708,307), (712,283), (62830,15), (7278,270), (592,351), (39070,335), (38459,311), (7333,94), (56039,103), (7336,98), (58906,30), (38061,51), (7014,47), (13981,512)] (by decide +kernel)
private theorem r62833 : OptReplay.Span certDb 62833 62834 :=
  OptReplay.advanceRup certDb 62833 [(56039,95), (49480,23), (55956,39), (46573,55), (49955,118), (56089,47), (56058,78), (1234,150), (57877,111), (34910,50), (34365,98), (38061,512)] (by decide +kernel)
private theorem r62834 : OptReplay.Span certDb 62834 62835 :=
  OptReplay.advanceRup certDb 62834 [(62266,123), (7280,26), (58652,3), (62589,290), (62829,263), (7459,286), (7267,6), (45746,71), (62832,346), (50525,371), (56705,307), (612,315), (25780,299), (4373,363), (20188,283), (38484,127), (58791,15), (7278,270), (39070,335), (38459,311), (62833,103), (7336,98), (58906,30), (56412,19), (38632,107), (38061,51), (42337,83), (56110,59), (58500,118), (54498,512)] (by decide +kernel)
private theorem r62835 : OptReplay.Span certDb 62835 62836 :=
  OptReplay.advanceRup certDb 62835 [(7312,50), (1206,59), (56620,19), (7315,62), (13959,30), (55989,512)] (by decide +kernel)
private theorem r62836 : OptReplay.Span certDb 62836 62837 :=
  OptReplay.advanceRup certDb 62836 [(56039,7), (41374,39), (46575,63), (59701,98), (7315,58), (56110,512)] (by decide +kernel)
private theorem r62837 : OptReplay.Span certDb 62837 62838 :=
  OptReplay.advanceRup certDb 62837 [(7280,26), (58832,366), (56435,286), (61633,319), (4216,335), (4965,311), (4756,351), (7333,94), (62835,54), (62836,103), (7336,98), (38061,51), (56110,59), (13981,46), (7315,62), (1200,512)] (by decide +kernel)
private theorem r62838 : OptReplay.Span certDb 62838 62839 :=
  OptReplay.advanceRup certDb 62838 [(56039,95), (7333,350), (54015,311), (583,335), (62833,512)] (by decide +kernel)
private theorem r62839 : OptReplay.Span certDb 62839 62840 :=
  OptReplay.advanceRup certDb 62839 [(62819,11), (62589,290), (22389,507), (37976,466), (99,499), (25190,475), (62827,75), (58652,3), (7280,26), (62266,123), (62828,339), (62834,266), (733,299), (55991,371), (51597,347), (56850,363), (23563,315), (56463,283), (22751,307), (62837,263), (7459,286), (7267,6), (45746,71), (38484,127), (62838,103), (7336,98), (13940,30), (56412,19), (38061,51), (42337,83), (56110,59), (1225,23), (16551,326), (37982,319), (46590,335), (32561,311), (7315,62), (45028,512)] (by decide +kernel)
private theorem r62840 : OptReplay.Span certDb 62840 62841 :=
  OptReplay.advanceRup certDb 62840 [(27317,451), (7502,448), (62589,290), (22389,507), (37976,466), (56097,403), (62819,11), (62839,483), (62768,457), (62822,512)] (by decide +kernel)
private theorem r62841 : OptReplay.Span certDb 62841 62842 :=
  OptReplay.advanceRup certDb 62841 [(1074,59), (1072,83), (52202,67), (1066,107), (21828,51), (1067,27), (27478,512)] (by decide +kernel)
private theorem r62842 : OptReplay.Span certDb 62842 62843 :=
  OptReplay.advanceRup certDb 62842 [(55927,3), (1206,59), (7057,27), (1095,115), (57186,67), (58757,62), (7342,118), (7319,70), (41471,512)] (by decide +kernel)
private theorem r62843 : OptReplay.Span certDb 62843 62844 :=
  OptReplay.advanceRup certDb 62843 [(27317,451), (7502,448), (26481,401), (59026,11), (7278,14), (50477,126), (46560,95), (1252,212), (47012,149), (48823,143), (56369,379), (7470,272), (716,305), (34902,425), (41271,176), (7488,296), (443,377), (4109,369), (62443,329), (5058,337), (25293,281), (40113,265), (7360,136), (62842,51), (7312,54), (45736,70), (56006,39), (53877,255), (59699,23), (7443,248), (46790,201), (1234,150), (61218,192), (7416,206), (54590,185), (57301,159), (62671,199), (41279,230), (41281,144), (33742,239), (52879,512)] (by decide +kernel)
private theorem r62844 : OptReplay.Span certDb 62844 62845 :=
  OptReplay.advanceRup certDb 62844 [(59026,11), (739,271), (7278,14), (646,307), (59022,7), (50255,47), (23347,315), (48329,371), (647,299), (62441,103), (7336,98), (56435,286), (4756,351), (4965,311), (58832,366), (4216,335), (61633,319), (3751,375), (681,327), (41460,395), (21380,418), (22389,507), (21382,410), (7518,352), (27317,451), (7502,448), (62589,290), (2057,403), (62481,257), (21378,384), (56512,441), (62841,123), (62843,274), (4384,363), (37958,283), (62437,376), (50087,305), (443,297), (21379,432), (7488,424), (34023,512)] (by decide +kernel)
private theorem r62845 : OptReplay.Span certDb 62845 62846 :=
  OptReplay.advanceRup certDb 62845 [(1074,59), (52202,67), (27817,115), (7315,62), (7319,70), (7342,118), (41471,512)] (by decide +kernel)
private theorem r62846 : OptReplay.Span certDb 62846 62847 :=
  OptReplay.advanceRup certDb 62846 [(27317,451), (34958,475), (62844,512)] (by decide +kernel)
private theorem r62847 : OptReplay.Span certDb 62847 62848 :=
  OptReplay.advanceRup certDb 62847 [(1248,460), (27307,27), (23437,115), (34542,445), (62000,443), (1263,500), (48926,388), (48928,512)] (by decide +kernel)
private theorem r62848 : OptReplay.Span certDb 62848 62849 :=
  OptReplay.advanceRup certDb 62848 [(681,327), (58832,366), (3751,375), (61633,319), (59026,11), (739,271), (7278,14), (59022,7), (50255,47), (62845,123), (56435,286), (4965,311), (50477,126), (62441,103), (7336,98), (55927,3), (4756,351), (4216,335), (41460,395), (21380,418), (22389,507), (21382,410), (7518,352), (62589,290), (27317,451), (56369,379), (62842,51), (7312,54), (45736,70), (58757,62), (41471,119), (7342,114), (50212,403), (62481,257), (62843,385), (21378,512)] (by decide +kernel)
private theorem r62849 : OptReplay.Span certDb 62849 62850 :=
  OptReplay.advanceRup certDb 62849 [(27317,451), (7502,448), (22389,507), (37976,466), (62792,457), (62846,499), (59026,11), (739,271), (7278,14), (681,327), (56435,286), (4965,311), (646,307), (50477,126), (55984,31), (56020,111), (23347,315), (48329,371), (647,299), (62441,103), (7336,98), (43593,18), (58832,366), (4216,335), (61633,319), (3751,375), (62847,59), (62848,274), (7315,62), (4384,363), (6316,79), (37031,119), (7342,114), (37129,67), (36817,107), (16620,512)] (by decide +kernel)
private theorem r62850 : OptReplay.Span certDb 62850 62851 :=
  OptReplay.advanceRup certDb 62850 [(681,327), (58832,366), (3751,375), (61633,319), (23347,315), (48329,371), (59026,11), (739,271), (7278,14), (646,307), (59022,7), (50255,47), (62845,123), (27317,451), (7502,448), (22389,507), (37976,466), (62792,457), (647,299), (62441,103), (7336,98), (56435,286), (4756,351), (4965,311), (4216,335), (7518,352), (41460,395), (62589,290), (62846,499), (62849,474), (45022,403), (26607,443), (62462,257), (21378,384), (56512,441), (62843,274), (4384,363), (37958,283), (62437,376), (50087,305), (45761,369), (31574,512)] (by decide +kernel)
private theorem r62851 : OptReplay.Span certDb 62851 62852 :=
  OptReplay.advanceRup certDb 62851 [(59026,11), (739,271), (7278,14), (62441,103), (7336,98), (43593,18), (58832,366), (61633,319), (3751,375), (681,327), (646,307), (23347,315), (59022,7), (48329,371), (50255,47), (62850,74), (1158,67), (32485,115), (56442,59), (7319,70), (7342,118), (7315,62), (41471,512)] (by decide +kernel)
private theorem r62852 : OptReplay.Span certDb 62852 62853 :=
  OptReplay.advanceRup certDb 62852 [(7451,274), (41460,395), (21380,418), (22389,507), (21382,410), (7518,352), (27317,451), (7502,448), (62589,290), (37976,466), (2057,403), (2035,443), (34958,475), (62768,457), (62462,257), (21378,384), (56512,441), (62475,376), (50087,305), (25226,345), (45761,369), (443,297), (444,281), (33560,329), (62455,424), (34023,433), (21379,306), (44744,473), (47499,489), (41787,378), (34937,512)] (by decide +kernel)
private theorem r62853 : OptReplay.Span certDb 62853 62854 :=
  OptReplay.advanceRup certDb 62853 [(62441,103), (7336,98), (38485,83), (37129,67), (36817,107), (1095,51), (16620,362), (54494,298), (528,512)] (by decide +kernel)
private theorem r62854 : OptReplay.Span certDb 62854 62855 :=
  OptReplay.advanceRup certDb 62854 [(50477,126), (55984,31), (56020,111), (7451,274), (62441,103), (7336,98), (55927,3), (62589,290), (6316,79), (37031,119), (62853,115), (7342,370), (24110,378), (43511,363), (23448,50), (43000,123), (7057,27), (57186,67), (50532,107), (16620,512)] (by decide +kernel)
private theorem r62855 : OptReplay.Span certDb 62855 62856 :=
  OptReplay.advanceRup certDb 62855 [(7451,274), (59026,11), (739,271), (7278,14), (62441,103), (7336,98), (55927,3), (56435,286), (4965,311), (58832,366), (4216,335), (61633,319), (3751,375), (681,327), (62589,290), (59022,7), (50477,126), (50255,47), (56020,111), (55984,31), (62854,63), (7315,314), (533,363), (32331,299), (26703,378), (13981,50), (43000,123), (7057,27), (57186,67), (50532,107), (52169,118), (16620,78), (44883,512)] (by decide +kernel)
private theorem r62856 : OptReplay.Span certDb 62856 62857 :=
  OptReplay.advanceRup certDb 62856 [(52202,67), (21828,51), (54493,6), (24548,512)] (by decide +kernel)
private theorem r62857 : OptReplay.Span certDb 62857 62858 :=
  OptReplay.advanceRup certDb 62857 [(62441,103), (7336,98), (55927,3), (58273,126), (54493,50), (56020,111), (6316,79), (7057,27), (57186,67), (50532,107), (16620,512)] (by decide +kernel)
private theorem r62858 : OptReplay.Span certDb 62858 62859 :=
  OptReplay.advanceRup certDb 62858 [(7451,274), (59026,11), (739,271), (7278,14), (62441,103), (7336,98), (55927,3), (56435,286), (4965,311), (58832,366), (4216,335), (61633,319), (681,327), (62589,290), (62855,306), (671,299), (56705,347), (24265,363), (708,315), (7315,62), (62856,123), (62857,6), (45746,71), (60595,47), (7319,66), (13981,50), (45702,512)] (by decide +kernel)
private theorem r62859 : OptReplay.Span certDb 62859 62860 :=
  OptReplay.advanceRup certDb 62859 [(7451,274), (59026,11), (739,271), (7278,14), (62441,103), (7336,98), (55927,3), (56435,286), (4965,311), (58832,366), (4216,335), (3751,375), (681,327), (62589,290), (62858,58), (1161,67), (1206,51), (1124,107), (23437,115), (52197,83), (7319,70), (24548,7), (37347,111), (56099,31), (50255,47), (54493,298), (723,307), (528,363), (32346,118), (62854,63), (16620,78), (44883,512)] (by decide +kernel)
private theorem r62860 : OptReplay.Span certDb 62860 62861 :=
  OptReplay.advanceRup certDb 62860 [(27317,451), (7502,448), (62589,290), (62768,457), (7451,274), (7518,352), (41460,395), (62481,257), (21378,384), (56512,441), (62475,376), (50087,305), (25226,345), (45761,369), (443,297), (444,281), (33560,329), (21379,432), (62455,424), (34023,512)] (by decide +kernel)
private theorem r62861 : OptReplay.Span certDb 62861 62862 :=
  OptReplay.advanceRup certDb 62861 [(21378,384), (7451,274), (7518,352), (41460,395), (27317,451), (7502,448), (62589,290), (22389,507), (7315,62), (41471,119), (7342,370), (32346,299), (56795,283), (24110,378), (43511,363), (62437,376), (59693,336), (61907,512)] (by decide +kernel)
private theorem r62862 : OptReplay.Span certDb 62862 62863 :=
  OptReplay.advanceRup certDb 62862 [(46560,95), (53877,255), (46556,126), (38699,39), (57112,54), (59699,23), (56099,31), (37347,111), (27317,451), (7502,448), (62589,290), (62768,457), (62441,103), (7518,352), (62860,474), (26607,443), (62462,257), (21378,384), (56512,441), (278,465), (62861,314), (32331,299), (57670,371), (62592,424), (7342,118), (34023,433), (56933,199), (6563,63), (44883,79), (21379,304), (7409,192), (53910,167), (33588,247), (50087,377), (39202,369), (41267,230), (7439,240), (7425,222), (7443,248), (42065,239), (43276,512)] (by decide +kernel)
private theorem r62863 : OptReplay.Span certDb 62863 62864 :=
  OptReplay.advanceRup certDb 62863 [(59026,11), (62589,290), (22389,507), (37976,466), (739,271), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (7278,14), (4216,335), (4965,311), (62441,103), (7336,98), (43593,18), (62851,339), (7451,274), (62859,74), (37905,83), (1158,67), (1189,51), (32485,115), (59233,403), (56442,59), (7319,70), (24548,7), (46556,126), (38699,39), (50255,47), (57112,54), (62862,306), (45759,371), (708,315), (7342,118), (7315,62), (6563,512)] (by decide +kernel)
private theorem r62864 : OptReplay.Span certDb 62864 62865 :=
  OptReplay.advanceRup certDb 62864 [(41460,395), (62480,474), (45022,403), (26607,443), (62457,512)] (by decide +kernel)
private theorem r62865 : OptReplay.Span certDb 62865 62866 :=
  OptReplay.advanceRup certDb 62865 [(45746,71), (7459,286), (4954,327), (23567,375), (39070,335), (23657,319), (38459,311), (7319,66), (7315,62), (45702,51), (52202,123), (45028,298), (7312,54), (62507,512)] (by decide +kernel)
private theorem r62866 : OptReplay.Span certDb 62866 62867 :=
  OptReplay.advanceRup certDb 62866 [(55927,3), (50358,27), (43000,123), (1181,83), (57186,67), (50532,107), (52820,512)] (by decide +kernel)
private theorem r62867 : OptReplay.Span certDb 62867 62868 :=
  OptReplay.advanceRup certDb 62867 [(7459,286), (35316,35), (59026,11), (62865,271), (7278,14), (60595,47), (17282,118), (25129,55), (23486,78), (7312,310), (54569,327), (59027,282), (48339,299), (25700,363), (7488,424), (59029,464), (279,512)] (by decide +kernel)
private theorem r62868 : OptReplay.Span certDb 62868 62869 :=
  OptReplay.advanceRup certDb 62868 [(7518,352), (4697,345), (24287,305), (21379,432), (1248,460), (22389,507), (62589,290), (27317,451), (7502,448), (34914,377), (582,281), (62430,297), (62864,339), (62852,499), (7451,274), (41460,395), (21380,418), (21382,410), (59026,11), (37976,466), (62860,402), (156,443), (50358,27), (50212,115), (1263,500), (50335,388), (48928,444), (48929,59), (52828,477), (57983,485), (1257,98), (55927,3), (43593,18), (7267,6), (62866,51), (62867,314), (32331,299), (612,347), (7488,424), (7516,472), (45449,512)] (by decide +kernel)
private theorem r62869 : OptReplay.Span certDb 62869 62870 :=
  OptReplay.advanceRup certDb 62869 [(27317,451), (7502,448), (62589,290), (22389,507), (45022,403), (26607,443), (62768,457), (62462,512)] (by decide +kernel)
private theorem r62870 : OptReplay.Span certDb 62870 62871 :=
  OptReplay.advanceRup certDb 62870 [(7518,352), (4697,345), (62430,297), (34914,377), (41460,395), (22389,507), (671,299), (56705,347), (24265,363), (708,315), (62793,457), (7488,424), (7516,472), (32466,505), (62458,385), (30569,409), (7528,512)] (by decide +kernel)
private theorem r62871 : OptReplay.Span certDb 62871 62872 :=
  OptReplay.advanceRup certDb 62871 [(7518,352), (1252,212), (47012,149), (62816,42), (62840,90), (27317,451), (7502,448), (62589,290), (22389,507), (37976,466), (62863,263), (41299,256), (34914,377), (582,281), (4697,345), (24287,305), (62430,297), (62864,339), (7451,274), (62869,475), (62870,307), (62868,74), (62860,402), (59233,512)] (by decide +kernel)
private theorem r62872 : OptReplay.Span certDb 62872 62873 :=
  OptReplay.advanceRup certDb 62872 [(61633,319), (32391,19), (34519,59), (7336,102), (46367,15), (51193,66), (7315,62), (46575,55), (45702,51), (7312,512)] (by decide +kernel)
private theorem r62873 : OptReplay.Span certDb 62873 62874 :=
  OptReplay.advanceRup certDb 62873 [(55927,3), (58832,366), (4216,335), (61633,319), (681,327), (59026,11), (43000,123), (1206,59), (7057,27), (57186,67), (50532,107), (7315,62), (7319,70), (62582,103), (56063,79), (28772,111), (16620,512)] (by decide +kernel)
private theorem r62874 : OptReplay.Span certDb 62874 62875 :=
  OptReplay.advanceRup certDb 62874 [(22751,307), (7312,54), (13981,46), (38394,79), (1200,63), (7315,58), (1161,67), (1124,107), (7319,70), (56082,103), (56083,111), (16620,512)] (by decide +kernel)
private theorem r62875 : OptReplay.Span certDb 62875 62876 :=
  OptReplay.advanceRup certDb 62875 [(56435,286), (4965,311), (58832,366), (4216,335), (61633,319), (3751,375), (681,327), (62589,290), (5009,339), (56392,378), (22751,307), (23563,315), (55991,371), (56850,363), (733,299), (62874,50), (1206,59), (1095,115), (62873,14), (7315,62), (7342,118), (62854,46), (6565,512)] (by decide +kernel)
private theorem r62876 : OptReplay.Span certDb 62876 62877 :=
  OptReplay.advanceRup certDb 62876 [(62589,290), (5009,339), (56392,378), (22751,307), (23563,315), (55991,371), (59026,11), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (4965,311), (62872,98), (43593,18), (62875,74), (1158,67), (1189,51), (32485,115), (56442,59), (7319,70), (7312,54), (7342,118), (7315,62), (1200,47), (41471,512)] (by decide +kernel)
private theorem r62877 : OptReplay.Span certDb 62877 62878 :=
  OptReplay.advanceRup certDb 62877 [(1252,212), (47012,149), (62816,42), (62840,90), (27317,451), (7502,448), (62589,290), (7518,352), (62871,266), (733,299), (51597,347), (22751,307), (62876,263), (41299,256), (4697,345), (62869,475), (24287,305), (62430,297), (7516,472), (21379,432), (7488,424), (41431,512)] (by decide +kernel)
private theorem r62878 : OptReplay.Span certDb 62878 62879 :=
  OptReplay.advanceRup certDb 62878 [(1206,59), (1181,83), (7057,27), (1095,115), (57186,67), (7315,62), (39866,118), (7319,70), (41471,512)] (by decide +kernel)
private theorem r62879 : OptReplay.Span certDb 62879 62880 :=
  OptReplay.advanceRup certDb 62879 [(99,499), (27307,27), (23437,115), (62045,83), (62000,443), (1263,500), (54513,395), (57334,469), (33875,508), (1401,437), (38172,413), (18151,512)] (by decide +kernel)
private theorem r62880 : OptReplay.Span certDb 62880 62881 :=
  OptReplay.advanceRup certDb 62880 [(22389,507), (37976,466), (27317,451), (56424,403), (25190,475), (99,499), (35316,35), (59026,11), (1248,460), (62879,59), (7315,62), (41471,119), (7342,114), (23782,27), (22634,501), (59031,443), (45655,410), (1245,444), (56142,477), (23069,469), (19849,512)] (by decide +kernel)
private theorem r62881 : OptReplay.Span certDb 62881 62882 :=
  OptReplay.advanceRup certDb 62881 [(59026,11), (43593,18), (46560,95), (56112,347), (23347,315), (48329,371), (62845,123), (62878,51), (7312,54), (45736,70), (62880,74), (37905,83), (32485,115), (56442,59), (39866,118), (7315,62), (6563,512)] (by decide +kernel)
private theorem r62882 : OptReplay.Span certDb 62882 62883 :=
  OptReplay.advanceRup certDb 62882 [(32485,115), (1263,500), (1245,444), (32392,404), (57698,512)] (by decide +kernel)
private theorem r62883 : OptReplay.Span certDb 62883 62884 :=
  OptReplay.advanceRup certDb 62883 [(59026,11), (43593,18), (99,499), (56442,59), (62882,442), (2342,419), (34672,411), (49462,512)] (by decide +kernel)
private theorem r62884 : OptReplay.Span certDb 62884 62885 :=
  OptReplay.advanceRup certDb 62884 [(22389,507), (37976,466), (27317,451), (56424,403), (25190,475), (59026,11), (739,271), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (7278,14), (4965,311), (62441,103), (7336,98), (62883,75), (62859,338), (646,307), (59022,7), (50477,126), (50255,47), (62881,512)] (by decide +kernel)
private theorem r62885 : OptReplay.Span certDb 62885 62886 :=
  OptReplay.advanceRup certDb 62885 [(59026,11), (34519,59), (7336,102), (62441,15), (7278,270), (4954,327), (23657,319), (38459,311), (7315,62), (34982,71), (46575,55), (7319,66), (7312,50), (45702,512)] (by decide +kernel)
private theorem r62886 : OptReplay.Span certDb 62886 62887 :=
  OptReplay.advanceRup certDb 62886 [(45746,71), (55927,3), (646,307), (7459,286), (4954,327), (23567,375), (38459,311), (7319,66), (45702,51), (52202,123), (37129,115), (7312,54), (7342,118), (56081,127), (43594,282), (7345,378), (37958,275), (23673,512)] (by decide +kernel)
private theorem r62887 : OptReplay.Span certDb 62887 62888 :=
  OptReplay.advanceRup certDb 62887 [(31849,127), (58791,282), (7345,378), (37958,275), (23673,512)] (by decide +kernel)
private theorem r62888 : OptReplay.Span certDb 62888 62889 :=
  OptReplay.advanceRup certDb 62888 [(7459,286), (59026,11), (646,307), (23347,315), (48329,371), (62885,98), (55927,3), (7267,6), (45746,71), (62886,271), (7278,14), (25129,55), (62887,122), (52202,67), (21828,51), (7319,326), (7312,310), (32561,512)] (by decide +kernel)
private theorem r62889 : OptReplay.Span certDb 62889 62890 :=
  OptReplay.advanceRup certDb 62889 [(7459,286), (59026,11), (32391,19), (7336,102), (62441,15), (7278,270), (4954,327), (38459,311), (60527,66), (37808,3), (45702,51), (7267,6), (7312,54), (46573,512)] (by decide +kernel)
private theorem r62890 : OptReplay.Span certDb 62890 62891 :=
  OptReplay.advanceRup certDb 62890 [(45746,71), (55927,3), (7459,286), (4954,327), (23567,375), (39070,335), (38459,311), (7319,66), (45702,51), (52202,123), (37129,115), (7312,54), (56005,39), (46573,103), (62508,512)] (by decide +kernel)
private theorem r62891 : OptReplay.Span certDb 62891 62892 :=
  OptReplay.advanceRup certDb 62891 [(99,499), (1157,83), (45702,51), (52202,123), (1161,59), (37129,115), (6919,27), (1263,500), (46297,418), (2342,443), (45655,410), (1245,444), (56142,477), (45496,421), (20040,437), (57983,485), (20039,512)] (by decide +kernel)
private theorem r62892 : OptReplay.Span certDb 62892 62893 :=
  OptReplay.advanceRup certDb 62892 [(7503,328), (738,265), (29814,345), (5283,273), (7460,392), (7516,472), (62484,385), (37919,465), (14087,512)] (by decide +kernel)
private theorem r62893 : OptReplay.Span certDb 62893 62894 :=
  OptReplay.advanceRup certDb 62893 [(27317,451), (62892,297), (7488,424), (59029,464), (279,512)] (by decide +kernel)
private theorem r62894 : OptReplay.Span certDb 62894 62895 :=
  OptReplay.advanceRup certDb 62894 [(54513,395), (27317,451), (25752,265), (62004,345), (48300,297), (7460,392), (7516,472), (7488,424), (28380,512)] (by decide +kernel)
private theorem r62895 : OptReplay.Span certDb 62895 62896 :=
  OptReplay.advanceRup certDb 62895 [(62884,263), (62888,339), (7451,274), (7459,286), (22389,507), (37976,466), (27317,451), (56424,403), (25190,475), (99,499), (59026,11), (7502,448), (62589,290), (62889,98), (55927,3), (43593,18), (62883,75), (7267,6), (1248,460), (45746,71), (62890,271), (7278,14), (25129,55), (62891,67), (7319,326), (32561,311), (7312,50), (43000,123), (56740,443), (58791,282), (54513,395), (48339,299), (56432,315), (20188,347), (25700,363), (45536,371), (62776,457), (62481,353), (7503,328), (23674,368), (62894,305), (21379,432), (62893,376), (32449,345), (31193,473), (7516,512)] (by decide +kernel)
private theorem r62896 : OptReplay.Span certDb 62896 62897 :=
  OptReplay.advanceRup certDb 62896 [(35316,35), (59026,11), (32391,19), (34519,59), (7336,102), (62441,15), (7278,270), (4954,327), (39070,335), (23657,319), (60527,66), (7315,62), (44496,107), (34982,71), (23547,111), (7279,114), (47481,512)] (by decide +kernel)
private theorem r62897 : OptReplay.Span certDb 62897 62898 :=
  OptReplay.advanceRup certDb 62897 [(22389,507), (37976,466), (27317,451), (56424,403), (25190,475), (59026,11), (62589,290), (62884,263), (41299,256), (7459,286), (62888,339), (62895,306), (671,299), (672,283), (56705,347), (24265,363), (708,315), (62896,98), (55927,3), (62883,75), (7267,6), (1248,460), (45746,71), (62891,67), (7319,326), (4954,271), (46590,335), (32561,311), (7278,14), (60595,47), (58791,122), (13981,50), (21828,512)] (by decide +kernel)
private theorem r62898 : OptReplay.Span certDb 62898 62899 :=
  OptReplay.advanceRup certDb 62898 [(62441,15), (51193,66), (37808,3), (1157,83), (7267,6), (45746,71), (49480,23), (16551,512)] (by decide +kernel)
private theorem r62899 : OptReplay.Span certDb 62899 62900 :=
  OptReplay.advanceRup certDb 62899 [(32391,19), (34519,59), (56328,75), (7336,102), (62441,15), (62898,326), (37982,319), (46590,335), (7315,62), (34982,71), (23547,111), (13987,512)] (by decide +kernel)
private theorem r62900 : OptReplay.Span certDb 62900 62901 :=
  OptReplay.advanceRup certDb 62900 [(47012,149), (738,265), (29814,345), (7360,136), (7516,472), (45706,409), (2836,401), (41431,425), (7369,144), (48931,193), (56687,248), (61218,512)] (by decide +kernel)
private theorem r62901 : OptReplay.Span certDb 62901 62902 :=
  OptReplay.advanceRup certDb 62901 [(21379,432), (41271,176), (62900,297), (7488,424), (279,465), (41431,473), (46431,376), (7516,344), (32449,512)] (by decide +kernel)
private theorem r62902 : OptReplay.Span certDb 62902 62903 :=
  OptReplay.advanceRup certDb 62902 [(35985,377), (62004,345), (48300,297), (49413,401), (7516,472), (7488,424), (30569,409), (243,441), (41431,433), (7546,512)] (by decide +kernel)
private theorem r62903 : OptReplay.Span certDb 62903 62904 :=
  OptReplay.advanceRup certDb 62903 [(22389,507), (27317,451), (7502,448), (62902,305), (1248,460), (59026,11), (43593,18), (55927,3), (37976,466), (56424,403), (62589,290), (1206,59), (7057,27), (50532,107), (58037,413), (56713,500), (56740,443), (1236,410), (54513,395), (1245,444), (56142,477), (62481,353), (57698,405), (46127,388), (57983,485), (7503,328), (48752,429), (62901,512)] (by decide +kernel)
private theorem r62904 : OptReplay.Span certDb 62904 62905 :=
  OptReplay.advanceRup certDb 62904 [(22389,507), (37976,466), (27317,451), (62816,42), (1252,212), (47012,149), (48823,143), (62589,290), (7502,448), (62840,90), (59026,11), (35316,35), (62877,482), (99,499), (25190,475), (56424,403), (62897,266), (733,299), (55991,371), (51597,347), (56850,363), (23563,315), (56431,274), (5009,339), (22751,307), (56392,378), (62876,263), (41299,256), (7459,286), (62776,457), (62899,98), (55927,3), (43593,18), (62883,75), (7267,6), (1248,460), (45746,71), (62890,271), (62891,67), (7319,326), (37982,319), (46590,335), (32561,311), (62903,51), (45028,63), (7315,58), (1074,123), (62879,512)] (by decide +kernel)
private theorem r62905 : OptReplay.Span certDb 62905 62906 :=
  OptReplay.advanceRup certDb 62905 [(1206,59), (56709,107), (21828,123), (56620,19), (7315,62), (23547,111), (25084,119), (16569,512)] (by decide +kernel)
private theorem r62906 : OptReplay.Span certDb 62906 62907 :=
  OptReplay.advanceRup certDb 62906 [(1257,484), (37495,389), (22389,507), (37976,466), (56097,403), (1233,404), (37377,501), (56050,397), (181,413), (180,437), (7336,102), (52759,66), (37808,3), (41778,469), (7518,352), (62787,257), (21382,410), (62798,457), (1254,476), (62639,498), (23690,421), (2035,443), (41766,509), (62623,512)] (by decide +kernel)
private theorem r62907 : OptReplay.Span certDb 62907 62908 :=
  OptReplay.advanceRup certDb 62907 [(25186,499), (26607,443), (62659,512)] (by decide +kernel)
private theorem r62908 : OptReplay.Span certDb 62908 62909 :=
  OptReplay.advanceRup certDb 62908 [(22389,507), (37976,466), (56097,403), (62819,11), (46560,15), (7278,266), (673,299), (62798,457), (62907,475), (41460,395), (21380,418), (674,283), (32584,371), (61633,319), (3751,375), (1257,484), (7336,102), (56039,7), (48310,22), (41374,39), (62905,51), (13971,118), (25084,63), (6510,71), (40102,79), (33494,31), (1089,55), (7315,58), (1074,123), (1124,107), (23629,83), (7329,114), (55955,19), (50077,453), (1233,404), (62663,75), (41778,469), (1248,460), (20282,445), (62906,512)] (by decide +kernel)
private theorem r62909 : OptReplay.Span certDb 62909 62910 :=
  OptReplay.advanceRup certDb 62909 [(22389,507), (37976,466), (56097,403), (62819,11), (46560,15), (7278,266), (673,299), (62798,457), (21382,410), (62907,475), (1254,476), (62639,498), (2035,443), (62908,98), (46260,35), (56412,19), (42337,83), (27854,59), (24218,501), (23222,75), (57035,444), (1248,460), (20104,512)] (by decide +kernel)
private theorem r62910 : OptReplay.Span certDb 62910 62911 :=
  OptReplay.advanceRup certDb 62910 [(29814,345), (5283,273), (7516,472), (7470,400), (244,417), (58363,425), (59409,497), (2836,433), (7550,512)] (by decide +kernel)
private theorem r62911 : OptReplay.Span certDb 62911 62912 :=
  OptReplay.advanceRup certDb 62911 [(25226,377), (56321,273), (49413,401), (7470,512)] (by decide +kernel)
private theorem r62912 : OptReplay.Span certDb 62912 62913 :=
  OptReplay.advanceRup certDb 62912 [(23674,368), (62910,297), (7488,424), (62911,345), (7516,472), (58363,401), (244,417), (41431,433), (7470,272), (7550,496), (62025,377), (20030,512)] (by decide +kernel)
private theorem r62913 : OptReplay.Span certDb 62913 62914 :=
  OptReplay.advanceRup certDb 62913 [(58889,169), (7390,172), (959,205), (962,181), (1249,206), (8894,174), (40422,167), (42463,165), (1240,512)] (by decide +kernel)
private theorem r62914 : OptReplay.Span certDb 62914 62915 :=
  OptReplay.advanceRup certDb 62914 [(48310,22), (1089,55), (40102,79), (46560,15), (56039,7), (25084,63), (41374,39), (7503,328), (48823,143), (443,377), (738,265), (661,337), (29814,345), (48300,305), (5283,273), (62670,150), (7360,136), (41271,176), (7470,400), (62678,199), (58363,425), (7409,192), (50131,248), (62913,254), (52059,175), (49275,206), (40537,191), (35462,158), (62672,230), (890,512)] (by decide +kernel)
private theorem r62915 : OptReplay.Span certDb 62915 62916 :=
  OptReplay.advanceRup certDb 62915 [(22389,507), (37976,466), (56097,403), (7503,328), (62912,449), (23674,368), (1254,476), (7333,94), (46560,15), (1252,212), (47012,149), (7336,102), (56039,7), (48310,22), (41374,39), (62905,51), (13971,118), (25084,63), (40102,79), (7315,58), (62473,429), (56300,19), (1233,404), (41778,469), (55947,389), (62914,297), (7488,424), (56755,401), (7470,272), (716,305), (662,337), (62025,377), (41271,176), (62619,150), (62680,255), (7443,248), (50330,209), (13995,196), (957,205), (53574,141), (36811,229), (47538,189), (927,221), (7366,156), (59943,245), (54991,512)] (by decide +kernel)
private theorem r62916 : OptReplay.Span certDb 62916 62917 :=
  OptReplay.advanceRup certDb 62916 [(62816,42), (62819,11), (22389,507), (37976,466), (56097,403), (62904,322), (36525,315), (645,339), (527,363), (607,347), (739,271), (32175,303), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (4965,311), (4756,351), (7333,94), (46560,15), (7278,266), (673,299), (32584,371), (5146,291), (62640,275), (62798,457), (62909,482), (99,499), (25190,475), (62827,75), (62669,256), (62661,353), (7503,328), (62912,449), (7566,488), (62915,98), (56412,19), (38632,107), (42337,83), (27854,59), (7286,22), (7315,62), (1114,111), (41797,119), (16569,512)] (by decide +kernel)
private theorem r62917 : OptReplay.Span certDb 62917 62918 :=
  OptReplay.advanceRup certDb 62917 [(7518,352), (41460,395), (645,339), (22389,507), (37976,466), (62465,456), (4043,371), (62777,298), (44869,512)] (by decide +kernel)
private theorem r62918 : OptReplay.Span certDb 62918 62919 :=
  OptReplay.advanceRup certDb 62918 [(56754,307), (22389,507), (7518,352), (62917,291), (62640,275), (62782,457), (62661,512)] (by decide +kernel)
private theorem r62919 : OptReplay.Span certDb 62919 62920 :=
  OptReplay.advanceRup certDb 62919 [(58652,3), (7267,6), (56754,307), (7459,286), (36525,315), (645,339), (607,347), (4043,371), (25203,274), (44869,299), (5242,283), (62830,15), (7278,270), (592,351), (23657,319), (38459,311), (7333,94), (62835,54), (56039,103), (38304,39), (43594,119), (7336,98), (13940,30), (54717,79), (56412,19), (42337,83), (27854,59), (56700,63), (58916,512)] (by decide +kernel)
private theorem r62920 : OptReplay.Span certDb 62920 62921 :=
  OptReplay.advanceRup certDb 62920 [(62819,11), (22389,507), (37976,466), (56097,403), (62918,482), (99,499), (25190,475), (62827,75), (62266,123), (62919,291), (62640,275), (7450,298), (62824,378), (37925,512)] (by decide +kernel)
private theorem r62921 : OptReplay.Span certDb 62921 62922 :=
  OptReplay.advanceRup certDb 62921 [(56039,95), (49480,23), (56089,47), (7333,350), (7286,18), (54015,311), (583,335), (56620,51), (13981,512)] (by decide +kernel)
private theorem r62922 : OptReplay.Span certDb 62922 62923 :=
  OptReplay.advanceRup certDb 62922 [(62904,322), (36525,315), (645,339), (527,363), (607,347), (22389,507), (37976,466), (62816,42), (56097,403), (62916,263), (41299,256), (62920,266), (673,299), (674,283), (5146,291), (25126,378), (28708,306), (62640,275), (62787,353), (7518,482), (99,499), (25190,475), (62827,75), (58652,3), (62266,123), (7267,6), (62921,103), (7336,98), (52850,30), (56412,19), (1225,23), (7286,512)] (by decide +kernel)
private theorem r62923 : OptReplay.Span certDb 62923 62924 :=
  OptReplay.advanceRup certDb 62923 [(56754,307), (645,339), (607,347), (22389,507), (37976,466), (62584,456), (4043,371), (25203,274), (44869,299), (7512,378), (5242,283), (62774,512)] (by decide +kernel)
private theorem r62924 : OptReplay.Span certDb 62924 62925 :=
  OptReplay.advanceRup certDb 62924 [(7345,126), (645,339), (607,347), (1206,59), (1181,83), (7057,27), (1095,115), (57186,67), (20053,38), (16626,118), (56041,512)] (by decide +kernel)
private theorem r62925 : OptReplay.Span certDb 62925 62926 :=
  OptReplay.advanceRup certDb 62925 [(59026,11), (7278,14), (46560,95), (7450,298), (37925,379), (56754,307), (7481,370), (62640,275), (41460,395), (21380,418), (22389,507), (21382,410), (527,363), (37976,466), (62782,457), (62639,498), (2035,443), (62841,123), (7345,126), (56020,111), (62924,51), (7312,54), (56006,39), (59699,23), (13950,114), (57830,27), (48924,512)] (by decide +kernel)
private theorem r62926 : OptReplay.Span certDb 62926 62927 :=
  OptReplay.advanceRup certDb 62926 [(59026,11), (43593,18), (7278,14), (62441,103), (62640,275), (41460,395), (21380,418), (22389,507), (21382,410), (36525,315), (527,363), (62925,402), (100,499), (50212,115), (62847,59), (32568,7), (7315,62), (58273,126), (21520,39), (19062,23), (56020,111), (13950,512)] (by decide +kernel)
private theorem r62927 : OptReplay.Span certDb 62927 62928 :=
  OptReplay.advanceRup certDb 62927 [(46560,95), (35316,35), (37905,83), (1158,67), (32485,115), (56748,123), (56442,59), (16626,118), (13973,38), (1090,512)] (by decide +kernel)
private theorem r62928 : OptReplay.Span certDb 62928 62929 :=
  OptReplay.advanceRup certDb 62928 [(7450,298), (37925,379), (62640,275), (56754,307), (59026,11), (36525,315), (645,339), (527,363), (607,347), (22389,507), (739,271), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (7278,14), (4965,311), (4756,351), (62441,103), (7336,98), (43593,18), (62927,75), (62926,474), (45022,403), (25186,499), (26607,443), (34928,115), (32568,7), (58273,126), (56020,111), (13950,22), (59699,38), (48162,63), (56006,55), (7315,58), (7312,50), (1206,512)] (by decide +kernel)
private theorem r62929 : OptReplay.Span certDb 62929 62930 :=
  OptReplay.advanceRup certDb 62929 [(45746,71), (56005,39), (56081,127), (25129,15), (46573,103), (7345,122), (7278,270), (52202,67), (23657,319), (13973,94), (7315,62), (49956,23), (55989,31), (1200,47), (6526,119), (56730,79), (57390,110), (57402,206), (58677,512)] (by decide +kernel)
private theorem r62930 : OptReplay.Span certDb 62930 62931 :=
  OptReplay.advanceRup certDb 62930 [(457,375), (38459,271), (7278,14), (32568,512)] (by decide +kernel)
private theorem r62931 : OptReplay.Span certDb 62931 62932 :=
  OptReplay.advanceRup certDb 62931 [(56754,307), (59026,11), (36525,315), (527,363), (607,347), (22389,507), (37976,466), (41460,395), (7518,352), (21382,410), (21380,418), (62923,291), (62640,275), (7450,298), (37925,379), (62928,263), (41299,256), (7459,286), (62918,402), (34914,377), (4697,345), (100,499), (156,443), (18296,475), (50358,27), (59233,75), (50212,115), (7524,504), (24287,305), (62430,297), (7516,472), (1248,460), (1263,500), (56131,441), (62,465), (21379,432), (50335,388), (14116,488), (45741,384), (48928,444), (33530,449), (48929,59), (60140,397), (48930,98), (55927,3), (62866,51), (7267,6), (62930,311), (7312,54), (32567,327), (62929,512)] (by decide +kernel)
private theorem r62932 : OptReplay.Span certDb 62932 62933 :=
  OptReplay.advanceRup certDb 62932 [(55927,3), (46560,95), (61633,319), (58273,126), (54493,50), (1206,59), (1181,83), (1095,115), (7315,62), (39866,118), (6563,55), (31328,512)] (by decide +kernel)
private theorem r62933 : OptReplay.Span certDb 62933 62934 :=
  OptReplay.advanceRup certDb 62933 [(7503,328), (26472,288), (17288,369), (52041,297), (714,305), (7522,496), (7488,424), (21379,432), (56509,512)] (by decide +kernel)
private theorem r62934 : OptReplay.Span certDb 62934 62935 :=
  OptReplay.advanceRup certDb 62934 [(607,347), (645,339), (4043,371), (7512,378), (44869,299), (25203,274), (56754,307), (22389,507), (37976,466), (21378,384), (62933,352), (62465,456), (62762,433), (62770,449), (21379,304), (62428,376), (50087,512)] (by decide +kernel)
private theorem r62935 : OptReplay.Span certDb 62935 62936 :=
  OptReplay.advanceRup certDb 62935 [(62902,305), (62901,512)] (by decide +kernel)
private theorem r62936 : OptReplay.Span certDb 62936 62937 :=
  OptReplay.advanceRup certDb 62936 [(41271,176), (52880,238), (34317,136), (35116,217), (6202,161), (6200,169), (5826,167), (814,247), (14039,440), (17519,173), (166,425), (7390,512)] (by decide +kernel)
private theorem r62937 : OptReplay.Span certDb 62937 62938 :=
  OptReplay.advanceRup certDb 62937 [(47012,149), (25203,274), (58506,401), (7369,144), (607,347), (645,339), (4043,371), (7512,378), (44869,299), (56754,307), (36525,315), (527,363), (22389,507), (37976,466), (62465,353), (7503,328), (57718,281), (62935,449), (7566,488), (62936,304), (25752,265), (48300,297), (7460,392), (7488,424), (168,512)] (by decide +kernel)
private theorem r62938 : OptReplay.Span certDb 62938 62939 :=
  OptReplay.advanceRup certDb 62938 [(25203,274), (5242,283), (607,347), (645,339), (4043,371), (7512,378), (44869,299), (22389,507), (37976,466), (27317,451), (56424,403), (25190,475), (99,499), (56754,307), (59026,11), (36525,315), (527,363), (1252,212), (47012,149), (48823,143), (739,271), (681,327), (58832,366), (56435,286), (7278,14), (4216,335), (4965,311), (46560,95), (62441,103), (7336,98), (55927,3), (43593,18), (62883,75), (1248,460), (62856,123), (62891,67), (62932,6), (45746,71), (28152,50), (31849,127), (24538,23), (60595,47), (25129,55), (25742,111), (29335,31), (25741,39), (23486,78), (17282,118), (60586,199), (1206,59), (50532,107), (58037,413), (56713,500), (56740,443), (1234,150), (21697,141), (21699,197), (17572,207), (21705,189), (52876,156), (59011,245), (7409,192), (1245,444), (54513,395), (41269,174), (52877,159), (7365,236), (52828,477), (45496,421), (57698,405), (46127,388), (57983,485), (48752,429), (62934,256), (62937,456), (62777,353), (7503,328), (57718,281), (62779,385), (62790,297), (61618,425), (7488,512)] (by decide +kernel)
private theorem r62939 : OptReplay.Span certDb 62939 62940 :=
  OptReplay.advanceRup certDb 62939 [(59026,11), (32391,19), (34519,59), (7336,102), (62441,15), (7278,270), (23657,319), (7315,62), (46575,55), (13959,30), (61697,119), (56700,512)] (by decide +kernel)
private theorem r62940 : OptReplay.Span certDb 62940 62941 :=
  OptReplay.advanceRup certDb 62940 [(58791,122), (25129,55), (21828,51), (7312,512)] (by decide +kernel)
private theorem r62941 : OptReplay.Span certDb 62941 62942 :=
  OptReplay.advanceRup certDb 62941 [(41299,256), (7503,328), (23674,368), (48823,143), (62902,305), (21379,432), (41271,176), (62893,376), (34317,136), (35116,217), (52879,238), (6200,169), (32449,345), (48788,265), (3625,289), (7427,222), (35486,167), (13994,512)] (by decide +kernel)
private theorem r62942 : OptReplay.Span certDb 62942 62943 :=
  OptReplay.advanceRup certDb 62942 [(883,233), (47012,149), (1234,150), (52879,238), (6181,201), (6019,225), (57328,159), (814,247), (7431,230), (7430,228), (1237,156), (36811,197), (899,205), (33700,237), (16721,512)] (by decide +kernel)
private theorem r62943 : OptReplay.Span certDb 62943 62944 :=
  OptReplay.advanceRup certDb 62943 [(41299,256), (4043,371), (44869,299), (56754,307), (36525,315), (645,339), (527,363), (607,347), (22389,507), (37976,466), (1252,212), (62465,353), (62941,449), (7566,488), (62942,177), (41271,304), (25752,265), (48300,297), (7460,392), (7488,424), (168,512)] (by decide +kernel)
private theorem r62944 : OptReplay.Span certDb 62944 62945 :=
  OptReplay.advanceRup certDb 62944 [(5242,283), (22389,507), (37976,466), (27317,451), (62777,353), (7503,328), (57718,281), (62779,385), (62790,297), (61618,425), (7488,512)] (by decide +kernel)
private theorem r62945 : OptReplay.Span certDb 62945 62946 :=
  OptReplay.advanceRup certDb 62945 [(56039,95), (55956,39), (1135,31), (56089,47), (56933,199), (7409,192), (62943,512)] (by decide +kernel)
private theorem r62946 : OptReplay.Span certDb 62946 62947 :=
  OptReplay.advanceRup certDb 62946 [(883,233), (6181,201), (6019,225), (16721,512)] (by decide +kernel)
private theorem r62947 : OptReplay.Span certDb 62947 62948 :=
  OptReplay.advanceRup certDb 62947 [(59026,11), (56754,307), (25203,274), (5242,283), (55927,3), (7267,6), (62940,15), (45746,71), (1248,460), (43593,18), (41299,256), (58506,401), (607,347), (645,339), (4043,371), (7512,378), (44869,299), (22389,507), (37976,466), (27317,451), (56424,403), (36525,315), (527,363), (1252,212), (47012,149), (43000,123), (1206,59), (1181,83), (7057,27), (1095,115), (50532,107), (58037,413), (56713,500), (56740,443), (38484,127), (7315,62), (1236,410), (7342,118), (54513,395), (1245,444), (49956,23), (56142,477), (43594,55), (23919,493), (57698,405), (57866,453), (1234,150), (57983,485), (56370,78), (7369,144), (59023,111), (62944,457), (62465,353), (62945,103), (13940,30), (34831,39), (55989,95), (57749,238), (40757,228), (60586,199), (35889,207), (57972,167), (814,247), (56106,253), (36811,197), (7409,192), (56897,230), (1240,164), (62941,449), (33700,237), (37368,205), (7566,488), (62946,177), (41271,304), (25752,265), (48300,297), (7460,392), (7488,424), (168,512)] (by decide +kernel)
private theorem r62948 : OptReplay.Span certDb 62948 62949 :=
  OptReplay.advanceRup certDb 62948 [(55927,3), (7267,6), (25203,274), (5242,283), (4043,371), (44869,299), (56754,307), (59026,11), (36525,315), (645,339), (62940,15), (7278,270), (592,351), (41989,303), (4954,327), (23567,375), (39070,335), (23657,319), (62947,51), (13981,46), (7312,54), (45028,63), (37852,119), (7315,58), (7342,114), (23437,512)] (by decide +kernel)
private theorem r62949 : OptReplay.Span certDb 62949 62950 :=
  OptReplay.advanceRup certDb 62949 [(27317,451), (62902,305), (21379,432), (62893,376), (62892,297), (32449,345), (7488,424), (7516,472), (45449,512)] (by decide +kernel)
private theorem r62950 : OptReplay.Span certDb 62950 62951 :=
  OptReplay.advanceRup certDb 62950 [(41299,256), (48823,143), (443,377), (738,265), (737,289), (7443,248), (7360,136), (58927,238), (61960,169), (57972,167), (13994,512)] (by decide +kernel)
private theorem r62951 : OptReplay.Span certDb 62951 62952 :=
  OptReplay.advanceRup certDb 62951 [(22389,507), (37976,466), (27317,451), (62816,42), (62904,322), (62922,90), (62931,482), (56424,403), (25190,475), (99,499), (56754,307), (59026,11), (36525,315), (645,339), (527,363), (607,347), (1252,212), (47012,149), (4043,371), (25203,274), (44869,299), (7512,378), (5242,283), (62938,263), (41299,256), (7459,286), (58506,401), (62939,98), (55927,3), (43593,18), (62883,75), (7267,6), (45746,71), (62948,310), (628,335), (719,303), (457,375), (4747,351), (38459,271), (54569,327), (7278,14), (46560,95), (62441,103), (58791,122), (31849,127), (24538,23), (60595,47), (25129,55), (25742,111), (29335,31), (25741,39), (23486,78), (17282,118), (60586,199), (21697,141), (1074,59), (21828,51), (60573,443), (27817,115), (1067,27), (1234,150), (41310,255), (59011,245), (17572,207), (7409,192), (54513,395), (45655,410), (1245,444), (62944,457), (1263,500), (23919,493), (20042,397), (57698,405), (62465,353), (7369,144), (7503,328), (23674,368), (62949,449), (7566,488), (62950,297), (7488,424), (23533,497), (168,393), (7460,264), (7359,136), (53742,241), (48788,377), (48895,176), (35116,217), (56581,337), (14081,512)] (by decide +kernel)
private theorem r62952 : OptReplay.Span certDb 62952 62953 :=
  OptReplay.advanceRup certDb 62952 [(43000,123), (62924,512)] (by decide +kernel)
private theorem r62953 : OptReplay.Span certDb 62953 62954 :=
  OptReplay.advanceRup certDb 62953 [(56754,307), (59026,11), (527,363), (739,271), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (7278,14), (4965,311), (4756,351), (46560,95), (62441,103), (7336,98), (62883,75), (1248,460), (62891,67), (62952,51), (7312,54), (56006,39), (59699,23), (20053,58), (23437,115), (34737,111), (13950,512)] (by decide +kernel)
private theorem r62954 : OptReplay.Span certDb 62954 62955 :=
  OptReplay.advanceRup certDb 62954 [(43000,123), (1206,59), (7345,126), (7315,62), (55965,95), (56231,103), (62952,99), (7336,512)] (by decide +kernel)
private theorem r62955 : OptReplay.Span certDb 62955 62956 :=
  OptReplay.advanceRup certDb 62955 [(34519,59), (7336,102), (7315,62), (46575,512)] (by decide +kernel)
private theorem r62956 : OptReplay.Span certDb 62956 62957 :=
  OptReplay.advanceRup certDb 62956 [(7459,286), (7450,298), (37925,379), (56754,307), (7481,370), (59026,11), (36525,315), (607,347), (7278,270), (592,351), (23567,375), (23657,319), (38459,311), (62954,51), (7312,54), (62955,98), (55927,3), (7267,6), (56081,127), (62929,58), (7345,122), (1074,512)] (by decide +kernel)
private theorem r62957 : OptReplay.Span certDb 62957 62958 :=
  OptReplay.advanceRup certDb 62957 [(62640,275), (56754,307), (7481,370), (7450,298), (37925,379), (62953,263), (35316,35), (59026,11), (607,347), (62956,14), (46560,95), (62441,103), (7336,98), (55927,3), (62883,75), (7267,6), (1248,460), (62891,67), (31849,127), (25129,55), (25741,39), (7345,122), (1074,59), (21828,51), (32564,311), (7312,512)] (by decide +kernel)
private theorem r62958 : OptReplay.Span certDb 62958 62959 :=
  OptReplay.advanceRup certDb 62958 [(62816,42), (62922,90), (59026,11), (62904,322), (527,363), (22389,507), (37976,466), (27317,451), (56754,307), (62931,482), (25190,475), (56424,403), (62951,291), (62640,275), (7450,298), (7481,370), (37925,379), (62953,263), (62957,326), (37982,319), (4954,271), (62510,303), (7278,14), (32565,375), (62441,103), (7336,98), (55927,3), (7267,6), (31849,127), (32568,114), (7345,122), (27817,512)] (by decide +kernel)
private theorem r62959 : OptReplay.Span certDb 62959 62960 :=
  OptReplay.advanceRup certDb 62959 [(32391,19), (34519,59), (7336,102), (7286,22), (7315,62), (56219,39), (52759,66), (41797,119), (45702,51), (13971,512)] (by decide +kernel)
private theorem r62960 : OptReplay.Span certDb 62960 62961 :=
  OptReplay.advanceRup certDb 62960 [(1206,59), (1095,115), (7315,62), (7342,118), (41797,23), (1234,150), (13950,110), (61696,31), (23547,103), (6489,55), (56584,79), (57034,512)] (by decide +kernel)
private theorem r62961 : OptReplay.Span certDb 62961 62962 :=
  OptReplay.advanceRup certDb 62961 [(41778,469), (40120,413), (56014,389), (8885,436), (23455,508), (55978,429), (180,485), (51581,512)] (by decide +kernel)
private theorem r62962 : OptReplay.Span certDb 62962 62963 :=
  OptReplay.advanceRup certDb 62962 [(22389,507), (48823,143), (26481,401), (56512,441), (278,465), (7470,272), (7369,144), (62592,424), (716,305), (358,393), (41271,176), (19378,496), (852,241), (34898,296), (443,377), (4109,369), (5058,337), (40113,265), (7439,246), (7360,136), (58911,174), (35116,217), (52059,255), (14081,512)] (by decide +kernel)
private theorem r62963 : OptReplay.Span certDb 62963 62964 :=
  OptReplay.advanceRup certDb 62963 [(6510,71), (33494,31), (40102,79), (44557,111), (1081,55), (48823,143), (443,377), (4109,369), (21388,408), (7439,246), (31827,497), (58911,174), (41483,231), (40106,206), (45645,191), (54337,167), (45015,188), (57315,158), (33261,236), (7438,244), (1240,164), (5651,512)] (by decide +kernel)
private theorem r62964 : OptReplay.Span certDb 62964 62965 :=
  OptReplay.advanceRup certDb 62964 [(41460,395), (21380,418), (7518,352), (47012,149), (7470,272), (7369,144), (716,305), (41271,176), (852,241), (62963,297), (7488,424), (166,441), (48281,409), (23533,497), (21388,376), (45428,512)] (by decide +kernel)
private theorem r62965 : OptReplay.Span certDb 62965 62966 :=
  OptReplay.advanceRup certDb 62965 [(7342,118), (22389,507), (7518,352), (62787,257), (47012,149), (62961,405), (62962,449), (7566,488), (62964,400), (56755,425), (27696,465), (62592,512)] (by decide +kernel)
private theorem r62966 : OptReplay.Span certDb 62966 62967 :=
  OptReplay.advanceRup certDb 62966 [(957,205), (47538,189), (927,221), (1249,206), (1246,190), (53705,512)] (by decide +kernel)
private theorem r62967 : OptReplay.Span certDb 62967 62968 :=
  OptReplay.advanceRup certDb 62967 [(7470,272), (7369,144), (13995,208), (716,305), (972,177), (41271,512)] (by decide +kernel)
private theorem r62968 : OptReplay.Span certDb 62968 62969 :=
  OptReplay.advanceRup certDb 62968 [(7342,118), (40102,79), (62966,197), (22389,507), (37976,466), (21382,410), (2035,443), (7518,352), (47012,149), (62965,500), (21284,509), (48928,389), (34369,477), (57007,469), (24097,405), (62962,449), (7566,488), (62967,400), (56755,425), (27696,465), (62592,512)] (by decide +kernel)
private theorem r62969 : OptReplay.Span certDb 62969 62970 :=
  OptReplay.advanceRup certDb 62969 [(59026,11), (43593,18), (41460,395), (21380,418), (1252,212), (27307,27), (1161,67), (1124,107), (23629,83), (34528,115), (56442,75), (7342,118), (1248,460), (13981,46), (44557,111), (56089,7), (34845,39), (13950,22), (25084,63), (62968,444), (56080,453), (58096,500), (57696,493), (44151,512)] (by decide +kernel)
private theorem r62970 : OptReplay.Span certDb 62970 62971 :=
  OptReplay.advanceRup certDb 62970 [(32485,75), (57830,27), (48924,512)] (by decide +kernel)
private theorem r62971 : OptReplay.Span certDb 62971 62972 :=
  OptReplay.advanceRup certDb 62971 [(1252,212), (47012,149), (59026,11), (62960,51), (22389,507), (21382,410), (7518,352), (37976,466), (62798,457), (62787,257), (62639,498), (21378,384), (2035,443), (62969,59), (7315,62), (23547,111), (62970,115), (7342,118), (13950,22), (41797,512)] (by decide +kernel)
private theorem r62972 : OptReplay.Span certDb 62972 62973 :=
  OptReplay.advanceRup certDb 62972 [(1252,212), (47012,149), (59026,11), (62960,51), (43593,18), (41460,395), (21380,418), (22389,507), (21382,410), (37976,466), (62971,402), (100,499), (59233,75), (50212,115), (13981,46), (62847,59), (7342,118), (56089,7), (7315,62), (25084,512)] (by decide +kernel)
private theorem r62973 : OptReplay.Span certDb 62973 62974 :=
  OptReplay.advanceRup certDb 62973 [(22389,507), (45022,403), (62907,456), (62798,512)] (by decide +kernel)
private theorem r62974 : OptReplay.Span certDb 62974 62975 :=
  OptReplay.advanceRup certDb 62974 [(852,241), (443,377), (5058,337), (7443,248), (14081,216), (5536,512)] (by decide +kernel)
private theorem r62975 : OptReplay.Span certDb 62975 62976 :=
  OptReplay.advanceRup certDb 62975 [(56761,207), (40106,512)] (by decide +kernel)
private theorem r62976 : OptReplay.Span certDb 62976 62977 :=
  OptReplay.advanceRup certDb 62976 [(1089,55), (49952,39), (1079,111), (40102,79), (54477,30), (7321,70), (6998,95), (50063,174), (54003,255), (62975,247), (41630,191), (7425,222), (57250,244), (42178,166), (49854,207), (58932,512)] (by decide +kernel)
private theorem r62977 : OptReplay.Span certDb 62977 62978 :=
  OptReplay.advanceRup certDb 62977 [(852,241), (4109,369), (62974,254), (7439,246), (760,512)] (by decide +kernel)
private theorem r62978 : OptReplay.Span certDb 62978 62979 :=
  OptReplay.advanceRup certDb 62978 [(23605,174), (54337,167), (44857,191), (5624,207), (1240,164), (1246,188), (1249,204), (6117,512)] (by decide +kernel)
private theorem r62979 : OptReplay.Span certDb 62979 62980 :=
  OptReplay.advanceRup certDb 62979 [(27696,465), (26702,425), (62592,512)] (by decide +kernel)
private theorem r62980 : OptReplay.Span certDb 62980 62981 :=
  OptReplay.advanceRup certDb 62980 [(852,241), (62977,297), (7439,368), (25202,512)] (by decide +kernel)
private theorem r62981 : OptReplay.Span certDb 62981 62982 :=
  OptReplay.advanceRup certDb 62981 [(40120,413), (8885,436), (324,445), (61793,501), (62961,512)] (by decide +kernel)
private theorem r62982 : OptReplay.Span certDb 62982 62983 :=
  OptReplay.advanceRup certDb 62982 [(41797,63), (62976,512)] (by decide +kernel)
private theorem r62983 : OptReplay.Span certDb 62983 62984 :=
  OptReplay.advanceRup certDb 62983 [(1252,212), (47012,149), (62982,23), (1234,150), (13950,110), (7272,70), (44270,63), (41954,127), (56815,39), (56584,79), (23493,55), (46559,95), (37373,230), (62978,247), (62980,512)] (by decide +kernel)
private theorem r62984 : OptReplay.Span certDb 62984 62985 :=
  OptReplay.advanceRup certDb 62984 [(7470,272), (716,305), (41271,176), (59026,11), (1252,212), (47012,149), (27307,27), (23629,83), (56442,75), (1248,460), (13981,46), (62981,405), (7369,144), (62983,6), (49957,23), (1217,39), (37852,55), (58066,78), (1234,150), (13950,110), (57877,512)] (by decide +kernel)
private theorem r62985 : OptReplay.Span certDb 62985 62986 :=
  OptReplay.advanceRup certDb 62985 [(62973,475), (22389,507), (21382,410), (7518,352), (59026,11), (37976,466), (1252,212), (47012,149), (62798,457), (62787,257), (62639,498), (21378,384), (2035,443), (62970,115), (7342,118), (62979,401), (62984,59), (7315,62), (41797,23), (1234,150), (13950,110), (61696,31), (6489,55), (56584,79), (57034,512)] (by decide +kernel)
private theorem r62986 : OptReplay.Span certDb 62986 62987 :=
  OptReplay.advanceRup certDb 62986 [(62973,475), (41460,395), (21380,418), (22389,507), (21382,410), (59026,11), (37976,466), (1252,212), (47012,149), (62959,98), (43593,18), (62960,51), (62972,103), (62985,402), (100,499), (59233,75), (50212,115), (13981,46), (62847,59), (7342,118), (7315,62), (41797,23), (44270,111), (13950,512)] (by decide +kernel)
private theorem r62987 : OptReplay.Span certDb 62987 62988 :=
  OptReplay.advanceRup certDb 62987 [(3751,375), (59026,11), (43000,123), (1189,75), (1095,115), (62932,6), (32568,512)] (by decide +kernel)
private theorem r62988 : OptReplay.Span certDb 62988 62989 :=
  OptReplay.advanceRup certDb 62988 [(4756,351), (4965,311), (4216,335), (61633,319), (3751,375), (59026,11), (22389,507), (37976,466), (41460,395), (21382,410), (21380,418), (62986,14), (62441,103), (7336,98), (55927,3), (43593,18), (62987,51), (62985,402), (59233,75), (50212,115), (54493,6), (32568,512)] (by decide +kernel)
private theorem r62989 : OptReplay.Span certDb 62989 62990 :=
  OptReplay.advanceRup certDb 62989 [(35316,35), (59026,11), (1074,123), (62879,512)] (by decide +kernel)
private theorem r62990 : OptReplay.Span certDb 62990 62991 :=
  OptReplay.advanceRup certDb 62990 [(22389,507), (37976,466), (27317,451), (56424,403), (25190,475), (99,499), (59026,11), (62441,15), (62959,98), (43593,18), (62883,75), (62960,51), (1248,460), (62891,67), (13981,46), (56089,7), (62989,59), (7315,62), (25084,119), (7342,114), (22634,501), (20120,27), (59031,443), (45655,410), (1245,444), (56142,477), (23069,469), (19849,512)] (by decide +kernel)
private theorem r62991 : OptReplay.Span certDb 62991 62992 :=
  OptReplay.advanceRup certDb 62991 [(13981,46), (62989,59), (7315,62), (48540,39), (1200,55), (7299,118), (13973,94), (56319,23), (55989,31), (6531,7), (24854,512)] (by decide +kernel)
private theorem r62992 : OptReplay.Span certDb 62992 62993 :=
  OptReplay.advanceRup certDb 62992 [(62904,322), (62958,266), (5146,291), (62640,275), (674,283), (32584,371), (673,299), (62816,42), (62922,90), (59026,11), (36525,315), (645,339), (527,363), (607,347), (22389,507), (37976,466), (27317,451), (1252,212), (47012,149), (739,271), (681,327), (58832,366), (3751,375), (56435,286), (61633,319), (4216,335), (4965,311), (62988,482), (25190,475), (56424,403), (62990,103), (7336,98), (43593,18), (62883,75), (1248,460), (62891,67), (62991,50), (62960,14), (62987,512)] (by decide +kernel)
private theorem r62993 : OptReplay.Span certDb 62993 62994 :=
  OptReplay.advanceRup certDb 62993 [(59085,2), (50478,106), (56599,395), (57160,512)] (by decide +kernel)
private theorem r62994 : OptReplay.Span certDb 62994 62995 :=
  OptReplay.advanceRup certDb 62994 [(59026,11), (1206,59), (45702,67), (62993,98), (55927,3), (1095,115), (7267,6), (7342,118), (56039,95), (49480,23), (55956,39), (44557,111), (13950,270), (4954,327), (23657,319), (13973,512)] (by decide +kernel)
private theorem r62995 : OptReplay.Span certDb 62995 62996 :=
  OptReplay.advanceRup certDb 62995 [(35316,35), (32391,19), (7297,114), (7286,22), (52191,3), (49480,7), (7267,512)] (by decide +kernel)
private theorem r62996 : OptReplay.Span certDb 62996 62997 :=
  OptReplay.advanceRup certDb 62996 [(59026,11), (62994,51), (62995,98), (55927,3), (43593,18), (62883,75), (7267,6), (1248,460), (62891,67), (56039,95), (55956,39), (56089,47), (62989,59), (13981,334), (46590,327), (20477,319), (13973,512)] (by decide +kernel)
private theorem r62997 : OptReplay.Span certDb 62997 62998 :=
  OptReplay.advanceRup certDb 62997 [(45746,71), (7336,98), (55927,3), (59026,11), (43000,123), (1206,59), (1095,115), (13940,30), (7342,118), (34831,39), (1225,23), (61987,47), (56166,111), (37284,95), (13950,270), (4954,327), (23657,319), (13973,512)] (by decide +kernel)
private theorem r62998 : OptReplay.Span certDb 62998 62999 :=
  OptReplay.advanceRup certDb 62998 [(7342,118), (13950,110), (61696,31), (6489,55), (56584,79), (57034,512)] (by decide +kernel)
private theorem r62999 : OptReplay.Span certDb 62999 63000 :=
  OptReplay.advanceRup certDb 62999 [(25190,475), (99,499), (22389,507), (37976,466), (22634,501), (20120,27), (59031,443), (45655,410), (1245,444), (56142,477), (23069,469), (19849,512)] (by decide +kernel)
private theorem r63000 : OptReplay.Span certDb 63000 63001 :=
  OptReplay.advanceRup certDb 63000 [(7342,118), (49957,23), (7468,366), (13950,110), (62998,63), (56584,79), (7315,318), (58066,47), (46166,335), (13981,512)] (by decide +kernel)
private theorem r63001 : OptReplay.Span certDb 63001 63002 :=
  OptReplay.advanceRup certDb 63001 [(25190,475), (7459,286), (59026,11), (22389,507), (37976,466), (62996,103), (7336,98), (55927,3), (43593,18), (62883,75), (7267,6), (1248,460), (62891,67), (62997,51), (62989,59), (62999,115), (7342,118), (49957,23), (1234,150), (63000,270), (4954,327), (39070,335), (23657,319), (62991,512)] (by decide +kernel)
private theorem r63002 : OptReplay.Span certDb 63002 63003 :=
  OptReplay.advanceRup certDb 63002 [(45702,67), (62993,98), (62994,103), (62997,7), (55927,3), (7267,512)] (by decide +kernel)
private theorem r63003 : OptReplay.Span certDb 63003 63004 :=
  OptReplay.advanceRup certDb 63003 [(59026,11), (62995,98), (55927,3), (43593,18), (62883,75), (7267,6), (1248,460), (62891,67), (56039,95), (55956,39), (62989,59), (13973,512)] (by decide +kernel)
private theorem r63004 : OptReplay.Span certDb 63004 63005 :=
  OptReplay.advanceRup certDb 63004 [(25190,475), (7459,286), (59026,11), (22389,507), (37976,466), (63001,310), (696,319), (38459,271), (54569,327), (63002,51), (63003,103), (7336,98), (55927,3), (43593,18), (62883,75), (7267,6), (1248,460), (62891,67), (62989,59), (62999,115), (7315,62), (49956,23), (62998,151), (1234,512)] (by decide +kernel)
private theorem r63005 : OptReplay.Span certDb 63005 63006 :=
  OptReplay.advanceRup certDb 63005 [(36313,78), (34756,512)] (by decide +kernel)
private theorem r63006 : OptReplay.Span certDb 63006 63007 :=
  OptReplay.advanceRup certDb 63006 [(43000,123), (1206,59), (45702,67), (62993,98), (7315,62), (55927,3), (7267,6), (63005,103), (13940,30), (34831,39), (55989,95), (13973,512)] (by decide +kernel)
private theorem r63007 : OptReplay.Span certDb 63007 63008 :=
  OptReplay.advanceRup certDb 63007 [(7459,286), (59026,11), (22389,507), (37976,466), (62787,353), (7518,482), (25190,475), (63004,374), (457,311), (3816,303), (58924,319), (3808,335), (32565,327), (63006,51), (63003,103), (7336,98), (43593,18), (62883,75), (1248,460), (62891,67), (62991,512)] (by decide +kernel)
private theorem r63008 : OptReplay.Span certDb 63008 63009 :=
  OptReplay.advanceRup certDb 63008 [(49957,23), (56089,47), (44557,111), (13950,270), (39070,335), (38459,311), (13981,512)] (by decide +kernel)
private theorem r63009 : OptReplay.Span certDb 63009 63010 :=
  OptReplay.advanceRup certDb 63009 [(7459,286), (7342,118), (63008,103), (63000,270), (4954,327), (39070,335), (23657,319), (13981,46), (1217,39), (6531,95), (56170,31), (13973,66), (52850,122), (52202,512)] (by decide +kernel)
private theorem r63010 : OptReplay.Span certDb 63010 63011 :=
  OptReplay.advanceRup certDb 63010 [(7459,286), (7342,118), (49957,23), (1234,150), (63008,103), (63009,310), (696,319), (38459,271), (7315,62), (62998,512)] (by decide +kernel)
private theorem r63011 : OptReplay.Span certDb 63011 63012 :=
  OptReplay.advanceRup certDb 63011 [(62816,42), (1252,212), (47012,149), (22389,507), (27317,451), (37976,466), (62904,322), (607,347), (527,363), (645,339), (36525,315), (62922,90), (59026,11), (62958,266), (673,299), (32584,371), (674,283), (5146,291), (25126,378), (28708,306), (62640,275), (62992,263), (41299,256), (7459,286), (63007,402), (46595,395), (100,499), (156,443), (18296,475), (56424,483), (50358,27), (59233,75), (7541,410), (48924,115), (1248,460), (1263,500), (50335,388), (48928,444), (48929,59), (37861,477), (57983,485), (1257,98), (55927,3), (62866,51), (7267,6), (45746,71), (63010,374), (457,311), (3816,303), (58924,319), (3808,335), (32565,327), (7315,62), (13981,46), (56089,103), (1217,39), (23558,31), (1200,55), (7299,118), (52850,122), (6531,95), (52202,67), (13973,512)] (by decide +kernel)
private theorem r63012 : OptReplay.Span certDb 63012 63013 :=
  OptReplay.advanceRup certDb 63012 [(1189,75), (1206,59), (56886,99), (1214,35), (21828,123), (56620,19), (21525,468), (1248,460), (21950,493), (1239,420), (40344,413), (56559,512)] (by decide +kernel)
private theorem r63013 : OptReplay.Span certDb 63013 63014 :=
  OptReplay.advanceRup certDb 63013 [(52764,19), (7336,102), (62441,15), (7278,266), (32584,371), (51597,347), (56850,363), (23563,315), (5146,323), (22751,307), (56392,378), (7333,94), (51193,66), (7312,54), (56039,7), (41374,39), (59701,74), (46575,63), (56598,59), (7315,512)] (by decide +kernel)
private theorem r63014 : OptReplay.Span certDb 63014 63015 :=
  OptReplay.advanceRup certDb 63014 [(56435,286), (4756,351), (4965,311), (58832,366), (4216,335), (61633,319), (681,327), (739,271), (34250,443), (62819,11), (62823,339), (63012,51), (63013,98), (46260,35), (56412,19), (42337,83), (27854,59), (1239,420), (1251,468), (23222,75), (1245,444), (35350,509), (1248,460), (48112,512)] (by decide +kernel)
private theorem r63015 : OptReplay.Span certDb 63015 63016 :=
  OptReplay.advanceRup certDb 63015 [(56886,99), (62993,512)] (by decide +kernel)
private theorem r63016 : OptReplay.Span certDb 63016 63017 :=
  OptReplay.advanceRup certDb 63016 [(63015,51), (35316,35), (34519,59), (45594,512)] (by decide +kernel)
private theorem r63017 : OptReplay.Span certDb 63017 63018 :=
  OptReplay.advanceRup certDb 63017 [(27415,467), (34250,443), (28426,419), (59026,11), (35316,35), (62737,482), (1239,420), (99,499), (2348,411), (51650,509), (58175,402), (63016,98), (43593,18), (60547,83), (52766,27), (1251,468), (1236,412), (47892,59), (40348,492), (1245,444), (47986,512)] (by decide +kernel)
private theorem r63018 : OptReplay.Span certDb 63018 63019 :=
  OptReplay.advanceRup certDb 63018 [(62819,11), (52764,19), (7336,102), (7286,22), (52759,66), (41374,39), (37808,3), (52202,123), (13971,118), (7270,26), (41797,63), (7315,58), (1124,107), (23629,83), (62663,75), (57097,114), (1251,468), (1248,460), (56565,35), (41778,405), (37553,403), (1233,512)] (by decide +kernel)
private theorem r63019 : OptReplay.Span certDb 63019 63020 :=
  OptReplay.advanceRup certDb 63019 [(46260,35), (56412,19), (42337,83), (27854,59), (1239,420), (1251,468), (23222,75), (1245,444), (35350,509), (1248,460), (48112,512)] (by decide +kernel)
private theorem r63020 : OptReplay.Span certDb 63020 63021 :=
  OptReplay.advanceRup certDb 63020 [(34250,443), (62819,11), (63019,99), (7336,102), (62441,15), (63012,51), (739,271), (681,327), (58832,366), (56435,286), (61633,319), (63014,291), (7278,266), (4965,311), (4756,351), (62589,322), (62640,275), (32584,371), (51597,347), (49266,315), (645,339), (63018,95), (7333,512)] (by decide +kernel)
private theorem r63021 : OptReplay.Span certDb 63021 63022 :=
  OptReplay.advanceRup certDb 63021 [(52764,19), (62819,11), (22389,507), (1124,107), (23629,83), (7279,114), (1251,468), (56565,35), (41778,405), (1233,402), (100,499), (34514,26), (34522,74), (32778,512)] (by decide +kernel)
private theorem r63022 : OptReplay.Span certDb 63022 63023 :=
  OptReplay.advanceRup certDb 63022 [(58652,74), (7192,512)] (by decide +kernel)
private theorem r63023 : OptReplay.Span certDb 63023 63024 :=
  OptReplay.advanceRup certDb 63023 [(592,351), (38459,311), (7333,346), (7312,306), (56705,512)] (by decide +kernel)
private theorem r63024 : OptReplay.Span certDb 63024 63025 :=
  OptReplay.advanceRup certDb 63024 [(63023,271), (7278,266), (51597,347), (5146,323), (22751,307), (7333,350), (7312,310), (54015,512)] (by decide +kernel)
private theorem r63025 : OptReplay.Span certDb 63025 63026 :=
  OptReplay.advanceRup certDb 63025 [(62816,42), (63011,426), (27415,467), (28426,419), (34250,443), (63017,91), (62819,11), (63012,51), (63019,99), (52764,19), (7336,102), (62441,15), (63020,263), (7459,286), (63021,59), (7287,26), (63022,3), (7267,6), (46573,55), (56039,95), (49480,23), (7286,274), (63024,291), (62589,322), (62640,512)] (by decide +kernel)
private theorem r63026 : OptReplay.Span certDb 63026 63027 :=
  OptReplay.advanceRup certDb 63026 [(56039,95), (56089,47), (7333,346), (7305,298), (25780,512)] (by decide +kernel)
private theorem r63027 : OptReplay.Span certDb 63027 63028 :=
  OptReplay.advanceRup certDb 63027 [(49101,19), (22389,507), (37976,466), (56097,403), (27317,451), (6444,75), (41375,115), (62726,483), (45306,475), (62586,456), (62768,449), (7502,322), (5146,267), (62917,306), (56754,512)] (by decide +kernel)
private theorem r63028 : OptReplay.Span certDb 63028 63029 :=
  OptReplay.advanceRup certDb 63028 [(22389,507), (37976,466), (56097,403), (27317,451), (62818,456), (62768,449), (7502,322), (5146,267), (62917,306), (56754,512)] (by decide +kernel)
private theorem r63029 : OptReplay.Span certDb 63029 63030 :=
  OptReplay.advanceRup certDb 63029 [(21536,3), (56739,122), (62439,59), (23550,115), (56142,411), (57305,512)] (by decide +kernel)
private theorem r63030 : OptReplay.Span certDb 63030 63031 :=
  OptReplay.advanceRup certDb 63030 [(1209,19), (6818,107), (23652,35), (62579,443), (47679,2), (1239,418), (54513,395), (62488,512)] (by decide +kernel)
private theorem r63031 : OptReplay.Span certDb 63031 63032 :=
  OptReplay.advanceRup certDb 63031 [(47025,83), (22389,507), (37976,466), (56097,403), (1242,428), (63028,482), (25190,475), (62726,74), (1254,476), (1190,27), (40787,421), (55930,469), (63029,11), (63030,59), (56941,67), (7298,34), (56617,3), (52758,122), (56618,115), (7267,6), (45746,71), (7319,322), (607,347), (4043,371), (25203,274), (56663,299), (7342,118), (48331,512)] (by decide +kernel)
private theorem r63032 : OptReplay.Span certDb 63032 63033 :=
  OptReplay.advanceRup certDb 63032 [(21536,3), (43352,35), (7267,6), (62628,23), (49101,19), (7286,512)] (by decide +kernel)
private theorem r63033 : OptReplay.Span certDb 63033 63034 :=
  OptReplay.advanceRup certDb 63033 [(62589,322), (62640,275), (645,339), (1209,19), (1208,27), (7286,22), (7280,74), (53255,114), (23652,35), (23552,123), (56874,67), (13944,6), (58727,127), (55951,47), (7345,378), (7305,298), (37925,512)] (by decide +kernel)
private theorem r63034 : OptReplay.Span certDb 63034 63035 :=
  OptReplay.advanceRup certDb 63034 [(7268,34), (7267,6), (62232,266), (52758,122), (1102,115), (673,299), (32584,371), (48331,119), (7342,512)] (by decide +kernel)
private theorem r63035 : OptReplay.Span certDb 63035 63036 :=
  OptReplay.advanceRup certDb 63035 [(47025,83), (63031,291), (62589,322), (607,347), (62640,275), (7333,94), (63032,11), (63033,59), (63034,2), (37808,67), (58652,74), (56617,35), (7298,512)] (by decide +kernel)
private theorem r63036 : OptReplay.Span certDb 63036 63037 :=
  OptReplay.advanceRup certDb 63036 [(1242,428), (63035,98), (38061,10), (49159,82), (56343,509), (57304,512)] (by decide +kernel)
private theorem r63037 : OptReplay.Span certDb 63037 63038 :=
  OptReplay.advanceRup certDb 63037 [(1121,107), (57579,34), (62439,59), (7307,122), (23235,18), (62031,512)] (by decide +kernel)
private theorem r63038 : OptReplay.Span certDb 63038 63039 :=
  OptReplay.advanceRup certDb 63038 [(62493,338), (5009,267), (647,299), (646,307), (56112,347), (23347,315), (7305,46), (7312,54), (7333,94), (48329,371), (38055,119), (46555,71), (7342,114), (7319,66), (56874,512)] (by decide +kernel)
private theorem r63039 : OptReplay.Span certDb 63039 63040 :=
  OptReplay.advanceRup certDb 63039 [(26600,351), (23541,303), (554,263), (24430,327), (552,311), (451,375), (63038,322), (607,347), (5146,267), (4043,371), (25203,274), (7333,94), (56754,307), (44869,299), (5242,283), (46560,15), (7312,54), (7305,46), (7278,270), (38055,119), (35436,367), (7342,114), (56448,31), (35709,287), (34501,2), (55955,19), (7291,26), (13954,106), (57261,512)] (by decide +kernel)
private theorem r63040 : OptReplay.Span certDb 63040 63041 :=
  OptReplay.advanceRup certDb 63040 [(22389,507), (37976,466), (56097,403), (1242,428), (63028,482), (99,499), (25190,475), (62726,74), (1254,476), (40787,421), (63037,11), (63039,59), (56142,411), (45655,442), (2342,419), (57332,107), (62579,18), (58437,3), (24864,115), (41993,83), (56130,67), (40685,27), (16550,512)] (by decide +kernel)
private theorem r63041 : OptReplay.Span certDb 63041 63042 :=
  OptReplay.advanceRup certDb 63041 [(25150,19), (56489,3), (7286,22), (13944,6), (62628,512)] (by decide +kernel)
private theorem r63042 : OptReplay.Span certDb 63042 63043 :=
  OptReplay.advanceRup certDb 63042 [(28449,67), (63041,59), (45097,3), (7267,6), (62628,23), (7286,18), (49126,122), (62031,512)] (by decide +kernel)
private theorem r63043 : OptReplay.Span certDb 63043 63044 :=
  OptReplay.advanceRup certDb 63043 [(7267,6), (34501,115), (62232,266), (673,299), (32584,371), (7305,46), (7342,118), (6531,512)] (by decide +kernel)
private theorem r63044 : OptReplay.Span certDb 63044 63045 :=
  OptReplay.advanceRup certDb 63044 [(56916,239), (7299,54), (41285,198), (51462,191), (55897,231), (62076,167), (45870,246), (57368,207), (30409,223), (38827,512)] (by decide +kernel)
private theorem r63045 : OptReplay.Span certDb 63045 63046 :=
  OptReplay.advanceRup certDb 63045 [(63043,2), (37808,67), (48709,19), (58652,74), (62663,103), (7286,22), (13944,6), (45746,71), (38304,39), (40848,127), (55951,47), (49956,63), (49957,119), (49401,79), (7309,110), (57909,158), (56916,239), (63044,150), (32868,207), (49275,255), (58932,167), (50300,198), (58029,512)] (by decide +kernel)
private theorem r63046 : OptReplay.Span certDb 63046 63047 :=
  OptReplay.advanceRup certDb 63046 [(7268,34), (7267,6), (62232,266), (62628,23), (673,299), (32584,371), (7286,18), (7305,46), (31447,115), (6531,119), (7342,512)] (by decide +kernel)
private theorem r63047 : OptReplay.Span certDb 63047 63048 :=
  OptReplay.advanceRup certDb 63047 [(22389,507), (37976,466), (56097,403), (1242,428), (26600,351), (23541,303), (554,263), (24430,327), (451,375), (63040,291), (62589,322), (607,347), (645,339), (62640,275), (7333,94), (63042,11), (63045,59), (63046,2), (37808,67), (57194,512)] (by decide +kernel)
private theorem r63048 : OptReplay.Span certDb 63048 63049 :=
  OptReplay.advanceRup certDb 63048 [(48746,58), (40668,114), (57278,512)] (by decide +kernel)
private theorem r63049 : OptReplay.Span certDb 63049 63050 :=
  OptReplay.advanceRup certDb 63049 [(40787,421), (26751,19), (62490,442), (62579,512)] (by decide +kernel)
private theorem r63050 : OptReplay.Span certDb 63050 63051 :=
  OptReplay.advanceRup certDb 63050 [(22389,507), (37976,466), (56097,403), (1242,428), (99,499), (25190,475), (62726,74), (1254,476), (63049,59), (56142,411), (45655,442), (2342,419), (49462,512)] (by decide +kernel)
private theorem r63051 : OptReplay.Span certDb 63051 63052 :=
  OptReplay.advanceRup certDb 63051 [(22389,507), (37976,466), (26600,351), (23541,303), (554,263), (24430,327), (451,375), (56097,403), (63036,51), (63047,98), (63050,483), (7518,352), (63028,291), (62589,322), (527,363), (36525,315), (62640,275), (62918,266), (62787,298), (673,512)] (by decide +kernel)
private theorem r63052 : OptReplay.Span certDb 63052 63053 :=
  OptReplay.advanceRup certDb 63052 [(45500,35), (1242,428), (62797,403), (41438,404), (40157,421), (1239,418), (22389,507), (37976,466), (27317,451), (7033,75), (58730,498), (62726,483), (34958,475), (62586,456), (62768,449), (7502,322), (5146,267), (62923,512)] (by decide +kernel)
private theorem r63053 : OptReplay.Span certDb 63053 63054 :=
  OptReplay.advanceRup certDb 63053 [(22389,507), (37976,466), (27317,451), (62726,483), (28443,475), (62578,512)] (by decide +kernel)
private theorem r63054 : OptReplay.Span certDb 63054 63055 :=
  OptReplay.advanceRup certDb 63054 [(50478,106), (63052,59), (45500,35), (1242,428), (62797,403), (41438,404), (40157,421), (1239,418), (41778,469), (22389,507), (37976,466), (43000,123), (49126,19), (60669,389), (60741,476), (58936,67), (27317,451), (7502,448), (60527,338), (62792,457), (63053,74), (45506,443), (45655,410), (62462,482), (56142,512)] (by decide +kernel)
private theorem r63055 : OptReplay.Span certDb 63055 63056 :=
  OptReplay.advanceRup certDb 63055 [(1242,428), (62797,403), (50478,106), (41438,404), (41778,469), (22389,507), (37976,466), (43000,123), (49126,19), (60669,389), (60741,476), (43107,83), (63052,59), (63054,322), (5146,267), (62918,482), (62726,74), (31642,508), (27222,115), (29,413), (28348,512)] (by decide +kernel)
private theorem r63056 : OptReplay.Span certDb 63056 63057 :=
  OptReplay.advanceRup certDb 63056 [(58936,67), (43000,123), (45500,35), (49126,19), (63055,291), (62589,322), (645,339), (62640,275), (13944,6), (7286,22), (58727,127), (55951,47), (7345,378), (7305,298), (37925,512)] (by decide +kernel)
private theorem r63057 : OptReplay.Span certDb 63057 63058 :=
  OptReplay.advanceRup certDb 63057 [(44255,11), (58936,67), (27307,27), (26507,19), (1070,123), (1163,35), (58818,83), (21515,107), (1233,404), (7279,114), (7306,74), (41778,469), (40157,421), (57544,412), (45406,475), (34580,499), (51966,509), (18522,512)] (by decide +kernel)
private theorem r63058 : OptReplay.Span certDb 63058 63059 :=
  OptReplay.advanceRup certDb 63058 [(5146,267), (4043,371), (56754,307), (44869,299), (7342,118), (7312,54), (7305,46), (37852,512)] (by decide +kernel)
private theorem r63059 : OptReplay.Span certDb 63059 63060 :=
  OptReplay.advanceRup certDb 63059 [(62797,403), (58936,67), (1242,428), (26600,351), (23541,303), (554,263), (24430,327), (552,311), (451,375), (44255,11), (63056,51), (63057,59), (45597,34), (57194,3), (25633,115), (7267,6), (45746,71), (7319,322), (527,363), (63058,291), (62628,23), (62640,275), (1234,150), (7286,18), (63046,95), (19588,107), (36206,118), (56058,78), (56584,111), (7339,366), (13950,270), (35436,512)] (by decide +kernel)
private theorem r63060 : OptReplay.Span certDb 63060 63061 :=
  OptReplay.advanceRup certDb 63060 [(1252,212), (47012,149), (1242,428), (63051,90), (58936,67), (62797,403), (63059,98), (48414,3), (56009,35), (23543,75), (49101,19), (7268,10), (1248,460), (62726,483), (1233,404), (55969,107), (31435,421), (56011,493), (26557,453), (8900,512)] (by decide +kernel)
private theorem r63061 : OptReplay.Span certDb 63061 63062 :=
  OptReplay.advanceRup certDb 63061 [(32338,282), (56369,379), (7286,22), (56432,315), (58757,62), (49956,512)] (by decide +kernel)
private theorem r63062 : OptReplay.Span certDb 63062 63063 :=
  OptReplay.advanceRup certDb 63062 [(45746,71), (554,263), (26600,351), (56112,347), (62820,270), (62887,15), (55960,371), (4384,363), (37958,283), (7333,94), (35436,367), (56039,103), (38304,39), (7339,110), (13954,118), (32083,30), (33494,62), (61696,512)] (by decide +kernel)
private theorem r63063 : OptReplay.Span certDb 63063 63064 :=
  OptReplay.advanceRup certDb 63063 [(554,263), (7267,6), (45746,71), (24430,327), (552,311), (63062,339), (16551,22), (24538,15), (42552,94), (49480,103), (49957,119), (40003,127), (1225,31), (34843,39), (7278,270), (7299,54), (7345,378), (13940,282), (35436,367), (35852,363), (48339,299), (56432,315), (45536,371), (60545,512)] (by decide +kernel)
private theorem r63064 : OptReplay.Span certDb 63064 63065 :=
  OptReplay.advanceRup certDb 63064 [(554,263), (7267,6), (45746,71), (26600,351), (24430,327), (63063,266), (51597,347), (5009,339), (674,283), (7333,94), (16551,22), (56039,103), (1225,31), (32083,512)] (by decide +kernel)
private theorem r63065 : OptReplay.Span certDb 63065 63066 :=
  OptReplay.advanceRup certDb 63065 [(554,263), (1189,75), (58652,3), (7267,6), (21828,123), (56620,19), (7280,26), (56709,107), (1181,83), (1206,59), (451,375), (63061,274), (63064,322), (56663,299), (5242,283), (5238,307), (4044,371), (607,347), (527,363), (645,339), (36525,315), (5146,267), (58791,15), (7278,270), (35436,367), (58450,30), (7339,110), (13954,118), (56166,512)] (by decide +kernel)
private theorem r63066 : OptReplay.Span certDb 63066 63067 :=
  OptReplay.advanceRup certDb 63066 [(554,263), (26600,351), (1189,75), (1214,35), (21828,123), (58652,3), (56620,19), (7267,6), (63065,291), (62589,322), (607,347), (62640,275), (7333,94), (7286,22), (58727,127), (56039,103), (1225,31), (7345,378), (13940,282), (56837,512)] (by decide +kernel)
private theorem r63067 : OptReplay.Span certDb 63067 63068 :=
  OptReplay.advanceRup certDb 63067 [(7267,6), (45746,71), (16551,22), (49480,103), (55951,47), (1225,31), (13981,298), (13940,282), (37880,512)] (by decide +kernel)
private theorem r63068 : OptReplay.Span certDb 63068 63069 :=
  OptReplay.advanceRup certDb 63068 [(5009,267), (63062,512)] (by decide +kernel)
private theorem r63069 : OptReplay.Span certDb 63069 63070 :=
  OptReplay.advanceRup certDb 63069 [(26600,351), (552,311), (554,263), (58652,3), (7267,6), (62260,127), (7345,378), (56369,274), (24430,327), (1124,107), (23629,83), (56300,19), (63068,339), (63067,322), (607,347), (37925,299), (45604,283), (7333,94), (13981,46), (56039,103), (7014,31), (32083,512)] (by decide +kernel)
private theorem r63070 : OptReplay.Span certDb 63070 63071 :=
  OptReplay.advanceRup certDb 63070 [(62819,11), (22389,507), (37976,466), (56097,403), (63028,482), (99,499), (25190,475), (1254,476), (62827,75), (1248,460), (62266,123), (63069,59), (56142,411), (45655,442), (57332,107), (62253,19), (2342,419), (62579,420), (46326,429), (45711,389), (24343,469), (20267,512)] (by decide +kernel)
private theorem r63071 : OptReplay.Span certDb 63071 63072 :=
  OptReplay.advanceRup certDb 63071 [(62589,322), (62640,275), (645,339), (58652,3), (7267,6), (58727,127), (55951,47), (7345,378), (13981,298), (53732,512)] (by decide +kernel)
private theorem r63072 : OptReplay.Span certDb 63072 63073 :=
  OptReplay.advanceRup certDb 63072 [(26600,351), (62589,322), (607,347), (7333,94), (62640,275), (36525,315), (645,339), (63066,51), (4521,335), (554,263), (24430,327), (552,311), (1074,123), (23629,83), (7329,114), (55955,19), (56565,35), (7286,22), (63071,74), (56598,67), (32778,27), (13944,6), (45746,71), (58727,127), (38304,39), (49956,63), (1225,31), (7345,378), (16596,318), (56837,283), (49978,270), (59704,287), (7291,512)] (by decide +kernel)
private theorem r63073 : OptReplay.Span certDb 63073 63074 :=
  OptReplay.advanceRup certDb 63073 [(62589,322), (645,339), (58652,3), (7280,26), (7267,6), (57222,123), (56039,103), (40848,127), (7345,378), (53732,299), (56837,283), (13981,46), (32083,30), (7014,512)] (by decide +kernel)
private theorem r63074 : OptReplay.Span certDb 63074 63075 :=
  OptReplay.advanceRup certDb 63074 [(62819,11), (4521,335), (554,263), (26600,351), (552,311), (63066,51), (63070,291), (62589,322), (607,347), (62640,275), (7333,94), (63072,59), (63073,74), (1120,107), (1178,83), (57259,35), (57896,66), (56748,123), (37808,3), (56130,19), (7267,6), (7286,22), (58727,127), (56039,103), (1225,31), (7345,378), (13940,282), (56837,512)] (by decide +kernel)
private theorem r63075 : OptReplay.Span certDb 63075 63076 :=
  OptReplay.advanceRup certDb 63075 [(554,263), (26600,351), (552,311), (5009,267), (646,307), (62820,270), (62887,15), (55960,371), (37958,283), (7312,54), (35436,367), (43594,119), (13954,512)] (by decide +kernel)
private theorem r63076 : OptReplay.Span certDb 63076 63077 :=
  OptReplay.advanceRup certDb 63076 [(38400,114), (42337,83), (7269,66), (50037,75), (554,263), (7267,6), (38061,51), (4521,335), (26600,351), (24430,327), (552,311), (451,375), (63061,274), (63075,339), (63067,322), (607,347), (36525,315), (5146,267), (4043,371), (56663,299), (5242,283), (7333,94), (13981,46), (58791,15), (6531,119), (58501,512)] (by decide +kernel)
private theorem r63077 : OptReplay.Span certDb 63077 63078 :=
  OptReplay.advanceRup certDb 63077 [(4521,335), (554,263), (26600,351), (552,311), (62819,11), (63074,98), (55927,3), (56412,19), (37789,123), (38061,51), (7267,6), (38400,114), (38632,107), (42337,83), (7269,66), (34528,59), (27424,26), (50037,75), (63076,291), (62589,322), (607,347), (645,339), (62640,275), (7333,94), (7286,22), (40848,127), (55951,47), (7345,378), (13981,298), (53732,512)] (by decide +kernel)
private theorem r63078 : OptReplay.Span certDb 63078 63079 :=
  OptReplay.advanceRup certDb 63078 [(554,263), (552,311), (5009,267), (646,307), (62887,15), (55960,371), (37958,283), (7278,270), (7312,54), (35436,367), (43594,119), (13954,512)] (by decide +kernel)
private theorem r63079 : OptReplay.Span certDb 63079 63080 :=
  OptReplay.advanceRup certDb 63079 [(554,263), (7267,6), (4521,335), (24430,327), (552,311), (451,375), (63061,274), (63078,339), (63067,322), (56663,299), (5242,283), (5238,307), (13981,46), (7312,54), (56089,103), (37852,119), (32083,30), (56448,512)] (by decide +kernel)
private theorem r63080 : OptReplay.Span certDb 63080 63081 :=
  OptReplay.advanceRup certDb 63080 [(35316,35), (59026,11), (4521,335), (554,263), (552,311), (32391,19), (34519,59), (56328,75), (62993,51), (58736,123), (7297,114), (42022,107), (57026,3), (38485,83), (7267,6), (63079,291), (62589,322), (645,339), (62640,275), (7286,22), (58727,127), (55951,47), (7345,378), (13981,298), (53732,512)] (by decide +kernel)
private theorem r63081 : OptReplay.Span certDb 63081 63082 :=
  OptReplay.advanceRup certDb 63081 [(645,339), (527,363), (607,347), (45746,71), (554,263), (552,311), (451,375), (5146,267), (4043,371), (56754,307), (7512,378), (57684,283), (7342,118), (62940,15), (38484,127), (7278,270), (35436,367), (35709,287), (7339,110), (7291,30), (52109,512)] (by decide +kernel)
private theorem r63082 : OptReplay.Span certDb 63082 63083 :=
  OptReplay.advanceRup certDb 63082 [(36525,315), (527,363), (554,263), (7267,6), (451,375), (674,267), (56837,379), (7345,126), (58757,62), (31849,15), (1050,111), (7278,270), (7339,366), (35436,512)] (by decide +kernel)
private theorem r63083 : OptReplay.Span certDb 63083 63084 :=
  OptReplay.advanceRup certDb 63083 [(554,263), (55927,3), (7267,6), (45746,71), (59026,11), (4521,335), (24430,327), (451,375), (43000,123), (1189,75), (1206,59), (7057,27), (45702,67), (50532,107), (1095,115), (7319,322), (607,347), (527,363), (36525,315), (63081,291), (62640,275), (63082,283), (57100,371), (63006,318), (7342,118), (49978,270), (59704,287), (42421,367), (7291,30), (7339,110), (56166,512)] (by decide +kernel)
private theorem r63084 : OptReplay.Span certDb 63084 63085 :=
  OptReplay.advanceRup certDb 63084 [(554,263), (55927,3), (7267,6), (45746,71), (59026,11), (43593,18), (24430,327), (27307,27), (1161,67), (1074,123), (1124,107), (34528,115), (6939,75), (7319,322), (36525,315), (63081,512)] (by decide +kernel)
private theorem r63085 : OptReplay.Span certDb 63085 63086 :=
  OptReplay.advanceRup certDb 63085 [(32338,282), (56369,379), (672,307), (7345,126), (7312,54), (56081,512)] (by decide +kernel)
private theorem r63086 : OptReplay.Span certDb 63086 63087 :=
  OptReplay.advanceRup certDb 63086 [(48339,299), (37958,339), (672,307), (45536,371), (13981,46), (7312,54), (7342,118), (37852,512)] (by decide +kernel)
private theorem r63087 : OptReplay.Span certDb 63087 63088 :=
  OptReplay.advanceRup certDb 63087 [(646,307), (55960,371), (7312,54), (7342,118), (43594,512)] (by decide +kernel)
private theorem r63088 : OptReplay.Span certDb 63088 63089 :=
  OptReplay.advanceRup certDb 63088 [(43594,55), (34910,46), (56089,103), (56170,31), (13940,512)] (by decide +kernel)
private theorem r63089 : OptReplay.Span certDb 63089 63090 :=
  OptReplay.advanceRup certDb 63089 [(55927,3), (7267,6), (45746,71), (7319,66), (52202,123), (37129,115), (63085,274), (63086,283), (63087,339), (63088,119), (55999,39), (49955,103), (7342,370), (62508,306), (31812,512)] (by decide +kernel)
private theorem r63090 : OptReplay.Span certDb 63090 63091 :=
  OptReplay.advanceRup certDb 63090 [(55927,3), (7267,6), (22389,507), (37976,466), (27317,451), (1248,460), (63089,322), (645,339), (5146,267), (4043,371), (62923,482), (56754,307), (44869,299), (25190,475), (56424,403), (7312,54), (13981,46), (62891,67), (37852,119), (62999,115), (7342,512)] (by decide +kernel)
private theorem r63091 : OptReplay.Span certDb 63091 63092 :=
  OptReplay.advanceRup certDb 63091 [(554,263), (55927,3), (7267,6), (45746,71), (22389,507), (37976,466), (24430,327), (552,311), (451,375), (63084,59), (63090,74), (1158,67), (59233,403), (7319,322), (5146,267), (62923,482), (25190,475), (62883,512)] (by decide +kernel)
private theorem r63092 : OptReplay.Span certDb 63092 63093 :=
  OptReplay.advanceRup certDb 63092 [(49957,23), (6526,63), (13961,512)] (by decide +kernel)
private theorem r63093 : OptReplay.Span certDb 63093 63094 :=
  OptReplay.advanceRup certDb 63093 [(55951,23), (1200,63), (13961,512)] (by decide +kernel)
private theorem r63094 : OptReplay.Span certDb 63094 63095 :=
  OptReplay.advanceRup certDb 63094 [(45746,71), (49956,63), (57909,158), (56916,239), (63044,150), (32868,207), (49275,255), (58932,167), (50300,198), (58029,512)] (by decide +kernel)
private theorem r63095 : OptReplay.Span certDb 63095 63096 :=
  OptReplay.advanceRup certDb 63095 [(45746,71), (552,311), (674,267), (672,307), (7312,54), (56081,127), (56005,39), (25129,15), (46573,103), (7278,270), (35436,367), (35709,287), (7339,110), (20121,94), (32519,79), (63092,119), (63093,47), (63094,23), (13961,62), (55989,31), (57402,206), (58677,512)] (by decide +kernel)
private theorem r63096 : OptReplay.Span certDb 63096 63097 :=
  OptReplay.advanceRup certDb 63096 [(62589,322), (36525,315), (645,339), (527,363), (607,347), (62640,275), (554,263), (55927,3), (7267,6), (59026,11), (24430,327), (552,311), (451,375), (1074,59), (52202,67), (1066,107), (27817,115), (1067,27), (63095,283), (7452,378), (57100,371), (53732,299), (7342,118), (13981,46), (1217,39), (56170,31), (6531,95), (7291,286), (13973,318), (4185,367), (35709,512)] (by decide +kernel)
private theorem r63097 : OptReplay.Span certDb 63097 63098 :=
  OptReplay.advanceRup certDb 63097 [(56837,379), (672,307), (7345,126), (7312,54), (56081,512)] (by decide +kernel)
private theorem r63098 : OptReplay.Span certDb 63098 63099 :=
  OptReplay.advanceRup certDb 63098 [(38602,63), (7014,95), (34916,111), (56333,512)] (by decide +kernel)
private theorem r63099 : OptReplay.Span certDb 63099 63100 :=
  OptReplay.advanceRup certDb 63099 [(62589,322), (36525,315), (645,339), (62640,275), (554,263), (55927,3), (7267,6), (552,311), (63096,123), (63097,283), (7452,378), (7472,306), (53732,299), (13981,46), (56089,103), (52850,30), (63098,512)] (by decide +kernel)
private theorem r63100 : OptReplay.Span certDb 63100 63101 :=
  OptReplay.advanceRup certDb 63100 [(4521,335), (554,263), (26600,351), (552,311), (22389,507), (37976,466), (63060,42), (63077,90), (63080,98), (55927,3), (7267,6), (63083,51), (63091,291), (62589,322), (62640,275), (527,363), (36525,315), (63099,74), (59233,403), (6389,123), (63097,283), (7452,378), (53732,299), (62787,353), (7518,482), (25190,475), (62883,512)] (by decide +kernel)
private theorem r63101 : OptReplay.Span certDb 63101 63102 :=
  OptReplay.advanceRup certDb 63101 [(554,263), (26600,351), (24430,327), (7267,2), (37808,67), (48709,19), (55859,83), (56124,123), (21536,11), (56096,35), (58739,107), (13944,338), (645,323), (56112,347), (62820,270), (7319,70), (7333,94), (35436,367), (46559,111), (42663,127), (7339,362), (7345,378), (3511,512)] (by decide +kernel)
private theorem r63102 : OptReplay.Span certDb 63102 63103 :=
  OptReplay.advanceRup certDb 63102 [(60526,483), (21384,512)] (by decide +kernel)
private theorem r63103 : OptReplay.Span certDb 63103 63104 :=
  OptReplay.advanceRup certDb 63103 [(28426,419), (27415,467), (37808,3), (61610,19), (51163,83), (54832,35), (56666,107), (1251,468), (7268,10), (40774,27), (41778,405), (1233,402), (100,499), (2393,411), (63102,512)] (by decide +kernel)
private theorem r63104 : OptReplay.Span certDb 63104 63105 :=
  OptReplay.advanceRup certDb 63104 [(26600,351), (23541,303), (24430,327), (451,375), (63101,6), (45746,71), (7319,322), (607,347), (527,363), (5146,267), (4043,371), (7333,94), (32120,378), (56754,307), (44869,299), (46560,15), (40848,127), (7305,46), (55951,23), (63098,31), (6531,119), (49647,79), (7342,114), (54643,83), (48330,19), (1102,35), (7269,2), (52870,270), (54667,286), (35436,367), (35709,512)] (by decide +kernel)
private theorem r63105 : OptReplay.Span certDb 63105 63106 :=
  OptReplay.advanceRup certDb 63105 [(26600,351), (23541,303), (4521,335), (554,263), (24430,327), (451,375), (63104,291), (62589,322), (62640,275), (607,347), (63032,11), (7333,94), (63033,59), (63046,2), (7298,34), (56096,512)] (by decide +kernel)
private theorem r63106 : OptReplay.Span certDb 63106 63107 :=
  OptReplay.advanceRup certDb 63106 [(27415,467), (34250,443), (28426,419), (63103,67), (63105,90), (62737,482), (43107,83), (50478,106), (99,499), (2348,411), (60604,512)] (by decide +kernel)
private theorem r63107 : OptReplay.Span certDb 63107 63108 :=
  OptReplay.advanceRup certDb 63107 [(37808,67), (48709,19), (58652,74), (57194,58), (60527,338), (63038,10), (646,307), (56112,347), (23488,123), (7333,94), (62521,512)] (by decide +kernel)
private theorem r63108 : OptReplay.Span certDb 63108 63109 :=
  OptReplay.advanceRup certDb 63108 [(28449,11), (45596,34), (58576,75), (47164,123), (1248,460), (57735,512)] (by decide +kernel)
private theorem r63109 : OptReplay.Span certDb 63109 63110 :=
  OptReplay.advanceRup certDb 63109 [(62589,290), (63107,3), (7319,70), (7267,6), (45746,512)] (by decide +kernel)
private theorem r63110 : OptReplay.Span certDb 63110 63111 :=
  OptReplay.advanceRup certDb 63110 [(7267,2), (13944,18), (48709,512)] (by decide +kernel)
private theorem r63111 : OptReplay.Span certDb 63111 63112 :=
  OptReplay.advanceRup certDb 63111 [(63058,114), (4043,371), (25203,274), (34501,59), (44869,299), (5242,283), (7298,34), (7305,46), (56618,75), (47164,123), (63098,31), (13940,512)] (by decide +kernel)
private theorem r63112 : OptReplay.Span certDb 63112 63113 :=
  OptReplay.advanceRup certDb 63112 [(38304,39), (46560,15), (645,339), (63111,291), (62640,275), (62628,23), (13938,266), (63043,59), (63046,10), (7286,18), (673,299), (32584,371), (674,283), (7298,34), (50263,119), (1105,115), (7342,512)] (by decide +kernel)
private theorem r63113 : OptReplay.Span certDb 63113 63114 :=
  OptReplay.advanceRup certDb 63113 [(582,281), (4697,345), (7476,408), (24287,305), (7427,216), (50268,168), (41271,176), (6091,512)] (by decide +kernel)
private theorem r63114 : OptReplay.Span certDb 63114 63115 :=
  OptReplay.advanceRup certDb 63114 [(55859,83), (1251,468), (41778,405), (59088,114), (58652,74), (26600,351), (607,347), (7333,94), (40848,127), (38304,39), (45746,71), (46560,15), (36525,315), (645,339), (527,363), (554,263), (41299,256), (23541,303), (24430,327), (552,311), (1252,212), (47012,149), (5146,267), (4043,371), (25203,274), (63039,10), (56754,307), (44869,299), (7512,378), (5242,283), (58506,401), (7183,35), (23488,123), (7312,54), (7305,46), (7369,144), (1239,420), (31823,31), (37852,119), (1200,63), (1185,79), (55951,23), (34446,429), (33429,206), (1234,150), (44189,253), (52126,188), (58609,191), (62671,199), (52127,166), (62514,133), (7409,192), (56127,175), (40422,254), (7346,384), (52134,228), (56075,223), (37531,173), (63113,353), (7503,328), (57718,281), (52229,249), (7476,408), (7442,504), (24397,512)] (by decide +kernel)
private theorem r63115 : OptReplay.Span certDb 63115 63116 :=
  OptReplay.advanceRup certDb 63115 [(27415,467), (34250,443), (28426,419), (26600,351), (23541,303), (554,263), (24430,327), (552,311), (451,375), (63109,322), (607,347), (645,339), (7333,94), (63110,6), (63026,103), (63112,2), (48709,19), (55859,83), (57194,58), (1251,468), (41778,405), (1233,402), (100,499), (2393,411), (7571,474), (47734,509), (50193,389), (63114,291), (62640,275), (63045,512)] (by decide +kernel)
private theorem r63116 : OptReplay.Span certDb 63116 63117 :=
  OptReplay.advanceRup certDb 63116 [(62589,290), (7319,70), (45746,7), (7267,2), (63110,338), (48709,19), (5009,267), (647,299), (646,307), (23347,315), (44651,123), (7305,46), (7312,54), (56032,127), (33519,362), (7345,378), (3511,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 60557 63117 :=
  (OptReplay.join certDb 60557 61837 63117 (OptReplay.join certDb 60557 61197 61837 (OptReplay.join certDb 60557 60877 61197 (OptReplay.join certDb 60557 60717 60877 (OptReplay.join certDb 60557 60637 60717 (OptReplay.join certDb 60557 60597 60637 (OptReplay.join certDb 60557 60577 60597 (OptReplay.join certDb 60557 60567 60577 (OptReplay.join certDb 60557 60562 60567 (OptReplay.join certDb 60557 60559 60562 (OptReplay.join certDb 60557 60558 60559 r60557 r60558) (OptReplay.join certDb 60559 60560 60562 r60559 (OptReplay.join certDb 60560 60561 60562 r60560 r60561))) (OptReplay.join certDb 60562 60564 60567 (OptReplay.join certDb 60562 60563 60564 r60562 r60563) (OptReplay.join certDb 60564 60565 60567 r60564 (OptReplay.join certDb 60565 60566 60567 r60565 r60566)))) (OptReplay.join certDb 60567 60572 60577 (OptReplay.join certDb 60567 60569 60572 (OptReplay.join certDb 60567 60568 60569 r60567 r60568) (OptReplay.join certDb 60569 60570 60572 r60569 (OptReplay.join certDb 60570 60571 60572 r60570 r60571))) (OptReplay.join certDb 60572 60574 60577 (OptReplay.join certDb 60572 60573 60574 r60572 r60573) (OptReplay.join certDb 60574 60575 60577 r60574 (OptReplay.join certDb 60575 60576 60577 r60575 r60576))))) (OptReplay.join certDb 60577 60587 60597 (OptReplay.join certDb 60577 60582 60587 (OptReplay.join certDb 60577 60579 60582 (OptReplay.join certDb 60577 60578 60579 r60577 r60578) (OptReplay.join certDb 60579 60580 60582 r60579 (OptReplay.join certDb 60580 60581 60582 r60580 r60581))) (OptReplay.join certDb 60582 60584 60587 (OptReplay.join certDb 60582 60583 60584 r60582 r60583) (OptReplay.join certDb 60584 60585 60587 r60584 (OptReplay.join certDb 60585 60586 60587 r60585 r60586)))) (OptReplay.join certDb 60587 60592 60597 (OptReplay.join certDb 60587 60589 60592 (OptReplay.join certDb 60587 60588 60589 r60587 r60588) (OptReplay.join certDb 60589 60590 60592 r60589 (OptReplay.join certDb 60590 60591 60592 r60590 r60591))) (OptReplay.join certDb 60592 60594 60597 (OptReplay.join certDb 60592 60593 60594 r60592 r60593) (OptReplay.join certDb 60594 60595 60597 r60594 (OptReplay.join certDb 60595 60596 60597 r60595 r60596)))))) (OptReplay.join certDb 60597 60617 60637 (OptReplay.join certDb 60597 60607 60617 (OptReplay.join certDb 60597 60602 60607 (OptReplay.join certDb 60597 60599 60602 (OptReplay.join certDb 60597 60598 60599 r60597 r60598) (OptReplay.join certDb 60599 60600 60602 r60599 (OptReplay.join certDb 60600 60601 60602 r60600 r60601))) (OptReplay.join certDb 60602 60604 60607 (OptReplay.join certDb 60602 60603 60604 r60602 r60603) (OptReplay.join certDb 60604 60605 60607 r60604 (OptReplay.join certDb 60605 60606 60607 r60605 r60606)))) (OptReplay.join certDb 60607 60612 60617 (OptReplay.join certDb 60607 60609 60612 (OptReplay.join certDb 60607 60608 60609 r60607 r60608) (OptReplay.join certDb 60609 60610 60612 r60609 (OptReplay.join certDb 60610 60611 60612 r60610 r60611))) (OptReplay.join certDb 60612 60614 60617 (OptReplay.join certDb 60612 60613 60614 r60612 r60613) (OptReplay.join certDb 60614 60615 60617 r60614 (OptReplay.join certDb 60615 60616 60617 r60615 r60616))))) (OptReplay.join certDb 60617 60627 60637 (OptReplay.join certDb 60617 60622 60627 (OptReplay.join certDb 60617 60619 60622 (OptReplay.join certDb 60617 60618 60619 r60617 r60618) (OptReplay.join certDb 60619 60620 60622 r60619 (OptReplay.join certDb 60620 60621 60622 r60620 r60621))) (OptReplay.join certDb 60622 60624 60627 (OptReplay.join certDb 60622 60623 60624 r60622 r60623) (OptReplay.join certDb 60624 60625 60627 r60624 (OptReplay.join certDb 60625 60626 60627 r60625 r60626)))) (OptReplay.join certDb 60627 60632 60637 (OptReplay.join certDb 60627 60629 60632 (OptReplay.join certDb 60627 60628 60629 r60627 r60628) (OptReplay.join certDb 60629 60630 60632 r60629 (OptReplay.join certDb 60630 60631 60632 r60630 r60631))) (OptReplay.join certDb 60632 60634 60637 (OptReplay.join certDb 60632 60633 60634 r60632 r60633) (OptReplay.join certDb 60634 60635 60637 r60634 (OptReplay.join certDb 60635 60636 60637 r60635 r60636))))))) (OptReplay.join certDb 60637 60677 60717 (OptReplay.join certDb 60637 60657 60677 (OptReplay.join certDb 60637 60647 60657 (OptReplay.join certDb 60637 60642 60647 (OptReplay.join certDb 60637 60639 60642 (OptReplay.join certDb 60637 60638 60639 r60637 r60638) (OptReplay.join certDb 60639 60640 60642 r60639 (OptReplay.join certDb 60640 60641 60642 r60640 r60641))) (OptReplay.join certDb 60642 60644 60647 (OptReplay.join certDb 60642 60643 60644 r60642 r60643) (OptReplay.join certDb 60644 60645 60647 r60644 (OptReplay.join certDb 60645 60646 60647 r60645 r60646)))) (OptReplay.join certDb 60647 60652 60657 (OptReplay.join certDb 60647 60649 60652 (OptReplay.join certDb 60647 60648 60649 r60647 r60648) (OptReplay.join certDb 60649 60650 60652 r60649 (OptReplay.join certDb 60650 60651 60652 r60650 r60651))) (OptReplay.join certDb 60652 60654 60657 (OptReplay.join certDb 60652 60653 60654 r60652 r60653) (OptReplay.join certDb 60654 60655 60657 r60654 (OptReplay.join certDb 60655 60656 60657 r60655 r60656))))) (OptReplay.join certDb 60657 60667 60677 (OptReplay.join certDb 60657 60662 60667 (OptReplay.join certDb 60657 60659 60662 (OptReplay.join certDb 60657 60658 60659 r60657 r60658) (OptReplay.join certDb 60659 60660 60662 r60659 (OptReplay.join certDb 60660 60661 60662 r60660 r60661))) (OptReplay.join certDb 60662 60664 60667 (OptReplay.join certDb 60662 60663 60664 r60662 r60663) (OptReplay.join certDb 60664 60665 60667 r60664 (OptReplay.join certDb 60665 60666 60667 r60665 r60666)))) (OptReplay.join certDb 60667 60672 60677 (OptReplay.join certDb 60667 60669 60672 (OptReplay.join certDb 60667 60668 60669 r60667 r60668) (OptReplay.join certDb 60669 60670 60672 r60669 (OptReplay.join certDb 60670 60671 60672 r60670 r60671))) (OptReplay.join certDb 60672 60674 60677 (OptReplay.join certDb 60672 60673 60674 r60672 r60673) (OptReplay.join certDb 60674 60675 60677 r60674 (OptReplay.join certDb 60675 60676 60677 r60675 r60676)))))) (OptReplay.join certDb 60677 60697 60717 (OptReplay.join certDb 60677 60687 60697 (OptReplay.join certDb 60677 60682 60687 (OptReplay.join certDb 60677 60679 60682 (OptReplay.join certDb 60677 60678 60679 r60677 r60678) (OptReplay.join certDb 60679 60680 60682 r60679 (OptReplay.join certDb 60680 60681 60682 r60680 r60681))) (OptReplay.join certDb 60682 60684 60687 (OptReplay.join certDb 60682 60683 60684 r60682 r60683) (OptReplay.join certDb 60684 60685 60687 r60684 (OptReplay.join certDb 60685 60686 60687 r60685 r60686)))) (OptReplay.join certDb 60687 60692 60697 (OptReplay.join certDb 60687 60689 60692 (OptReplay.join certDb 60687 60688 60689 r60687 r60688) (OptReplay.join certDb 60689 60690 60692 r60689 (OptReplay.join certDb 60690 60691 60692 r60690 r60691))) (OptReplay.join certDb 60692 60694 60697 (OptReplay.join certDb 60692 60693 60694 r60692 r60693) (OptReplay.join certDb 60694 60695 60697 r60694 (OptReplay.join certDb 60695 60696 60697 r60695 r60696))))) (OptReplay.join certDb 60697 60707 60717 (OptReplay.join certDb 60697 60702 60707 (OptReplay.join certDb 60697 60699 60702 (OptReplay.join certDb 60697 60698 60699 r60697 r60698) (OptReplay.join certDb 60699 60700 60702 r60699 (OptReplay.join certDb 60700 60701 60702 r60700 r60701))) (OptReplay.join certDb 60702 60704 60707 (OptReplay.join certDb 60702 60703 60704 r60702 r60703) (OptReplay.join certDb 60704 60705 60707 r60704 (OptReplay.join certDb 60705 60706 60707 r60705 r60706)))) (OptReplay.join certDb 60707 60712 60717 (OptReplay.join certDb 60707 60709 60712 (OptReplay.join certDb 60707 60708 60709 r60707 r60708) (OptReplay.join certDb 60709 60710 60712 r60709 (OptReplay.join certDb 60710 60711 60712 r60710 r60711))) (OptReplay.join certDb 60712 60714 60717 (OptReplay.join certDb 60712 60713 60714 r60712 r60713) (OptReplay.join certDb 60714 60715 60717 r60714 (OptReplay.join certDb 60715 60716 60717 r60715 r60716)))))))) (OptReplay.join certDb 60717 60797 60877 (OptReplay.join certDb 60717 60757 60797 (OptReplay.join certDb 60717 60737 60757 (OptReplay.join certDb 60717 60727 60737 (OptReplay.join certDb 60717 60722 60727 (OptReplay.join certDb 60717 60719 60722 (OptReplay.join certDb 60717 60718 60719 r60717 r60718) (OptReplay.join certDb 60719 60720 60722 r60719 (OptReplay.join certDb 60720 60721 60722 r60720 r60721))) (OptReplay.join certDb 60722 60724 60727 (OptReplay.join certDb 60722 60723 60724 r60722 r60723) (OptReplay.join certDb 60724 60725 60727 r60724 (OptReplay.join certDb 60725 60726 60727 r60725 r60726)))) (OptReplay.join certDb 60727 60732 60737 (OptReplay.join certDb 60727 60729 60732 (OptReplay.join certDb 60727 60728 60729 r60727 r60728) (OptReplay.join certDb 60729 60730 60732 r60729 (OptReplay.join certDb 60730 60731 60732 r60730 r60731))) (OptReplay.join certDb 60732 60734 60737 (OptReplay.join certDb 60732 60733 60734 r60732 r60733) (OptReplay.join certDb 60734 60735 60737 r60734 (OptReplay.join certDb 60735 60736 60737 r60735 r60736))))) (OptReplay.join certDb 60737 60747 60757 (OptReplay.join certDb 60737 60742 60747 (OptReplay.join certDb 60737 60739 60742 (OptReplay.join certDb 60737 60738 60739 r60737 r60738) (OptReplay.join certDb 60739 60740 60742 r60739 (OptReplay.join certDb 60740 60741 60742 r60740 r60741))) (OptReplay.join certDb 60742 60744 60747 (OptReplay.join certDb 60742 60743 60744 r60742 r60743) (OptReplay.join certDb 60744 60745 60747 r60744 (OptReplay.join certDb 60745 60746 60747 r60745 r60746)))) (OptReplay.join certDb 60747 60752 60757 (OptReplay.join certDb 60747 60749 60752 (OptReplay.join certDb 60747 60748 60749 r60747 r60748) (OptReplay.join certDb 60749 60750 60752 r60749 (OptReplay.join certDb 60750 60751 60752 r60750 r60751))) (OptReplay.join certDb 60752 60754 60757 (OptReplay.join certDb 60752 60753 60754 r60752 r60753) (OptReplay.join certDb 60754 60755 60757 r60754 (OptReplay.join certDb 60755 60756 60757 r60755 r60756)))))) (OptReplay.join certDb 60757 60777 60797 (OptReplay.join certDb 60757 60767 60777 (OptReplay.join certDb 60757 60762 60767 (OptReplay.join certDb 60757 60759 60762 (OptReplay.join certDb 60757 60758 60759 r60757 r60758) (OptReplay.join certDb 60759 60760 60762 r60759 (OptReplay.join certDb 60760 60761 60762 r60760 r60761))) (OptReplay.join certDb 60762 60764 60767 (OptReplay.join certDb 60762 60763 60764 r60762 r60763) (OptReplay.join certDb 60764 60765 60767 r60764 (OptReplay.join certDb 60765 60766 60767 r60765 r60766)))) (OptReplay.join certDb 60767 60772 60777 (OptReplay.join certDb 60767 60769 60772 (OptReplay.join certDb 60767 60768 60769 r60767 r60768) (OptReplay.join certDb 60769 60770 60772 r60769 (OptReplay.join certDb 60770 60771 60772 r60770 r60771))) (OptReplay.join certDb 60772 60774 60777 (OptReplay.join certDb 60772 60773 60774 r60772 r60773) (OptReplay.join certDb 60774 60775 60777 r60774 (OptReplay.join certDb 60775 60776 60777 r60775 r60776))))) (OptReplay.join certDb 60777 60787 60797 (OptReplay.join certDb 60777 60782 60787 (OptReplay.join certDb 60777 60779 60782 (OptReplay.join certDb 60777 60778 60779 r60777 r60778) (OptReplay.join certDb 60779 60780 60782 r60779 (OptReplay.join certDb 60780 60781 60782 r60780 r60781))) (OptReplay.join certDb 60782 60784 60787 (OptReplay.join certDb 60782 60783 60784 r60782 r60783) (OptReplay.join certDb 60784 60785 60787 r60784 (OptReplay.join certDb 60785 60786 60787 r60785 r60786)))) (OptReplay.join certDb 60787 60792 60797 (OptReplay.join certDb 60787 60789 60792 (OptReplay.join certDb 60787 60788 60789 r60787 r60788) (OptReplay.join certDb 60789 60790 60792 r60789 (OptReplay.join certDb 60790 60791 60792 r60790 r60791))) (OptReplay.join certDb 60792 60794 60797 (OptReplay.join certDb 60792 60793 60794 r60792 r60793) (OptReplay.join certDb 60794 60795 60797 r60794 (OptReplay.join certDb 60795 60796 60797 r60795 r60796))))))) (OptReplay.join certDb 60797 60837 60877 (OptReplay.join certDb 60797 60817 60837 (OptReplay.join certDb 60797 60807 60817 (OptReplay.join certDb 60797 60802 60807 (OptReplay.join certDb 60797 60799 60802 (OptReplay.join certDb 60797 60798 60799 r60797 r60798) (OptReplay.join certDb 60799 60800 60802 r60799 (OptReplay.join certDb 60800 60801 60802 r60800 r60801))) (OptReplay.join certDb 60802 60804 60807 (OptReplay.join certDb 60802 60803 60804 r60802 r60803) (OptReplay.join certDb 60804 60805 60807 r60804 (OptReplay.join certDb 60805 60806 60807 r60805 r60806)))) (OptReplay.join certDb 60807 60812 60817 (OptReplay.join certDb 60807 60809 60812 (OptReplay.join certDb 60807 60808 60809 r60807 r60808) (OptReplay.join certDb 60809 60810 60812 r60809 (OptReplay.join certDb 60810 60811 60812 r60810 r60811))) (OptReplay.join certDb 60812 60814 60817 (OptReplay.join certDb 60812 60813 60814 r60812 r60813) (OptReplay.join certDb 60814 60815 60817 r60814 (OptReplay.join certDb 60815 60816 60817 r60815 r60816))))) (OptReplay.join certDb 60817 60827 60837 (OptReplay.join certDb 60817 60822 60827 (OptReplay.join certDb 60817 60819 60822 (OptReplay.join certDb 60817 60818 60819 r60817 r60818) (OptReplay.join certDb 60819 60820 60822 r60819 (OptReplay.join certDb 60820 60821 60822 r60820 r60821))) (OptReplay.join certDb 60822 60824 60827 (OptReplay.join certDb 60822 60823 60824 r60822 r60823) (OptReplay.join certDb 60824 60825 60827 r60824 (OptReplay.join certDb 60825 60826 60827 r60825 r60826)))) (OptReplay.join certDb 60827 60832 60837 (OptReplay.join certDb 60827 60829 60832 (OptReplay.join certDb 60827 60828 60829 r60827 r60828) (OptReplay.join certDb 60829 60830 60832 r60829 (OptReplay.join certDb 60830 60831 60832 r60830 r60831))) (OptReplay.join certDb 60832 60834 60837 (OptReplay.join certDb 60832 60833 60834 r60832 r60833) (OptReplay.join certDb 60834 60835 60837 r60834 (OptReplay.join certDb 60835 60836 60837 r60835 r60836)))))) (OptReplay.join certDb 60837 60857 60877 (OptReplay.join certDb 60837 60847 60857 (OptReplay.join certDb 60837 60842 60847 (OptReplay.join certDb 60837 60839 60842 (OptReplay.join certDb 60837 60838 60839 r60837 r60838) (OptReplay.join certDb 60839 60840 60842 r60839 (OptReplay.join certDb 60840 60841 60842 r60840 r60841))) (OptReplay.join certDb 60842 60844 60847 (OptReplay.join certDb 60842 60843 60844 r60842 r60843) (OptReplay.join certDb 60844 60845 60847 r60844 (OptReplay.join certDb 60845 60846 60847 r60845 r60846)))) (OptReplay.join certDb 60847 60852 60857 (OptReplay.join certDb 60847 60849 60852 (OptReplay.join certDb 60847 60848 60849 r60847 r60848) (OptReplay.join certDb 60849 60850 60852 r60849 (OptReplay.join certDb 60850 60851 60852 r60850 r60851))) (OptReplay.join certDb 60852 60854 60857 (OptReplay.join certDb 60852 60853 60854 r60852 r60853) (OptReplay.join certDb 60854 60855 60857 r60854 (OptReplay.join certDb 60855 60856 60857 r60855 r60856))))) (OptReplay.join certDb 60857 60867 60877 (OptReplay.join certDb 60857 60862 60867 (OptReplay.join certDb 60857 60859 60862 (OptReplay.join certDb 60857 60858 60859 r60857 r60858) (OptReplay.join certDb 60859 60860 60862 r60859 (OptReplay.join certDb 60860 60861 60862 r60860 r60861))) (OptReplay.join certDb 60862 60864 60867 (OptReplay.join certDb 60862 60863 60864 r60862 r60863) (OptReplay.join certDb 60864 60865 60867 r60864 (OptReplay.join certDb 60865 60866 60867 r60865 r60866)))) (OptReplay.join certDb 60867 60872 60877 (OptReplay.join certDb 60867 60869 60872 (OptReplay.join certDb 60867 60868 60869 r60867 r60868) (OptReplay.join certDb 60869 60870 60872 r60869 (OptReplay.join certDb 60870 60871 60872 r60870 r60871))) (OptReplay.join certDb 60872 60874 60877 (OptReplay.join certDb 60872 60873 60874 r60872 r60873) (OptReplay.join certDb 60874 60875 60877 r60874 (OptReplay.join certDb 60875 60876 60877 r60875 r60876))))))))) (OptReplay.join certDb 60877 61037 61197 (OptReplay.join certDb 60877 60957 61037 (OptReplay.join certDb 60877 60917 60957 (OptReplay.join certDb 60877 60897 60917 (OptReplay.join certDb 60877 60887 60897 (OptReplay.join certDb 60877 60882 60887 (OptReplay.join certDb 60877 60879 60882 (OptReplay.join certDb 60877 60878 60879 r60877 r60878) (OptReplay.join certDb 60879 60880 60882 r60879 (OptReplay.join certDb 60880 60881 60882 r60880 r60881))) (OptReplay.join certDb 60882 60884 60887 (OptReplay.join certDb 60882 60883 60884 r60882 r60883) (OptReplay.join certDb 60884 60885 60887 r60884 (OptReplay.join certDb 60885 60886 60887 r60885 r60886)))) (OptReplay.join certDb 60887 60892 60897 (OptReplay.join certDb 60887 60889 60892 (OptReplay.join certDb 60887 60888 60889 r60887 r60888) (OptReplay.join certDb 60889 60890 60892 r60889 (OptReplay.join certDb 60890 60891 60892 r60890 r60891))) (OptReplay.join certDb 60892 60894 60897 (OptReplay.join certDb 60892 60893 60894 r60892 r60893) (OptReplay.join certDb 60894 60895 60897 r60894 (OptReplay.join certDb 60895 60896 60897 r60895 r60896))))) (OptReplay.join certDb 60897 60907 60917 (OptReplay.join certDb 60897 60902 60907 (OptReplay.join certDb 60897 60899 60902 (OptReplay.join certDb 60897 60898 60899 r60897 r60898) (OptReplay.join certDb 60899 60900 60902 r60899 (OptReplay.join certDb 60900 60901 60902 r60900 r60901))) (OptReplay.join certDb 60902 60904 60907 (OptReplay.join certDb 60902 60903 60904 r60902 r60903) (OptReplay.join certDb 60904 60905 60907 r60904 (OptReplay.join certDb 60905 60906 60907 r60905 r60906)))) (OptReplay.join certDb 60907 60912 60917 (OptReplay.join certDb 60907 60909 60912 (OptReplay.join certDb 60907 60908 60909 r60907 r60908) (OptReplay.join certDb 60909 60910 60912 r60909 (OptReplay.join certDb 60910 60911 60912 r60910 r60911))) (OptReplay.join certDb 60912 60914 60917 (OptReplay.join certDb 60912 60913 60914 r60912 r60913) (OptReplay.join certDb 60914 60915 60917 r60914 (OptReplay.join certDb 60915 60916 60917 r60915 r60916)))))) (OptReplay.join certDb 60917 60937 60957 (OptReplay.join certDb 60917 60927 60937 (OptReplay.join certDb 60917 60922 60927 (OptReplay.join certDb 60917 60919 60922 (OptReplay.join certDb 60917 60918 60919 r60917 r60918) (OptReplay.join certDb 60919 60920 60922 r60919 (OptReplay.join certDb 60920 60921 60922 r60920 r60921))) (OptReplay.join certDb 60922 60924 60927 (OptReplay.join certDb 60922 60923 60924 r60922 r60923) (OptReplay.join certDb 60924 60925 60927 r60924 (OptReplay.join certDb 60925 60926 60927 r60925 r60926)))) (OptReplay.join certDb 60927 60932 60937 (OptReplay.join certDb 60927 60929 60932 (OptReplay.join certDb 60927 60928 60929 r60927 r60928) (OptReplay.join certDb 60929 60930 60932 r60929 (OptReplay.join certDb 60930 60931 60932 r60930 r60931))) (OptReplay.join certDb 60932 60934 60937 (OptReplay.join certDb 60932 60933 60934 r60932 r60933) (OptReplay.join certDb 60934 60935 60937 r60934 (OptReplay.join certDb 60935 60936 60937 r60935 r60936))))) (OptReplay.join certDb 60937 60947 60957 (OptReplay.join certDb 60937 60942 60947 (OptReplay.join certDb 60937 60939 60942 (OptReplay.join certDb 60937 60938 60939 r60937 r60938) (OptReplay.join certDb 60939 60940 60942 r60939 (OptReplay.join certDb 60940 60941 60942 r60940 r60941))) (OptReplay.join certDb 60942 60944 60947 (OptReplay.join certDb 60942 60943 60944 r60942 r60943) (OptReplay.join certDb 60944 60945 60947 r60944 (OptReplay.join certDb 60945 60946 60947 r60945 r60946)))) (OptReplay.join certDb 60947 60952 60957 (OptReplay.join certDb 60947 60949 60952 (OptReplay.join certDb 60947 60948 60949 r60947 r60948) (OptReplay.join certDb 60949 60950 60952 r60949 (OptReplay.join certDb 60950 60951 60952 r60950 r60951))) (OptReplay.join certDb 60952 60954 60957 (OptReplay.join certDb 60952 60953 60954 r60952 r60953) (OptReplay.join certDb 60954 60955 60957 r60954 (OptReplay.join certDb 60955 60956 60957 r60955 r60956))))))) (OptReplay.join certDb 60957 60997 61037 (OptReplay.join certDb 60957 60977 60997 (OptReplay.join certDb 60957 60967 60977 (OptReplay.join certDb 60957 60962 60967 (OptReplay.join certDb 60957 60959 60962 (OptReplay.join certDb 60957 60958 60959 r60957 r60958) (OptReplay.join certDb 60959 60960 60962 r60959 (OptReplay.join certDb 60960 60961 60962 r60960 r60961))) (OptReplay.join certDb 60962 60964 60967 (OptReplay.join certDb 60962 60963 60964 r60962 r60963) (OptReplay.join certDb 60964 60965 60967 r60964 (OptReplay.join certDb 60965 60966 60967 r60965 r60966)))) (OptReplay.join certDb 60967 60972 60977 (OptReplay.join certDb 60967 60969 60972 (OptReplay.join certDb 60967 60968 60969 r60967 r60968) (OptReplay.join certDb 60969 60970 60972 r60969 (OptReplay.join certDb 60970 60971 60972 r60970 r60971))) (OptReplay.join certDb 60972 60974 60977 (OptReplay.join certDb 60972 60973 60974 r60972 r60973) (OptReplay.join certDb 60974 60975 60977 r60974 (OptReplay.join certDb 60975 60976 60977 r60975 r60976))))) (OptReplay.join certDb 60977 60987 60997 (OptReplay.join certDb 60977 60982 60987 (OptReplay.join certDb 60977 60979 60982 (OptReplay.join certDb 60977 60978 60979 r60977 r60978) (OptReplay.join certDb 60979 60980 60982 r60979 (OptReplay.join certDb 60980 60981 60982 r60980 r60981))) (OptReplay.join certDb 60982 60984 60987 (OptReplay.join certDb 60982 60983 60984 r60982 r60983) (OptReplay.join certDb 60984 60985 60987 r60984 (OptReplay.join certDb 60985 60986 60987 r60985 r60986)))) (OptReplay.join certDb 60987 60992 60997 (OptReplay.join certDb 60987 60989 60992 (OptReplay.join certDb 60987 60988 60989 r60987 r60988) (OptReplay.join certDb 60989 60990 60992 r60989 (OptReplay.join certDb 60990 60991 60992 r60990 r60991))) (OptReplay.join certDb 60992 60994 60997 (OptReplay.join certDb 60992 60993 60994 r60992 r60993) (OptReplay.join certDb 60994 60995 60997 r60994 (OptReplay.join certDb 60995 60996 60997 r60995 r60996)))))) (OptReplay.join certDb 60997 61017 61037 (OptReplay.join certDb 60997 61007 61017 (OptReplay.join certDb 60997 61002 61007 (OptReplay.join certDb 60997 60999 61002 (OptReplay.join certDb 60997 60998 60999 r60997 r60998) (OptReplay.join certDb 60999 61000 61002 r60999 (OptReplay.join certDb 61000 61001 61002 r61000 r61001))) (OptReplay.join certDb 61002 61004 61007 (OptReplay.join certDb 61002 61003 61004 r61002 r61003) (OptReplay.join certDb 61004 61005 61007 r61004 (OptReplay.join certDb 61005 61006 61007 r61005 r61006)))) (OptReplay.join certDb 61007 61012 61017 (OptReplay.join certDb 61007 61009 61012 (OptReplay.join certDb 61007 61008 61009 r61007 r61008) (OptReplay.join certDb 61009 61010 61012 r61009 (OptReplay.join certDb 61010 61011 61012 r61010 r61011))) (OptReplay.join certDb 61012 61014 61017 (OptReplay.join certDb 61012 61013 61014 r61012 r61013) (OptReplay.join certDb 61014 61015 61017 r61014 (OptReplay.join certDb 61015 61016 61017 r61015 r61016))))) (OptReplay.join certDb 61017 61027 61037 (OptReplay.join certDb 61017 61022 61027 (OptReplay.join certDb 61017 61019 61022 (OptReplay.join certDb 61017 61018 61019 r61017 r61018) (OptReplay.join certDb 61019 61020 61022 r61019 (OptReplay.join certDb 61020 61021 61022 r61020 r61021))) (OptReplay.join certDb 61022 61024 61027 (OptReplay.join certDb 61022 61023 61024 r61022 r61023) (OptReplay.join certDb 61024 61025 61027 r61024 (OptReplay.join certDb 61025 61026 61027 r61025 r61026)))) (OptReplay.join certDb 61027 61032 61037 (OptReplay.join certDb 61027 61029 61032 (OptReplay.join certDb 61027 61028 61029 r61027 r61028) (OptReplay.join certDb 61029 61030 61032 r61029 (OptReplay.join certDb 61030 61031 61032 r61030 r61031))) (OptReplay.join certDb 61032 61034 61037 (OptReplay.join certDb 61032 61033 61034 r61032 r61033) (OptReplay.join certDb 61034 61035 61037 r61034 (OptReplay.join certDb 61035 61036 61037 r61035 r61036)))))))) (OptReplay.join certDb 61037 61117 61197 (OptReplay.join certDb 61037 61077 61117 (OptReplay.join certDb 61037 61057 61077 (OptReplay.join certDb 61037 61047 61057 (OptReplay.join certDb 61037 61042 61047 (OptReplay.join certDb 61037 61039 61042 (OptReplay.join certDb 61037 61038 61039 r61037 r61038) (OptReplay.join certDb 61039 61040 61042 r61039 (OptReplay.join certDb 61040 61041 61042 r61040 r61041))) (OptReplay.join certDb 61042 61044 61047 (OptReplay.join certDb 61042 61043 61044 r61042 r61043) (OptReplay.join certDb 61044 61045 61047 r61044 (OptReplay.join certDb 61045 61046 61047 r61045 r61046)))) (OptReplay.join certDb 61047 61052 61057 (OptReplay.join certDb 61047 61049 61052 (OptReplay.join certDb 61047 61048 61049 r61047 r61048) (OptReplay.join certDb 61049 61050 61052 r61049 (OptReplay.join certDb 61050 61051 61052 r61050 r61051))) (OptReplay.join certDb 61052 61054 61057 (OptReplay.join certDb 61052 61053 61054 r61052 r61053) (OptReplay.join certDb 61054 61055 61057 r61054 (OptReplay.join certDb 61055 61056 61057 r61055 r61056))))) (OptReplay.join certDb 61057 61067 61077 (OptReplay.join certDb 61057 61062 61067 (OptReplay.join certDb 61057 61059 61062 (OptReplay.join certDb 61057 61058 61059 r61057 r61058) (OptReplay.join certDb 61059 61060 61062 r61059 (OptReplay.join certDb 61060 61061 61062 r61060 r61061))) (OptReplay.join certDb 61062 61064 61067 (OptReplay.join certDb 61062 61063 61064 r61062 r61063) (OptReplay.join certDb 61064 61065 61067 r61064 (OptReplay.join certDb 61065 61066 61067 r61065 r61066)))) (OptReplay.join certDb 61067 61072 61077 (OptReplay.join certDb 61067 61069 61072 (OptReplay.join certDb 61067 61068 61069 r61067 r61068) (OptReplay.join certDb 61069 61070 61072 r61069 (OptReplay.join certDb 61070 61071 61072 r61070 r61071))) (OptReplay.join certDb 61072 61074 61077 (OptReplay.join certDb 61072 61073 61074 r61072 r61073) (OptReplay.join certDb 61074 61075 61077 r61074 (OptReplay.join certDb 61075 61076 61077 r61075 r61076)))))) (OptReplay.join certDb 61077 61097 61117 (OptReplay.join certDb 61077 61087 61097 (OptReplay.join certDb 61077 61082 61087 (OptReplay.join certDb 61077 61079 61082 (OptReplay.join certDb 61077 61078 61079 r61077 r61078) (OptReplay.join certDb 61079 61080 61082 r61079 (OptReplay.join certDb 61080 61081 61082 r61080 r61081))) (OptReplay.join certDb 61082 61084 61087 (OptReplay.join certDb 61082 61083 61084 r61082 r61083) (OptReplay.join certDb 61084 61085 61087 r61084 (OptReplay.join certDb 61085 61086 61087 r61085 r61086)))) (OptReplay.join certDb 61087 61092 61097 (OptReplay.join certDb 61087 61089 61092 (OptReplay.join certDb 61087 61088 61089 r61087 r61088) (OptReplay.join certDb 61089 61090 61092 r61089 (OptReplay.join certDb 61090 61091 61092 r61090 r61091))) (OptReplay.join certDb 61092 61094 61097 (OptReplay.join certDb 61092 61093 61094 r61092 r61093) (OptReplay.join certDb 61094 61095 61097 r61094 (OptReplay.join certDb 61095 61096 61097 r61095 r61096))))) (OptReplay.join certDb 61097 61107 61117 (OptReplay.join certDb 61097 61102 61107 (OptReplay.join certDb 61097 61099 61102 (OptReplay.join certDb 61097 61098 61099 r61097 r61098) (OptReplay.join certDb 61099 61100 61102 r61099 (OptReplay.join certDb 61100 61101 61102 r61100 r61101))) (OptReplay.join certDb 61102 61104 61107 (OptReplay.join certDb 61102 61103 61104 r61102 r61103) (OptReplay.join certDb 61104 61105 61107 r61104 (OptReplay.join certDb 61105 61106 61107 r61105 r61106)))) (OptReplay.join certDb 61107 61112 61117 (OptReplay.join certDb 61107 61109 61112 (OptReplay.join certDb 61107 61108 61109 r61107 r61108) (OptReplay.join certDb 61109 61110 61112 r61109 (OptReplay.join certDb 61110 61111 61112 r61110 r61111))) (OptReplay.join certDb 61112 61114 61117 (OptReplay.join certDb 61112 61113 61114 r61112 r61113) (OptReplay.join certDb 61114 61115 61117 r61114 (OptReplay.join certDb 61115 61116 61117 r61115 r61116))))))) (OptReplay.join certDb 61117 61157 61197 (OptReplay.join certDb 61117 61137 61157 (OptReplay.join certDb 61117 61127 61137 (OptReplay.join certDb 61117 61122 61127 (OptReplay.join certDb 61117 61119 61122 (OptReplay.join certDb 61117 61118 61119 r61117 r61118) (OptReplay.join certDb 61119 61120 61122 r61119 (OptReplay.join certDb 61120 61121 61122 r61120 r61121))) (OptReplay.join certDb 61122 61124 61127 (OptReplay.join certDb 61122 61123 61124 r61122 r61123) (OptReplay.join certDb 61124 61125 61127 r61124 (OptReplay.join certDb 61125 61126 61127 r61125 r61126)))) (OptReplay.join certDb 61127 61132 61137 (OptReplay.join certDb 61127 61129 61132 (OptReplay.join certDb 61127 61128 61129 r61127 r61128) (OptReplay.join certDb 61129 61130 61132 r61129 (OptReplay.join certDb 61130 61131 61132 r61130 r61131))) (OptReplay.join certDb 61132 61134 61137 (OptReplay.join certDb 61132 61133 61134 r61132 r61133) (OptReplay.join certDb 61134 61135 61137 r61134 (OptReplay.join certDb 61135 61136 61137 r61135 r61136))))) (OptReplay.join certDb 61137 61147 61157 (OptReplay.join certDb 61137 61142 61147 (OptReplay.join certDb 61137 61139 61142 (OptReplay.join certDb 61137 61138 61139 r61137 r61138) (OptReplay.join certDb 61139 61140 61142 r61139 (OptReplay.join certDb 61140 61141 61142 r61140 r61141))) (OptReplay.join certDb 61142 61144 61147 (OptReplay.join certDb 61142 61143 61144 r61142 r61143) (OptReplay.join certDb 61144 61145 61147 r61144 (OptReplay.join certDb 61145 61146 61147 r61145 r61146)))) (OptReplay.join certDb 61147 61152 61157 (OptReplay.join certDb 61147 61149 61152 (OptReplay.join certDb 61147 61148 61149 r61147 r61148) (OptReplay.join certDb 61149 61150 61152 r61149 (OptReplay.join certDb 61150 61151 61152 r61150 r61151))) (OptReplay.join certDb 61152 61154 61157 (OptReplay.join certDb 61152 61153 61154 r61152 r61153) (OptReplay.join certDb 61154 61155 61157 r61154 (OptReplay.join certDb 61155 61156 61157 r61155 r61156)))))) (OptReplay.join certDb 61157 61177 61197 (OptReplay.join certDb 61157 61167 61177 (OptReplay.join certDb 61157 61162 61167 (OptReplay.join certDb 61157 61159 61162 (OptReplay.join certDb 61157 61158 61159 r61157 r61158) (OptReplay.join certDb 61159 61160 61162 r61159 (OptReplay.join certDb 61160 61161 61162 r61160 r61161))) (OptReplay.join certDb 61162 61164 61167 (OptReplay.join certDb 61162 61163 61164 r61162 r61163) (OptReplay.join certDb 61164 61165 61167 r61164 (OptReplay.join certDb 61165 61166 61167 r61165 r61166)))) (OptReplay.join certDb 61167 61172 61177 (OptReplay.join certDb 61167 61169 61172 (OptReplay.join certDb 61167 61168 61169 r61167 r61168) (OptReplay.join certDb 61169 61170 61172 r61169 (OptReplay.join certDb 61170 61171 61172 r61170 r61171))) (OptReplay.join certDb 61172 61174 61177 (OptReplay.join certDb 61172 61173 61174 r61172 r61173) (OptReplay.join certDb 61174 61175 61177 r61174 (OptReplay.join certDb 61175 61176 61177 r61175 r61176))))) (OptReplay.join certDb 61177 61187 61197 (OptReplay.join certDb 61177 61182 61187 (OptReplay.join certDb 61177 61179 61182 (OptReplay.join certDb 61177 61178 61179 r61177 r61178) (OptReplay.join certDb 61179 61180 61182 r61179 (OptReplay.join certDb 61180 61181 61182 r61180 r61181))) (OptReplay.join certDb 61182 61184 61187 (OptReplay.join certDb 61182 61183 61184 r61182 r61183) (OptReplay.join certDb 61184 61185 61187 r61184 (OptReplay.join certDb 61185 61186 61187 r61185 r61186)))) (OptReplay.join certDb 61187 61192 61197 (OptReplay.join certDb 61187 61189 61192 (OptReplay.join certDb 61187 61188 61189 r61187 r61188) (OptReplay.join certDb 61189 61190 61192 r61189 (OptReplay.join certDb 61190 61191 61192 r61190 r61191))) (OptReplay.join certDb 61192 61194 61197 (OptReplay.join certDb 61192 61193 61194 r61192 r61193) (OptReplay.join certDb 61194 61195 61197 r61194 (OptReplay.join certDb 61195 61196 61197 r61195 r61196)))))))))) (OptReplay.join certDb 61197 61517 61837 (OptReplay.join certDb 61197 61357 61517 (OptReplay.join certDb 61197 61277 61357 (OptReplay.join certDb 61197 61237 61277 (OptReplay.join certDb 61197 61217 61237 (OptReplay.join certDb 61197 61207 61217 (OptReplay.join certDb 61197 61202 61207 (OptReplay.join certDb 61197 61199 61202 (OptReplay.join certDb 61197 61198 61199 r61197 r61198) (OptReplay.join certDb 61199 61200 61202 r61199 (OptReplay.join certDb 61200 61201 61202 r61200 r61201))) (OptReplay.join certDb 61202 61204 61207 (OptReplay.join certDb 61202 61203 61204 r61202 r61203) (OptReplay.join certDb 61204 61205 61207 r61204 (OptReplay.join certDb 61205 61206 61207 r61205 r61206)))) (OptReplay.join certDb 61207 61212 61217 (OptReplay.join certDb 61207 61209 61212 (OptReplay.join certDb 61207 61208 61209 r61207 r61208) (OptReplay.join certDb 61209 61210 61212 r61209 (OptReplay.join certDb 61210 61211 61212 r61210 r61211))) (OptReplay.join certDb 61212 61214 61217 (OptReplay.join certDb 61212 61213 61214 r61212 r61213) (OptReplay.join certDb 61214 61215 61217 r61214 (OptReplay.join certDb 61215 61216 61217 r61215 r61216))))) (OptReplay.join certDb 61217 61227 61237 (OptReplay.join certDb 61217 61222 61227 (OptReplay.join certDb 61217 61219 61222 (OptReplay.join certDb 61217 61218 61219 r61217 r61218) (OptReplay.join certDb 61219 61220 61222 r61219 (OptReplay.join certDb 61220 61221 61222 r61220 r61221))) (OptReplay.join certDb 61222 61224 61227 (OptReplay.join certDb 61222 61223 61224 r61222 r61223) (OptReplay.join certDb 61224 61225 61227 r61224 (OptReplay.join certDb 61225 61226 61227 r61225 r61226)))) (OptReplay.join certDb 61227 61232 61237 (OptReplay.join certDb 61227 61229 61232 (OptReplay.join certDb 61227 61228 61229 r61227 r61228) (OptReplay.join certDb 61229 61230 61232 r61229 (OptReplay.join certDb 61230 61231 61232 r61230 r61231))) (OptReplay.join certDb 61232 61234 61237 (OptReplay.join certDb 61232 61233 61234 r61232 r61233) (OptReplay.join certDb 61234 61235 61237 r61234 (OptReplay.join certDb 61235 61236 61237 r61235 r61236)))))) (OptReplay.join certDb 61237 61257 61277 (OptReplay.join certDb 61237 61247 61257 (OptReplay.join certDb 61237 61242 61247 (OptReplay.join certDb 61237 61239 61242 (OptReplay.join certDb 61237 61238 61239 r61237 r61238) (OptReplay.join certDb 61239 61240 61242 r61239 (OptReplay.join certDb 61240 61241 61242 r61240 r61241))) (OptReplay.join certDb 61242 61244 61247 (OptReplay.join certDb 61242 61243 61244 r61242 r61243) (OptReplay.join certDb 61244 61245 61247 r61244 (OptReplay.join certDb 61245 61246 61247 r61245 r61246)))) (OptReplay.join certDb 61247 61252 61257 (OptReplay.join certDb 61247 61249 61252 (OptReplay.join certDb 61247 61248 61249 r61247 r61248) (OptReplay.join certDb 61249 61250 61252 r61249 (OptReplay.join certDb 61250 61251 61252 r61250 r61251))) (OptReplay.join certDb 61252 61254 61257 (OptReplay.join certDb 61252 61253 61254 r61252 r61253) (OptReplay.join certDb 61254 61255 61257 r61254 (OptReplay.join certDb 61255 61256 61257 r61255 r61256))))) (OptReplay.join certDb 61257 61267 61277 (OptReplay.join certDb 61257 61262 61267 (OptReplay.join certDb 61257 61259 61262 (OptReplay.join certDb 61257 61258 61259 r61257 r61258) (OptReplay.join certDb 61259 61260 61262 r61259 (OptReplay.join certDb 61260 61261 61262 r61260 r61261))) (OptReplay.join certDb 61262 61264 61267 (OptReplay.join certDb 61262 61263 61264 r61262 r61263) (OptReplay.join certDb 61264 61265 61267 r61264 (OptReplay.join certDb 61265 61266 61267 r61265 r61266)))) (OptReplay.join certDb 61267 61272 61277 (OptReplay.join certDb 61267 61269 61272 (OptReplay.join certDb 61267 61268 61269 r61267 r61268) (OptReplay.join certDb 61269 61270 61272 r61269 (OptReplay.join certDb 61270 61271 61272 r61270 r61271))) (OptReplay.join certDb 61272 61274 61277 (OptReplay.join certDb 61272 61273 61274 r61272 r61273) (OptReplay.join certDb 61274 61275 61277 r61274 (OptReplay.join certDb 61275 61276 61277 r61275 r61276))))))) (OptReplay.join certDb 61277 61317 61357 (OptReplay.join certDb 61277 61297 61317 (OptReplay.join certDb 61277 61287 61297 (OptReplay.join certDb 61277 61282 61287 (OptReplay.join certDb 61277 61279 61282 (OptReplay.join certDb 61277 61278 61279 r61277 r61278) (OptReplay.join certDb 61279 61280 61282 r61279 (OptReplay.join certDb 61280 61281 61282 r61280 r61281))) (OptReplay.join certDb 61282 61284 61287 (OptReplay.join certDb 61282 61283 61284 r61282 r61283) (OptReplay.join certDb 61284 61285 61287 r61284 (OptReplay.join certDb 61285 61286 61287 r61285 r61286)))) (OptReplay.join certDb 61287 61292 61297 (OptReplay.join certDb 61287 61289 61292 (OptReplay.join certDb 61287 61288 61289 r61287 r61288) (OptReplay.join certDb 61289 61290 61292 r61289 (OptReplay.join certDb 61290 61291 61292 r61290 r61291))) (OptReplay.join certDb 61292 61294 61297 (OptReplay.join certDb 61292 61293 61294 r61292 r61293) (OptReplay.join certDb 61294 61295 61297 r61294 (OptReplay.join certDb 61295 61296 61297 r61295 r61296))))) (OptReplay.join certDb 61297 61307 61317 (OptReplay.join certDb 61297 61302 61307 (OptReplay.join certDb 61297 61299 61302 (OptReplay.join certDb 61297 61298 61299 r61297 r61298) (OptReplay.join certDb 61299 61300 61302 r61299 (OptReplay.join certDb 61300 61301 61302 r61300 r61301))) (OptReplay.join certDb 61302 61304 61307 (OptReplay.join certDb 61302 61303 61304 r61302 r61303) (OptReplay.join certDb 61304 61305 61307 r61304 (OptReplay.join certDb 61305 61306 61307 r61305 r61306)))) (OptReplay.join certDb 61307 61312 61317 (OptReplay.join certDb 61307 61309 61312 (OptReplay.join certDb 61307 61308 61309 r61307 r61308) (OptReplay.join certDb 61309 61310 61312 r61309 (OptReplay.join certDb 61310 61311 61312 r61310 r61311))) (OptReplay.join certDb 61312 61314 61317 (OptReplay.join certDb 61312 61313 61314 r61312 r61313) (OptReplay.join certDb 61314 61315 61317 r61314 (OptReplay.join certDb 61315 61316 61317 r61315 r61316)))))) (OptReplay.join certDb 61317 61337 61357 (OptReplay.join certDb 61317 61327 61337 (OptReplay.join certDb 61317 61322 61327 (OptReplay.join certDb 61317 61319 61322 (OptReplay.join certDb 61317 61318 61319 r61317 r61318) (OptReplay.join certDb 61319 61320 61322 r61319 (OptReplay.join certDb 61320 61321 61322 r61320 r61321))) (OptReplay.join certDb 61322 61324 61327 (OptReplay.join certDb 61322 61323 61324 r61322 r61323) (OptReplay.join certDb 61324 61325 61327 r61324 (OptReplay.join certDb 61325 61326 61327 r61325 r61326)))) (OptReplay.join certDb 61327 61332 61337 (OptReplay.join certDb 61327 61329 61332 (OptReplay.join certDb 61327 61328 61329 r61327 r61328) (OptReplay.join certDb 61329 61330 61332 r61329 (OptReplay.join certDb 61330 61331 61332 r61330 r61331))) (OptReplay.join certDb 61332 61334 61337 (OptReplay.join certDb 61332 61333 61334 r61332 r61333) (OptReplay.join certDb 61334 61335 61337 r61334 (OptReplay.join certDb 61335 61336 61337 r61335 r61336))))) (OptReplay.join certDb 61337 61347 61357 (OptReplay.join certDb 61337 61342 61347 (OptReplay.join certDb 61337 61339 61342 (OptReplay.join certDb 61337 61338 61339 r61337 r61338) (OptReplay.join certDb 61339 61340 61342 r61339 (OptReplay.join certDb 61340 61341 61342 r61340 r61341))) (OptReplay.join certDb 61342 61344 61347 (OptReplay.join certDb 61342 61343 61344 r61342 r61343) (OptReplay.join certDb 61344 61345 61347 r61344 (OptReplay.join certDb 61345 61346 61347 r61345 r61346)))) (OptReplay.join certDb 61347 61352 61357 (OptReplay.join certDb 61347 61349 61352 (OptReplay.join certDb 61347 61348 61349 r61347 r61348) (OptReplay.join certDb 61349 61350 61352 r61349 (OptReplay.join certDb 61350 61351 61352 r61350 r61351))) (OptReplay.join certDb 61352 61354 61357 (OptReplay.join certDb 61352 61353 61354 r61352 r61353) (OptReplay.join certDb 61354 61355 61357 r61354 (OptReplay.join certDb 61355 61356 61357 r61355 r61356)))))))) (OptReplay.join certDb 61357 61437 61517 (OptReplay.join certDb 61357 61397 61437 (OptReplay.join certDb 61357 61377 61397 (OptReplay.join certDb 61357 61367 61377 (OptReplay.join certDb 61357 61362 61367 (OptReplay.join certDb 61357 61359 61362 (OptReplay.join certDb 61357 61358 61359 r61357 r61358) (OptReplay.join certDb 61359 61360 61362 r61359 (OptReplay.join certDb 61360 61361 61362 r61360 r61361))) (OptReplay.join certDb 61362 61364 61367 (OptReplay.join certDb 61362 61363 61364 r61362 r61363) (OptReplay.join certDb 61364 61365 61367 r61364 (OptReplay.join certDb 61365 61366 61367 r61365 r61366)))) (OptReplay.join certDb 61367 61372 61377 (OptReplay.join certDb 61367 61369 61372 (OptReplay.join certDb 61367 61368 61369 r61367 r61368) (OptReplay.join certDb 61369 61370 61372 r61369 (OptReplay.join certDb 61370 61371 61372 r61370 r61371))) (OptReplay.join certDb 61372 61374 61377 (OptReplay.join certDb 61372 61373 61374 r61372 r61373) (OptReplay.join certDb 61374 61375 61377 r61374 (OptReplay.join certDb 61375 61376 61377 r61375 r61376))))) (OptReplay.join certDb 61377 61387 61397 (OptReplay.join certDb 61377 61382 61387 (OptReplay.join certDb 61377 61379 61382 (OptReplay.join certDb 61377 61378 61379 r61377 r61378) (OptReplay.join certDb 61379 61380 61382 r61379 (OptReplay.join certDb 61380 61381 61382 r61380 r61381))) (OptReplay.join certDb 61382 61384 61387 (OptReplay.join certDb 61382 61383 61384 r61382 r61383) (OptReplay.join certDb 61384 61385 61387 r61384 (OptReplay.join certDb 61385 61386 61387 r61385 r61386)))) (OptReplay.join certDb 61387 61392 61397 (OptReplay.join certDb 61387 61389 61392 (OptReplay.join certDb 61387 61388 61389 r61387 r61388) (OptReplay.join certDb 61389 61390 61392 r61389 (OptReplay.join certDb 61390 61391 61392 r61390 r61391))) (OptReplay.join certDb 61392 61394 61397 (OptReplay.join certDb 61392 61393 61394 r61392 r61393) (OptReplay.join certDb 61394 61395 61397 r61394 (OptReplay.join certDb 61395 61396 61397 r61395 r61396)))))) (OptReplay.join certDb 61397 61417 61437 (OptReplay.join certDb 61397 61407 61417 (OptReplay.join certDb 61397 61402 61407 (OptReplay.join certDb 61397 61399 61402 (OptReplay.join certDb 61397 61398 61399 r61397 r61398) (OptReplay.join certDb 61399 61400 61402 r61399 (OptReplay.join certDb 61400 61401 61402 r61400 r61401))) (OptReplay.join certDb 61402 61404 61407 (OptReplay.join certDb 61402 61403 61404 r61402 r61403) (OptReplay.join certDb 61404 61405 61407 r61404 (OptReplay.join certDb 61405 61406 61407 r61405 r61406)))) (OptReplay.join certDb 61407 61412 61417 (OptReplay.join certDb 61407 61409 61412 (OptReplay.join certDb 61407 61408 61409 r61407 r61408) (OptReplay.join certDb 61409 61410 61412 r61409 (OptReplay.join certDb 61410 61411 61412 r61410 r61411))) (OptReplay.join certDb 61412 61414 61417 (OptReplay.join certDb 61412 61413 61414 r61412 r61413) (OptReplay.join certDb 61414 61415 61417 r61414 (OptReplay.join certDb 61415 61416 61417 r61415 r61416))))) (OptReplay.join certDb 61417 61427 61437 (OptReplay.join certDb 61417 61422 61427 (OptReplay.join certDb 61417 61419 61422 (OptReplay.join certDb 61417 61418 61419 r61417 r61418) (OptReplay.join certDb 61419 61420 61422 r61419 (OptReplay.join certDb 61420 61421 61422 r61420 r61421))) (OptReplay.join certDb 61422 61424 61427 (OptReplay.join certDb 61422 61423 61424 r61422 r61423) (OptReplay.join certDb 61424 61425 61427 r61424 (OptReplay.join certDb 61425 61426 61427 r61425 r61426)))) (OptReplay.join certDb 61427 61432 61437 (OptReplay.join certDb 61427 61429 61432 (OptReplay.join certDb 61427 61428 61429 r61427 r61428) (OptReplay.join certDb 61429 61430 61432 r61429 (OptReplay.join certDb 61430 61431 61432 r61430 r61431))) (OptReplay.join certDb 61432 61434 61437 (OptReplay.join certDb 61432 61433 61434 r61432 r61433) (OptReplay.join certDb 61434 61435 61437 r61434 (OptReplay.join certDb 61435 61436 61437 r61435 r61436))))))) (OptReplay.join certDb 61437 61477 61517 (OptReplay.join certDb 61437 61457 61477 (OptReplay.join certDb 61437 61447 61457 (OptReplay.join certDb 61437 61442 61447 (OptReplay.join certDb 61437 61439 61442 (OptReplay.join certDb 61437 61438 61439 r61437 r61438) (OptReplay.join certDb 61439 61440 61442 r61439 (OptReplay.join certDb 61440 61441 61442 r61440 r61441))) (OptReplay.join certDb 61442 61444 61447 (OptReplay.join certDb 61442 61443 61444 r61442 r61443) (OptReplay.join certDb 61444 61445 61447 r61444 (OptReplay.join certDb 61445 61446 61447 r61445 r61446)))) (OptReplay.join certDb 61447 61452 61457 (OptReplay.join certDb 61447 61449 61452 (OptReplay.join certDb 61447 61448 61449 r61447 r61448) (OptReplay.join certDb 61449 61450 61452 r61449 (OptReplay.join certDb 61450 61451 61452 r61450 r61451))) (OptReplay.join certDb 61452 61454 61457 (OptReplay.join certDb 61452 61453 61454 r61452 r61453) (OptReplay.join certDb 61454 61455 61457 r61454 (OptReplay.join certDb 61455 61456 61457 r61455 r61456))))) (OptReplay.join certDb 61457 61467 61477 (OptReplay.join certDb 61457 61462 61467 (OptReplay.join certDb 61457 61459 61462 (OptReplay.join certDb 61457 61458 61459 r61457 r61458) (OptReplay.join certDb 61459 61460 61462 r61459 (OptReplay.join certDb 61460 61461 61462 r61460 r61461))) (OptReplay.join certDb 61462 61464 61467 (OptReplay.join certDb 61462 61463 61464 r61462 r61463) (OptReplay.join certDb 61464 61465 61467 r61464 (OptReplay.join certDb 61465 61466 61467 r61465 r61466)))) (OptReplay.join certDb 61467 61472 61477 (OptReplay.join certDb 61467 61469 61472 (OptReplay.join certDb 61467 61468 61469 r61467 r61468) (OptReplay.join certDb 61469 61470 61472 r61469 (OptReplay.join certDb 61470 61471 61472 r61470 r61471))) (OptReplay.join certDb 61472 61474 61477 (OptReplay.join certDb 61472 61473 61474 r61472 r61473) (OptReplay.join certDb 61474 61475 61477 r61474 (OptReplay.join certDb 61475 61476 61477 r61475 r61476)))))) (OptReplay.join certDb 61477 61497 61517 (OptReplay.join certDb 61477 61487 61497 (OptReplay.join certDb 61477 61482 61487 (OptReplay.join certDb 61477 61479 61482 (OptReplay.join certDb 61477 61478 61479 r61477 r61478) (OptReplay.join certDb 61479 61480 61482 r61479 (OptReplay.join certDb 61480 61481 61482 r61480 r61481))) (OptReplay.join certDb 61482 61484 61487 (OptReplay.join certDb 61482 61483 61484 r61482 r61483) (OptReplay.join certDb 61484 61485 61487 r61484 (OptReplay.join certDb 61485 61486 61487 r61485 r61486)))) (OptReplay.join certDb 61487 61492 61497 (OptReplay.join certDb 61487 61489 61492 (OptReplay.join certDb 61487 61488 61489 r61487 r61488) (OptReplay.join certDb 61489 61490 61492 r61489 (OptReplay.join certDb 61490 61491 61492 r61490 r61491))) (OptReplay.join certDb 61492 61494 61497 (OptReplay.join certDb 61492 61493 61494 r61492 r61493) (OptReplay.join certDb 61494 61495 61497 r61494 (OptReplay.join certDb 61495 61496 61497 r61495 r61496))))) (OptReplay.join certDb 61497 61507 61517 (OptReplay.join certDb 61497 61502 61507 (OptReplay.join certDb 61497 61499 61502 (OptReplay.join certDb 61497 61498 61499 r61497 r61498) (OptReplay.join certDb 61499 61500 61502 r61499 (OptReplay.join certDb 61500 61501 61502 r61500 r61501))) (OptReplay.join certDb 61502 61504 61507 (OptReplay.join certDb 61502 61503 61504 r61502 r61503) (OptReplay.join certDb 61504 61505 61507 r61504 (OptReplay.join certDb 61505 61506 61507 r61505 r61506)))) (OptReplay.join certDb 61507 61512 61517 (OptReplay.join certDb 61507 61509 61512 (OptReplay.join certDb 61507 61508 61509 r61507 r61508) (OptReplay.join certDb 61509 61510 61512 r61509 (OptReplay.join certDb 61510 61511 61512 r61510 r61511))) (OptReplay.join certDb 61512 61514 61517 (OptReplay.join certDb 61512 61513 61514 r61512 r61513) (OptReplay.join certDb 61514 61515 61517 r61514 (OptReplay.join certDb 61515 61516 61517 r61515 r61516))))))))) (OptReplay.join certDb 61517 61677 61837 (OptReplay.join certDb 61517 61597 61677 (OptReplay.join certDb 61517 61557 61597 (OptReplay.join certDb 61517 61537 61557 (OptReplay.join certDb 61517 61527 61537 (OptReplay.join certDb 61517 61522 61527 (OptReplay.join certDb 61517 61519 61522 (OptReplay.join certDb 61517 61518 61519 r61517 r61518) (OptReplay.join certDb 61519 61520 61522 r61519 (OptReplay.join certDb 61520 61521 61522 r61520 r61521))) (OptReplay.join certDb 61522 61524 61527 (OptReplay.join certDb 61522 61523 61524 r61522 r61523) (OptReplay.join certDb 61524 61525 61527 r61524 (OptReplay.join certDb 61525 61526 61527 r61525 r61526)))) (OptReplay.join certDb 61527 61532 61537 (OptReplay.join certDb 61527 61529 61532 (OptReplay.join certDb 61527 61528 61529 r61527 r61528) (OptReplay.join certDb 61529 61530 61532 r61529 (OptReplay.join certDb 61530 61531 61532 r61530 r61531))) (OptReplay.join certDb 61532 61534 61537 (OptReplay.join certDb 61532 61533 61534 r61532 r61533) (OptReplay.join certDb 61534 61535 61537 r61534 (OptReplay.join certDb 61535 61536 61537 r61535 r61536))))) (OptReplay.join certDb 61537 61547 61557 (OptReplay.join certDb 61537 61542 61547 (OptReplay.join certDb 61537 61539 61542 (OptReplay.join certDb 61537 61538 61539 r61537 r61538) (OptReplay.join certDb 61539 61540 61542 r61539 (OptReplay.join certDb 61540 61541 61542 r61540 r61541))) (OptReplay.join certDb 61542 61544 61547 (OptReplay.join certDb 61542 61543 61544 r61542 r61543) (OptReplay.join certDb 61544 61545 61547 r61544 (OptReplay.join certDb 61545 61546 61547 r61545 r61546)))) (OptReplay.join certDb 61547 61552 61557 (OptReplay.join certDb 61547 61549 61552 (OptReplay.join certDb 61547 61548 61549 r61547 r61548) (OptReplay.join certDb 61549 61550 61552 r61549 (OptReplay.join certDb 61550 61551 61552 r61550 r61551))) (OptReplay.join certDb 61552 61554 61557 (OptReplay.join certDb 61552 61553 61554 r61552 r61553) (OptReplay.join certDb 61554 61555 61557 r61554 (OptReplay.join certDb 61555 61556 61557 r61555 r61556)))))) (OptReplay.join certDb 61557 61577 61597 (OptReplay.join certDb 61557 61567 61577 (OptReplay.join certDb 61557 61562 61567 (OptReplay.join certDb 61557 61559 61562 (OptReplay.join certDb 61557 61558 61559 r61557 r61558) (OptReplay.join certDb 61559 61560 61562 r61559 (OptReplay.join certDb 61560 61561 61562 r61560 r61561))) (OptReplay.join certDb 61562 61564 61567 (OptReplay.join certDb 61562 61563 61564 r61562 r61563) (OptReplay.join certDb 61564 61565 61567 r61564 (OptReplay.join certDb 61565 61566 61567 r61565 r61566)))) (OptReplay.join certDb 61567 61572 61577 (OptReplay.join certDb 61567 61569 61572 (OptReplay.join certDb 61567 61568 61569 r61567 r61568) (OptReplay.join certDb 61569 61570 61572 r61569 (OptReplay.join certDb 61570 61571 61572 r61570 r61571))) (OptReplay.join certDb 61572 61574 61577 (OptReplay.join certDb 61572 61573 61574 r61572 r61573) (OptReplay.join certDb 61574 61575 61577 r61574 (OptReplay.join certDb 61575 61576 61577 r61575 r61576))))) (OptReplay.join certDb 61577 61587 61597 (OptReplay.join certDb 61577 61582 61587 (OptReplay.join certDb 61577 61579 61582 (OptReplay.join certDb 61577 61578 61579 r61577 r61578) (OptReplay.join certDb 61579 61580 61582 r61579 (OptReplay.join certDb 61580 61581 61582 r61580 r61581))) (OptReplay.join certDb 61582 61584 61587 (OptReplay.join certDb 61582 61583 61584 r61582 r61583) (OptReplay.join certDb 61584 61585 61587 r61584 (OptReplay.join certDb 61585 61586 61587 r61585 r61586)))) (OptReplay.join certDb 61587 61592 61597 (OptReplay.join certDb 61587 61589 61592 (OptReplay.join certDb 61587 61588 61589 r61587 r61588) (OptReplay.join certDb 61589 61590 61592 r61589 (OptReplay.join certDb 61590 61591 61592 r61590 r61591))) (OptReplay.join certDb 61592 61594 61597 (OptReplay.join certDb 61592 61593 61594 r61592 r61593) (OptReplay.join certDb 61594 61595 61597 r61594 (OptReplay.join certDb 61595 61596 61597 r61595 r61596))))))) (OptReplay.join certDb 61597 61637 61677 (OptReplay.join certDb 61597 61617 61637 (OptReplay.join certDb 61597 61607 61617 (OptReplay.join certDb 61597 61602 61607 (OptReplay.join certDb 61597 61599 61602 (OptReplay.join certDb 61597 61598 61599 r61597 r61598) (OptReplay.join certDb 61599 61600 61602 r61599 (OptReplay.join certDb 61600 61601 61602 r61600 r61601))) (OptReplay.join certDb 61602 61604 61607 (OptReplay.join certDb 61602 61603 61604 r61602 r61603) (OptReplay.join certDb 61604 61605 61607 r61604 (OptReplay.join certDb 61605 61606 61607 r61605 r61606)))) (OptReplay.join certDb 61607 61612 61617 (OptReplay.join certDb 61607 61609 61612 (OptReplay.join certDb 61607 61608 61609 r61607 r61608) (OptReplay.join certDb 61609 61610 61612 r61609 (OptReplay.join certDb 61610 61611 61612 r61610 r61611))) (OptReplay.join certDb 61612 61614 61617 (OptReplay.join certDb 61612 61613 61614 r61612 r61613) (OptReplay.join certDb 61614 61615 61617 r61614 (OptReplay.join certDb 61615 61616 61617 r61615 r61616))))) (OptReplay.join certDb 61617 61627 61637 (OptReplay.join certDb 61617 61622 61627 (OptReplay.join certDb 61617 61619 61622 (OptReplay.join certDb 61617 61618 61619 r61617 r61618) (OptReplay.join certDb 61619 61620 61622 r61619 (OptReplay.join certDb 61620 61621 61622 r61620 r61621))) (OptReplay.join certDb 61622 61624 61627 (OptReplay.join certDb 61622 61623 61624 r61622 r61623) (OptReplay.join certDb 61624 61625 61627 r61624 (OptReplay.join certDb 61625 61626 61627 r61625 r61626)))) (OptReplay.join certDb 61627 61632 61637 (OptReplay.join certDb 61627 61629 61632 (OptReplay.join certDb 61627 61628 61629 r61627 r61628) (OptReplay.join certDb 61629 61630 61632 r61629 (OptReplay.join certDb 61630 61631 61632 r61630 r61631))) (OptReplay.join certDb 61632 61634 61637 (OptReplay.join certDb 61632 61633 61634 r61632 r61633) (OptReplay.join certDb 61634 61635 61637 r61634 (OptReplay.join certDb 61635 61636 61637 r61635 r61636)))))) (OptReplay.join certDb 61637 61657 61677 (OptReplay.join certDb 61637 61647 61657 (OptReplay.join certDb 61637 61642 61647 (OptReplay.join certDb 61637 61639 61642 (OptReplay.join certDb 61637 61638 61639 r61637 r61638) (OptReplay.join certDb 61639 61640 61642 r61639 (OptReplay.join certDb 61640 61641 61642 r61640 r61641))) (OptReplay.join certDb 61642 61644 61647 (OptReplay.join certDb 61642 61643 61644 r61642 r61643) (OptReplay.join certDb 61644 61645 61647 r61644 (OptReplay.join certDb 61645 61646 61647 r61645 r61646)))) (OptReplay.join certDb 61647 61652 61657 (OptReplay.join certDb 61647 61649 61652 (OptReplay.join certDb 61647 61648 61649 r61647 r61648) (OptReplay.join certDb 61649 61650 61652 r61649 (OptReplay.join certDb 61650 61651 61652 r61650 r61651))) (OptReplay.join certDb 61652 61654 61657 (OptReplay.join certDb 61652 61653 61654 r61652 r61653) (OptReplay.join certDb 61654 61655 61657 r61654 (OptReplay.join certDb 61655 61656 61657 r61655 r61656))))) (OptReplay.join certDb 61657 61667 61677 (OptReplay.join certDb 61657 61662 61667 (OptReplay.join certDb 61657 61659 61662 (OptReplay.join certDb 61657 61658 61659 r61657 r61658) (OptReplay.join certDb 61659 61660 61662 r61659 (OptReplay.join certDb 61660 61661 61662 r61660 r61661))) (OptReplay.join certDb 61662 61664 61667 (OptReplay.join certDb 61662 61663 61664 r61662 r61663) (OptReplay.join certDb 61664 61665 61667 r61664 (OptReplay.join certDb 61665 61666 61667 r61665 r61666)))) (OptReplay.join certDb 61667 61672 61677 (OptReplay.join certDb 61667 61669 61672 (OptReplay.join certDb 61667 61668 61669 r61667 r61668) (OptReplay.join certDb 61669 61670 61672 r61669 (OptReplay.join certDb 61670 61671 61672 r61670 r61671))) (OptReplay.join certDb 61672 61674 61677 (OptReplay.join certDb 61672 61673 61674 r61672 r61673) (OptReplay.join certDb 61674 61675 61677 r61674 (OptReplay.join certDb 61675 61676 61677 r61675 r61676)))))))) (OptReplay.join certDb 61677 61757 61837 (OptReplay.join certDb 61677 61717 61757 (OptReplay.join certDb 61677 61697 61717 (OptReplay.join certDb 61677 61687 61697 (OptReplay.join certDb 61677 61682 61687 (OptReplay.join certDb 61677 61679 61682 (OptReplay.join certDb 61677 61678 61679 r61677 r61678) (OptReplay.join certDb 61679 61680 61682 r61679 (OptReplay.join certDb 61680 61681 61682 r61680 r61681))) (OptReplay.join certDb 61682 61684 61687 (OptReplay.join certDb 61682 61683 61684 r61682 r61683) (OptReplay.join certDb 61684 61685 61687 r61684 (OptReplay.join certDb 61685 61686 61687 r61685 r61686)))) (OptReplay.join certDb 61687 61692 61697 (OptReplay.join certDb 61687 61689 61692 (OptReplay.join certDb 61687 61688 61689 r61687 r61688) (OptReplay.join certDb 61689 61690 61692 r61689 (OptReplay.join certDb 61690 61691 61692 r61690 r61691))) (OptReplay.join certDb 61692 61694 61697 (OptReplay.join certDb 61692 61693 61694 r61692 r61693) (OptReplay.join certDb 61694 61695 61697 r61694 (OptReplay.join certDb 61695 61696 61697 r61695 r61696))))) (OptReplay.join certDb 61697 61707 61717 (OptReplay.join certDb 61697 61702 61707 (OptReplay.join certDb 61697 61699 61702 (OptReplay.join certDb 61697 61698 61699 r61697 r61698) (OptReplay.join certDb 61699 61700 61702 r61699 (OptReplay.join certDb 61700 61701 61702 r61700 r61701))) (OptReplay.join certDb 61702 61704 61707 (OptReplay.join certDb 61702 61703 61704 r61702 r61703) (OptReplay.join certDb 61704 61705 61707 r61704 (OptReplay.join certDb 61705 61706 61707 r61705 r61706)))) (OptReplay.join certDb 61707 61712 61717 (OptReplay.join certDb 61707 61709 61712 (OptReplay.join certDb 61707 61708 61709 r61707 r61708) (OptReplay.join certDb 61709 61710 61712 r61709 (OptReplay.join certDb 61710 61711 61712 r61710 r61711))) (OptReplay.join certDb 61712 61714 61717 (OptReplay.join certDb 61712 61713 61714 r61712 r61713) (OptReplay.join certDb 61714 61715 61717 r61714 (OptReplay.join certDb 61715 61716 61717 r61715 r61716)))))) (OptReplay.join certDb 61717 61737 61757 (OptReplay.join certDb 61717 61727 61737 (OptReplay.join certDb 61717 61722 61727 (OptReplay.join certDb 61717 61719 61722 (OptReplay.join certDb 61717 61718 61719 r61717 r61718) (OptReplay.join certDb 61719 61720 61722 r61719 (OptReplay.join certDb 61720 61721 61722 r61720 r61721))) (OptReplay.join certDb 61722 61724 61727 (OptReplay.join certDb 61722 61723 61724 r61722 r61723) (OptReplay.join certDb 61724 61725 61727 r61724 (OptReplay.join certDb 61725 61726 61727 r61725 r61726)))) (OptReplay.join certDb 61727 61732 61737 (OptReplay.join certDb 61727 61729 61732 (OptReplay.join certDb 61727 61728 61729 r61727 r61728) (OptReplay.join certDb 61729 61730 61732 r61729 (OptReplay.join certDb 61730 61731 61732 r61730 r61731))) (OptReplay.join certDb 61732 61734 61737 (OptReplay.join certDb 61732 61733 61734 r61732 r61733) (OptReplay.join certDb 61734 61735 61737 r61734 (OptReplay.join certDb 61735 61736 61737 r61735 r61736))))) (OptReplay.join certDb 61737 61747 61757 (OptReplay.join certDb 61737 61742 61747 (OptReplay.join certDb 61737 61739 61742 (OptReplay.join certDb 61737 61738 61739 r61737 r61738) (OptReplay.join certDb 61739 61740 61742 r61739 (OptReplay.join certDb 61740 61741 61742 r61740 r61741))) (OptReplay.join certDb 61742 61744 61747 (OptReplay.join certDb 61742 61743 61744 r61742 r61743) (OptReplay.join certDb 61744 61745 61747 r61744 (OptReplay.join certDb 61745 61746 61747 r61745 r61746)))) (OptReplay.join certDb 61747 61752 61757 (OptReplay.join certDb 61747 61749 61752 (OptReplay.join certDb 61747 61748 61749 r61747 r61748) (OptReplay.join certDb 61749 61750 61752 r61749 (OptReplay.join certDb 61750 61751 61752 r61750 r61751))) (OptReplay.join certDb 61752 61754 61757 (OptReplay.join certDb 61752 61753 61754 r61752 r61753) (OptReplay.join certDb 61754 61755 61757 r61754 (OptReplay.join certDb 61755 61756 61757 r61755 r61756))))))) (OptReplay.join certDb 61757 61797 61837 (OptReplay.join certDb 61757 61777 61797 (OptReplay.join certDb 61757 61767 61777 (OptReplay.join certDb 61757 61762 61767 (OptReplay.join certDb 61757 61759 61762 (OptReplay.join certDb 61757 61758 61759 r61757 r61758) (OptReplay.join certDb 61759 61760 61762 r61759 (OptReplay.join certDb 61760 61761 61762 r61760 r61761))) (OptReplay.join certDb 61762 61764 61767 (OptReplay.join certDb 61762 61763 61764 r61762 r61763) (OptReplay.join certDb 61764 61765 61767 r61764 (OptReplay.join certDb 61765 61766 61767 r61765 r61766)))) (OptReplay.join certDb 61767 61772 61777 (OptReplay.join certDb 61767 61769 61772 (OptReplay.join certDb 61767 61768 61769 r61767 r61768) (OptReplay.join certDb 61769 61770 61772 r61769 (OptReplay.join certDb 61770 61771 61772 r61770 r61771))) (OptReplay.join certDb 61772 61774 61777 (OptReplay.join certDb 61772 61773 61774 r61772 r61773) (OptReplay.join certDb 61774 61775 61777 r61774 (OptReplay.join certDb 61775 61776 61777 r61775 r61776))))) (OptReplay.join certDb 61777 61787 61797 (OptReplay.join certDb 61777 61782 61787 (OptReplay.join certDb 61777 61779 61782 (OptReplay.join certDb 61777 61778 61779 r61777 r61778) (OptReplay.join certDb 61779 61780 61782 r61779 (OptReplay.join certDb 61780 61781 61782 r61780 r61781))) (OptReplay.join certDb 61782 61784 61787 (OptReplay.join certDb 61782 61783 61784 r61782 r61783) (OptReplay.join certDb 61784 61785 61787 r61784 (OptReplay.join certDb 61785 61786 61787 r61785 r61786)))) (OptReplay.join certDb 61787 61792 61797 (OptReplay.join certDb 61787 61789 61792 (OptReplay.join certDb 61787 61788 61789 r61787 r61788) (OptReplay.join certDb 61789 61790 61792 r61789 (OptReplay.join certDb 61790 61791 61792 r61790 r61791))) (OptReplay.join certDb 61792 61794 61797 (OptReplay.join certDb 61792 61793 61794 r61792 r61793) (OptReplay.join certDb 61794 61795 61797 r61794 (OptReplay.join certDb 61795 61796 61797 r61795 r61796)))))) (OptReplay.join certDb 61797 61817 61837 (OptReplay.join certDb 61797 61807 61817 (OptReplay.join certDb 61797 61802 61807 (OptReplay.join certDb 61797 61799 61802 (OptReplay.join certDb 61797 61798 61799 r61797 r61798) (OptReplay.join certDb 61799 61800 61802 r61799 (OptReplay.join certDb 61800 61801 61802 r61800 r61801))) (OptReplay.join certDb 61802 61804 61807 (OptReplay.join certDb 61802 61803 61804 r61802 r61803) (OptReplay.join certDb 61804 61805 61807 r61804 (OptReplay.join certDb 61805 61806 61807 r61805 r61806)))) (OptReplay.join certDb 61807 61812 61817 (OptReplay.join certDb 61807 61809 61812 (OptReplay.join certDb 61807 61808 61809 r61807 r61808) (OptReplay.join certDb 61809 61810 61812 r61809 (OptReplay.join certDb 61810 61811 61812 r61810 r61811))) (OptReplay.join certDb 61812 61814 61817 (OptReplay.join certDb 61812 61813 61814 r61812 r61813) (OptReplay.join certDb 61814 61815 61817 r61814 (OptReplay.join certDb 61815 61816 61817 r61815 r61816))))) (OptReplay.join certDb 61817 61827 61837 (OptReplay.join certDb 61817 61822 61827 (OptReplay.join certDb 61817 61819 61822 (OptReplay.join certDb 61817 61818 61819 r61817 r61818) (OptReplay.join certDb 61819 61820 61822 r61819 (OptReplay.join certDb 61820 61821 61822 r61820 r61821))) (OptReplay.join certDb 61822 61824 61827 (OptReplay.join certDb 61822 61823 61824 r61822 r61823) (OptReplay.join certDb 61824 61825 61827 r61824 (OptReplay.join certDb 61825 61826 61827 r61825 r61826)))) (OptReplay.join certDb 61827 61832 61837 (OptReplay.join certDb 61827 61829 61832 (OptReplay.join certDb 61827 61828 61829 r61827 r61828) (OptReplay.join certDb 61829 61830 61832 r61829 (OptReplay.join certDb 61830 61831 61832 r61830 r61831))) (OptReplay.join certDb 61832 61834 61837 (OptReplay.join certDb 61832 61833 61834 r61832 r61833) (OptReplay.join certDb 61834 61835 61837 r61834 (OptReplay.join certDb 61835 61836 61837 r61835 r61836))))))))))) (OptReplay.join certDb 61837 62477 63117 (OptReplay.join certDb 61837 62157 62477 (OptReplay.join certDb 61837 61997 62157 (OptReplay.join certDb 61837 61917 61997 (OptReplay.join certDb 61837 61877 61917 (OptReplay.join certDb 61837 61857 61877 (OptReplay.join certDb 61837 61847 61857 (OptReplay.join certDb 61837 61842 61847 (OptReplay.join certDb 61837 61839 61842 (OptReplay.join certDb 61837 61838 61839 r61837 r61838) (OptReplay.join certDb 61839 61840 61842 r61839 (OptReplay.join certDb 61840 61841 61842 r61840 r61841))) (OptReplay.join certDb 61842 61844 61847 (OptReplay.join certDb 61842 61843 61844 r61842 r61843) (OptReplay.join certDb 61844 61845 61847 r61844 (OptReplay.join certDb 61845 61846 61847 r61845 r61846)))) (OptReplay.join certDb 61847 61852 61857 (OptReplay.join certDb 61847 61849 61852 (OptReplay.join certDb 61847 61848 61849 r61847 r61848) (OptReplay.join certDb 61849 61850 61852 r61849 (OptReplay.join certDb 61850 61851 61852 r61850 r61851))) (OptReplay.join certDb 61852 61854 61857 (OptReplay.join certDb 61852 61853 61854 r61852 r61853) (OptReplay.join certDb 61854 61855 61857 r61854 (OptReplay.join certDb 61855 61856 61857 r61855 r61856))))) (OptReplay.join certDb 61857 61867 61877 (OptReplay.join certDb 61857 61862 61867 (OptReplay.join certDb 61857 61859 61862 (OptReplay.join certDb 61857 61858 61859 r61857 r61858) (OptReplay.join certDb 61859 61860 61862 r61859 (OptReplay.join certDb 61860 61861 61862 r61860 r61861))) (OptReplay.join certDb 61862 61864 61867 (OptReplay.join certDb 61862 61863 61864 r61862 r61863) (OptReplay.join certDb 61864 61865 61867 r61864 (OptReplay.join certDb 61865 61866 61867 r61865 r61866)))) (OptReplay.join certDb 61867 61872 61877 (OptReplay.join certDb 61867 61869 61872 (OptReplay.join certDb 61867 61868 61869 r61867 r61868) (OptReplay.join certDb 61869 61870 61872 r61869 (OptReplay.join certDb 61870 61871 61872 r61870 r61871))) (OptReplay.join certDb 61872 61874 61877 (OptReplay.join certDb 61872 61873 61874 r61872 r61873) (OptReplay.join certDb 61874 61875 61877 r61874 (OptReplay.join certDb 61875 61876 61877 r61875 r61876)))))) (OptReplay.join certDb 61877 61897 61917 (OptReplay.join certDb 61877 61887 61897 (OptReplay.join certDb 61877 61882 61887 (OptReplay.join certDb 61877 61879 61882 (OptReplay.join certDb 61877 61878 61879 r61877 r61878) (OptReplay.join certDb 61879 61880 61882 r61879 (OptReplay.join certDb 61880 61881 61882 r61880 r61881))) (OptReplay.join certDb 61882 61884 61887 (OptReplay.join certDb 61882 61883 61884 r61882 r61883) (OptReplay.join certDb 61884 61885 61887 r61884 (OptReplay.join certDb 61885 61886 61887 r61885 r61886)))) (OptReplay.join certDb 61887 61892 61897 (OptReplay.join certDb 61887 61889 61892 (OptReplay.join certDb 61887 61888 61889 r61887 r61888) (OptReplay.join certDb 61889 61890 61892 r61889 (OptReplay.join certDb 61890 61891 61892 r61890 r61891))) (OptReplay.join certDb 61892 61894 61897 (OptReplay.join certDb 61892 61893 61894 r61892 r61893) (OptReplay.join certDb 61894 61895 61897 r61894 (OptReplay.join certDb 61895 61896 61897 r61895 r61896))))) (OptReplay.join certDb 61897 61907 61917 (OptReplay.join certDb 61897 61902 61907 (OptReplay.join certDb 61897 61899 61902 (OptReplay.join certDb 61897 61898 61899 r61897 r61898) (OptReplay.join certDb 61899 61900 61902 r61899 (OptReplay.join certDb 61900 61901 61902 r61900 r61901))) (OptReplay.join certDb 61902 61904 61907 (OptReplay.join certDb 61902 61903 61904 r61902 r61903) (OptReplay.join certDb 61904 61905 61907 r61904 (OptReplay.join certDb 61905 61906 61907 r61905 r61906)))) (OptReplay.join certDb 61907 61912 61917 (OptReplay.join certDb 61907 61909 61912 (OptReplay.join certDb 61907 61908 61909 r61907 r61908) (OptReplay.join certDb 61909 61910 61912 r61909 (OptReplay.join certDb 61910 61911 61912 r61910 r61911))) (OptReplay.join certDb 61912 61914 61917 (OptReplay.join certDb 61912 61913 61914 r61912 r61913) (OptReplay.join certDb 61914 61915 61917 r61914 (OptReplay.join certDb 61915 61916 61917 r61915 r61916))))))) (OptReplay.join certDb 61917 61957 61997 (OptReplay.join certDb 61917 61937 61957 (OptReplay.join certDb 61917 61927 61937 (OptReplay.join certDb 61917 61922 61927 (OptReplay.join certDb 61917 61919 61922 (OptReplay.join certDb 61917 61918 61919 r61917 r61918) (OptReplay.join certDb 61919 61920 61922 r61919 (OptReplay.join certDb 61920 61921 61922 r61920 r61921))) (OptReplay.join certDb 61922 61924 61927 (OptReplay.join certDb 61922 61923 61924 r61922 r61923) (OptReplay.join certDb 61924 61925 61927 r61924 (OptReplay.join certDb 61925 61926 61927 r61925 r61926)))) (OptReplay.join certDb 61927 61932 61937 (OptReplay.join certDb 61927 61929 61932 (OptReplay.join certDb 61927 61928 61929 r61927 r61928) (OptReplay.join certDb 61929 61930 61932 r61929 (OptReplay.join certDb 61930 61931 61932 r61930 r61931))) (OptReplay.join certDb 61932 61934 61937 (OptReplay.join certDb 61932 61933 61934 r61932 r61933) (OptReplay.join certDb 61934 61935 61937 r61934 (OptReplay.join certDb 61935 61936 61937 r61935 r61936))))) (OptReplay.join certDb 61937 61947 61957 (OptReplay.join certDb 61937 61942 61947 (OptReplay.join certDb 61937 61939 61942 (OptReplay.join certDb 61937 61938 61939 r61937 r61938) (OptReplay.join certDb 61939 61940 61942 r61939 (OptReplay.join certDb 61940 61941 61942 r61940 r61941))) (OptReplay.join certDb 61942 61944 61947 (OptReplay.join certDb 61942 61943 61944 r61942 r61943) (OptReplay.join certDb 61944 61945 61947 r61944 (OptReplay.join certDb 61945 61946 61947 r61945 r61946)))) (OptReplay.join certDb 61947 61952 61957 (OptReplay.join certDb 61947 61949 61952 (OptReplay.join certDb 61947 61948 61949 r61947 r61948) (OptReplay.join certDb 61949 61950 61952 r61949 (OptReplay.join certDb 61950 61951 61952 r61950 r61951))) (OptReplay.join certDb 61952 61954 61957 (OptReplay.join certDb 61952 61953 61954 r61952 r61953) (OptReplay.join certDb 61954 61955 61957 r61954 (OptReplay.join certDb 61955 61956 61957 r61955 r61956)))))) (OptReplay.join certDb 61957 61977 61997 (OptReplay.join certDb 61957 61967 61977 (OptReplay.join certDb 61957 61962 61967 (OptReplay.join certDb 61957 61959 61962 (OptReplay.join certDb 61957 61958 61959 r61957 r61958) (OptReplay.join certDb 61959 61960 61962 r61959 (OptReplay.join certDb 61960 61961 61962 r61960 r61961))) (OptReplay.join certDb 61962 61964 61967 (OptReplay.join certDb 61962 61963 61964 r61962 r61963) (OptReplay.join certDb 61964 61965 61967 r61964 (OptReplay.join certDb 61965 61966 61967 r61965 r61966)))) (OptReplay.join certDb 61967 61972 61977 (OptReplay.join certDb 61967 61969 61972 (OptReplay.join certDb 61967 61968 61969 r61967 r61968) (OptReplay.join certDb 61969 61970 61972 r61969 (OptReplay.join certDb 61970 61971 61972 r61970 r61971))) (OptReplay.join certDb 61972 61974 61977 (OptReplay.join certDb 61972 61973 61974 r61972 r61973) (OptReplay.join certDb 61974 61975 61977 r61974 (OptReplay.join certDb 61975 61976 61977 r61975 r61976))))) (OptReplay.join certDb 61977 61987 61997 (OptReplay.join certDb 61977 61982 61987 (OptReplay.join certDb 61977 61979 61982 (OptReplay.join certDb 61977 61978 61979 r61977 r61978) (OptReplay.join certDb 61979 61980 61982 r61979 (OptReplay.join certDb 61980 61981 61982 r61980 r61981))) (OptReplay.join certDb 61982 61984 61987 (OptReplay.join certDb 61982 61983 61984 r61982 r61983) (OptReplay.join certDb 61984 61985 61987 r61984 (OptReplay.join certDb 61985 61986 61987 r61985 r61986)))) (OptReplay.join certDb 61987 61992 61997 (OptReplay.join certDb 61987 61989 61992 (OptReplay.join certDb 61987 61988 61989 r61987 r61988) (OptReplay.join certDb 61989 61990 61992 r61989 (OptReplay.join certDb 61990 61991 61992 r61990 r61991))) (OptReplay.join certDb 61992 61994 61997 (OptReplay.join certDb 61992 61993 61994 r61992 r61993) (OptReplay.join certDb 61994 61995 61997 r61994 (OptReplay.join certDb 61995 61996 61997 r61995 r61996)))))))) (OptReplay.join certDb 61997 62077 62157 (OptReplay.join certDb 61997 62037 62077 (OptReplay.join certDb 61997 62017 62037 (OptReplay.join certDb 61997 62007 62017 (OptReplay.join certDb 61997 62002 62007 (OptReplay.join certDb 61997 61999 62002 (OptReplay.join certDb 61997 61998 61999 r61997 r61998) (OptReplay.join certDb 61999 62000 62002 r61999 (OptReplay.join certDb 62000 62001 62002 r62000 r62001))) (OptReplay.join certDb 62002 62004 62007 (OptReplay.join certDb 62002 62003 62004 r62002 r62003) (OptReplay.join certDb 62004 62005 62007 r62004 (OptReplay.join certDb 62005 62006 62007 r62005 r62006)))) (OptReplay.join certDb 62007 62012 62017 (OptReplay.join certDb 62007 62009 62012 (OptReplay.join certDb 62007 62008 62009 r62007 r62008) (OptReplay.join certDb 62009 62010 62012 r62009 (OptReplay.join certDb 62010 62011 62012 r62010 r62011))) (OptReplay.join certDb 62012 62014 62017 (OptReplay.join certDb 62012 62013 62014 r62012 r62013) (OptReplay.join certDb 62014 62015 62017 r62014 (OptReplay.join certDb 62015 62016 62017 r62015 r62016))))) (OptReplay.join certDb 62017 62027 62037 (OptReplay.join certDb 62017 62022 62027 (OptReplay.join certDb 62017 62019 62022 (OptReplay.join certDb 62017 62018 62019 r62017 r62018) (OptReplay.join certDb 62019 62020 62022 r62019 (OptReplay.join certDb 62020 62021 62022 r62020 r62021))) (OptReplay.join certDb 62022 62024 62027 (OptReplay.join certDb 62022 62023 62024 r62022 r62023) (OptReplay.join certDb 62024 62025 62027 r62024 (OptReplay.join certDb 62025 62026 62027 r62025 r62026)))) (OptReplay.join certDb 62027 62032 62037 (OptReplay.join certDb 62027 62029 62032 (OptReplay.join certDb 62027 62028 62029 r62027 r62028) (OptReplay.join certDb 62029 62030 62032 r62029 (OptReplay.join certDb 62030 62031 62032 r62030 r62031))) (OptReplay.join certDb 62032 62034 62037 (OptReplay.join certDb 62032 62033 62034 r62032 r62033) (OptReplay.join certDb 62034 62035 62037 r62034 (OptReplay.join certDb 62035 62036 62037 r62035 r62036)))))) (OptReplay.join certDb 62037 62057 62077 (OptReplay.join certDb 62037 62047 62057 (OptReplay.join certDb 62037 62042 62047 (OptReplay.join certDb 62037 62039 62042 (OptReplay.join certDb 62037 62038 62039 r62037 r62038) (OptReplay.join certDb 62039 62040 62042 r62039 (OptReplay.join certDb 62040 62041 62042 r62040 r62041))) (OptReplay.join certDb 62042 62044 62047 (OptReplay.join certDb 62042 62043 62044 r62042 r62043) (OptReplay.join certDb 62044 62045 62047 r62044 (OptReplay.join certDb 62045 62046 62047 r62045 r62046)))) (OptReplay.join certDb 62047 62052 62057 (OptReplay.join certDb 62047 62049 62052 (OptReplay.join certDb 62047 62048 62049 r62047 r62048) (OptReplay.join certDb 62049 62050 62052 r62049 (OptReplay.join certDb 62050 62051 62052 r62050 r62051))) (OptReplay.join certDb 62052 62054 62057 (OptReplay.join certDb 62052 62053 62054 r62052 r62053) (OptReplay.join certDb 62054 62055 62057 r62054 (OptReplay.join certDb 62055 62056 62057 r62055 r62056))))) (OptReplay.join certDb 62057 62067 62077 (OptReplay.join certDb 62057 62062 62067 (OptReplay.join certDb 62057 62059 62062 (OptReplay.join certDb 62057 62058 62059 r62057 r62058) (OptReplay.join certDb 62059 62060 62062 r62059 (OptReplay.join certDb 62060 62061 62062 r62060 r62061))) (OptReplay.join certDb 62062 62064 62067 (OptReplay.join certDb 62062 62063 62064 r62062 r62063) (OptReplay.join certDb 62064 62065 62067 r62064 (OptReplay.join certDb 62065 62066 62067 r62065 r62066)))) (OptReplay.join certDb 62067 62072 62077 (OptReplay.join certDb 62067 62069 62072 (OptReplay.join certDb 62067 62068 62069 r62067 r62068) (OptReplay.join certDb 62069 62070 62072 r62069 (OptReplay.join certDb 62070 62071 62072 r62070 r62071))) (OptReplay.join certDb 62072 62074 62077 (OptReplay.join certDb 62072 62073 62074 r62072 r62073) (OptReplay.join certDb 62074 62075 62077 r62074 (OptReplay.join certDb 62075 62076 62077 r62075 r62076))))))) (OptReplay.join certDb 62077 62117 62157 (OptReplay.join certDb 62077 62097 62117 (OptReplay.join certDb 62077 62087 62097 (OptReplay.join certDb 62077 62082 62087 (OptReplay.join certDb 62077 62079 62082 (OptReplay.join certDb 62077 62078 62079 r62077 r62078) (OptReplay.join certDb 62079 62080 62082 r62079 (OptReplay.join certDb 62080 62081 62082 r62080 r62081))) (OptReplay.join certDb 62082 62084 62087 (OptReplay.join certDb 62082 62083 62084 r62082 r62083) (OptReplay.join certDb 62084 62085 62087 r62084 (OptReplay.join certDb 62085 62086 62087 r62085 r62086)))) (OptReplay.join certDb 62087 62092 62097 (OptReplay.join certDb 62087 62089 62092 (OptReplay.join certDb 62087 62088 62089 r62087 r62088) (OptReplay.join certDb 62089 62090 62092 r62089 (OptReplay.join certDb 62090 62091 62092 r62090 r62091))) (OptReplay.join certDb 62092 62094 62097 (OptReplay.join certDb 62092 62093 62094 r62092 r62093) (OptReplay.join certDb 62094 62095 62097 r62094 (OptReplay.join certDb 62095 62096 62097 r62095 r62096))))) (OptReplay.join certDb 62097 62107 62117 (OptReplay.join certDb 62097 62102 62107 (OptReplay.join certDb 62097 62099 62102 (OptReplay.join certDb 62097 62098 62099 r62097 r62098) (OptReplay.join certDb 62099 62100 62102 r62099 (OptReplay.join certDb 62100 62101 62102 r62100 r62101))) (OptReplay.join certDb 62102 62104 62107 (OptReplay.join certDb 62102 62103 62104 r62102 r62103) (OptReplay.join certDb 62104 62105 62107 r62104 (OptReplay.join certDb 62105 62106 62107 r62105 r62106)))) (OptReplay.join certDb 62107 62112 62117 (OptReplay.join certDb 62107 62109 62112 (OptReplay.join certDb 62107 62108 62109 r62107 r62108) (OptReplay.join certDb 62109 62110 62112 r62109 (OptReplay.join certDb 62110 62111 62112 r62110 r62111))) (OptReplay.join certDb 62112 62114 62117 (OptReplay.join certDb 62112 62113 62114 r62112 r62113) (OptReplay.join certDb 62114 62115 62117 r62114 (OptReplay.join certDb 62115 62116 62117 r62115 r62116)))))) (OptReplay.join certDb 62117 62137 62157 (OptReplay.join certDb 62117 62127 62137 (OptReplay.join certDb 62117 62122 62127 (OptReplay.join certDb 62117 62119 62122 (OptReplay.join certDb 62117 62118 62119 r62117 r62118) (OptReplay.join certDb 62119 62120 62122 r62119 (OptReplay.join certDb 62120 62121 62122 r62120 r62121))) (OptReplay.join certDb 62122 62124 62127 (OptReplay.join certDb 62122 62123 62124 r62122 r62123) (OptReplay.join certDb 62124 62125 62127 r62124 (OptReplay.join certDb 62125 62126 62127 r62125 r62126)))) (OptReplay.join certDb 62127 62132 62137 (OptReplay.join certDb 62127 62129 62132 (OptReplay.join certDb 62127 62128 62129 r62127 r62128) (OptReplay.join certDb 62129 62130 62132 r62129 (OptReplay.join certDb 62130 62131 62132 r62130 r62131))) (OptReplay.join certDb 62132 62134 62137 (OptReplay.join certDb 62132 62133 62134 r62132 r62133) (OptReplay.join certDb 62134 62135 62137 r62134 (OptReplay.join certDb 62135 62136 62137 r62135 r62136))))) (OptReplay.join certDb 62137 62147 62157 (OptReplay.join certDb 62137 62142 62147 (OptReplay.join certDb 62137 62139 62142 (OptReplay.join certDb 62137 62138 62139 r62137 r62138) (OptReplay.join certDb 62139 62140 62142 r62139 (OptReplay.join certDb 62140 62141 62142 r62140 r62141))) (OptReplay.join certDb 62142 62144 62147 (OptReplay.join certDb 62142 62143 62144 r62142 r62143) (OptReplay.join certDb 62144 62145 62147 r62144 (OptReplay.join certDb 62145 62146 62147 r62145 r62146)))) (OptReplay.join certDb 62147 62152 62157 (OptReplay.join certDb 62147 62149 62152 (OptReplay.join certDb 62147 62148 62149 r62147 r62148) (OptReplay.join certDb 62149 62150 62152 r62149 (OptReplay.join certDb 62150 62151 62152 r62150 r62151))) (OptReplay.join certDb 62152 62154 62157 (OptReplay.join certDb 62152 62153 62154 r62152 r62153) (OptReplay.join certDb 62154 62155 62157 r62154 (OptReplay.join certDb 62155 62156 62157 r62155 r62156))))))))) (OptReplay.join certDb 62157 62317 62477 (OptReplay.join certDb 62157 62237 62317 (OptReplay.join certDb 62157 62197 62237 (OptReplay.join certDb 62157 62177 62197 (OptReplay.join certDb 62157 62167 62177 (OptReplay.join certDb 62157 62162 62167 (OptReplay.join certDb 62157 62159 62162 (OptReplay.join certDb 62157 62158 62159 r62157 r62158) (OptReplay.join certDb 62159 62160 62162 r62159 (OptReplay.join certDb 62160 62161 62162 r62160 r62161))) (OptReplay.join certDb 62162 62164 62167 (OptReplay.join certDb 62162 62163 62164 r62162 r62163) (OptReplay.join certDb 62164 62165 62167 r62164 (OptReplay.join certDb 62165 62166 62167 r62165 r62166)))) (OptReplay.join certDb 62167 62172 62177 (OptReplay.join certDb 62167 62169 62172 (OptReplay.join certDb 62167 62168 62169 r62167 r62168) (OptReplay.join certDb 62169 62170 62172 r62169 (OptReplay.join certDb 62170 62171 62172 r62170 r62171))) (OptReplay.join certDb 62172 62174 62177 (OptReplay.join certDb 62172 62173 62174 r62172 r62173) (OptReplay.join certDb 62174 62175 62177 r62174 (OptReplay.join certDb 62175 62176 62177 r62175 r62176))))) (OptReplay.join certDb 62177 62187 62197 (OptReplay.join certDb 62177 62182 62187 (OptReplay.join certDb 62177 62179 62182 (OptReplay.join certDb 62177 62178 62179 r62177 r62178) (OptReplay.join certDb 62179 62180 62182 r62179 (OptReplay.join certDb 62180 62181 62182 r62180 r62181))) (OptReplay.join certDb 62182 62184 62187 (OptReplay.join certDb 62182 62183 62184 r62182 r62183) (OptReplay.join certDb 62184 62185 62187 r62184 (OptReplay.join certDb 62185 62186 62187 r62185 r62186)))) (OptReplay.join certDb 62187 62192 62197 (OptReplay.join certDb 62187 62189 62192 (OptReplay.join certDb 62187 62188 62189 r62187 r62188) (OptReplay.join certDb 62189 62190 62192 r62189 (OptReplay.join certDb 62190 62191 62192 r62190 r62191))) (OptReplay.join certDb 62192 62194 62197 (OptReplay.join certDb 62192 62193 62194 r62192 r62193) (OptReplay.join certDb 62194 62195 62197 r62194 (OptReplay.join certDb 62195 62196 62197 r62195 r62196)))))) (OptReplay.join certDb 62197 62217 62237 (OptReplay.join certDb 62197 62207 62217 (OptReplay.join certDb 62197 62202 62207 (OptReplay.join certDb 62197 62199 62202 (OptReplay.join certDb 62197 62198 62199 r62197 r62198) (OptReplay.join certDb 62199 62200 62202 r62199 (OptReplay.join certDb 62200 62201 62202 r62200 r62201))) (OptReplay.join certDb 62202 62204 62207 (OptReplay.join certDb 62202 62203 62204 r62202 r62203) (OptReplay.join certDb 62204 62205 62207 r62204 (OptReplay.join certDb 62205 62206 62207 r62205 r62206)))) (OptReplay.join certDb 62207 62212 62217 (OptReplay.join certDb 62207 62209 62212 (OptReplay.join certDb 62207 62208 62209 r62207 r62208) (OptReplay.join certDb 62209 62210 62212 r62209 (OptReplay.join certDb 62210 62211 62212 r62210 r62211))) (OptReplay.join certDb 62212 62214 62217 (OptReplay.join certDb 62212 62213 62214 r62212 r62213) (OptReplay.join certDb 62214 62215 62217 r62214 (OptReplay.join certDb 62215 62216 62217 r62215 r62216))))) (OptReplay.join certDb 62217 62227 62237 (OptReplay.join certDb 62217 62222 62227 (OptReplay.join certDb 62217 62219 62222 (OptReplay.join certDb 62217 62218 62219 r62217 r62218) (OptReplay.join certDb 62219 62220 62222 r62219 (OptReplay.join certDb 62220 62221 62222 r62220 r62221))) (OptReplay.join certDb 62222 62224 62227 (OptReplay.join certDb 62222 62223 62224 r62222 r62223) (OptReplay.join certDb 62224 62225 62227 r62224 (OptReplay.join certDb 62225 62226 62227 r62225 r62226)))) (OptReplay.join certDb 62227 62232 62237 (OptReplay.join certDb 62227 62229 62232 (OptReplay.join certDb 62227 62228 62229 r62227 r62228) (OptReplay.join certDb 62229 62230 62232 r62229 (OptReplay.join certDb 62230 62231 62232 r62230 r62231))) (OptReplay.join certDb 62232 62234 62237 (OptReplay.join certDb 62232 62233 62234 r62232 r62233) (OptReplay.join certDb 62234 62235 62237 r62234 (OptReplay.join certDb 62235 62236 62237 r62235 r62236))))))) (OptReplay.join certDb 62237 62277 62317 (OptReplay.join certDb 62237 62257 62277 (OptReplay.join certDb 62237 62247 62257 (OptReplay.join certDb 62237 62242 62247 (OptReplay.join certDb 62237 62239 62242 (OptReplay.join certDb 62237 62238 62239 r62237 r62238) (OptReplay.join certDb 62239 62240 62242 r62239 (OptReplay.join certDb 62240 62241 62242 r62240 r62241))) (OptReplay.join certDb 62242 62244 62247 (OptReplay.join certDb 62242 62243 62244 r62242 r62243) (OptReplay.join certDb 62244 62245 62247 r62244 (OptReplay.join certDb 62245 62246 62247 r62245 r62246)))) (OptReplay.join certDb 62247 62252 62257 (OptReplay.join certDb 62247 62249 62252 (OptReplay.join certDb 62247 62248 62249 r62247 r62248) (OptReplay.join certDb 62249 62250 62252 r62249 (OptReplay.join certDb 62250 62251 62252 r62250 r62251))) (OptReplay.join certDb 62252 62254 62257 (OptReplay.join certDb 62252 62253 62254 r62252 r62253) (OptReplay.join certDb 62254 62255 62257 r62254 (OptReplay.join certDb 62255 62256 62257 r62255 r62256))))) (OptReplay.join certDb 62257 62267 62277 (OptReplay.join certDb 62257 62262 62267 (OptReplay.join certDb 62257 62259 62262 (OptReplay.join certDb 62257 62258 62259 r62257 r62258) (OptReplay.join certDb 62259 62260 62262 r62259 (OptReplay.join certDb 62260 62261 62262 r62260 r62261))) (OptReplay.join certDb 62262 62264 62267 (OptReplay.join certDb 62262 62263 62264 r62262 r62263) (OptReplay.join certDb 62264 62265 62267 r62264 (OptReplay.join certDb 62265 62266 62267 r62265 r62266)))) (OptReplay.join certDb 62267 62272 62277 (OptReplay.join certDb 62267 62269 62272 (OptReplay.join certDb 62267 62268 62269 r62267 r62268) (OptReplay.join certDb 62269 62270 62272 r62269 (OptReplay.join certDb 62270 62271 62272 r62270 r62271))) (OptReplay.join certDb 62272 62274 62277 (OptReplay.join certDb 62272 62273 62274 r62272 r62273) (OptReplay.join certDb 62274 62275 62277 r62274 (OptReplay.join certDb 62275 62276 62277 r62275 r62276)))))) (OptReplay.join certDb 62277 62297 62317 (OptReplay.join certDb 62277 62287 62297 (OptReplay.join certDb 62277 62282 62287 (OptReplay.join certDb 62277 62279 62282 (OptReplay.join certDb 62277 62278 62279 r62277 r62278) (OptReplay.join certDb 62279 62280 62282 r62279 (OptReplay.join certDb 62280 62281 62282 r62280 r62281))) (OptReplay.join certDb 62282 62284 62287 (OptReplay.join certDb 62282 62283 62284 r62282 r62283) (OptReplay.join certDb 62284 62285 62287 r62284 (OptReplay.join certDb 62285 62286 62287 r62285 r62286)))) (OptReplay.join certDb 62287 62292 62297 (OptReplay.join certDb 62287 62289 62292 (OptReplay.join certDb 62287 62288 62289 r62287 r62288) (OptReplay.join certDb 62289 62290 62292 r62289 (OptReplay.join certDb 62290 62291 62292 r62290 r62291))) (OptReplay.join certDb 62292 62294 62297 (OptReplay.join certDb 62292 62293 62294 r62292 r62293) (OptReplay.join certDb 62294 62295 62297 r62294 (OptReplay.join certDb 62295 62296 62297 r62295 r62296))))) (OptReplay.join certDb 62297 62307 62317 (OptReplay.join certDb 62297 62302 62307 (OptReplay.join certDb 62297 62299 62302 (OptReplay.join certDb 62297 62298 62299 r62297 r62298) (OptReplay.join certDb 62299 62300 62302 r62299 (OptReplay.join certDb 62300 62301 62302 r62300 r62301))) (OptReplay.join certDb 62302 62304 62307 (OptReplay.join certDb 62302 62303 62304 r62302 r62303) (OptReplay.join certDb 62304 62305 62307 r62304 (OptReplay.join certDb 62305 62306 62307 r62305 r62306)))) (OptReplay.join certDb 62307 62312 62317 (OptReplay.join certDb 62307 62309 62312 (OptReplay.join certDb 62307 62308 62309 r62307 r62308) (OptReplay.join certDb 62309 62310 62312 r62309 (OptReplay.join certDb 62310 62311 62312 r62310 r62311))) (OptReplay.join certDb 62312 62314 62317 (OptReplay.join certDb 62312 62313 62314 r62312 r62313) (OptReplay.join certDb 62314 62315 62317 r62314 (OptReplay.join certDb 62315 62316 62317 r62315 r62316)))))))) (OptReplay.join certDb 62317 62397 62477 (OptReplay.join certDb 62317 62357 62397 (OptReplay.join certDb 62317 62337 62357 (OptReplay.join certDb 62317 62327 62337 (OptReplay.join certDb 62317 62322 62327 (OptReplay.join certDb 62317 62319 62322 (OptReplay.join certDb 62317 62318 62319 r62317 r62318) (OptReplay.join certDb 62319 62320 62322 r62319 (OptReplay.join certDb 62320 62321 62322 r62320 r62321))) (OptReplay.join certDb 62322 62324 62327 (OptReplay.join certDb 62322 62323 62324 r62322 r62323) (OptReplay.join certDb 62324 62325 62327 r62324 (OptReplay.join certDb 62325 62326 62327 r62325 r62326)))) (OptReplay.join certDb 62327 62332 62337 (OptReplay.join certDb 62327 62329 62332 (OptReplay.join certDb 62327 62328 62329 r62327 r62328) (OptReplay.join certDb 62329 62330 62332 r62329 (OptReplay.join certDb 62330 62331 62332 r62330 r62331))) (OptReplay.join certDb 62332 62334 62337 (OptReplay.join certDb 62332 62333 62334 r62332 r62333) (OptReplay.join certDb 62334 62335 62337 r62334 (OptReplay.join certDb 62335 62336 62337 r62335 r62336))))) (OptReplay.join certDb 62337 62347 62357 (OptReplay.join certDb 62337 62342 62347 (OptReplay.join certDb 62337 62339 62342 (OptReplay.join certDb 62337 62338 62339 r62337 r62338) (OptReplay.join certDb 62339 62340 62342 r62339 (OptReplay.join certDb 62340 62341 62342 r62340 r62341))) (OptReplay.join certDb 62342 62344 62347 (OptReplay.join certDb 62342 62343 62344 r62342 r62343) (OptReplay.join certDb 62344 62345 62347 r62344 (OptReplay.join certDb 62345 62346 62347 r62345 r62346)))) (OptReplay.join certDb 62347 62352 62357 (OptReplay.join certDb 62347 62349 62352 (OptReplay.join certDb 62347 62348 62349 r62347 r62348) (OptReplay.join certDb 62349 62350 62352 r62349 (OptReplay.join certDb 62350 62351 62352 r62350 r62351))) (OptReplay.join certDb 62352 62354 62357 (OptReplay.join certDb 62352 62353 62354 r62352 r62353) (OptReplay.join certDb 62354 62355 62357 r62354 (OptReplay.join certDb 62355 62356 62357 r62355 r62356)))))) (OptReplay.join certDb 62357 62377 62397 (OptReplay.join certDb 62357 62367 62377 (OptReplay.join certDb 62357 62362 62367 (OptReplay.join certDb 62357 62359 62362 (OptReplay.join certDb 62357 62358 62359 r62357 r62358) (OptReplay.join certDb 62359 62360 62362 r62359 (OptReplay.join certDb 62360 62361 62362 r62360 r62361))) (OptReplay.join certDb 62362 62364 62367 (OptReplay.join certDb 62362 62363 62364 r62362 r62363) (OptReplay.join certDb 62364 62365 62367 r62364 (OptReplay.join certDb 62365 62366 62367 r62365 r62366)))) (OptReplay.join certDb 62367 62372 62377 (OptReplay.join certDb 62367 62369 62372 (OptReplay.join certDb 62367 62368 62369 r62367 r62368) (OptReplay.join certDb 62369 62370 62372 r62369 (OptReplay.join certDb 62370 62371 62372 r62370 r62371))) (OptReplay.join certDb 62372 62374 62377 (OptReplay.join certDb 62372 62373 62374 r62372 r62373) (OptReplay.join certDb 62374 62375 62377 r62374 (OptReplay.join certDb 62375 62376 62377 r62375 r62376))))) (OptReplay.join certDb 62377 62387 62397 (OptReplay.join certDb 62377 62382 62387 (OptReplay.join certDb 62377 62379 62382 (OptReplay.join certDb 62377 62378 62379 r62377 r62378) (OptReplay.join certDb 62379 62380 62382 r62379 (OptReplay.join certDb 62380 62381 62382 r62380 r62381))) (OptReplay.join certDb 62382 62384 62387 (OptReplay.join certDb 62382 62383 62384 r62382 r62383) (OptReplay.join certDb 62384 62385 62387 r62384 (OptReplay.join certDb 62385 62386 62387 r62385 r62386)))) (OptReplay.join certDb 62387 62392 62397 (OptReplay.join certDb 62387 62389 62392 (OptReplay.join certDb 62387 62388 62389 r62387 r62388) (OptReplay.join certDb 62389 62390 62392 r62389 (OptReplay.join certDb 62390 62391 62392 r62390 r62391))) (OptReplay.join certDb 62392 62394 62397 (OptReplay.join certDb 62392 62393 62394 r62392 r62393) (OptReplay.join certDb 62394 62395 62397 r62394 (OptReplay.join certDb 62395 62396 62397 r62395 r62396))))))) (OptReplay.join certDb 62397 62437 62477 (OptReplay.join certDb 62397 62417 62437 (OptReplay.join certDb 62397 62407 62417 (OptReplay.join certDb 62397 62402 62407 (OptReplay.join certDb 62397 62399 62402 (OptReplay.join certDb 62397 62398 62399 r62397 r62398) (OptReplay.join certDb 62399 62400 62402 r62399 (OptReplay.join certDb 62400 62401 62402 r62400 r62401))) (OptReplay.join certDb 62402 62404 62407 (OptReplay.join certDb 62402 62403 62404 r62402 r62403) (OptReplay.join certDb 62404 62405 62407 r62404 (OptReplay.join certDb 62405 62406 62407 r62405 r62406)))) (OptReplay.join certDb 62407 62412 62417 (OptReplay.join certDb 62407 62409 62412 (OptReplay.join certDb 62407 62408 62409 r62407 r62408) (OptReplay.join certDb 62409 62410 62412 r62409 (OptReplay.join certDb 62410 62411 62412 r62410 r62411))) (OptReplay.join certDb 62412 62414 62417 (OptReplay.join certDb 62412 62413 62414 r62412 r62413) (OptReplay.join certDb 62414 62415 62417 r62414 (OptReplay.join certDb 62415 62416 62417 r62415 r62416))))) (OptReplay.join certDb 62417 62427 62437 (OptReplay.join certDb 62417 62422 62427 (OptReplay.join certDb 62417 62419 62422 (OptReplay.join certDb 62417 62418 62419 r62417 r62418) (OptReplay.join certDb 62419 62420 62422 r62419 (OptReplay.join certDb 62420 62421 62422 r62420 r62421))) (OptReplay.join certDb 62422 62424 62427 (OptReplay.join certDb 62422 62423 62424 r62422 r62423) (OptReplay.join certDb 62424 62425 62427 r62424 (OptReplay.join certDb 62425 62426 62427 r62425 r62426)))) (OptReplay.join certDb 62427 62432 62437 (OptReplay.join certDb 62427 62429 62432 (OptReplay.join certDb 62427 62428 62429 r62427 r62428) (OptReplay.join certDb 62429 62430 62432 r62429 (OptReplay.join certDb 62430 62431 62432 r62430 r62431))) (OptReplay.join certDb 62432 62434 62437 (OptReplay.join certDb 62432 62433 62434 r62432 r62433) (OptReplay.join certDb 62434 62435 62437 r62434 (OptReplay.join certDb 62435 62436 62437 r62435 r62436)))))) (OptReplay.join certDb 62437 62457 62477 (OptReplay.join certDb 62437 62447 62457 (OptReplay.join certDb 62437 62442 62447 (OptReplay.join certDb 62437 62439 62442 (OptReplay.join certDb 62437 62438 62439 r62437 r62438) (OptReplay.join certDb 62439 62440 62442 r62439 (OptReplay.join certDb 62440 62441 62442 r62440 r62441))) (OptReplay.join certDb 62442 62444 62447 (OptReplay.join certDb 62442 62443 62444 r62442 r62443) (OptReplay.join certDb 62444 62445 62447 r62444 (OptReplay.join certDb 62445 62446 62447 r62445 r62446)))) (OptReplay.join certDb 62447 62452 62457 (OptReplay.join certDb 62447 62449 62452 (OptReplay.join certDb 62447 62448 62449 r62447 r62448) (OptReplay.join certDb 62449 62450 62452 r62449 (OptReplay.join certDb 62450 62451 62452 r62450 r62451))) (OptReplay.join certDb 62452 62454 62457 (OptReplay.join certDb 62452 62453 62454 r62452 r62453) (OptReplay.join certDb 62454 62455 62457 r62454 (OptReplay.join certDb 62455 62456 62457 r62455 r62456))))) (OptReplay.join certDb 62457 62467 62477 (OptReplay.join certDb 62457 62462 62467 (OptReplay.join certDb 62457 62459 62462 (OptReplay.join certDb 62457 62458 62459 r62457 r62458) (OptReplay.join certDb 62459 62460 62462 r62459 (OptReplay.join certDb 62460 62461 62462 r62460 r62461))) (OptReplay.join certDb 62462 62464 62467 (OptReplay.join certDb 62462 62463 62464 r62462 r62463) (OptReplay.join certDb 62464 62465 62467 r62464 (OptReplay.join certDb 62465 62466 62467 r62465 r62466)))) (OptReplay.join certDb 62467 62472 62477 (OptReplay.join certDb 62467 62469 62472 (OptReplay.join certDb 62467 62468 62469 r62467 r62468) (OptReplay.join certDb 62469 62470 62472 r62469 (OptReplay.join certDb 62470 62471 62472 r62470 r62471))) (OptReplay.join certDb 62472 62474 62477 (OptReplay.join certDb 62472 62473 62474 r62472 r62473) (OptReplay.join certDb 62474 62475 62477 r62474 (OptReplay.join certDb 62475 62476 62477 r62475 r62476)))))))))) (OptReplay.join certDb 62477 62797 63117 (OptReplay.join certDb 62477 62637 62797 (OptReplay.join certDb 62477 62557 62637 (OptReplay.join certDb 62477 62517 62557 (OptReplay.join certDb 62477 62497 62517 (OptReplay.join certDb 62477 62487 62497 (OptReplay.join certDb 62477 62482 62487 (OptReplay.join certDb 62477 62479 62482 (OptReplay.join certDb 62477 62478 62479 r62477 r62478) (OptReplay.join certDb 62479 62480 62482 r62479 (OptReplay.join certDb 62480 62481 62482 r62480 r62481))) (OptReplay.join certDb 62482 62484 62487 (OptReplay.join certDb 62482 62483 62484 r62482 r62483) (OptReplay.join certDb 62484 62485 62487 r62484 (OptReplay.join certDb 62485 62486 62487 r62485 r62486)))) (OptReplay.join certDb 62487 62492 62497 (OptReplay.join certDb 62487 62489 62492 (OptReplay.join certDb 62487 62488 62489 r62487 r62488) (OptReplay.join certDb 62489 62490 62492 r62489 (OptReplay.join certDb 62490 62491 62492 r62490 r62491))) (OptReplay.join certDb 62492 62494 62497 (OptReplay.join certDb 62492 62493 62494 r62492 r62493) (OptReplay.join certDb 62494 62495 62497 r62494 (OptReplay.join certDb 62495 62496 62497 r62495 r62496))))) (OptReplay.join certDb 62497 62507 62517 (OptReplay.join certDb 62497 62502 62507 (OptReplay.join certDb 62497 62499 62502 (OptReplay.join certDb 62497 62498 62499 r62497 r62498) (OptReplay.join certDb 62499 62500 62502 r62499 (OptReplay.join certDb 62500 62501 62502 r62500 r62501))) (OptReplay.join certDb 62502 62504 62507 (OptReplay.join certDb 62502 62503 62504 r62502 r62503) (OptReplay.join certDb 62504 62505 62507 r62504 (OptReplay.join certDb 62505 62506 62507 r62505 r62506)))) (OptReplay.join certDb 62507 62512 62517 (OptReplay.join certDb 62507 62509 62512 (OptReplay.join certDb 62507 62508 62509 r62507 r62508) (OptReplay.join certDb 62509 62510 62512 r62509 (OptReplay.join certDb 62510 62511 62512 r62510 r62511))) (OptReplay.join certDb 62512 62514 62517 (OptReplay.join certDb 62512 62513 62514 r62512 r62513) (OptReplay.join certDb 62514 62515 62517 r62514 (OptReplay.join certDb 62515 62516 62517 r62515 r62516)))))) (OptReplay.join certDb 62517 62537 62557 (OptReplay.join certDb 62517 62527 62537 (OptReplay.join certDb 62517 62522 62527 (OptReplay.join certDb 62517 62519 62522 (OptReplay.join certDb 62517 62518 62519 r62517 r62518) (OptReplay.join certDb 62519 62520 62522 r62519 (OptReplay.join certDb 62520 62521 62522 r62520 r62521))) (OptReplay.join certDb 62522 62524 62527 (OptReplay.join certDb 62522 62523 62524 r62522 r62523) (OptReplay.join certDb 62524 62525 62527 r62524 (OptReplay.join certDb 62525 62526 62527 r62525 r62526)))) (OptReplay.join certDb 62527 62532 62537 (OptReplay.join certDb 62527 62529 62532 (OptReplay.join certDb 62527 62528 62529 r62527 r62528) (OptReplay.join certDb 62529 62530 62532 r62529 (OptReplay.join certDb 62530 62531 62532 r62530 r62531))) (OptReplay.join certDb 62532 62534 62537 (OptReplay.join certDb 62532 62533 62534 r62532 r62533) (OptReplay.join certDb 62534 62535 62537 r62534 (OptReplay.join certDb 62535 62536 62537 r62535 r62536))))) (OptReplay.join certDb 62537 62547 62557 (OptReplay.join certDb 62537 62542 62547 (OptReplay.join certDb 62537 62539 62542 (OptReplay.join certDb 62537 62538 62539 r62537 r62538) (OptReplay.join certDb 62539 62540 62542 r62539 (OptReplay.join certDb 62540 62541 62542 r62540 r62541))) (OptReplay.join certDb 62542 62544 62547 (OptReplay.join certDb 62542 62543 62544 r62542 r62543) (OptReplay.join certDb 62544 62545 62547 r62544 (OptReplay.join certDb 62545 62546 62547 r62545 r62546)))) (OptReplay.join certDb 62547 62552 62557 (OptReplay.join certDb 62547 62549 62552 (OptReplay.join certDb 62547 62548 62549 r62547 r62548) (OptReplay.join certDb 62549 62550 62552 r62549 (OptReplay.join certDb 62550 62551 62552 r62550 r62551))) (OptReplay.join certDb 62552 62554 62557 (OptReplay.join certDb 62552 62553 62554 r62552 r62553) (OptReplay.join certDb 62554 62555 62557 r62554 (OptReplay.join certDb 62555 62556 62557 r62555 r62556))))))) (OptReplay.join certDb 62557 62597 62637 (OptReplay.join certDb 62557 62577 62597 (OptReplay.join certDb 62557 62567 62577 (OptReplay.join certDb 62557 62562 62567 (OptReplay.join certDb 62557 62559 62562 (OptReplay.join certDb 62557 62558 62559 r62557 r62558) (OptReplay.join certDb 62559 62560 62562 r62559 (OptReplay.join certDb 62560 62561 62562 r62560 r62561))) (OptReplay.join certDb 62562 62564 62567 (OptReplay.join certDb 62562 62563 62564 r62562 r62563) (OptReplay.join certDb 62564 62565 62567 r62564 (OptReplay.join certDb 62565 62566 62567 r62565 r62566)))) (OptReplay.join certDb 62567 62572 62577 (OptReplay.join certDb 62567 62569 62572 (OptReplay.join certDb 62567 62568 62569 r62567 r62568) (OptReplay.join certDb 62569 62570 62572 r62569 (OptReplay.join certDb 62570 62571 62572 r62570 r62571))) (OptReplay.join certDb 62572 62574 62577 (OptReplay.join certDb 62572 62573 62574 r62572 r62573) (OptReplay.join certDb 62574 62575 62577 r62574 (OptReplay.join certDb 62575 62576 62577 r62575 r62576))))) (OptReplay.join certDb 62577 62587 62597 (OptReplay.join certDb 62577 62582 62587 (OptReplay.join certDb 62577 62579 62582 (OptReplay.join certDb 62577 62578 62579 r62577 r62578) (OptReplay.join certDb 62579 62580 62582 r62579 (OptReplay.join certDb 62580 62581 62582 r62580 r62581))) (OptReplay.join certDb 62582 62584 62587 (OptReplay.join certDb 62582 62583 62584 r62582 r62583) (OptReplay.join certDb 62584 62585 62587 r62584 (OptReplay.join certDb 62585 62586 62587 r62585 r62586)))) (OptReplay.join certDb 62587 62592 62597 (OptReplay.join certDb 62587 62589 62592 (OptReplay.join certDb 62587 62588 62589 r62587 r62588) (OptReplay.join certDb 62589 62590 62592 r62589 (OptReplay.join certDb 62590 62591 62592 r62590 r62591))) (OptReplay.join certDb 62592 62594 62597 (OptReplay.join certDb 62592 62593 62594 r62592 r62593) (OptReplay.join certDb 62594 62595 62597 r62594 (OptReplay.join certDb 62595 62596 62597 r62595 r62596)))))) (OptReplay.join certDb 62597 62617 62637 (OptReplay.join certDb 62597 62607 62617 (OptReplay.join certDb 62597 62602 62607 (OptReplay.join certDb 62597 62599 62602 (OptReplay.join certDb 62597 62598 62599 r62597 r62598) (OptReplay.join certDb 62599 62600 62602 r62599 (OptReplay.join certDb 62600 62601 62602 r62600 r62601))) (OptReplay.join certDb 62602 62604 62607 (OptReplay.join certDb 62602 62603 62604 r62602 r62603) (OptReplay.join certDb 62604 62605 62607 r62604 (OptReplay.join certDb 62605 62606 62607 r62605 r62606)))) (OptReplay.join certDb 62607 62612 62617 (OptReplay.join certDb 62607 62609 62612 (OptReplay.join certDb 62607 62608 62609 r62607 r62608) (OptReplay.join certDb 62609 62610 62612 r62609 (OptReplay.join certDb 62610 62611 62612 r62610 r62611))) (OptReplay.join certDb 62612 62614 62617 (OptReplay.join certDb 62612 62613 62614 r62612 r62613) (OptReplay.join certDb 62614 62615 62617 r62614 (OptReplay.join certDb 62615 62616 62617 r62615 r62616))))) (OptReplay.join certDb 62617 62627 62637 (OptReplay.join certDb 62617 62622 62627 (OptReplay.join certDb 62617 62619 62622 (OptReplay.join certDb 62617 62618 62619 r62617 r62618) (OptReplay.join certDb 62619 62620 62622 r62619 (OptReplay.join certDb 62620 62621 62622 r62620 r62621))) (OptReplay.join certDb 62622 62624 62627 (OptReplay.join certDb 62622 62623 62624 r62622 r62623) (OptReplay.join certDb 62624 62625 62627 r62624 (OptReplay.join certDb 62625 62626 62627 r62625 r62626)))) (OptReplay.join certDb 62627 62632 62637 (OptReplay.join certDb 62627 62629 62632 (OptReplay.join certDb 62627 62628 62629 r62627 r62628) (OptReplay.join certDb 62629 62630 62632 r62629 (OptReplay.join certDb 62630 62631 62632 r62630 r62631))) (OptReplay.join certDb 62632 62634 62637 (OptReplay.join certDb 62632 62633 62634 r62632 r62633) (OptReplay.join certDb 62634 62635 62637 r62634 (OptReplay.join certDb 62635 62636 62637 r62635 r62636)))))))) (OptReplay.join certDb 62637 62717 62797 (OptReplay.join certDb 62637 62677 62717 (OptReplay.join certDb 62637 62657 62677 (OptReplay.join certDb 62637 62647 62657 (OptReplay.join certDb 62637 62642 62647 (OptReplay.join certDb 62637 62639 62642 (OptReplay.join certDb 62637 62638 62639 r62637 r62638) (OptReplay.join certDb 62639 62640 62642 r62639 (OptReplay.join certDb 62640 62641 62642 r62640 r62641))) (OptReplay.join certDb 62642 62644 62647 (OptReplay.join certDb 62642 62643 62644 r62642 r62643) (OptReplay.join certDb 62644 62645 62647 r62644 (OptReplay.join certDb 62645 62646 62647 r62645 r62646)))) (OptReplay.join certDb 62647 62652 62657 (OptReplay.join certDb 62647 62649 62652 (OptReplay.join certDb 62647 62648 62649 r62647 r62648) (OptReplay.join certDb 62649 62650 62652 r62649 (OptReplay.join certDb 62650 62651 62652 r62650 r62651))) (OptReplay.join certDb 62652 62654 62657 (OptReplay.join certDb 62652 62653 62654 r62652 r62653) (OptReplay.join certDb 62654 62655 62657 r62654 (OptReplay.join certDb 62655 62656 62657 r62655 r62656))))) (OptReplay.join certDb 62657 62667 62677 (OptReplay.join certDb 62657 62662 62667 (OptReplay.join certDb 62657 62659 62662 (OptReplay.join certDb 62657 62658 62659 r62657 r62658) (OptReplay.join certDb 62659 62660 62662 r62659 (OptReplay.join certDb 62660 62661 62662 r62660 r62661))) (OptReplay.join certDb 62662 62664 62667 (OptReplay.join certDb 62662 62663 62664 r62662 r62663) (OptReplay.join certDb 62664 62665 62667 r62664 (OptReplay.join certDb 62665 62666 62667 r62665 r62666)))) (OptReplay.join certDb 62667 62672 62677 (OptReplay.join certDb 62667 62669 62672 (OptReplay.join certDb 62667 62668 62669 r62667 r62668) (OptReplay.join certDb 62669 62670 62672 r62669 (OptReplay.join certDb 62670 62671 62672 r62670 r62671))) (OptReplay.join certDb 62672 62674 62677 (OptReplay.join certDb 62672 62673 62674 r62672 r62673) (OptReplay.join certDb 62674 62675 62677 r62674 (OptReplay.join certDb 62675 62676 62677 r62675 r62676)))))) (OptReplay.join certDb 62677 62697 62717 (OptReplay.join certDb 62677 62687 62697 (OptReplay.join certDb 62677 62682 62687 (OptReplay.join certDb 62677 62679 62682 (OptReplay.join certDb 62677 62678 62679 r62677 r62678) (OptReplay.join certDb 62679 62680 62682 r62679 (OptReplay.join certDb 62680 62681 62682 r62680 r62681))) (OptReplay.join certDb 62682 62684 62687 (OptReplay.join certDb 62682 62683 62684 r62682 r62683) (OptReplay.join certDb 62684 62685 62687 r62684 (OptReplay.join certDb 62685 62686 62687 r62685 r62686)))) (OptReplay.join certDb 62687 62692 62697 (OptReplay.join certDb 62687 62689 62692 (OptReplay.join certDb 62687 62688 62689 r62687 r62688) (OptReplay.join certDb 62689 62690 62692 r62689 (OptReplay.join certDb 62690 62691 62692 r62690 r62691))) (OptReplay.join certDb 62692 62694 62697 (OptReplay.join certDb 62692 62693 62694 r62692 r62693) (OptReplay.join certDb 62694 62695 62697 r62694 (OptReplay.join certDb 62695 62696 62697 r62695 r62696))))) (OptReplay.join certDb 62697 62707 62717 (OptReplay.join certDb 62697 62702 62707 (OptReplay.join certDb 62697 62699 62702 (OptReplay.join certDb 62697 62698 62699 r62697 r62698) (OptReplay.join certDb 62699 62700 62702 r62699 (OptReplay.join certDb 62700 62701 62702 r62700 r62701))) (OptReplay.join certDb 62702 62704 62707 (OptReplay.join certDb 62702 62703 62704 r62702 r62703) (OptReplay.join certDb 62704 62705 62707 r62704 (OptReplay.join certDb 62705 62706 62707 r62705 r62706)))) (OptReplay.join certDb 62707 62712 62717 (OptReplay.join certDb 62707 62709 62712 (OptReplay.join certDb 62707 62708 62709 r62707 r62708) (OptReplay.join certDb 62709 62710 62712 r62709 (OptReplay.join certDb 62710 62711 62712 r62710 r62711))) (OptReplay.join certDb 62712 62714 62717 (OptReplay.join certDb 62712 62713 62714 r62712 r62713) (OptReplay.join certDb 62714 62715 62717 r62714 (OptReplay.join certDb 62715 62716 62717 r62715 r62716))))))) (OptReplay.join certDb 62717 62757 62797 (OptReplay.join certDb 62717 62737 62757 (OptReplay.join certDb 62717 62727 62737 (OptReplay.join certDb 62717 62722 62727 (OptReplay.join certDb 62717 62719 62722 (OptReplay.join certDb 62717 62718 62719 r62717 r62718) (OptReplay.join certDb 62719 62720 62722 r62719 (OptReplay.join certDb 62720 62721 62722 r62720 r62721))) (OptReplay.join certDb 62722 62724 62727 (OptReplay.join certDb 62722 62723 62724 r62722 r62723) (OptReplay.join certDb 62724 62725 62727 r62724 (OptReplay.join certDb 62725 62726 62727 r62725 r62726)))) (OptReplay.join certDb 62727 62732 62737 (OptReplay.join certDb 62727 62729 62732 (OptReplay.join certDb 62727 62728 62729 r62727 r62728) (OptReplay.join certDb 62729 62730 62732 r62729 (OptReplay.join certDb 62730 62731 62732 r62730 r62731))) (OptReplay.join certDb 62732 62734 62737 (OptReplay.join certDb 62732 62733 62734 r62732 r62733) (OptReplay.join certDb 62734 62735 62737 r62734 (OptReplay.join certDb 62735 62736 62737 r62735 r62736))))) (OptReplay.join certDb 62737 62747 62757 (OptReplay.join certDb 62737 62742 62747 (OptReplay.join certDb 62737 62739 62742 (OptReplay.join certDb 62737 62738 62739 r62737 r62738) (OptReplay.join certDb 62739 62740 62742 r62739 (OptReplay.join certDb 62740 62741 62742 r62740 r62741))) (OptReplay.join certDb 62742 62744 62747 (OptReplay.join certDb 62742 62743 62744 r62742 r62743) (OptReplay.join certDb 62744 62745 62747 r62744 (OptReplay.join certDb 62745 62746 62747 r62745 r62746)))) (OptReplay.join certDb 62747 62752 62757 (OptReplay.join certDb 62747 62749 62752 (OptReplay.join certDb 62747 62748 62749 r62747 r62748) (OptReplay.join certDb 62749 62750 62752 r62749 (OptReplay.join certDb 62750 62751 62752 r62750 r62751))) (OptReplay.join certDb 62752 62754 62757 (OptReplay.join certDb 62752 62753 62754 r62752 r62753) (OptReplay.join certDb 62754 62755 62757 r62754 (OptReplay.join certDb 62755 62756 62757 r62755 r62756)))))) (OptReplay.join certDb 62757 62777 62797 (OptReplay.join certDb 62757 62767 62777 (OptReplay.join certDb 62757 62762 62767 (OptReplay.join certDb 62757 62759 62762 (OptReplay.join certDb 62757 62758 62759 r62757 r62758) (OptReplay.join certDb 62759 62760 62762 r62759 (OptReplay.join certDb 62760 62761 62762 r62760 r62761))) (OptReplay.join certDb 62762 62764 62767 (OptReplay.join certDb 62762 62763 62764 r62762 r62763) (OptReplay.join certDb 62764 62765 62767 r62764 (OptReplay.join certDb 62765 62766 62767 r62765 r62766)))) (OptReplay.join certDb 62767 62772 62777 (OptReplay.join certDb 62767 62769 62772 (OptReplay.join certDb 62767 62768 62769 r62767 r62768) (OptReplay.join certDb 62769 62770 62772 r62769 (OptReplay.join certDb 62770 62771 62772 r62770 r62771))) (OptReplay.join certDb 62772 62774 62777 (OptReplay.join certDb 62772 62773 62774 r62772 r62773) (OptReplay.join certDb 62774 62775 62777 r62774 (OptReplay.join certDb 62775 62776 62777 r62775 r62776))))) (OptReplay.join certDb 62777 62787 62797 (OptReplay.join certDb 62777 62782 62787 (OptReplay.join certDb 62777 62779 62782 (OptReplay.join certDb 62777 62778 62779 r62777 r62778) (OptReplay.join certDb 62779 62780 62782 r62779 (OptReplay.join certDb 62780 62781 62782 r62780 r62781))) (OptReplay.join certDb 62782 62784 62787 (OptReplay.join certDb 62782 62783 62784 r62782 r62783) (OptReplay.join certDb 62784 62785 62787 r62784 (OptReplay.join certDb 62785 62786 62787 r62785 r62786)))) (OptReplay.join certDb 62787 62792 62797 (OptReplay.join certDb 62787 62789 62792 (OptReplay.join certDb 62787 62788 62789 r62787 r62788) (OptReplay.join certDb 62789 62790 62792 r62789 (OptReplay.join certDb 62790 62791 62792 r62790 r62791))) (OptReplay.join certDb 62792 62794 62797 (OptReplay.join certDb 62792 62793 62794 r62792 r62793) (OptReplay.join certDb 62794 62795 62797 r62794 (OptReplay.join certDb 62795 62796 62797 r62795 r62796))))))))) (OptReplay.join certDb 62797 62957 63117 (OptReplay.join certDb 62797 62877 62957 (OptReplay.join certDb 62797 62837 62877 (OptReplay.join certDb 62797 62817 62837 (OptReplay.join certDb 62797 62807 62817 (OptReplay.join certDb 62797 62802 62807 (OptReplay.join certDb 62797 62799 62802 (OptReplay.join certDb 62797 62798 62799 r62797 r62798) (OptReplay.join certDb 62799 62800 62802 r62799 (OptReplay.join certDb 62800 62801 62802 r62800 r62801))) (OptReplay.join certDb 62802 62804 62807 (OptReplay.join certDb 62802 62803 62804 r62802 r62803) (OptReplay.join certDb 62804 62805 62807 r62804 (OptReplay.join certDb 62805 62806 62807 r62805 r62806)))) (OptReplay.join certDb 62807 62812 62817 (OptReplay.join certDb 62807 62809 62812 (OptReplay.join certDb 62807 62808 62809 r62807 r62808) (OptReplay.join certDb 62809 62810 62812 r62809 (OptReplay.join certDb 62810 62811 62812 r62810 r62811))) (OptReplay.join certDb 62812 62814 62817 (OptReplay.join certDb 62812 62813 62814 r62812 r62813) (OptReplay.join certDb 62814 62815 62817 r62814 (OptReplay.join certDb 62815 62816 62817 r62815 r62816))))) (OptReplay.join certDb 62817 62827 62837 (OptReplay.join certDb 62817 62822 62827 (OptReplay.join certDb 62817 62819 62822 (OptReplay.join certDb 62817 62818 62819 r62817 r62818) (OptReplay.join certDb 62819 62820 62822 r62819 (OptReplay.join certDb 62820 62821 62822 r62820 r62821))) (OptReplay.join certDb 62822 62824 62827 (OptReplay.join certDb 62822 62823 62824 r62822 r62823) (OptReplay.join certDb 62824 62825 62827 r62824 (OptReplay.join certDb 62825 62826 62827 r62825 r62826)))) (OptReplay.join certDb 62827 62832 62837 (OptReplay.join certDb 62827 62829 62832 (OptReplay.join certDb 62827 62828 62829 r62827 r62828) (OptReplay.join certDb 62829 62830 62832 r62829 (OptReplay.join certDb 62830 62831 62832 r62830 r62831))) (OptReplay.join certDb 62832 62834 62837 (OptReplay.join certDb 62832 62833 62834 r62832 r62833) (OptReplay.join certDb 62834 62835 62837 r62834 (OptReplay.join certDb 62835 62836 62837 r62835 r62836)))))) (OptReplay.join certDb 62837 62857 62877 (OptReplay.join certDb 62837 62847 62857 (OptReplay.join certDb 62837 62842 62847 (OptReplay.join certDb 62837 62839 62842 (OptReplay.join certDb 62837 62838 62839 r62837 r62838) (OptReplay.join certDb 62839 62840 62842 r62839 (OptReplay.join certDb 62840 62841 62842 r62840 r62841))) (OptReplay.join certDb 62842 62844 62847 (OptReplay.join certDb 62842 62843 62844 r62842 r62843) (OptReplay.join certDb 62844 62845 62847 r62844 (OptReplay.join certDb 62845 62846 62847 r62845 r62846)))) (OptReplay.join certDb 62847 62852 62857 (OptReplay.join certDb 62847 62849 62852 (OptReplay.join certDb 62847 62848 62849 r62847 r62848) (OptReplay.join certDb 62849 62850 62852 r62849 (OptReplay.join certDb 62850 62851 62852 r62850 r62851))) (OptReplay.join certDb 62852 62854 62857 (OptReplay.join certDb 62852 62853 62854 r62852 r62853) (OptReplay.join certDb 62854 62855 62857 r62854 (OptReplay.join certDb 62855 62856 62857 r62855 r62856))))) (OptReplay.join certDb 62857 62867 62877 (OptReplay.join certDb 62857 62862 62867 (OptReplay.join certDb 62857 62859 62862 (OptReplay.join certDb 62857 62858 62859 r62857 r62858) (OptReplay.join certDb 62859 62860 62862 r62859 (OptReplay.join certDb 62860 62861 62862 r62860 r62861))) (OptReplay.join certDb 62862 62864 62867 (OptReplay.join certDb 62862 62863 62864 r62862 r62863) (OptReplay.join certDb 62864 62865 62867 r62864 (OptReplay.join certDb 62865 62866 62867 r62865 r62866)))) (OptReplay.join certDb 62867 62872 62877 (OptReplay.join certDb 62867 62869 62872 (OptReplay.join certDb 62867 62868 62869 r62867 r62868) (OptReplay.join certDb 62869 62870 62872 r62869 (OptReplay.join certDb 62870 62871 62872 r62870 r62871))) (OptReplay.join certDb 62872 62874 62877 (OptReplay.join certDb 62872 62873 62874 r62872 r62873) (OptReplay.join certDb 62874 62875 62877 r62874 (OptReplay.join certDb 62875 62876 62877 r62875 r62876))))))) (OptReplay.join certDb 62877 62917 62957 (OptReplay.join certDb 62877 62897 62917 (OptReplay.join certDb 62877 62887 62897 (OptReplay.join certDb 62877 62882 62887 (OptReplay.join certDb 62877 62879 62882 (OptReplay.join certDb 62877 62878 62879 r62877 r62878) (OptReplay.join certDb 62879 62880 62882 r62879 (OptReplay.join certDb 62880 62881 62882 r62880 r62881))) (OptReplay.join certDb 62882 62884 62887 (OptReplay.join certDb 62882 62883 62884 r62882 r62883) (OptReplay.join certDb 62884 62885 62887 r62884 (OptReplay.join certDb 62885 62886 62887 r62885 r62886)))) (OptReplay.join certDb 62887 62892 62897 (OptReplay.join certDb 62887 62889 62892 (OptReplay.join certDb 62887 62888 62889 r62887 r62888) (OptReplay.join certDb 62889 62890 62892 r62889 (OptReplay.join certDb 62890 62891 62892 r62890 r62891))) (OptReplay.join certDb 62892 62894 62897 (OptReplay.join certDb 62892 62893 62894 r62892 r62893) (OptReplay.join certDb 62894 62895 62897 r62894 (OptReplay.join certDb 62895 62896 62897 r62895 r62896))))) (OptReplay.join certDb 62897 62907 62917 (OptReplay.join certDb 62897 62902 62907 (OptReplay.join certDb 62897 62899 62902 (OptReplay.join certDb 62897 62898 62899 r62897 r62898) (OptReplay.join certDb 62899 62900 62902 r62899 (OptReplay.join certDb 62900 62901 62902 r62900 r62901))) (OptReplay.join certDb 62902 62904 62907 (OptReplay.join certDb 62902 62903 62904 r62902 r62903) (OptReplay.join certDb 62904 62905 62907 r62904 (OptReplay.join certDb 62905 62906 62907 r62905 r62906)))) (OptReplay.join certDb 62907 62912 62917 (OptReplay.join certDb 62907 62909 62912 (OptReplay.join certDb 62907 62908 62909 r62907 r62908) (OptReplay.join certDb 62909 62910 62912 r62909 (OptReplay.join certDb 62910 62911 62912 r62910 r62911))) (OptReplay.join certDb 62912 62914 62917 (OptReplay.join certDb 62912 62913 62914 r62912 r62913) (OptReplay.join certDb 62914 62915 62917 r62914 (OptReplay.join certDb 62915 62916 62917 r62915 r62916)))))) (OptReplay.join certDb 62917 62937 62957 (OptReplay.join certDb 62917 62927 62937 (OptReplay.join certDb 62917 62922 62927 (OptReplay.join certDb 62917 62919 62922 (OptReplay.join certDb 62917 62918 62919 r62917 r62918) (OptReplay.join certDb 62919 62920 62922 r62919 (OptReplay.join certDb 62920 62921 62922 r62920 r62921))) (OptReplay.join certDb 62922 62924 62927 (OptReplay.join certDb 62922 62923 62924 r62922 r62923) (OptReplay.join certDb 62924 62925 62927 r62924 (OptReplay.join certDb 62925 62926 62927 r62925 r62926)))) (OptReplay.join certDb 62927 62932 62937 (OptReplay.join certDb 62927 62929 62932 (OptReplay.join certDb 62927 62928 62929 r62927 r62928) (OptReplay.join certDb 62929 62930 62932 r62929 (OptReplay.join certDb 62930 62931 62932 r62930 r62931))) (OptReplay.join certDb 62932 62934 62937 (OptReplay.join certDb 62932 62933 62934 r62932 r62933) (OptReplay.join certDb 62934 62935 62937 r62934 (OptReplay.join certDb 62935 62936 62937 r62935 r62936))))) (OptReplay.join certDb 62937 62947 62957 (OptReplay.join certDb 62937 62942 62947 (OptReplay.join certDb 62937 62939 62942 (OptReplay.join certDb 62937 62938 62939 r62937 r62938) (OptReplay.join certDb 62939 62940 62942 r62939 (OptReplay.join certDb 62940 62941 62942 r62940 r62941))) (OptReplay.join certDb 62942 62944 62947 (OptReplay.join certDb 62942 62943 62944 r62942 r62943) (OptReplay.join certDb 62944 62945 62947 r62944 (OptReplay.join certDb 62945 62946 62947 r62945 r62946)))) (OptReplay.join certDb 62947 62952 62957 (OptReplay.join certDb 62947 62949 62952 (OptReplay.join certDb 62947 62948 62949 r62947 r62948) (OptReplay.join certDb 62949 62950 62952 r62949 (OptReplay.join certDb 62950 62951 62952 r62950 r62951))) (OptReplay.join certDb 62952 62954 62957 (OptReplay.join certDb 62952 62953 62954 r62952 r62953) (OptReplay.join certDb 62954 62955 62957 r62954 (OptReplay.join certDb 62955 62956 62957 r62955 r62956)))))))) (OptReplay.join certDb 62957 63037 63117 (OptReplay.join certDb 62957 62997 63037 (OptReplay.join certDb 62957 62977 62997 (OptReplay.join certDb 62957 62967 62977 (OptReplay.join certDb 62957 62962 62967 (OptReplay.join certDb 62957 62959 62962 (OptReplay.join certDb 62957 62958 62959 r62957 r62958) (OptReplay.join certDb 62959 62960 62962 r62959 (OptReplay.join certDb 62960 62961 62962 r62960 r62961))) (OptReplay.join certDb 62962 62964 62967 (OptReplay.join certDb 62962 62963 62964 r62962 r62963) (OptReplay.join certDb 62964 62965 62967 r62964 (OptReplay.join certDb 62965 62966 62967 r62965 r62966)))) (OptReplay.join certDb 62967 62972 62977 (OptReplay.join certDb 62967 62969 62972 (OptReplay.join certDb 62967 62968 62969 r62967 r62968) (OptReplay.join certDb 62969 62970 62972 r62969 (OptReplay.join certDb 62970 62971 62972 r62970 r62971))) (OptReplay.join certDb 62972 62974 62977 (OptReplay.join certDb 62972 62973 62974 r62972 r62973) (OptReplay.join certDb 62974 62975 62977 r62974 (OptReplay.join certDb 62975 62976 62977 r62975 r62976))))) (OptReplay.join certDb 62977 62987 62997 (OptReplay.join certDb 62977 62982 62987 (OptReplay.join certDb 62977 62979 62982 (OptReplay.join certDb 62977 62978 62979 r62977 r62978) (OptReplay.join certDb 62979 62980 62982 r62979 (OptReplay.join certDb 62980 62981 62982 r62980 r62981))) (OptReplay.join certDb 62982 62984 62987 (OptReplay.join certDb 62982 62983 62984 r62982 r62983) (OptReplay.join certDb 62984 62985 62987 r62984 (OptReplay.join certDb 62985 62986 62987 r62985 r62986)))) (OptReplay.join certDb 62987 62992 62997 (OptReplay.join certDb 62987 62989 62992 (OptReplay.join certDb 62987 62988 62989 r62987 r62988) (OptReplay.join certDb 62989 62990 62992 r62989 (OptReplay.join certDb 62990 62991 62992 r62990 r62991))) (OptReplay.join certDb 62992 62994 62997 (OptReplay.join certDb 62992 62993 62994 r62992 r62993) (OptReplay.join certDb 62994 62995 62997 r62994 (OptReplay.join certDb 62995 62996 62997 r62995 r62996)))))) (OptReplay.join certDb 62997 63017 63037 (OptReplay.join certDb 62997 63007 63017 (OptReplay.join certDb 62997 63002 63007 (OptReplay.join certDb 62997 62999 63002 (OptReplay.join certDb 62997 62998 62999 r62997 r62998) (OptReplay.join certDb 62999 63000 63002 r62999 (OptReplay.join certDb 63000 63001 63002 r63000 r63001))) (OptReplay.join certDb 63002 63004 63007 (OptReplay.join certDb 63002 63003 63004 r63002 r63003) (OptReplay.join certDb 63004 63005 63007 r63004 (OptReplay.join certDb 63005 63006 63007 r63005 r63006)))) (OptReplay.join certDb 63007 63012 63017 (OptReplay.join certDb 63007 63009 63012 (OptReplay.join certDb 63007 63008 63009 r63007 r63008) (OptReplay.join certDb 63009 63010 63012 r63009 (OptReplay.join certDb 63010 63011 63012 r63010 r63011))) (OptReplay.join certDb 63012 63014 63017 (OptReplay.join certDb 63012 63013 63014 r63012 r63013) (OptReplay.join certDb 63014 63015 63017 r63014 (OptReplay.join certDb 63015 63016 63017 r63015 r63016))))) (OptReplay.join certDb 63017 63027 63037 (OptReplay.join certDb 63017 63022 63027 (OptReplay.join certDb 63017 63019 63022 (OptReplay.join certDb 63017 63018 63019 r63017 r63018) (OptReplay.join certDb 63019 63020 63022 r63019 (OptReplay.join certDb 63020 63021 63022 r63020 r63021))) (OptReplay.join certDb 63022 63024 63027 (OptReplay.join certDb 63022 63023 63024 r63022 r63023) (OptReplay.join certDb 63024 63025 63027 r63024 (OptReplay.join certDb 63025 63026 63027 r63025 r63026)))) (OptReplay.join certDb 63027 63032 63037 (OptReplay.join certDb 63027 63029 63032 (OptReplay.join certDb 63027 63028 63029 r63027 r63028) (OptReplay.join certDb 63029 63030 63032 r63029 (OptReplay.join certDb 63030 63031 63032 r63030 r63031))) (OptReplay.join certDb 63032 63034 63037 (OptReplay.join certDb 63032 63033 63034 r63032 r63033) (OptReplay.join certDb 63034 63035 63037 r63034 (OptReplay.join certDb 63035 63036 63037 r63035 r63036))))))) (OptReplay.join certDb 63037 63077 63117 (OptReplay.join certDb 63037 63057 63077 (OptReplay.join certDb 63037 63047 63057 (OptReplay.join certDb 63037 63042 63047 (OptReplay.join certDb 63037 63039 63042 (OptReplay.join certDb 63037 63038 63039 r63037 r63038) (OptReplay.join certDb 63039 63040 63042 r63039 (OptReplay.join certDb 63040 63041 63042 r63040 r63041))) (OptReplay.join certDb 63042 63044 63047 (OptReplay.join certDb 63042 63043 63044 r63042 r63043) (OptReplay.join certDb 63044 63045 63047 r63044 (OptReplay.join certDb 63045 63046 63047 r63045 r63046)))) (OptReplay.join certDb 63047 63052 63057 (OptReplay.join certDb 63047 63049 63052 (OptReplay.join certDb 63047 63048 63049 r63047 r63048) (OptReplay.join certDb 63049 63050 63052 r63049 (OptReplay.join certDb 63050 63051 63052 r63050 r63051))) (OptReplay.join certDb 63052 63054 63057 (OptReplay.join certDb 63052 63053 63054 r63052 r63053) (OptReplay.join certDb 63054 63055 63057 r63054 (OptReplay.join certDb 63055 63056 63057 r63055 r63056))))) (OptReplay.join certDb 63057 63067 63077 (OptReplay.join certDb 63057 63062 63067 (OptReplay.join certDb 63057 63059 63062 (OptReplay.join certDb 63057 63058 63059 r63057 r63058) (OptReplay.join certDb 63059 63060 63062 r63059 (OptReplay.join certDb 63060 63061 63062 r63060 r63061))) (OptReplay.join certDb 63062 63064 63067 (OptReplay.join certDb 63062 63063 63064 r63062 r63063) (OptReplay.join certDb 63064 63065 63067 r63064 (OptReplay.join certDb 63065 63066 63067 r63065 r63066)))) (OptReplay.join certDb 63067 63072 63077 (OptReplay.join certDb 63067 63069 63072 (OptReplay.join certDb 63067 63068 63069 r63067 r63068) (OptReplay.join certDb 63069 63070 63072 r63069 (OptReplay.join certDb 63070 63071 63072 r63070 r63071))) (OptReplay.join certDb 63072 63074 63077 (OptReplay.join certDb 63072 63073 63074 r63072 r63073) (OptReplay.join certDb 63074 63075 63077 r63074 (OptReplay.join certDb 63075 63076 63077 r63075 r63076)))))) (OptReplay.join certDb 63077 63097 63117 (OptReplay.join certDb 63077 63087 63097 (OptReplay.join certDb 63077 63082 63087 (OptReplay.join certDb 63077 63079 63082 (OptReplay.join certDb 63077 63078 63079 r63077 r63078) (OptReplay.join certDb 63079 63080 63082 r63079 (OptReplay.join certDb 63080 63081 63082 r63080 r63081))) (OptReplay.join certDb 63082 63084 63087 (OptReplay.join certDb 63082 63083 63084 r63082 r63083) (OptReplay.join certDb 63084 63085 63087 r63084 (OptReplay.join certDb 63085 63086 63087 r63085 r63086)))) (OptReplay.join certDb 63087 63092 63097 (OptReplay.join certDb 63087 63089 63092 (OptReplay.join certDb 63087 63088 63089 r63087 r63088) (OptReplay.join certDb 63089 63090 63092 r63089 (OptReplay.join certDb 63090 63091 63092 r63090 r63091))) (OptReplay.join certDb 63092 63094 63097 (OptReplay.join certDb 63092 63093 63094 r63092 r63093) (OptReplay.join certDb 63094 63095 63097 r63094 (OptReplay.join certDb 63095 63096 63097 r63095 r63096))))) (OptReplay.join certDb 63097 63107 63117 (OptReplay.join certDb 63097 63102 63107 (OptReplay.join certDb 63097 63099 63102 (OptReplay.join certDb 63097 63098 63099 r63097 r63098) (OptReplay.join certDb 63099 63100 63102 r63099 (OptReplay.join certDb 63100 63101 63102 r63100 r63101))) (OptReplay.join certDb 63102 63104 63107 (OptReplay.join certDb 63102 63103 63104 r63102 r63103) (OptReplay.join certDb 63104 63105 63107 r63104 (OptReplay.join certDb 63105 63106 63107 r63105 r63106)))) (OptReplay.join certDb 63107 63112 63117 (OptReplay.join certDb 63107 63109 63112 (OptReplay.join certDb 63107 63108 63109 r63107 r63108) (OptReplay.join certDb 63109 63110 63112 r63109 (OptReplay.join certDb 63110 63111 63112 r63110 r63111))) (OptReplay.join certDb 63112 63114 63117 (OptReplay.join certDb 63112 63113 63114 r63112 r63113) (OptReplay.join certDb 63114 63115 63117 r63114 (OptReplay.join certDb 63115 63116 63117 r63115 r63116))))))))))))

example : OptReplay.Span certDb 60557 63117 := @solution

#print axioms solution
