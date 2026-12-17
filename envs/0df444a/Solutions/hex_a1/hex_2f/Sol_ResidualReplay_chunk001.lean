-- Prove2me | solution 1 for ResidualReplay.chunk001
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:32:49.268482+00:00
-- url     : https://prove2.me/submissions/8e899065-80df-48e1-a7ea-cd1f138f80da

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r24397 : OptReplay.Span certDb 24397 24398 :=
  OptReplay.advanceRup certDb 24397 [(370,401), (66,465), (371,393), (19060,449), (22748,497), (7538,488), (23297,457), (2469,425), (1662,433), (7558,512)] (by decide +kernel)
private theorem r24398 : OptReplay.Span certDb 24398 24399 :=
  OptReplay.advanceRup certDb 24398 [(1727,449), (1730,433), (1657,489), (7502,322), (21379,306), (7520,362), (4405,512)] (by decide +kernel)
private theorem r24399 : OptReplay.Span certDb 24399 24400 :=
  OptReplay.advanceRup certDb 24399 [(5032,307), (5023,323), (21379,432), (7502,448), (3071,512)] (by decide +kernel)
private theorem r24400 : OptReplay.Span certDb 24400 24401 :=
  OptReplay.advanceRup certDb 24400 [(21746,475), (2622,419), (7553,512)] (by decide +kernel)
private theorem r24401 : OptReplay.Span certDb 24401 24402 :=
  OptReplay.advanceRup certDb 24401 [(3598,323), (3611,299), (3615,267), (7319,70), (7305,46), (7278,14), (6891,512)] (by decide +kernel)
private theorem r24402 : OptReplay.Span certDb 24402 24403 :=
  OptReplay.advanceRup certDb 24402 [(2025,499), (2809,419), (21384,512)] (by decide +kernel)
private theorem r24403 : OptReplay.Span certDb 24403 24404 :=
  OptReplay.advanceRup certDb 24403 [(2343,491), (2615,427), (2616,419), (1260,492), (1242,428), (1239,420), (2329,512)] (by decide +kernel)
private theorem r24404 : OptReplay.Span certDb 24404 24405 :=
  OptReplay.advanceRup certDb 24404 [(1217,7), (6703,111), (1216,15), (24309,63), (13979,512)] (by decide +kernel)
private theorem r24405 : OptReplay.Span certDb 24405 24406 :=
  OptReplay.advanceRup certDb 24405 [(1132,55), (1135,31), (20463,87), (7308,78), (6878,63), (6884,23), (7288,512)] (by decide +kernel)
private theorem r24406 : OptReplay.Span certDb 24406 24407 :=
  OptReplay.advanceRup certDb 24406 [(544,361), (692,321), (23300,512)] (by decide +kernel)
private theorem r24407 : OptReplay.Span certDb 24407 24408 :=
  OptReplay.advanceRup certDb 24407 [(561,357), (4835,285), (24344,269), (23514,364), (20328,512)] (by decide +kernel)
private theorem r24408 : OptReplay.Span certDb 24408 24409 :=
  OptReplay.advanceRup certDb 24408 [(6,431), (9,471), (7564,512)] (by decide +kernel)
private theorem r24409 : OptReplay.Span certDb 24409 24410 :=
  OptReplay.advanceRup certDb 24409 [(2698,447), (283,431), (1340,511), (7565,512)] (by decide +kernel)
private theorem r24410 : OptReplay.Span certDb 24410 24411 :=
  OptReplay.advanceRup certDb 24410 [(89,485), (1970,405), (1960,445), (1950,461), (1257,482), (1233,402), (1245,442), (1248,458), (2608,512)] (by decide +kernel)
private theorem r24411 : OptReplay.Span certDb 24411 24412 :=
  OptReplay.advanceRup certDb 24411 [(20393,452), (218,512)] (by decide +kernel)
private theorem r24412 : OptReplay.Span certDb 24412 24413 :=
  OptReplay.advanceRup certDb 24412 [(9629,1), (9623,33), (9628,9), (7264,512)] (by decide +kernel)
private theorem r24413 : OptReplay.Span certDb 24413 24414 :=
  OptReplay.advanceRup certDb 24413 [(24412,65), (24337,57), (7295,88), (24051,9), (9452,1), (7264,512)] (by decide +kernel)
private theorem r24414 : OptReplay.Span certDb 24414 24415 :=
  OptReplay.advanceRup certDb 24414 [(24337,57), (24413,40), (9444,89), (9619,65), (7295,512)] (by decide +kernel)
private theorem r24415 : OptReplay.Span certDb 24415 24416 :=
  OptReplay.advanceRup certDb 24415 [(4707,257), (659,297), (21386,512)] (by decide +kernel)
private theorem r24416 : OptReplay.Span certDb 24416 24417 :=
  OptReplay.advanceRup certDb 24416 [(24286,465), (2833,473), (7570,512)] (by decide +kernel)
private theorem r24417 : OptReplay.Span certDb 24417 24418 :=
  OptReplay.advanceRup certDb 24417 [(9684,49), (9691,41), (9557,81), (7303,512)] (by decide +kernel)
private theorem r24418 : OptReplay.Span certDb 24418 24419 :=
  OptReplay.advanceRup certDb 24418 [(24286,465), (19196,433), (7570,472), (19931,417), (2635,481), (7550,512)] (by decide +kernel)
private theorem r24419 : OptReplay.Span certDb 24419 24420 :=
  OptReplay.advanceRup certDb 24419 [(24345,121), (24014,512)] (by decide +kernel)
private theorem r24420 : OptReplay.Span certDb 24420 24421 :=
  OptReplay.advanceRup certDb 24420 [(23932,89), (17674,41), (10498,1), (17655,512)] (by decide +kernel)
private theorem r24421 : OptReplay.Span certDb 24421 24422 :=
  OptReplay.advanceRup certDb 24421 [(349,399), (1815,479), (7545,512)] (by decide +kernel)
private theorem r24422 : OptReplay.Span certDb 24422 24423 :=
  OptReplay.advanceRup certDb 24422 [(24421,391), (7537,510), (2,479), (1283,399), (7545,512)] (by decide +kernel)
private theorem r24423 : OptReplay.Span certDb 24423 24424 :=
  OptReplay.advanceRup certDb 24423 [(24420,97), (10144,105), (10848,65), (7318,512)] (by decide +kernel)
private theorem r24424 : OptReplay.Span certDb 24424 24425 :=
  OptReplay.advanceRup certDb 24424 [(24420,97), (10844,65), (13159,105), (7318,512)] (by decide +kernel)
private theorem r24425 : OptReplay.Span certDb 24425 24426 :=
  OptReplay.advanceRup certDb 24425 [(24420,97), (24423,33), (7264,8), (24424,49), (10149,105), (7294,112), (7318,64), (24417,512)] (by decide +kernel)
private theorem r24426 : OptReplay.Span certDb 24426 24427 :=
  OptReplay.advanceRup certDb 24426 [(24420,97), (24425,72), (24337,113), (10821,33), (19233,49), (7294,512)] (by decide +kernel)
private theorem r24427 : OptReplay.Span certDb 24427 24428 :=
  OptReplay.advanceRup certDb 24427 [(10826,73), (24420,97), (10967,65), (13160,105), (7318,512)] (by decide +kernel)
private theorem r24428 : OptReplay.Span certDb 24428 24429 :=
  OptReplay.advanceRup certDb 24428 [(24420,97), (24426,0), (10826,73), (24423,33), (24427,49), (7294,112), (19295,105), (24417,65), (7318,512)] (by decide +kernel)
private theorem r24429 : OptReplay.Span certDb 24429 24430 :=
  OptReplay.advanceRup certDb 24429 [(1256,356), (3887,333), (3897,261), (8890,308), (8875,380), (3359,512)] (by decide +kernel)
private theorem r24430 : OptReplay.Span certDb 24430 24431 :=
  OptReplay.advanceRup certDb 24430 [(552,311), (547,335), (23499,383), (24179,512)] (by decide +kernel)
private theorem r24431 : OptReplay.Span certDb 24431 24432 :=
  OptReplay.advanceRup certDb 24431 [(504,367), (682,279), (555,287), (631,343), (23553,311), (7475,318), (20123,512)] (by decide +kernel)
private theorem r24432 : OptReplay.Span certDb 24432 24433 :=
  OptReplay.advanceRup certDb 24432 [(504,367), (4541,319), (4544,303), (7497,512)] (by decide +kernel)
private theorem r24433 : OptReplay.Span certDb 24433 24434 :=
  OptReplay.advanceRup certDb 24433 [(1163,59), (1245,444), (323,413), (321,429), (1236,26), (1242,42), (7062,512)] (by decide +kernel)
private theorem r24434 : OptReplay.Span certDb 24434 24435 :=
  OptReplay.advanceRup certDb 24434 [(224,413), (24323,493), (321,429), (7534,484), (17098,469), (19786,512)] (by decide +kernel)
private theorem r24435 : OptReplay.Span certDb 24435 24436 :=
  OptReplay.advanceRup certDb 24435 [(1220,3), (7062,27), (6423,123), (7270,512)] (by decide +kernel)
private theorem r24436 : OptReplay.Span certDb 24436 24437 :=
  OptReplay.advanceRup certDb 24436 [(2735,389), (27,509), (24434,512)] (by decide +kernel)
private theorem r24437 : OptReplay.Span certDb 24437 24438 :=
  OptReplay.advanceRup certDb 24437 [(7100,75), (6651,115), (1248,460), (1263,500), (23079,493), (23576,512)] (by decide +kernel)
private theorem r24438 : OptReplay.Span certDb 24438 24439 :=
  OptReplay.advanceRup certDb 24438 [(706,285), (3895,357), (3357,381), (7456,512)] (by decide +kernel)
private theorem r24439 : OptReplay.Span certDb 24439 24440 :=
  OptReplay.advanceRup certDb 24439 [(1148,95), (7072,87), (6558,119), (7330,512)] (by decide +kernel)
private theorem r24440 : OptReplay.Span certDb 24440 24441 :=
  OptReplay.advanceRup certDb 24440 [(1145,87), (6989,47), (13981,512)] (by decide +kernel)
private theorem r24441 : OptReplay.Span certDb 24441 24442 :=
  OptReplay.advanceRup certDb 24441 [(87,493), (20,509), (7563,444), (1891,485), (2770,389), (7534,512)] (by decide +kernel)
private theorem r24442 : OptReplay.Span certDb 24442 24443 :=
  OptReplay.advanceRup certDb 24442 [(600,325), (24333,341), (7474,316), (7455,260), (4329,365), (24335,512)] (by decide +kernel)
private theorem r24443 : OptReplay.Span certDb 24443 24444 :=
  OptReplay.advanceRup certDb 24443 [(23579,471), (84,503), (1398,511), (7573,512)] (by decide +kernel)
private theorem r24444 : OptReplay.Span certDb 24444 24445 :=
  OptReplay.advanceRup certDb 24444 [(340,439), (80,503), (2497,487), (7556,512)] (by decide +kernel)
private theorem r24445 : OptReplay.Span certDb 24445 24446 :=
  OptReplay.advanceRup certDb 24445 [(23571,99), (1257,482), (1254,474), (1214,51), (7280,26), (7261,19), (1233,402), (21742,411), (17742,419), (8880,458), (8893,498), (23509,512)] (by decide +kernel)
private theorem r24446 : OptReplay.Span certDb 24446 24447 :=
  OptReplay.advanceRup certDb 24446 [(1214,51), (23571,99), (1254,474), (24445,10), (24249,19), (1126,107), (1233,402), (7320,66), (21742,411), (7225,27), (1236,512)] (by decide +kernel)
private theorem r24447 : OptReplay.Span certDb 24447 24448 :=
  OptReplay.advanceRup certDb 24447 [(1214,51), (1163,59), (7062,27), (23655,19), (7287,512)] (by decide +kernel)
private theorem r24448 : OptReplay.Span certDb 24448 24449 :=
  OptReplay.advanceRup certDb 24448 [(1220,3), (24447,91), (23571,99), (24446,74), (7171,67), (6664,115), (1178,83), (1191,11), (23076,19), (7269,512)] (by decide +kernel)
private theorem r24449 : OptReplay.Span certDb 24449 24450 :=
  OptReplay.advanceRup certDb 24449 [(1254,474), (85,485), (24358,509), (1882,413), (7534,388), (1886,429), (87,397), (86,405), (23650,460), (24448,43), (1242,426), (1257,482), (23075,114), (21742,411), (18454,459), (23374,512)] (by decide +kernel)
private theorem r24450 : OptReplay.Span certDb 24450 24451 :=
  OptReplay.advanceRup certDb 24450 [(23652,51), (86,405), (1233,402), (85,485), (24358,509), (1882,413), (7534,388), (1886,429), (87,397), (23650,460), (24448,43), (23392,122), (24449,98), (6406,59), (23222,512)] (by decide +kernel)
private theorem r24451 : OptReplay.Span certDb 24451 24452 :=
  OptReplay.advanceRup certDb 24451 [(85,485), (24358,509), (1882,413), (7534,388), (1886,429), (87,397), (86,405), (23650,460), (24448,43), (23652,51), (24450,10), (6941,99), (7175,67), (7183,59), (7103,83), (18219,512)] (by decide +kernel)
private theorem r24452 : OptReplay.Span certDb 24452 24453 :=
  OptReplay.advanceRup certDb 24452 [(23655,58), (22956,512)] (by decide +kernel)
private theorem r24453 : OptReplay.Span certDb 24453 24454 :=
  OptReplay.advanceRup certDb 24453 [(24451,90), (1163,59), (6797,107), (23235,512)] (by decide +kernel)
private theorem r24454 : OptReplay.Span certDb 24454 24455 :=
  OptReplay.advanceRup certDb 24454 [(1165,11), (20047,123), (18158,50), (18155,411), (7059,27), (1236,512)] (by decide +kernel)
private theorem r24455 : OptReplay.Span certDb 24455 24456 :=
  OptReplay.advanceRup certDb 24455 [(24358,509), (1882,413), (85,485), (7534,388), (1873,469), (1886,429), (87,397), (86,405), (23650,460), (24448,43), (24452,19), (1233,402), (24453,75), (24454,91), (1242,426), (7280,26), (23392,122), (6358,115), (1067,99), (23075,512)] (by decide +kernel)
private theorem r24456 : OptReplay.Span certDb 24456 24457 :=
  OptReplay.advanceRup certDb 24456 [(6472,27), (6440,83), (6412,99), (1236,410), (1251,466), (1257,482), (2605,512)] (by decide +kernel)
private theorem r24457 : OptReplay.Span certDb 24457 24458 :=
  OptReplay.advanceRup certDb 24457 [(85,485), (24358,509), (1882,413), (7534,388), (1886,429), (1873,469), (23650,460), (87,397), (86,405), (24448,43), (24452,19), (1233,402), (24453,75), (24455,10), (24456,123), (18158,50), (18155,411), (7256,27), (1236,512)] (by decide +kernel)
private theorem r24458 : OptReplay.Span certDb 24458 24459 :=
  OptReplay.advanceRup certDb 24458 [(2809,475), (2057,499), (18155,42), (1254,90), (8903,82), (7027,512)] (by decide +kernel)
private theorem r24459 : OptReplay.Span certDb 24459 24460 :=
  OptReplay.advanceRup certDb 24459 [(24358,509), (1236,410), (24458,403), (1233,18), (20114,483), (24257,90), (1257,98), (7061,51), (8885,442), (234,475), (2052,499), (24045,512)] (by decide +kernel)
private theorem r24460 : OptReplay.Span certDb 24460 24461 :=
  OptReplay.advanceRup certDb 24460 [(24358,509), (24459,26), (1166,91), (1227,19), (1254,474), (1233,402), (234,443), (2790,467), (24226,42), (1251,82), (7130,512)] (by decide +kernel)
private theorem r24461 : OptReplay.Span certDb 24461 24462 :=
  OptReplay.advanceRup certDb 24461 [(6442,83), (1067,99), (1227,19), (1251,466), (1257,482), (1233,402), (2604,512)] (by decide +kernel)
private theorem r24462 : OptReplay.Span certDb 24462 24463 :=
  OptReplay.advanceRup certDb 24462 [(2809,475), (3211,427), (1254,90), (1242,42), (6424,512)] (by decide +kernel)
private theorem r24463 : OptReplay.Span certDb 24463 24464 :=
  OptReplay.advanceRup certDb 24463 [(24460,122), (24461,27), (1236,410), (24462,403), (1233,18), (24257,90), (6426,512)] (by decide +kernel)
private theorem r24464 : OptReplay.Span certDb 24464 24465 :=
  OptReplay.advanceRup certDb 24464 [(252,455), (24444,422), (23897,512)] (by decide +kernel)
private theorem r24465 : OptReplay.Span certDb 24465 24466 :=
  OptReplay.advanceRup certDb 24465 [(115,481), (275,457), (117,473), (7566,488), (18291,512)] (by decide +kernel)
private theorem r24466 : OptReplay.Span certDb 24466 24467 :=
  OptReplay.advanceRup certDb 24466 [(22950,490), (1978,512)] (by decide +kernel)
private theorem r24467 : OptReplay.Span certDb 24467 24468 :=
  OptReplay.advanceRup certDb 24467 [(4457,361), (4909,313), (4120,369), (14095,264), (3696,377), (677,297), (7490,512)] (by decide +kernel)
private theorem r24468 : OptReplay.Span certDb 24468 24469 :=
  OptReplay.advanceRup certDb 24468 [(11377,57), (11391,33), (11210,89), (11364,65), (7295,512)] (by decide +kernel)
private theorem r24469 : OptReplay.Span certDb 24469 24470 :=
  OptReplay.advanceRup certDb 24469 [(24468,1), (11358,41), (11363,9), (7264,512)] (by decide +kernel)
private theorem r24470 : OptReplay.Span certDb 24470 24471 :=
  OptReplay.advanceRup certDb 24470 [(24468,1), (24469,65), (7295,88), (11209,9), (11207,41), (7264,512)] (by decide +kernel)
private theorem r24471 : OptReplay.Span certDb 24471 24472 :=
  OptReplay.advanceRup certDb 24471 [(11524,17), (11473,65), (7265,512)] (by decide +kernel)
private theorem r24472 : OptReplay.Span certDb 24472 24473 :=
  OptReplay.advanceRup certDb 24472 [(22791,17), (11469,65), (7265,512)] (by decide +kernel)
private theorem r24473 : OptReplay.Span certDb 24473 24474 :=
  OptReplay.advanceRup certDb 24473 [(24471,9), (24472,41), (7264,32), (11520,17), (11471,65), (7265,512)] (by decide +kernel)
private theorem r24474 : OptReplay.Span certDb 24474 24475 :=
  OptReplay.advanceRup certDb 24474 [(9083,121), (11139,97), (7266,512)] (by decide +kernel)
private theorem r24475 : OptReplay.Span certDb 24475 24476 :=
  OptReplay.advanceRup certDb 24475 [(24473,25), (24474,17), (7265,64), (9057,121), (11112,97), (7266,512)] (by decide +kernel)
private theorem r24476 : OptReplay.Span certDb 24476 24477 :=
  OptReplay.advanceRup certDb 24476 [(21859,9), (11111,41), (7264,512)] (by decide +kernel)
private theorem r24477 : OptReplay.Span certDb 24477 24478 :=
  OptReplay.advanceRup certDb 24477 [(24476,97), (7266,120), (9056,41), (9058,9), (7264,512)] (by decide +kernel)
private theorem r24478 : OptReplay.Span certDb 24478 24479 :=
  OptReplay.advanceRup certDb 24478 [(9080,41), (9087,9), (7264,512)] (by decide +kernel)
private theorem r24479 : OptReplay.Span certDb 24479 24480 :=
  OptReplay.advanceRup certDb 24479 [(24473,25), (24475,33), (24477,65), (7265,16), (24478,121), (7266,96), (22548,41), (11144,9), (7264,512)] (by decide +kernel)
private theorem r24480 : OptReplay.Span certDb 24480 24481 :=
  OptReplay.advanceRup certDb 24480 [(572,291), (569,323), (427,299), (424,339), (412,371), (20431,307), (17732,347), (24079,274), (24153,512)] (by decide +kernel)
private theorem r24481 : OptReplay.Span certDb 24481 24482 :=
  OptReplay.advanceRup certDb 24481 [(76,471), (1811,431), (1810,439), (7564,512)] (by decide +kernel)
private theorem r24482 : OptReplay.Span certDb 24482 24483 :=
  OptReplay.advanceRup certDb 24482 [(18302,511), (20439,479), (23578,471), (7573,512)] (by decide +kernel)
private theorem r24483 : OptReplay.Span certDb 24483 24484 :=
  OptReplay.advanceRup certDb 24483 [(1106,111), (1169,47), (6263,127), (7309,512)] (by decide +kernel)
private theorem r24484 : OptReplay.Span certDb 24484 24485 :=
  OptReplay.advanceRup certDb 24484 [(1251,82), (20274,493), (6767,107), (1260,512)] (by decide +kernel)
private theorem r24485 : OptReplay.Span certDb 24485 24486 :=
  OptReplay.advanceRup certDb 24485 [(22950,467), (21284,509), (24221,477), (89,485), (1254,90), (1257,98), (24484,468), (1939,389), (7534,412), (24164,461), (1960,445), (1248,74), (1245,58), (6937,43), (23543,512)] (by decide +kernel)
private theorem r24486 : OptReplay.Span certDb 24486 24487 :=
  OptReplay.advanceRup certDb 24486 [(1254,90), (23543,42), (6389,123), (1178,83), (16485,512)] (by decide +kernel)
private theorem r24487 : OptReplay.Span certDb 24487 24488 :=
  OptReplay.advanceRup certDb 24487 [(24486,75), (1248,460), (23666,429), (258,453), (23507,389), (24097,405), (7534,412), (23455,437), (23424,58), (23613,397), (24112,445), (23364,512)] (by decide +kernel)
private theorem r24488 : OptReplay.Span certDb 24488 24489 :=
  OptReplay.advanceRup certDb 24488 [(184,437), (1458,405), (1466,445), (25,413), (7548,512)] (by decide +kernel)
private theorem r24489 : OptReplay.Span certDb 24489 24490 :=
  OptReplay.advanceRup certDb 24489 [(6767,99), (20467,123), (7270,512)] (by decide +kernel)
private theorem r24490 : OptReplay.Span certDb 24490 24491 :=
  OptReplay.advanceRup certDb 24490 [(1099,11), (7268,42), (6630,75), (6582,107), (6636,59), (1248,460), (1260,492), (1245,444), (23575,512)] (by decide +kernel)
private theorem r24491 : OptReplay.Span certDb 24491 24492 :=
  OptReplay.advanceRup certDb 24491 [(174,455), (8,511), (178,415), (24356,503), (2475,479), (23578,463), (7557,422), (18398,431), (22817,495), (7565,512)] (by decide +kernel)
private theorem r24492 : OptReplay.Span certDb 24492 24493 :=
  OptReplay.advanceRup certDb 24492 [(24491,471), (8,511), (19450,503), (7573,478), (2169,495), (22498,438), (23587,512)] (by decide +kernel)
private theorem r24493 : OptReplay.Span certDb 24493 24494 :=
  OptReplay.advanceRup certDb 24493 [(221,453), (224,413), (7505,326), (7477,286), (3328,512)] (by decide +kernel)
private theorem r24494 : OptReplay.Span certDb 24494 24495 :=
  OptReplay.advanceRup certDb 24494 [(2735,469), (20104,461), (7554,484), (7562,428), (2575,512)] (by decide +kernel)
private theorem r24495 : OptReplay.Span certDb 24495 24496 :=
  OptReplay.advanceRup certDb 24495 [(1891,485), (22329,493), (1257,98), (1260,106), (19885,512)] (by decide +kernel)
private theorem r24496 : OptReplay.Span certDb 24496 24497 :=
  OptReplay.advanceRup certDb 24496 [(2808,427), (2809,403), (234,443), (1242,42), (1233,18), (1189,51), (7191,27), (8885,512)] (by decide +kernel)
private theorem r24497 : OptReplay.Span certDb 24497 24498 :=
  OptReplay.advanceRup certDb 24497 [(102,499), (7571,466), (2602,427), (2604,403), (1242,42), (1233,18), (18544,490), (1189,51), (7191,27), (18151,512)] (by decide +kernel)
private theorem r24498 : OptReplay.Span certDb 24498 24499 :=
  OptReplay.advanceRup certDb 24498 [(1239,418), (24497,474), (2598,411), (2336,491), (1236,26), (1260,106), (1192,11), (6825,3), (1120,43), (7268,512)] (by decide +kernel)
private theorem r24499 : OptReplay.Span certDb 24499 24500 :=
  OptReplay.advanceRup certDb 24499 [(446,257), (23260,369), (3716,321), (676,305), (21871,512)] (by decide +kernel)
private theorem r24500 : OptReplay.Span certDb 24500 24501 :=
  OptReplay.advanceRup certDb 24500 [(3549,315), (3555,267), (7315,62), (7278,14), (18449,512)] (by decide +kernel)
private theorem r24501 : OptReplay.Span certDb 24501 24502 :=
  OptReplay.advanceRup certDb 24501 [(19329,433), (7528,480), (7546,440), (23529,512)] (by decide +kernel)
private theorem r24502 : OptReplay.Span certDb 24502 24503 :=
  OptReplay.advanceRup certDb 24502 [(678,265), (7520,360), (4083,369), (7522,496), (14095,400), (123,512)] (by decide +kernel)
private theorem r24503 : OptReplay.Span certDb 24503 24504 :=
  OptReplay.advanceRup certDb 24503 [(22329,436), (1883,512)] (by decide +kernel)
private theorem r24504 : OptReplay.Span certDb 24504 24505 :=
  OptReplay.advanceRup certDb 24504 [(94,405), (19930,512)] (by decide +kernel)
private theorem r24505 : OptReplay.Span certDb 24505 24506 :=
  OptReplay.advanceRup certDb 24505 [(520,325), (746,285), (23585,341), (23586,317), (7514,380), (7485,292), (3390,512)] (by decide +kernel)
private theorem r24506 : OptReplay.Span certDb 24506 24507 :=
  OptReplay.advanceRup certDb 24506 [(392,287), (3261,271), (3249,335), (7469,512)] (by decide +kernel)
private theorem r24507 : OptReplay.Span certDb 24507 24508 :=
  OptReplay.advanceRup certDb 24507 [(505,335), (17189,303), (19279,512)] (by decide +kernel)
private theorem r24508 : OptReplay.Span certDb 24508 24509 :=
  OptReplay.advanceRup certDb 24508 [(19930,469), (352,389), (2759,453), (7533,512)] (by decide +kernel)
private theorem r24509 : OptReplay.Span certDb 24509 24510 :=
  OptReplay.advanceRup certDb 24509 [(23646,436), (2311,512)] (by decide +kernel)
private theorem r24510 : OptReplay.Span certDb 24510 24511 :=
  OptReplay.advanceRup certDb 24510 [(24508,397), (7542,492), (19930,469), (24509,453), (7533,388), (2331,413), (2270,485), (24,509), (321,445), (341,421), (18629,461), (22440,459), (1248,74), (22446,490), (22447,443), (18482,451), (1245,58), (22448,402), (22442,427), (158,395), (100,499), (21385,466), (18296,475), (18522,91), (2340,483), (18529,512)] (by decide +kernel)
private theorem r24511 : OptReplay.Span certDb 24511 24512 :=
  OptReplay.advanceRup certDb 24511 [(24508,397), (19930,469), (7542,492), (24509,453), (7533,388), (2270,485), (2331,413), (24510,437), (7554,420), (7548,444), (325,512)] (by decide +kernel)
private theorem r24512 : OptReplay.Span certDb 24512 24513 :=
  OptReplay.advanceRup certDb 24512 [(7467,284), (23627,357), (722,309), (7484,512)] (by decide +kernel)
private theorem r24513 : OptReplay.Span certDb 24513 24514 :=
  OptReplay.advanceRup certDb 24513 [(2688,479), (24312,455), (2245,423), (2236,447), (7557,512)] (by decide +kernel)
private theorem r24514 : OptReplay.Span certDb 24514 24515 :=
  OptReplay.advanceRup certDb 24514 [(2340,403), (2339,427), (1233,18), (1242,42), (7181,512)] (by decide +kernel)
private theorem r24515 : OptReplay.Span certDb 24515 24516 :=
  OptReplay.advanceRup certDb 24515 [(1260,490), (22389,507), (8900,482), (24514,467), (23230,419), (22407,35), (1239,512)] (by decide +kernel)
private theorem r24516 : OptReplay.Span certDb 24516 24517 :=
  OptReplay.advanceRup certDb 24516 [(22432,509), (22329,493), (7563,444), (23644,460), (224,413), (1891,485), (24331,469), (24026,115), (17718,67), (221,453), (24221,421), (23651,107), (1260,490), (24515,458), (148,483), (1257,98), (6399,123), (6939,19), (6937,43), (17183,2), (6915,91), (7329,82), (24029,512)] (by decide +kernel)
private theorem r24517 : OptReplay.Span certDb 24517 24518 :=
  OptReplay.advanceRup certDb 24517 [(23492,451), (19967,467), (156,443), (2382,411), (7553,418), (19914,426), (2392,512)] (by decide +kernel)
private theorem r24518 : OptReplay.Span certDb 24518 24519 :=
  OptReplay.advanceRup certDb 24518 [(22634,115), (24517,403), (22399,507), (1233,18), (21382,410), (1211,27), (1209,51), (22108,512)] (by decide +kernel)
private theorem r24519 : OptReplay.Span certDb 24519 24520 :=
  OptReplay.advanceRup certDb 24519 [(1211,27), (20066,411), (1236,512)] (by decide +kernel)
private theorem r24520 : OptReplay.Span certDb 24520 24521 :=
  OptReplay.advanceRup certDb 24520 [(1260,490), (22432,509), (22409,475), (7563,444), (224,413), (24518,501), (7542,396), (20104,461), (2770,389), (7562,468), (24519,19), (1233,402), (20256,114), (24143,3), (2382,411), (1061,123), (8876,512)] (by decide +kernel)
private theorem r24521 : OptReplay.Span certDb 24521 24522 :=
  OptReplay.advanceRup certDb 24521 [(1260,490), (24520,99), (23602,403), (7320,66), (1233,18), (1161,91), (20402,83), (1211,27), (1209,51), (7306,42), (19719,512)] (by decide +kernel)
private theorem r24522 : OptReplay.Span certDb 24522 24523 :=
  OptReplay.advanceRup certDb 24522 [(7563,444), (1124,43), (23669,115), (1065,123), (22411,91), (7329,82), (6814,3), (17183,18), (1211,27), (6774,99), (7270,512)] (by decide +kernel)
private theorem r24523 : OptReplay.Span certDb 24523 24524 :=
  OptReplay.advanceRup certDb 24523 [(22432,509), (24522,107), (1260,490), (24521,482), (148,512)] (by decide +kernel)
private theorem r24524 : OptReplay.Span certDb 24524 24525 :=
  OptReplay.advanceRup certDb 24524 [(1211,27), (1209,51), (18151,512)] (by decide +kernel)
private theorem r24525 : OptReplay.Span certDb 24525 24526 :=
  OptReplay.advanceRup certDb 24525 [(24524,19), (1233,402), (2340,467), (2350,419), (22407,35), (1239,512)] (by decide +kernel)
private theorem r24526 : OptReplay.Span certDb 24526 24527 :=
  OptReplay.advanceRup certDb 24526 [(24525,491), (1260,106), (1124,43), (1065,123), (1242,426), (8888,442), (2615,411), (1236,26), (1208,51), (18505,99), (21821,512)] (by decide +kernel)
private theorem r24527 : OptReplay.Span certDb 24527 24528 :=
  OptReplay.advanceRup certDb 24527 [(22432,509), (7563,444), (224,413), (24523,459), (22389,507), (1248,460), (17797,421), (20104,500), (23544,67), (1891,485), (24331,469), (24526,483), (8900,106), (21382,410), (1257,98), (1124,43), (1065,123), (18155,403), (19885,35), (6779,3), (6768,91), (1233,18), (24257,11), (7268,512)] (by decide +kernel)
private theorem r24528 : OptReplay.Span certDb 24528 24529 :=
  OptReplay.advanceRup certDb 24528 [(1121,11), (6819,35), (6818,51), (6820,27), (1124,43), (6796,91), (1239,418), (1242,426), (20412,99), (23133,499), (18415,512)] (by decide +kernel)
private theorem r24529 : OptReplay.Span certDb 24529 24530 :=
  OptReplay.advanceRup certDb 24529 [(1239,418), (1992,499), (2392,403), (18415,50), (1233,18), (1209,512)] (by decide +kernel)
private theorem r24530 : OptReplay.Span certDb 24530 24531 :=
  OptReplay.advanceRup certDb 24530 [(1260,490), (24529,34), (1163,91), (7182,27), (1236,410), (2393,403), (1233,18), (6677,115), (23147,512)] (by decide +kernel)
private theorem r24531 : OptReplay.Span certDb 24531 24532 :=
  OptReplay.advanceRup certDb 24531 [(1260,490), (7181,19), (7165,67), (7180,27), (1233,402), (8900,458), (1236,410), (2382,512)] (by decide +kernel)
private theorem r24532 : OptReplay.Span certDb 24532 24533 :=
  OptReplay.advanceRup certDb 24532 [(24528,107), (1260,490), (24531,43), (1242,426), (24530,98), (6938,35), (6939,19), (1239,418), (1233,402), (2392,512)] (by decide +kernel)
private theorem r24533 : OptReplay.Span certDb 24533 24534 :=
  OptReplay.advanceRup certDb 24533 [(7563,444), (148,459), (99,499), (24514,467), (22389,507), (1263,114), (7571,474), (19518,402), (24498,34), (23380,411), (7182,27), (1236,512)] (by decide +kernel)
private theorem r24534 : OptReplay.Span certDb 24534 24535 :=
  OptReplay.advanceRup certDb 24534 [(22432,509), (7563,444), (224,413), (24527,74), (24516,501), (7542,396), (20104,461), (225,421), (22961,484), (7562,468), (24532,482), (24533,491), (1260,106), (23651,114), (6819,35), (1124,43), (1065,123), (17775,410), (1239,418), (8888,442), (2616,512)] (by decide +kernel)
private theorem r24535 : OptReplay.Span certDb 24535 24536 :=
  OptReplay.advanceRup certDb 24535 [(24221,501), (225,397), (7542,512)] (by decide +kernel)
private theorem r24536 : OptReplay.Span certDb 24536 24537 :=
  OptReplay.advanceRup certDb 24536 [(102,499), (24048,474), (6804,27), (2598,411), (1236,512)] (by decide +kernel)
private theorem r24537 : OptReplay.Span certDb 24537 24538 :=
  OptReplay.advanceRup certDb 24537 [(1239,418), (7298,90), (18153,123), (24536,43), (18159,474), (234,443), (24226,512)] (by decide +kernel)
private theorem r24538 : OptReplay.Span certDb 24538 24539 :=
  OptReplay.advanceRup certDb 24538 [(17282,118), (23486,78), (6508,103), (6214,127), (1080,111), (22088,47), (7153,63), (7309,512)] (by decide +kernel)
private theorem r24539 : OptReplay.Span certDb 24539 24540 :=
  OptReplay.advanceRup certDb 24539 [(3614,299), (3568,347), (7305,46), (7333,94), (6531,512)] (by decide +kernel)
private theorem r24540 : OptReplay.Span certDb 24540 24541 :=
  OptReplay.advanceRup certDb 24540 [(488,371), (535,363), (653,339), (17704,347), (7512,378), (24153,290), (3594,331), (24119,512)] (by decide +kernel)
private theorem r24541 : OptReplay.Span certDb 24541 24542 :=
  OptReplay.advanceRup certDb 24541 [(427,299), (3569,347), (7305,46), (7333,94), (6996,512)] (by decide +kernel)
private theorem r24542 : OptReplay.Span certDb 24542 24543 :=
  OptReplay.advanceRup certDb 24542 [(746,269), (4339,301), (7454,512)] (by decide +kernel)
private theorem r24543 : OptReplay.Span certDb 24543 24544 :=
  OptReplay.advanceRup certDb 24543 [(521,301), (4330,269), (7454,512)] (by decide +kernel)
private theorem r24544 : OptReplay.Span certDb 24544 24545 :=
  OptReplay.advanceRup certDb 24544 [(4337,269), (4333,301), (7454,512)] (by decide +kernel)
private theorem r24545 : OptReplay.Span certDb 24545 24546 :=
  OptReplay.advanceRup certDb 24545 [(20210,319), (4190,303), (19459,279), (7475,512)] (by decide +kernel)
private theorem r24546 : OptReplay.Span certDb 24546 24547 :=
  OptReplay.advanceRup certDb 24546 [(24544,309), (7484,356), (4280,269), (4275,301), (7454,512)] (by decide +kernel)
private theorem r24547 : OptReplay.Span certDb 24547 24548 :=
  OptReplay.advanceRup certDb 24547 [(24546,285), (7484,308), (7456,380), (3378,512)] (by decide +kernel)
private theorem r24548 : OptReplay.Span certDb 24548 24549 :=
  OptReplay.advanceRup certDb 24548 [(23486,78), (24178,55), (22137,71), (7312,306), (7319,322), (5140,331), (724,283), (4869,347), (7464,512)] (by decide +kernel)
private theorem r24549 : OptReplay.Span certDb 24549 24550 :=
  OptReplay.advanceRup certDb 24549 [(1195,71), (1225,31), (1089,55), (6233,127), (6534,95), (6519,103), (19266,78), (7312,306), (7345,378), (24104,512)] (by decide +kernel)
private theorem r24550 : OptReplay.Span certDb 24550 24551 :=
  OptReplay.advanceRup certDb 24550 [(4053,307), (4017,347), (3489,379), (7312,54), (7333,94), (7345,126), (6290,512)] (by decide +kernel)
private theorem r24551 : OptReplay.Span certDb 24551 24552 :=
  OptReplay.advanceRup certDb 24551 [(1089,55), (6217,127), (6552,79), (7312,306), (7345,378), (7324,330), (3592,512)] (by decide +kernel)
private theorem r24552 : OptReplay.Span certDb 24552 24553 :=
  OptReplay.advanceRup certDb 24552 [(483,339), (3496,379), (4065,267), (4062,299), (7345,126), (7278,14), (13981,46), (6337,512)] (by decide +kernel)
private theorem r24553 : OptReplay.Span certDb 24553 24554 :=
  OptReplay.advanceRup certDb 24553 [(99,499), (23542,83), (1067,123), (1251,466), (8903,474), (2334,512)] (by decide +kernel)
private theorem r24554 : OptReplay.Span certDb 24554 24555 :=
  OptReplay.advanceRup certDb 24554 [(2352,403), (20110,512)] (by decide +kernel)
private theorem r24555 : OptReplay.Span certDb 24555 24556 :=
  OptReplay.advanceRup certDb 24555 [(1233,18), (21383,442), (23512,466), (2342,419), (2339,427), (1239,34), (1242,42), (20096,512)] (by decide +kernel)
private theorem r24556 : OptReplay.Span certDb 24556 24557 :=
  OptReplay.advanceRup certDb 24556 [(23655,461), (7064,91), (6967,99), (6686,115), (23147,512)] (by decide +kernel)
private theorem r24557 : OptReplay.Span certDb 24557 24558 :=
  OptReplay.advanceRup certDb 24557 [(224,413), (1236,26), (21382,506), (21868,467), (23485,451), (22389,458), (22399,402), (2361,475), (156,443), (23602,98), (7553,418), (24517,501), (2392,427), (20104,461), (17079,512)] (by decide +kernel)
private theorem r24558 : OptReplay.Span certDb 24558 24559 :=
  OptReplay.advanceRup certDb 24558 [(1138,75), (23644,501), (1248,458), (1984,499), (2382,403), (1263,114), (1233,18), (6625,512)] (by decide +kernel)
private theorem r24559 : OptReplay.Span certDb 24559 24560 :=
  OptReplay.advanceRup certDb 24559 [(1260,490), (224,413), (23542,83), (1067,123), (24558,460), (20104,500), (23544,67), (1891,485), (8900,458), (24331,469), (21322,512)] (by decide +kernel)
private theorem r24560 : OptReplay.Span certDb 24560 24561 :=
  OptReplay.advanceRup certDb 24560 [(1984,499), (2382,403), (3060,427), (2360,475), (1263,114), (1233,18), (1242,42), (17970,75), (6686,35), (7320,66), (18415,50), (7217,512)] (by decide +kernel)
private theorem r24561 : OptReplay.Span certDb 24561 24562 :=
  OptReplay.advanceRup certDb 24561 [(22432,509), (7563,444), (1260,490), (24557,410), (24535,421), (24534,59), (24559,99), (1257,484), (1891,501), (19786,468), (20104,461), (24560,459), (8900,66), (1248,74), (1190,51), (7176,19), (7174,35), (1233,402), (18415,498), (100,512)] (by decide +kernel)
private theorem r24562 : OptReplay.Span certDb 24562 24563 :=
  OptReplay.advanceRup certDb 24562 [(1158,91), (1189,51), (19719,19), (7287,512)] (by decide +kernel)
private theorem r24563 : OptReplay.Span certDb 24563 24564 :=
  OptReplay.advanceRup certDb 24563 [(1260,490), (8900,66), (1248,74), (24562,43), (7307,122), (1242,426), (6339,115), (1992,499), (1263,512)] (by decide +kernel)
private theorem r24564 : OptReplay.Span certDb 24564 24565 :=
  OptReplay.advanceRup certDb 24564 [(1260,490), (1257,484), (1891,501), (19786,468), (20104,461), (24563,458), (1984,499), (2382,403), (3060,427), (2360,475), (1263,114), (1233,18), (1242,42), (17970,75), (23565,91), (19719,67), (7320,512)] (by decide +kernel)
private theorem r24565 : OptReplay.Span certDb 24565 24566 :=
  OptReplay.advanceRup certDb 24565 [(224,413), (22432,509), (1984,499), (2382,403), (3060,427), (2377,443), (1233,18), (1242,42), (8885,50), (1095,115), (6409,123), (1181,83), (1263,500), (21322,468), (1891,485), (24331,512)] (by decide +kernel)
private theorem r24566 : OptReplay.Span certDb 24566 24567 :=
  OptReplay.advanceRup certDb 24566 [(22432,509), (7563,444), (1260,490), (24557,410), (24534,59), (24561,27), (24564,98), (24565,459), (8900,66), (23544,461), (23644,501), (24563,512)] (by decide +kernel)
private theorem r24567 : OptReplay.Span certDb 24567 24568 :=
  OptReplay.advanceRup certDb 24567 [(24535,421), (22432,509), (7563,444), (224,413), (1260,490), (24557,410), (24566,419), (21384,498), (1239,34), (100,403), (1984,459), (1233,18), (8900,66), (22968,442), (23512,466), (2035,512)] (by decide +kernel)
private theorem r24568 : OptReplay.Span certDb 24568 24569 :=
  OptReplay.advanceRup certDb 24568 [(7204,39), (7201,47), (6890,103), (6995,95), (7305,298), (7336,354), (7333,346), (3994,371), (4849,291), (13971,512)] (by decide +kernel)
private theorem r24569 : OptReplay.Span certDb 24569 24570 :=
  OptReplay.advanceRup certDb 24569 [(24568,55), (7312,306), (483,371), (650,299), (7305,46), (7207,15), (7206,39), (7278,266), (13971,290), (5030,512)] (by decide +kernel)
private theorem r24570 : OptReplay.Span certDb 24570 24571 :=
  OptReplay.advanceRup certDb 24570 [(24569,118), (1089,55), (6510,103), (6524,95), (7312,306), (7336,354), (7333,346), (4626,512)] (by decide +kernel)
private theorem r24571 : OptReplay.Span certDb 24571 24572 :=
  OptReplay.advanceRup certDb 24571 [(1170,87), (7328,338), (24570,512)] (by decide +kernel)
private theorem r24572 : OptReplay.Span certDb 24572 24573 :=
  OptReplay.advanceRup certDb 24572 [(1089,55), (6532,31), (7312,306), (7291,282), (5019,512)] (by decide +kernel)
private theorem r24573 : OptReplay.Span certDb 24573 24574 :=
  OptReplay.advanceRup certDb 24573 [(24572,119), (483,371), (5019,283), (5018,291), (7291,30), (13971,38), (7015,512)] (by decide +kernel)
private theorem r24574 : OptReplay.Span certDb 24574 24575 :=
  OptReplay.advanceRup certDb 24574 [(606,347), (7333,94), (24573,307), (7312,54), (23670,15), (7011,39), (7278,266), (7271,46), (5023,283), (7008,31), (7291,512)] (by decide +kernel)
private theorem r24575 : OptReplay.Span certDb 24575 24576 :=
  OptReplay.advanceRup certDb 24575 [(1168,79), (23555,111), (1172,47), (7321,102), (6903,15), (1132,39), (7271,512)] (by decide +kernel)
private theorem r24576 : OptReplay.Span certDb 24576 24577 :=
  OptReplay.advanceRup certDb 24576 [(7312,306), (1087,119), (24111,127), (7299,102), (6876,31), (7291,282), (5239,259), (5237,291), (13946,378), (13971,370), (3495,512)] (by decide +kernel)
private theorem r24577 : OptReplay.Span certDb 24577 24578 :=
  OptReplay.advanceRup certDb 24577 [(24571,71), (24574,339), (7328,86), (24575,55), (7312,306), (24576,38), (7095,47), (7099,15), (6979,95), (7305,298), (7278,266), (7333,346), (4883,512)] (by decide +kernel)
private theorem r24578 : OptReplay.Span certDb 24578 24579 :=
  OptReplay.advanceRup certDb 24578 [(24577,6), (1225,31), (1175,87), (24538,15), (7291,282), (7328,338), (7278,266), (5023,512)] (by decide +kernel)
private theorem r24579 : OptReplay.Span certDb 24579 24580 :=
  OptReplay.advanceRup certDb 24579 [(24571,71), (7319,322), (24578,512)] (by decide +kernel)
private theorem r24580 : OptReplay.Span certDb 24580 24581 :=
  OptReplay.advanceRup certDb 24580 [(6869,103), (7075,63), (7336,354), (13961,314), (4663,512)] (by decide +kernel)
private theorem r24581 : OptReplay.Span certDb 24581 24582 :=
  OptReplay.advanceRup certDb 24581 [(6869,103), (24580,274), (7336,354), (4667,512)] (by decide +kernel)
private theorem r24582 : OptReplay.Span certDb 24582 24583 :=
  OptReplay.advanceRup certDb 24582 [(6994,55), (6860,103), (7312,306), (7336,354), (4644,512)] (by decide +kernel)
private theorem r24583 : OptReplay.Span certDb 24583 24584 :=
  OptReplay.advanceRup certDb 24583 [(1107,111), (24062,119), (6861,15), (7281,512)] (by decide +kernel)
private theorem r24584 : OptReplay.Span certDb 24584 24585 :=
  OptReplay.advanceRup certDb 24584 [(7079,55), (7083,15), (7312,306), (7278,266), (4678,275), (4680,259), (7451,512)] (by decide +kernel)
private theorem r24585 : OptReplay.Span certDb 24585 24586 :=
  OptReplay.advanceRup certDb 24585 [(1171,7), (7336,354), (24584,31), (7291,282), (7273,126), (21516,346), (1048,119), (6301,39), (20188,291), (3990,371), (13971,512)] (by decide +kernel)
private theorem r24586 : OptReplay.Span certDb 24586 24587 :=
  OptReplay.advanceRup certDb 24586 [(19510,99), (7298,66), (7297,114), (23544,461), (23658,75), (1248,512)] (by decide +kernel)
private theorem r24587 : OptReplay.Span certDb 24587 24588 :=
  OptReplay.advanceRup certDb 24587 [(1239,418), (22389,507), (21382,410), (224,413), (24586,90), (20467,123), (21514,115), (7297,98), (18505,27), (6767,83), (7287,18), (6798,75), (19588,42), (1248,460), (20104,500), (1891,485), (24331,469), (1251,466), (21602,427), (23090,490), (23085,403), (8885,442), (18166,499), (18501,474), (234,512)] (by decide +kernel)
private theorem r24588 : OptReplay.Span certDb 24588 24589 :=
  OptReplay.advanceRup certDb 24588 [(224,413), (24331,469), (1257,98), (6772,83), (6780,43), (21602,427), (1242,512)] (by decide +kernel)
private theorem r24589 : OptReplay.Span certDb 24589 24590 :=
  OptReplay.advanceRup certDb 24589 [(22389,507), (21382,410), (20467,123), (24588,484), (1891,501), (20104,461), (1248,74), (1120,43), (7037,19), (18155,403), (1233,512)] (by decide +kernel)
private theorem r24590 : OptReplay.Span certDb 24590 24591 :=
  OptReplay.advanceRup certDb 24590 [(1239,418), (7298,66), (6829,27), (6592,115), (6827,43), (18260,512)] (by decide +kernel)
private theorem r24591 : OptReplay.Span certDb 24591 24592 :=
  OptReplay.advanceRup certDb 24591 [(19510,99), (1239,418), (7298,66), (7297,114), (18415,498), (6585,83), (23658,75), (6594,3), (2046,411), (23821,123), (8876,512)] (by decide +kernel)
private theorem r24592 : OptReplay.Span certDb 24592 24593 :=
  OptReplay.advanceRup certDb 24592 [(23658,75), (6600,43), (6602,3), (16922,82), (1101,19), (1063,123), (17183,512)] (by decide +kernel)
private theorem r24593 : OptReplay.Span certDb 24593 24594 :=
  OptReplay.advanceRup certDb 24593 [(2253,445), (22433,413), (7548,512)] (by decide +kernel)
private theorem r24594 : OptReplay.Span certDb 24594 24595 :=
  OptReplay.advanceRup certDb 24594 [(1245,442), (22927,19), (2608,403), (1233,512)] (by decide +kernel)
private theorem r24595 : OptReplay.Span certDb 24595 24596 :=
  OptReplay.advanceRup certDb 24595 [(148,491), (24594,58), (6596,115), (6837,11), (22526,403), (8881,512)] (by decide +kernel)
private theorem r24596 : OptReplay.Span certDb 24596 24597 :=
  OptReplay.advanceRup certDb 24596 [(24595,459), (1248,74), (1121,11), (6819,59), (23658,115), (18214,443), (1245,512)] (by decide +kernel)
private theorem r24597 : OptReplay.Span certDb 24597 24598 :=
  OptReplay.advanceRup certDb 24597 [(24323,388), (2735,512)] (by decide +kernel)
private theorem r24598 : OptReplay.Span certDb 24598 24599 :=
  OptReplay.advanceRup certDb 24598 [(7297,114), (1121,11), (1120,43), (23658,58), (6584,83), (7268,2), (1242,426), (1065,123), (6826,19), (21821,443), (21629,419), (8888,490), (8893,498), (99,512)] (by decide +kernel)
private theorem r24599 : OptReplay.Span certDb 24599 24600 :=
  OptReplay.advanceRup certDb 24599 [(22432,509), (17093,461), (7562,468), (24597,445), (24593,485), (22329,501), (7297,114), (24598,75), (23669,59), (1248,458), (24594,512)] (by decide +kernel)
private theorem r24600 : OptReplay.Span certDb 24600 24601 :=
  OptReplay.advanceRup certDb 24600 [(22432,509), (17093,461), (7562,468), (24597,445), (23643,397), (22329,501), (24596,35), (24599,98), (19510,58), (18505,27), (20412,10), (1124,43), (1121,75), (24257,19), (7306,82), (23669,115), (1248,458), (19540,443), (20127,491), (22474,512)] (by decide +kernel)
private theorem r24601 : OptReplay.Span certDb 24601 24602 :=
  OptReplay.advanceRup certDb 24601 [(22329,501), (24593,485), (7554,420), (22432,509), (17093,461), (7562,468), (24597,445), (7548,412), (2779,389), (24600,483), (1257,98), (19885,35), (19510,58), (20412,10), (1124,43), (1065,123), (6779,3), (24257,19), (8876,410), (1233,402), (18155,512)] (by decide +kernel)
private theorem r24602 : OptReplay.Span certDb 24602 24603 :=
  OptReplay.advanceRup certDb 24602 [(8876,410), (18155,512)] (by decide +kernel)
private theorem r24603 : OptReplay.Span certDb 24603 24604 :=
  OptReplay.advanceRup certDb 24603 [(6951,27), (23249,75), (7280,512)] (by decide +kernel)
private theorem r24604 : OptReplay.Span certDb 24604 24605 :=
  OptReplay.advanceRup certDb 24604 [(148,491), (2608,443), (8888,512)] (by decide +kernel)
private theorem r24605 : OptReplay.Span certDb 24605 24606 :=
  OptReplay.advanceRup certDb 24605 [(1195,7), (7273,126), (6320,47), (6287,95), (7305,298), (7333,346), (4850,512)] (by decide +kernel)
private theorem r24606 : OptReplay.Span certDb 24606 24607 :=
  OptReplay.advanceRup certDb 24606 [(645,331), (1148,79), (1055,127), (13985,354), (7345,378), (3537,512)] (by decide +kernel)
private theorem r24607 : OptReplay.Span certDb 24607 24608 :=
  OptReplay.advanceRup certDb 24607 [(24603,67), (7298,58), (1211,27), (6939,75), (7280,512)] (by decide +kernel)
private theorem r24608 : OptReplay.Span certDb 24608 24609 :=
  OptReplay.advanceRup certDb 24608 [(24257,11), (24607,512)] (by decide +kernel)
private theorem r24609 : OptReplay.Span certDb 24609 24610 :=
  OptReplay.advanceRup certDb 24609 [(6482,119), (6731,63), (17282,15), (20457,307), (7278,266), (23548,275), (5232,315), (13961,512)] (by decide +kernel)
private theorem r24610 : OptReplay.Span certDb 24610 24611 :=
  OptReplay.advanceRup certDb 24610 [(645,331), (650,299), (4386,363), (4644,355), (7305,46), (7339,110), (13985,102), (6704,512)] (by decide +kernel)
private theorem r24611 : OptReplay.Span certDb 24611 24612 :=
  OptReplay.advanceRup certDb 24611 [(1170,23), (1171,7), (1151,39), (1053,127), (20164,31), (7273,102), (24583,512)] (by decide +kernel)
private theorem r24612 : OptReplay.Span certDb 24612 24613 :=
  OptReplay.advanceRup certDb 24612 [(24611,95), (1167,79), (7291,282), (7282,14), (6729,111), (7081,47), (7339,362), (7305,298), (4380,512)] (by decide +kernel)
private theorem r24613 : OptReplay.Span certDb 24613 24614 :=
  OptReplay.advanceRup certDb 24613 [(7297,114), (7320,74), (7298,58), (6665,43), (6350,123), (1242,426), (21821,443), (8888,490), (99,499), (2347,419), (8893,512)] (by decide +kernel)
private theorem r24614 : OptReplay.Span certDb 24614 24615 :=
  OptReplay.advanceRup certDb 24614 [(22942,499), (2617,419), (8893,512)] (by decide +kernel)
private theorem r24615 : OptReplay.Span certDb 24615 24616 :=
  OptReplay.advanceRup certDb 24615 [(24611,95), (1167,79), (7291,282), (7282,14), (20188,291), (7082,39), (7296,512)] (by decide +kernel)
private theorem r24616 : OptReplay.Span certDb 24616 24617 :=
  OptReplay.advanceRup certDb 24616 [(6995,55), (6287,127), (7312,306), (7345,378), (24023,512)] (by decide +kernel)
private theorem r24617 : OptReplay.Span certDb 24617 24618 :=
  OptReplay.advanceRup certDb 24617 [(1147,79), (7291,282), (24583,103), (4651,355), (5011,331), (13985,512)] (by decide +kernel)
private theorem r24618 : OptReplay.Span certDb 24618 24619 :=
  OptReplay.advanceRup certDb 24618 [(1161,67), (1163,35), (1257,482), (7297,114), (7320,74), (24614,443), (21510,490), (99,499), (2350,419), (8893,512)] (by decide +kernel)
private theorem r24619 : OptReplay.Span certDb 24619 24620 :=
  OptReplay.advanceRup certDb 24619 [(1161,67), (24618,98), (6915,75), (6606,115), (1248,458), (19949,474), (1263,498), (2016,512)] (by decide +kernel)
private theorem r24620 : OptReplay.Span certDb 24620 24621 :=
  OptReplay.advanceRup certDb 24620 [(24395,107), (24619,403), (1233,18), (7020,83), (7035,75), (6637,115), (22518,459), (1248,512)] (by decide +kernel)
private theorem r24621 : OptReplay.Span certDb 24621 24622 :=
  OptReplay.advanceRup certDb 24621 [(1208,27), (1248,458), (7280,10), (22526,114), (6673,512)] (by decide +kernel)
private theorem r24622 : OptReplay.Span certDb 24622 24623 :=
  OptReplay.advanceRup certDb 24622 [(5035,299), (5039,267), (7305,46), (7278,14), (6996,512)] (by decide +kernel)
private theorem r24623 : OptReplay.Span certDb 24623 24624 :=
  OptReplay.advanceRup certDb 24623 [(1151,39), (7296,290), (24622,275), (7286,22), (6998,31), (6287,127), (7291,282), (24605,102), (7345,378), (24401,512)] (by decide +kernel)
private theorem r24624 : OptReplay.Span certDb 24624 24625 :=
  OptReplay.advanceRup certDb 24624 [(4849,299), (614,267), (7305,46), (7278,14), (7207,512)] (by decide +kernel)
private theorem r24625 : OptReplay.Span certDb 24625 24626 :=
  OptReplay.advanceRup certDb 24625 [(24624,291), (7296,38), (1131,103), (7208,31), (7291,282), (24605,512)] (by decide +kernel)
private theorem r24626 : OptReplay.Span certDb 24626 24627 :=
  OptReplay.advanceRup certDb 24626 [(24623,95), (7333,346), (24625,23), (7286,274), (4854,283), (4852,291), (7291,30), (24177,379), (7296,38), (6321,127), (7345,512)] (by decide +kernel)
private theorem r24627 : OptReplay.Span certDb 24627 24628 :=
  OptReplay.advanceRup certDb 24627 [(24626,339), (7328,86), (1170,23), (24611,95), (7286,274), (7333,346), (24615,30), (7083,15), (6302,127), (7278,266), (7345,378), (3568,512)] (by decide +kernel)
private theorem r24628 : OptReplay.Span certDb 24628 24629 :=
  OptReplay.advanceRup certDb 24628 [(7328,86), (1053,127), (7345,378), (6981,31), (6979,39), (7291,282), (7296,290), (23561,259), (24165,512)] (by decide +kernel)
private theorem r24629 : OptReplay.Span certDb 24629 24630 :=
  OptReplay.advanceRup certDb 24629 [(606,347), (645,331), (651,307), (24093,371), (23548,267), (7464,282), (4646,355), (5242,291), (7481,512)] (by decide +kernel)
private theorem r24630 : OptReplay.Span certDb 24630 24631 :=
  OptReplay.advanceRup certDb 24630 [(3576,379), (5023,267), (7345,126), (7278,14), (6294,512)] (by decide +kernel)
private theorem r24631 : OptReplay.Span certDb 24631 24632 :=
  OptReplay.advanceRup certDb 24631 [(22942,499), (1263,114), (1095,99), (1102,35), (1257,482), (7298,66), (2608,459), (6659,75), (1248,512)] (by decide +kernel)
private theorem r24632 : OptReplay.Span certDb 24632 24633 :=
  OptReplay.advanceRup certDb 24632 [(22433,413), (7548,444), (1891,501), (20104,461), (24593,493), (24534,59), (7298,66), (1123,107), (23249,75), (1260,490), (24567,482), (1248,458), (148,512)] (by decide +kernel)
private theorem r24633 : OptReplay.Span certDb 24633 24634 :=
  OptReplay.advanceRup certDb 24633 [(1139,99), (1123,107), (6671,115), (23147,512)] (by decide +kernel)
private theorem r24634 : OptReplay.Span certDb 24634 24635 :=
  OptReplay.advanceRup certDb 24634 [(224,413), (24331,469), (7562,460), (23544,67), (17093,493), (7298,58), (24534,512)] (by decide +kernel)
private theorem r24635 : OptReplay.Span certDb 24635 24636 :=
  OptReplay.advanceRup certDb 24635 [(22432,509), (24632,485), (24634,445), (7563,492), (24608,99), (1257,482), (7298,58), (1209,51), (24601,107), (24613,512)] (by decide +kernel)
private theorem r24636 : OptReplay.Span certDb 24636 24637 :=
  OptReplay.advanceRup certDb 24636 [(22432,509), (24257,11), (24608,99), (24632,485), (1257,482), (24634,445), (7563,492), (17093,461), (24635,66), (23249,75), (1199,3), (1248,458), (7280,26), (7268,42), (1211,59), (7217,51), (1245,442), (23491,499), (2607,419), (8893,512)] (by decide +kernel)
private theorem r24637 : OptReplay.Span certDb 24637 24638 :=
  OptReplay.advanceRup certDb 24637 [(7068,79), (1114,111), (6876,103), (7321,512)] (by decide +kernel)
private theorem r24638 : OptReplay.Span certDb 24638 24639 :=
  OptReplay.advanceRup certDb 24638 [(24505,348), (20276,512)] (by decide +kernel)
private theorem r24639 : OptReplay.Span certDb 24639 24640 :=
  OptReplay.advanceRup certDb 24639 [(5129,309), (4600,357), (7484,512)] (by decide +kernel)
private theorem r24640 : OptReplay.Span certDb 24640 24641 :=
  OptReplay.advanceRup certDb 24640 [(23575,500), (23334,437), (24457,512)] (by decide +kernel)
private theorem r24641 : OptReplay.Span certDb 24641 24642 :=
  OptReplay.advanceRup certDb 24641 [(23655,58), (1163,91), (1209,51), (1211,27), (7242,11), (7243,3), (6958,99), (6677,115), (7280,74), (7270,122), (23651,107), (6444,67), (1260,490), (21299,485), (1257,482), (22931,468), (23069,512)] (by decide +kernel)
private theorem r24642 : OptReplay.Span certDb 24642 24643 :=
  OptReplay.advanceRup certDb 24642 [(262,389), (2904,413), (7534,512)] (by decide +kernel)
private theorem r24643 : OptReplay.Span certDb 24643 24644 :=
  OptReplay.advanceRup certDb 24643 [(1254,474), (24641,461), (7568,452), (23190,509), (24642,469), (7572,500), (1953,397), (23642,437), (23023,115), (1257,482), (23147,106), (23034,443), (23017,419), (8893,498), (16854,507), (99,491), (103,467), (7561,426), (1251,82), (23075,10), (7132,512)] (by decide +kernel)
private theorem r24644 : OptReplay.Span certDb 24644 24645 :=
  OptReplay.advanceRup certDb 24644 [(7572,500), (7562,428), (1904,512)] (by decide +kernel)
private theorem r24645 : OptReplay.Span certDb 24645 24646 :=
  OptReplay.advanceRup certDb 24645 [(20261,479), (170,455), (1325,447), (7557,512)] (by decide +kernel)
private theorem r24646 : OptReplay.Span certDb 24646 24647 :=
  OptReplay.advanceRup certDb 24646 [(1087,23), (24062,512)] (by decide +kernel)
private theorem r24647 : OptReplay.Span certDb 24647 24648 :=
  OptReplay.advanceRup certDb 24647 [(100,403), (1984,411), (23491,443), (21383,512)] (by decide +kernel)
private theorem r24648 : OptReplay.Span certDb 24648 24649 :=
  OptReplay.advanceRup certDb 24648 [(20037,421), (20040,437), (20039,512)] (by decide +kernel)
private theorem r24649 : OptReplay.Span certDb 24649 24650 :=
  OptReplay.advanceRup certDb 24649 [(462,277), (3857,341), (516,325), (7455,260), (23515,301), (3383,381), (14120,512)] (by decide +kernel)
private theorem r24650 : OptReplay.Span certDb 24650 24651 :=
  OptReplay.advanceRup certDb 24650 [(3864,333), (3872,309), (3885,341), (4275,301), (7494,512)] (by decide +kernel)
private theorem r24651 : OptReplay.Span certDb 24651 24652 :=
  OptReplay.advanceRup certDb 24651 [(103,499), (2334,491), (7540,512)] (by decide +kernel)
private theorem r24652 : OptReplay.Span certDb 24652 24653 :=
  OptReplay.advanceRup certDb 24652 [(502,369), (742,289), (3684,353), (3736,305), (7479,512)] (by decide +kernel)
private theorem r24653 : OptReplay.Span certDb 24653 24654 :=
  OptReplay.advanceRup certDb 24653 [(662,337), (738,297), (546,361), (502,369), (24652,377), (7490,312), (7511,344), (4927,512)] (by decide +kernel)
private theorem r24654 : OptReplay.Span certDb 24654 24655 :=
  OptReplay.advanceRup certDb 24654 [(733,299), (23113,512)] (by decide +kernel)
private theorem r24655 : OptReplay.Span certDb 24655 24656 :=
  OptReplay.advanceRup certDb 24655 [(20188,338), (480,512)] (by decide +kernel)
private theorem r24656 : OptReplay.Span certDb 24656 24657 :=
  OptReplay.advanceRup certDb 24656 [(463,269), (3864,333), (3870,317), (3856,349), (24650,357), (1247,72), (1244,56), (1256,96), (20235,89), (8878,8), (11913,113), (10564,121), (13503,81), (7327,512)] (by decide +kernel)
private theorem r24657 : OptReplay.Span certDb 24657 24658 :=
  OptReplay.advanceRup certDb 24657 [(462,277), (463,269), (7467,348), (1247,72), (3855,301), (18308,357), (3854,317), (1241,40), (1256,96), (1244,56), (18547,512)] (by decide +kernel)
private theorem r24658 : OptReplay.Span certDb 24658 24659 :=
  OptReplay.advanceRup certDb 24658 [(463,269), (462,277), (1232,16), (24656,285), (24657,332), (3863,293), (3857,341), (516,325), (3852,349), (1238,32), (1250,80), (23515,301), (7485,316), (7455,260), (1241,40), (4270,357), (18299,57), (23283,89), (1256,96), (16478,64), (8878,8), (13543,512)] (by decide +kernel)
private theorem r24659 : OptReplay.Span certDb 24659 24660 :=
  OptReplay.advanceRup certDb 24659 [(516,325), (7514,380), (3383,261), (399,301), (398,317), (7455,276), (1241,40), (24638,269), (1244,56), (22900,9), (23412,89), (8878,512)] (by decide +kernel)
private theorem r24660 : OptReplay.Span certDb 24660 24661 :=
  OptReplay.advanceRup certDb 24660 [(24659,348), (4289,277), (4288,293), (1232,16), (1238,32), (18288,512)] (by decide +kernel)
private theorem r24661 : OptReplay.Span certDb 24661 24662 :=
  OptReplay.advanceRup certDb 24661 [(21496,341), (1250,80), (24660,97), (1256,356), (397,381), (557,309), (7514,348), (23525,512)] (by decide +kernel)
private theorem r24662 : OptReplay.Span certDb 24662 24663 :=
  OptReplay.advanceRup certDb 24662 [(397,381), (4258,341), (4259,317), (4260,293), (1250,80), (1244,56), (1238,32), (18307,17), (12210,1), (9524,121), (23309,41), (1232,276), (8875,260), (1241,300), (4341,512)] (by decide +kernel)
private theorem r24663 : OptReplay.Span certDb 24663 24664 :=
  OptReplay.advanceRup certDb 24663 [(397,381), (24662,349), (7467,268), (17194,261), (523,301), (24505,277), (4278,293), (1241,40), (1232,16), (1238,32), (12358,1), (17139,121), (8875,512)] (by decide +kernel)
private theorem r24664 : OptReplay.Span certDb 24664 24665 :=
  OptReplay.advanceRup certDb 24664 [(7467,268), (523,301), (24505,277), (1241,40), (1232,16), (23314,512)] (by decide +kernel)
private theorem r24665 : OptReplay.Span certDb 24665 24666 :=
  OptReplay.advanceRup certDb 24665 [(23956,81), (23304,33), (1250,340), (1238,292), (24333,512)] (by decide +kernel)
private theorem r24666 : OptReplay.Span certDb 24666 24667 :=
  OptReplay.advanceRup certDb 24666 [(24663,357), (1256,96), (24664,348), (24665,17), (1232,276), (4285,341), (4296,293), (1250,80), (1238,32), (23208,512)] (by decide +kernel)
private theorem r24667 : OptReplay.Span certDb 24667 24668 :=
  OptReplay.advanceRup certDb 24667 [(24661,333), (1247,72), (24666,512)] (by decide +kernel)
private theorem r24668 : OptReplay.Span certDb 24668 24669 :=
  OptReplay.advanceRup certDb 24668 [(23304,33), (23314,41), (1238,292), (24414,121), (1241,300), (3476,381), (705,317), (4340,261), (1244,56), (8875,0), (11914,512)] (by decide +kernel)
private theorem r24669 : OptReplay.Span certDb 24669 24670 :=
  OptReplay.advanceRup certDb 24669 [(24668,17), (1232,276), (706,317), (4339,301), (1244,56), (1241,40), (16944,81), (11904,1), (11865,65), (7265,512)] (by decide +kernel)
private theorem r24670 : OptReplay.Span certDb 24670 24671 :=
  OptReplay.advanceRup certDb 24670 [(24669,97), (1256,356), (4280,269), (4269,317), (4279,277), (4275,301), (4261,349), (1244,56), (1232,16), (1241,40), (24212,9), (12094,89), (8878,512)] (by decide +kernel)
private theorem r24671 : OptReplay.Span certDb 24671 24672 :=
  OptReplay.advanceRup certDb 24671 [(24667,284), (24670,73), (1247,332), (4316,261), (516,325), (4315,277), (3382,381), (4311,317), (24546,292), (7455,340), (1232,16), (1244,56), (5130,301), (4581,357), (1241,40), (1256,96), (17678,121), (11977,1), (8875,512)] (by decide +kernel)
private theorem r24672 : OptReplay.Span certDb 24672 24673 :=
  OptReplay.advanceRup certDb 24672 [(24658,373), (1262,112), (24671,512)] (by decide +kernel)
private theorem r24673 : OptReplay.Span certDb 24673 24674 :=
  OptReplay.advanceRup certDb 24673 [(670,269), (24189,349), (23518,341), (7466,276), (1250,80), (7514,380), (706,317), (3464,325), (23627,357), (5131,301), (1244,56), (1256,96), (1241,40), (11088,105), (11810,65), (8899,512)] (by decide +kernel)
private theorem r24674 : OptReplay.Span certDb 24674 24675 :=
  OptReplay.advanceRup certDb 24674 [(23964,9), (23412,89), (22886,105), (11810,65), (23309,33), (8899,324), (1238,292), (5114,269), (596,349), (8878,512)] (by decide +kernel)
private theorem r24675 : OptReplay.Span certDb 24675 24676 :=
  OptReplay.advanceRup certDb 24675 [(1244,56), (7495,380), (23412,89), (23964,9), (24674,81), (1250,340), (4979,269), (402,349), (8878,512)] (by decide +kernel)
private theorem r24676 : OptReplay.Span certDb 24676 24677 :=
  OptReplay.advanceRup certDb 24676 [(1241,40), (24675,316), (4974,341), (5124,269), (18300,349), (1250,80), (7514,380), (23191,9), (22886,105), (3451,325), (8878,88), (8899,64), (11635,512)] (by decide +kernel)
private theorem r24677 : OptReplay.Span certDb 24677 24678 :=
  OptReplay.advanceRup certDb 24677 [(1256,96), (24673,285), (24676,300), (5111,325), (17347,317), (669,269), (19927,261), (1244,56), (7456,380), (3422,349), (405,341), (1250,80), (20224,89), (8878,8), (11094,105), (23132,65), (8899,512)] (by decide +kernel)
private theorem r24678 : OptReplay.Span certDb 24678 24679 :=
  OptReplay.advanceRup certDb 24678 [(24673,285), (1256,96), (24677,277), (7466,268), (1232,16), (669,301), (1241,40), (23312,81), (1250,340), (3438,381), (4980,261), (7456,512)] (by decide +kernel)
private theorem r24679 : OptReplay.Span certDb 24679 24680 :=
  OptReplay.advanceRup certDb 24679 [(24678,356), (1241,40), (24676,277), (7466,268), (1232,16), (4597,293), (4600,261), (3408,381), (17678,121), (1238,32), (8875,0), (11989,512)] (by decide +kernel)
private theorem r24680 : OptReplay.Span certDb 24680 24681 :=
  OptReplay.advanceRup certDb 24680 [(24678,356), (24679,300), (4595,293), (669,269), (4592,317), (3407,381), (1238,32), (7466,276), (1244,56), (4582,341), (1250,80), (24674,41), (9261,121), (11090,105), (16473,512)] (by decide +kernel)
private theorem r24681 : OptReplay.Span certDb 24681 24682 :=
  OptReplay.advanceRup certDb 24681 [(1244,56), (23309,41), (8875,0), (16473,104), (11441,512)] (by decide +kernel)
private theorem r24682 : OptReplay.Span certDb 24682 24683 :=
  OptReplay.advanceRup certDb 24682 [(4595,293), (669,269), (4596,261), (4592,317), (3407,381), (1238,32), (7466,276), (1244,56), (4582,341), (1250,80), (24681,120), (9039,105), (9555,65), (7318,512)] (by decide +kernel)
private theorem r24683 : OptReplay.Span certDb 24683 24684 :=
  OptReplay.advanceRup certDb 24683 [(7495,316), (4593,293), (4594,277), (17675,349), (1238,32), (7466,268), (1232,16), (17139,121), (20225,89), (4600,261), (5106,325), (8875,0), (12402,57), (12395,65), (16478,512)] (by decide +kernel)
private theorem r24684 : OptReplay.Span certDb 24684 24685 :=
  OptReplay.advanceRup certDb 24684 [(24678,356), (1241,40), (24683,380), (3401,341), (3408,269), (23523,349), (3406,317), (1250,80), (7466,276), (1244,56), (23308,89), (23191,9), (8878,512)] (by decide +kernel)
private theorem r24685 : OptReplay.Span certDb 24685 24686 :=
  OptReplay.advanceRup certDb 24685 [(24678,356), (24680,97), (24684,300), (4595,293), (669,269), (4596,261), (4592,317), (3407,381), (24682,72), (1238,32), (7466,276), (1244,56), (4582,341), (1250,80), (9524,121), (24681,512)] (by decide +kernel)
private theorem r24686 : OptReplay.Span certDb 24686 24687 :=
  OptReplay.advanceRup certDb 24686 [(1244,56), (11373,105), (9524,121), (23309,41), (16473,512)] (by decide +kernel)
private theorem r24687 : OptReplay.Span certDb 24687 24688 :=
  OptReplay.advanceRup certDb 24687 [(12178,65), (24468,105), (8899,512)] (by decide +kernel)
private theorem r24688 : OptReplay.Span certDb 24688 24689 :=
  OptReplay.advanceRup certDb 24688 [(1244,56), (1250,80), (7514,348), (24686,33), (1238,292), (600,325), (4842,261), (24687,1), (8875,120), (9521,41), (23096,9), (7264,512)] (by decide +kernel)
private theorem r24689 : OptReplay.Span certDb 24689 24690 :=
  OptReplay.advanceRup certDb 24689 [(9082,105), (9594,65), (8899,512)] (by decide +kernel)
private theorem r24690 : OptReplay.Span certDb 24690 24691 :=
  OptReplay.advanceRup certDb 24690 [(1244,56), (24688,340), (644,261), (4590,293), (639,325), (1238,32), (24689,121), (8875,0), (12339,41), (11521,105), (16473,512)] (by decide +kernel)
private theorem r24691 : OptReplay.Span certDb 24691 24692 :=
  OptReplay.advanceRup certDb 24691 [(24690,277), (7466,268), (17628,285), (4616,309), (7474,512)] (by decide +kernel)
private theorem r24692 : OptReplay.Span certDb 24692 24693 :=
  OptReplay.advanceRup certDb 24692 [(24689,121), (12347,1), (8875,512)] (by decide +kernel)
private theorem r24693 : OptReplay.Span certDb 24693 24694 :=
  OptReplay.advanceRup certDb 24693 [(11543,105), (12323,65), (8899,512)] (by decide +kernel)
private theorem r24694 : OptReplay.Span certDb 24694 24695 :=
  OptReplay.advanceRup certDb 24694 [(1232,16), (7455,340), (18307,81), (24693,1), (22794,105), (8875,120), (8899,64), (9623,512)] (by decide +kernel)
private theorem r24695 : OptReplay.Span certDb 24695 24696 :=
  OptReplay.advanceRup certDb 24695 [(9018,105), (9509,65), (8899,512)] (by decide +kernel)
private theorem r24696 : OptReplay.Span certDb 24696 24697 :=
  OptReplay.advanceRup certDb 24696 [(24691,316), (705,293), (4612,261), (4602,325), (1238,32), (24694,276), (4992,341), (1250,80), (24695,121), (8875,0), (12210,57), (11391,105), (12225,41), (7304,512)] (by decide +kernel)
private theorem r24697 : OptReplay.Span certDb 24697 24698 :=
  OptReplay.advanceRup certDb 24697 [(24696,380), (3410,325), (3417,293), (405,341), (24327,317), (1238,32), (1250,80), (1244,56), (12175,65), (11373,105), (8899,512)] (by decide +kernel)
private theorem r24698 : OptReplay.Span certDb 24698 24699 :=
  OptReplay.advanceRup certDb 24698 [(1244,56), (7495,380), (401,261), (23523,349), (24138,285), (7467,268), (3420,277), (3419,293), (1232,16), (1238,32), (12337,512)] (by decide +kernel)
private theorem r24699 : OptReplay.Span certDb 24699 24700 :=
  OptReplay.advanceRup certDb 24699 [(3414,277), (3409,325), (1232,16), (22791,105), (12313,65), (8899,512)] (by decide +kernel)
private theorem r24700 : OptReplay.Span certDb 24700 24701 :=
  OptReplay.advanceRup certDb 24700 [(18307,81), (22791,105), (12358,1), (17139,121), (12313,65), (1250,340), (8875,260), (8899,324), (640,512)] (by decide +kernel)
private theorem r24701 : OptReplay.Span certDb 24701 24702 :=
  OptReplay.advanceRup certDb 24701 [(12315,1), (9617,121), (8875,512)] (by decide +kernel)
private theorem r24702 : OptReplay.Span certDb 24702 24703 :=
  OptReplay.advanceRup certDb 24702 [(1247,72), (24699,381), (24700,17), (1232,276), (706,285), (18300,349), (4615,261), (7467,268), (4609,325), (24701,65), (8899,104), (11386,81), (21779,1), (7265,512)] (by decide +kernel)
private theorem r24703 : OptReplay.Span certDb 24703 24704 :=
  OptReplay.advanceRup certDb 24703 [(1247,72), (24697,301), (1241,40), (24698,316), (24702,33), (1238,292), (4614,277), (683,325), (3413,381), (7466,268), (1232,16), (740,261), (22791,105), (24414,121), (8899,64), (8875,0), (12319,512)] (by decide +kernel)
private theorem r24704 : OptReplay.Span certDb 24704 24705 :=
  OptReplay.advanceRup certDb 24704 [(17347,301), (683,293), (1241,40), (7484,308), (23241,81), (4981,341), (1250,512)] (by decide +kernel)
private theorem r24705 : OptReplay.Span certDb 24705 24706 :=
  OptReplay.advanceRup certDb 24705 [(24685,333), (1247,72), (24703,357), (1256,96), (7506,324), (24704,317), (1244,56), (16944,81), (1250,340), (639,277), (7466,268), (1232,16), (18830,293), (23304,33), (1238,512)] (by decide +kernel)
private theorem r24706 : OptReplay.Span certDb 24706 24707 :=
  OptReplay.advanceRup certDb 24706 [(24672,365), (1262,112), (24705,512)] (by decide +kernel)
private theorem r24707 : OptReplay.Span certDb 24707 24708 :=
  OptReplay.advanceRup certDb 24707 [(1256,96), (7506,324), (16944,81), (1250,340), (639,277), (3921,293), (1232,16), (1238,32), (23304,512)] (by decide +kernel)
private theorem r24708 : OptReplay.Span certDb 24708 24709 :=
  OptReplay.advanceRup certDb 24708 [(3883,341), (3891,277), (1250,80), (1232,16), (18307,512)] (by decide +kernel)
private theorem r24709 : OptReplay.Span certDb 24709 24710 :=
  OptReplay.advanceRup certDb 24709 [(1244,56), (1238,32), (7485,348), (24689,121), (395,381), (24681,81), (7495,300), (1250,340), (3884,512)] (by decide +kernel)
private theorem r24710 : OptReplay.Span certDb 24710 24711 :=
  OptReplay.advanceRup certDb 24710 [(17142,285), (4590,277), (7474,512)] (by decide +kernel)
private theorem r24711 : OptReplay.Span certDb 24711 24712 :=
  OptReplay.advanceRup certDb 24711 [(1247,72), (1244,56), (24707,356), (18951,261), (24708,325), (20192,309), (24709,292), (24710,341), (7455,276), (7494,300), (3957,512)] (by decide +kernel)
private theorem r24712 : OptReplay.Span certDb 24712 24713 :=
  OptReplay.advanceRup certDb 24712 [(20433,349), (3894,285), (3893,301), (7467,268), (1241,40), (473,293), (24702,33), (1238,512)] (by decide +kernel)
private theorem r24713 : OptReplay.Span certDb 24713 24714 :=
  OptReplay.advanceRup certDb 24713 [(1247,72), (24711,316), (24712,357), (1256,96), (7506,324), (3920,341), (683,293), (1250,80), (1238,32), (23208,512)] (by decide +kernel)
private theorem r24714 : OptReplay.Span certDb 24714 24715 :=
  OptReplay.advanceRup certDb 24714 [(636,325), (4974,277), (23513,301), (1232,16), (1241,40), (11200,105), (11952,65), (8899,512)] (by decide +kernel)
private theorem r24715 : OptReplay.Span certDb 24715 24716 :=
  OptReplay.advanceRup certDb 24715 [(1256,96), (24672,365), (1238,32), (24714,341), (1250,80), (18288,17), (1232,276), (17687,349), (3947,301), (3934,325), (1241,40), (24674,57), (23283,89), (11821,65), (16478,512)] (by decide +kernel)
private theorem r24716 : OptReplay.Span certDb 24716 24717 :=
  OptReplay.advanceRup certDb 24716 [(1256,96), (24715,292), (3924,341), (3937,301), (3950,277), (1250,80), (1241,40), (1232,16), (23312,512)] (by decide +kernel)
private theorem r24717 : OptReplay.Span certDb 24717 24718 :=
  OptReplay.advanceRup certDb 24717 [(471,309), (3939,285), (3937,301), (7474,276), (1241,40), (24675,512)] (by decide +kernel)
private theorem r24718 : OptReplay.Span certDb 24718 24719 :=
  OptReplay.advanceRup certDb 24718 [(24672,365), (1256,96), (24716,317), (17688,349), (1244,56), (24717,293), (7485,324), (636,341), (3934,277), (1250,80), (1232,16), (24419,512)] (by decide +kernel)
private theorem r24719 : OptReplay.Span certDb 24719 24720 :=
  OptReplay.advanceRup certDb 24719 [(24718,356), (3889,269), (3877,349), (3887,301), (3882,341), (3888,277), (1241,40), (1250,80), (1232,16), (23209,9), (23344,89), (8878,512)] (by decide +kernel)
private theorem r24720 : OptReplay.Span certDb 24720 24721 :=
  OptReplay.advanceRup certDb 24720 [(24706,372), (24672,365), (24713,332), (24719,512)] (by decide +kernel)
private theorem r24721 : OptReplay.Span certDb 24721 24722 :=
  OptReplay.advanceRup certDb 24721 [(3889,269), (3877,349), (23519,260), (3887,301), (557,309), (3882,341), (3888,277), (564,285), (560,325), (1241,40), (1250,80), (1232,16), (7474,316), (4593,293), (1238,32), (23283,89), (23269,57), (8878,8), (16478,64), (13893,512)] (by decide +kernel)
private theorem r24722 : OptReplay.Span certDb 24722 24723 :=
  OptReplay.advanceRup certDb 24722 [(13583,33), (13567,57), (13543,65), (7295,512)] (by decide +kernel)
private theorem r24723 : OptReplay.Span certDb 24723 24724 :=
  OptReplay.advanceRup certDb 24723 [(24722,9), (22755,293), (8878,268), (1238,32), (3935,325), (18299,57), (13540,65), (16478,512)] (by decide +kernel)
private theorem r24724 : OptReplay.Span certDb 24724 24725 :=
  OptReplay.advanceRup certDb 24724 [(24723,88), (23279,33), (13274,65), (12472,105), (1238,292), (8899,324), (3933,512)] (by decide +kernel)
private theorem r24725 : OptReplay.Span certDb 24725 24726 :=
  OptReplay.advanceRup certDb 24725 [(18928,104), (12477,512)] (by decide +kernel)
private theorem r24726 : OptReplay.Span certDb 24726 24727 :=
  OptReplay.advanceRup certDb 24726 [(24724,41), (1241,300), (3937,293), (669,269), (1238,32), (24725,89), (8878,8), (12745,105), (10511,121), (13571,57), (7304,512)] (by decide +kernel)
private theorem r24727 : OptReplay.Span certDb 24727 24728 :=
  OptReplay.advanceRup certDb 24727 [(24726,348), (596,325), (3903,301), (24189,285), (3902,309), (24442,293), (1241,40), (1238,32), (12739,105), (13540,65), (8899,512)] (by decide +kernel)
private theorem r24728 : OptReplay.Span certDb 24728 24729 :=
  OptReplay.advanceRup certDb 24728 [(13408,89), (10596,121), (7327,512)] (by decide +kernel)
private theorem r24729 : OptReplay.Span certDb 24729 24730 :=
  OptReplay.advanceRup certDb 24729 [(1256,96), (1232,16), (24727,81), (1250,340), (23518,285), (636,325), (469,309), (396,381), (3917,293), (23513,301), (7474,316), (7456,260), (1238,32), (1241,40), (4796,349), (24728,65), (8899,104), (17641,57), (12607,89), (16478,512)] (by decide +kernel)
private theorem r24730 : OptReplay.Span certDb 24730 24731 :=
  OptReplay.advanceRup certDb 24730 [(3938,301), (4974,317), (396,381), (7495,512)] (by decide +kernel)
private theorem r24731 : OptReplay.Span certDb 24731 24732 :=
  OptReplay.advanceRup certDb 24731 [(1244,56), (7485,292), (23966,89), (22755,8), (23219,65), (12716,105), (8899,512)] (by decide +kernel)
private theorem r24732 : OptReplay.Span certDb 24732 24733 :=
  OptReplay.advanceRup certDb 24732 [(24672,365), (24721,357), (1256,96), (24729,276), (17687,349), (3934,325), (3938,301), (1241,40), (24730,341), (1250,80), (24731,316), (3950,293), (5124,269), (1238,32), (23283,89), (8878,8), (13541,65), (12740,105), (8899,512)] (by decide +kernel)
private theorem r24733 : OptReplay.Span certDb 24733 24734 :=
  OptReplay.advanceRup certDb 24733 [(686,261), (639,341), (3944,293), (24438,317), (1250,80), (1238,32), (1244,56), (23963,512)] (by decide +kernel)
private theorem r24734 : OptReplay.Span certDb 24734 24735 :=
  OptReplay.advanceRup certDb 24734 [(23963,33), (18580,512)] (by decide +kernel)
private theorem r24735 : OptReplay.Span certDb 24735 24736 :=
  OptReplay.advanceRup certDb 24735 [(24734,57), (1244,316), (683,293), (1238,32), (21853,105), (18583,41), (10456,121), (7304,512)] (by decide +kernel)
private theorem r24736 : OptReplay.Span certDb 24736 24737 :=
  OptReplay.advanceRup certDb 24736 [(1256,96), (7506,324), (24733,277), (1232,16), (24735,81), (1250,340), (396,381), (3920,317), (3921,293), (1244,56), (1238,32), (18547,41), (18548,105), (23942,121), (16473,512)] (by decide +kernel)
private theorem r24737 : OptReplay.Span certDb 24737 24738 :=
  OptReplay.advanceRup certDb 24737 [(1250,340), (469,309), (3883,325), (3885,285), (3884,301), (7474,316), (1241,40), (3924,293), (22796,105), (1238,32), (8899,64), (13726,89), (10908,121), (7327,512)] (by decide +kernel)
private theorem r24738 : OptReplay.Span certDb 24738 24739 :=
  OptReplay.advanceRup certDb 24738 [(3894,285), (3890,325), (3893,301), (24140,340), (1241,40), (3924,293), (23342,89), (1238,32), (13843,57), (13820,65), (16478,512)] (by decide +kernel)
private theorem r24739 : OptReplay.Span certDb 24739 24740 :=
  OptReplay.advanceRup certDb 24739 [(13843,41), (23321,9), (1241,300), (8878,268), (3896,512)] (by decide +kernel)
private theorem r24740 : OptReplay.Span certDb 24740 24741 :=
  OptReplay.advanceRup certDb 24740 [(1232,16), (18308,349), (24737,80), (24738,317), (1244,56), (24734,97), (19077,89), (24739,33), (1238,292), (7294,48), (22755,8), (13839,512)] (by decide +kernel)
private theorem r24741 : OptReplay.Span certDb 24741 24742 :=
  OptReplay.advanceRup certDb 24741 [(3895,317), (472,309), (24710,341), (3957,301), (7494,512)] (by decide +kernel)
private theorem r24742 : OptReplay.Span certDb 24742 24743 :=
  OptReplay.advanceRup certDb 24742 [(1244,56), (13081,105), (13843,41), (10821,121), (16473,512)] (by decide +kernel)
private theorem r24743 : OptReplay.Span certDb 24743 24744 :=
  OptReplay.advanceRup certDb 24743 [(24742,17), (1244,56), (16473,120), (7276,8), (10822,512)] (by decide +kernel)
private theorem r24744 : OptReplay.Span certDb 24744 24745 :=
  OptReplay.advanceRup certDb 24744 [(10092,121), (13083,1), (8875,512)] (by decide +kernel)
private theorem r24745 : OptReplay.Span certDb 24745 24746 :=
  OptReplay.advanceRup certDb 24745 [(24672,365), (24706,372), (24720,113), (24732,333), (1247,72), (24736,356), (18951,261), (24740,276), (3891,325), (3895,317), (1244,56), (24741,293), (1238,32), (7485,348), (395,381), (7495,300), (3884,341), (1250,80), (24744,105), (18578,41), (24743,512)] (by decide +kernel)
private theorem r24746 : OptReplay.Span certDb 24746 24747 :=
  OptReplay.advanceRup certDb 24746 [(10823,9), (10646,89), (8878,512)] (by decide +kernel)
private theorem r24747 : OptReplay.Span certDb 24747 24748 :=
  OptReplay.advanceRup certDb 24747 [(564,261), (3880,349), (3898,277), (1232,16), (24746,121), (8875,0), (24302,9), (13501,97), (24017,89), (8878,512)] (by decide +kernel)
private theorem r24748 : OptReplay.Span certDb 24748 24749 :=
  OptReplay.advanceRup certDb 24748 [(1244,56), (8875,0), (12202,41), (11375,105), (16473,512)] (by decide +kernel)
private theorem r24749 : OptReplay.Span certDb 24749 24750 :=
  OptReplay.advanceRup certDb 24749 [(564,261), (24138,381), (1244,56), (17142,341), (7495,300), (1250,80), (4622,269), (24747,373), (1262,112), (17628,276), (4607,325), (24748,120), (9010,105), (9498,65), (8899,512)] (by decide +kernel)
private theorem r24750 : OptReplay.Span certDb 24750 24751 :=
  OptReplay.advanceRup certDb 24750 [(1244,56), (24749,364), (24650,373), (4280,269), (4275,301), (4261,349), (4279,277), (1262,112), (1241,40), (1232,16), (21293,89), (24212,9), (8878,512)] (by decide +kernel)
private theorem r24751 : OptReplay.Span certDb 24751 24752 :=
  OptReplay.advanceRup certDb 24751 [(1247,72), (1235,284), (562,309), (1244,56), (24750,33), (1238,292), (4624,269), (4623,277), (4579,349), (4621,301), (1232,16), (1241,40), (7494,340), (3885,373), (1262,112), (24212,9), (8878,88), (12096,1), (19054,97), (21929,121), (7266,512)] (by decide +kernel)
private theorem r24752 : OptReplay.Span certDb 24752 24753 :=
  OptReplay.advanceRup certDb 24752 [(12340,1), (23462,97), (24001,121), (7266,512)] (by decide +kernel)
private theorem r24753 : OptReplay.Span certDb 24753 24754 :=
  OptReplay.advanceRup certDb 24753 [(1238,32), (12118,89), (12317,65), (16478,512)] (by decide +kernel)
private theorem r24754 : OptReplay.Span certDb 24754 24755 :=
  OptReplay.advanceRup certDb 24754 [(24745,25), (1235,284), (564,261), (1247,72), (24751,316), (4269,365), (3894,373), (4603,325), (602,349), (706,277), (4613,293), (4611,301), (1262,112), (7466,268), (7455,340), (1232,16), (1238,32), (1241,40), (3449,381), (24752,57), (24753,1), (8875,120), (24000,65), (23986,105), (8899,512)] (by decide +kernel)
private theorem r24755 : OptReplay.Span certDb 24755 24756 :=
  OptReplay.advanceRup certDb 24755 [(24745,25), (1235,284), (564,261), (24754,332), (670,269), (24189,349), (23519,373), (23627,277), (7466,364), (3382,381), (24546,292), (7514,340), (4581,512)] (by decide +kernel)
private theorem r24756 : OptReplay.Span certDb 24756 24757 :=
  OptReplay.advanceRup certDb 24756 [(1235,284), (670,269), (1232,16), (7466,364), (24345,121), (3382,381), (8875,0), (20476,9), (11906,73), (23945,89), (7277,512)] (by decide +kernel)
private theorem r24757 : OptReplay.Span certDb 24757 24758 :=
  OptReplay.advanceRup certDb 24757 [(22884,105), (22913,65), (8899,512)] (by decide +kernel)
private theorem r24758 : OptReplay.Span certDb 24758 24759 :=
  OptReplay.advanceRup certDb 24758 [(11630,65), (24156,105), (8899,512)] (by decide +kernel)
private theorem r24759 : OptReplay.Span certDb 24759 24760 :=
  OptReplay.advanceRup certDb 24759 [(1235,284), (668,309), (24189,349), (670,269), (1256,96), (1262,112), (7484,292), (5134,261), (5122,317), (5130,301), (5113,325), (1244,56), (1241,40), (24756,276), (4315,365), (4977,341), (1250,80), (24757,9), (24758,89), (8878,512)] (by decide +kernel)
private theorem r24760 : OptReplay.Span certDb 24760 24761 :=
  OptReplay.advanceRup certDb 24760 [(13565,9), (22534,89), (8878,512)] (by decide +kernel)
private theorem r24761 : OptReplay.Span certDb 24761 24762 :=
  OptReplay.advanceRup certDb 24761 [(13574,1), (23941,121), (8875,512)] (by decide +kernel)
private theorem r24762 : OptReplay.Span certDb 24762 24763 :=
  OptReplay.advanceRup certDb 24762 [(24189,349), (670,269), (24760,41), (1241,300), (5132,261), (24761,9), (8878,88), (23927,105), (13244,73), (10321,121), (21856,512)] (by decide +kernel)
private theorem r24763 : OptReplay.Span certDb 24763 24764 :=
  OptReplay.advanceRup certDb 24763 [(13273,65), (12471,105), (8899,512)] (by decide +kernel)
private theorem r24764 : OptReplay.Span certDb 24764 24765 :=
  OptReplay.advanceRup certDb 24764 [(1256,96), (1235,284), (670,269), (24189,349), (24759,372), (3864,365), (3918,341), (3349,381), (3939,293), (3940,277), (1250,80), (1238,32), (1232,16), (24762,57), (1244,316), (5105,325), (5120,301), (1241,40), (24763,89), (8878,8), (16478,64), (13542,512)] (by decide +kernel)
private theorem r24765 : OptReplay.Span certDb 24765 24766 :=
  OptReplay.advanceRup certDb 24765 [(1247,72), (1250,80), (7494,308), (703,317), (722,277), (1244,56), (1232,16), (23926,113), (13491,33), (13495,9), (1262,372), (1238,292), (22755,512)] (by decide +kernel)
private theorem r24766 : OptReplay.Span certDb 24766 24767 :=
  OptReplay.advanceRup certDb 24766 [(23974,113), (1262,372), (3925,317), (3930,261), (3929,269), (1244,56), (7454,292), (13495,9), (22755,512)] (by decide +kernel)
private theorem r24767 : OptReplay.Span certDb 24767 24768 :=
  OptReplay.advanceRup certDb 24767 [(1247,72), (24766,17), (1232,276), (639,325), (706,317), (746,269), (4805,349), (7506,364), (1244,56), (8878,8), (462,373), (11785,113), (1262,512)] (by decide +kernel)
private theorem r24768 : OptReplay.Span certDb 24768 24769 :=
  OptReplay.advanceRup certDb 24768 [(1247,72), (639,325), (706,317), (746,269), (4805,349), (7506,364), (1244,56), (8878,8), (462,373), (22529,120), (1262,112), (22537,512)] (by decide +kernel)
private theorem r24769 : OptReplay.Span certDb 24769 24770 :=
  OptReplay.advanceRup certDb 24769 [(404,381), (4806,261), (8875,512)] (by decide +kernel)
private theorem r24770 : OptReplay.Span certDb 24770 24771 :=
  OptReplay.advanceRup certDb 24770 [(24215,9), (1235,284), (24752,33), (11906,1), (22537,121), (1238,292), (24769,349), (8878,268), (740,261), (3480,381), (8875,512)] (by decide +kernel)
private theorem r24771 : OptReplay.Span certDb 24771 24772 :=
  OptReplay.advanceRup certDb 24771 [(1247,72), (1256,96), (1235,284), (24215,9), (24770,57), (1244,316), (602,349), (4983,325), (8878,268), (7506,364), (4330,512)] (by decide +kernel)
private theorem r24772 : OptReplay.Span certDb 24772 24773 :=
  OptReplay.advanceRup certDb 24772 [(1247,72), (1256,96), (1235,284), (24765,340), (24767,81), (24768,277), (1232,16), (24771,113), (1262,372), (7327,120), (3925,317), (3930,261), (3929,269), (1244,56), (7454,292), (10556,9), (22755,512)] (by decide +kernel)
private theorem r24773 : OptReplay.Span certDb 24773 24774 :=
  OptReplay.advanceRup certDb 24773 [(23952,121), (396,381), (3930,261), (3959,277), (8875,0), (1232,16), (13356,512)] (by decide +kernel)
private theorem r24774 : OptReplay.Span certDb 24774 24775 :=
  OptReplay.advanceRup certDb 24774 [(22533,81), (22531,33), (1238,292), (24773,373), (1262,112), (19054,17), (11684,1), (11674,65), (7265,512)] (by decide +kernel)
private theorem r24775 : OptReplay.Span certDb 24775 24776 :=
  OptReplay.advanceRup certDb 24775 [(1256,96), (24774,57), (1244,316), (706,277), (703,309), (4995,261), (3925,373), (1232,16), (7484,292), (1262,112), (3443,381), (11707,1), (23943,121), (8875,512)] (by decide +kernel)
private theorem r24776 : OptReplay.Span certDb 24776 24777 :=
  OptReplay.advanceRup certDb 24776 [(1247,72), (1256,96), (1235,284), (1241,40), (24772,88), (24775,341), (1250,80), (7494,308), (22533,57), (703,317), (1244,512)] (by decide +kernel)
private theorem r24777 : OptReplay.Span certDb 24777 24778 :=
  OptReplay.advanceRup certDb 24777 [(22533,57), (1244,316), (706,277), (705,293), (1232,16), (1238,32), (13254,512)] (by decide +kernel)
private theorem r24778 : OptReplay.Span certDb 24778 24779 :=
  OptReplay.advanceRup certDb 24778 [(1256,96), (21761,1), (706,277), (703,309), (22910,372), (3870,365), (705,293), (5264,261), (1232,16), (7506,324), (1238,32), (23524,381), (10304,121), (8875,512)] (by decide +kernel)
private theorem r24779 : OptReplay.Span certDb 24779 24780 :=
  OptReplay.advanceRup certDb 24779 [(742,289), (7479,304), (5191,329), (1247,72), (1256,96), (1235,284), (24653,273), (738,297), (24777,41), (24778,317), (1244,56), (23981,17), (23724,121), (23976,113), (1232,276), (21680,32), (1262,372), (4339,365), (3367,381), (12407,105), (16473,512)] (by decide +kernel)
private theorem r24780 : OptReplay.Span certDb 24780 24781 :=
  OptReplay.advanceRup certDb 24780 [(738,297), (742,289), (24653,273), (7479,304), (5191,329), (24776,300), (1247,72), (1256,96), (1235,284), (24779,81), (1250,340), (4991,317), (24775,41), (5002,277), (405,381), (1244,56), (1232,16), (23724,121), (17702,113), (1262,372), (3930,261), (3926,293), (8875,0), (1238,32), (13361,512)] (by decide +kernel)
private theorem r24781 : OptReplay.Span certDb 24781 24782 :=
  OptReplay.advanceRup certDb 24781 [(11911,113), (23941,121), (7327,512)] (by decide +kernel)
private theorem r24782 : OptReplay.Span certDb 24782 24783 :=
  OptReplay.advanceRup certDb 24782 [(1262,112), (7466,364), (24345,121), (4340,261), (8875,512)] (by decide +kernel)
private theorem r24783 : OptReplay.Span certDb 24783 24784 :=
  OptReplay.advanceRup certDb 24783 [(1256,96), (23504,349), (4991,317), (5002,277), (405,381), (5003,269), (1244,56), (1232,16), (8878,8), (20476,1), (24782,372), (3930,261), (3926,293), (8875,120), (1238,32), (23941,512)] (by decide +kernel)
private theorem r24784 : OptReplay.Span certDb 24784 24785 :=
  OptReplay.advanceRup certDb 24784 [(10450,9), (22535,41), (22540,512)] (by decide +kernel)
private theorem r24785 : OptReplay.Span certDb 24785 24786 :=
  OptReplay.advanceRup certDb 24785 [(395,381), (3855,365), (16473,512)] (by decide +kernel)
private theorem r24786 : OptReplay.Span certDb 24786 24787 :=
  OptReplay.advanceRup certDb 24786 [(22755,293), (1238,32), (22530,41), (24785,349), (8878,268), (523,365), (3478,381), (16473,512)] (by decide +kernel)
private theorem r24787 : OptReplay.Span certDb 24787 24788 :=
  OptReplay.advanceRup certDb 24787 [(22547,105), (24784,121), (19040,113), (1262,372), (24786,8), (13495,41), (23971,33), (1238,292), (3476,381), (3873,365), (16473,512)] (by decide +kernel)
private theorem r24788 : OptReplay.Span certDb 24788 24789 :=
  OptReplay.advanceRup certDb 24788 [(1247,72), (1235,284), (24787,17), (1232,276), (4339,365), (722,309), (746,269), (5320,293), (3477,381), (7506,324), (1238,32), (7484,372), (3906,349), (8878,8), (10448,121), (22423,105), (13492,41), (16473,512)] (by decide +kernel)
private theorem r24789 : OptReplay.Span certDb 24789 24790 :=
  OptReplay.advanceRup certDb 24789 [(602,349), (706,277), (22910,372), (3951,269), (705,293), (8878,8), (1232,16), (1238,32), (23971,512)] (by decide +kernel)
private theorem r24790 : OptReplay.Span certDb 24790 24791 :=
  OptReplay.advanceRup certDb 24790 [(626,281), (738,297), (742,289), (24653,273), (496,369), (3698,377), (4700,353), (4922,321), (7479,304), (4923,313), (4898,337), (5191,329), (24745,25), (1235,284), (24755,357), (1256,96), (24764,333), (1247,72), (24776,300), (24780,89), (24783,341), (1250,80), (24789,317), (1244,56), (24788,512)] (by decide +kernel)
private theorem r24791 : OptReplay.Span certDb 24791 24792 :=
  OptReplay.advanceRup certDb 24791 [(1247,72), (4339,365), (722,309), (747,261), (746,269), (5320,293), (3477,381), (7506,324), (1238,32), (7484,372), (3906,349), (8878,8), (10448,121), (13502,1), (8875,512)] (by decide +kernel)
private theorem r24792 : OptReplay.Span certDb 24792 24793 :=
  OptReplay.advanceRup certDb 24792 [(20476,1), (23971,33), (1238,292), (3476,381), (3960,261), (8875,512)] (by decide +kernel)
private theorem r24793 : OptReplay.Span certDb 24793 24794 :=
  OptReplay.advanceRup certDb 24793 [(748,269), (3915,349), (8878,512)] (by decide +kernel)
private theorem r24794 : OptReplay.Span certDb 24794 24795 :=
  OptReplay.advanceRup certDb 24794 [(1247,72), (24791,277), (1232,16), (24784,121), (19040,113), (1262,372), (24792,9), (22755,293), (1238,32), (13501,1), (24793,261), (8875,380), (395,349), (3368,269), (8878,512)] (by decide +kernel)
private theorem r24795 : OptReplay.Span certDb 24795 24796 :=
  OptReplay.advanceRup certDb 24795 [(23724,121), (23976,113), (21761,1), (23981,17), (1262,372), (1232,276), (3367,381), (747,261), (8875,512)] (by decide +kernel)
private theorem r24796 : OptReplay.Span certDb 24796 24797 :=
  OptReplay.advanceRup certDb 24796 [(20124,319), (377,351), (23567,271), (23625,311), (23500,327), (7487,294), (3231,287), (3807,335), (7469,512)] (by decide +kernel)
private theorem r24797 : OptReplay.Span certDb 24797 24798 :=
  OptReplay.advanceRup certDb 24797 [(75,503), (7573,510), (7545,398), (1338,512)] (by decide +kernel)
private theorem r24798 : OptReplay.Span certDb 24798 24799 :=
  OptReplay.advanceRup certDb 24798 [(22634,501), (7572,476), (18084,75), (20110,58), (23669,107), (22492,98), (1260,492), (19486,512)] (by decide +kernel)
private theorem r24799 : OptReplay.Span certDb 24799 24800 :=
  OptReplay.advanceRup certDb 24799 [(24798,115), (7572,476), (18084,75), (20110,58), (1248,460), (19495,493), (20104,445), (1260,106), (7563,428), (18077,405), (24511,512)] (by decide +kernel)
private theorem r24800 : OptReplay.Span certDb 24800 24801 :=
  OptReplay.advanceRup certDb 24800 [(21381,450), (188,459), (24221,421), (20110,58), (1239,34), (7100,75), (1124,43), (6813,51), (22582,512)] (by decide +kernel)
private theorem r24801 : OptReplay.Span certDb 24801 24802 :=
  OptReplay.advanceRup certDb 24801 [(21381,450), (20429,426), (22399,507), (7571,498), (2008,443), (102,419), (99,491), (24800,477), (1254,90), (17123,43), (6792,59), (6794,19), (8888,428), (1245,444), (1233,404), (1958,512)] (by decide +kernel)
private theorem r24802 : OptReplay.Span certDb 24802 24803 :=
  OptReplay.advanceRup certDb 24802 [(1251,82), (21381,450), (20429,426), (22399,507), (7571,498), (2008,443), (102,419), (99,491), (188,459), (24799,500), (24801,107), (1260,492), (20274,421), (86,405), (1239,34), (1233,18), (7128,43), (7120,59), (7307,512)] (by decide +kernel)
private theorem r24803 : OptReplay.Span certDb 24803 24804 :=
  OptReplay.advanceRup certDb 24803 [(23190,35), (1101,115), (1182,51), (7020,91), (7297,98), (24608,512)] (by decide +kernel)
private theorem r24804 : OptReplay.Span certDb 24804 24805 :=
  OptReplay.advanceRup certDb 24804 [(1251,82), (24,429), (24358,445), (1245,58), (24803,19), (1233,404), (1446,413), (23630,460), (1443,437), (17093,477), (22407,35), (1254,90), (21945,27), (8885,50), (18077,107), (20403,98), (6921,512)] (by decide +kernel)
private theorem r24805 : OptReplay.Span certDb 24805 24806 :=
  OptReplay.advanceRup certDb 24805 [(24803,19), (6807,75), (1233,404), (1248,460), (18077,512)] (by decide +kernel)
private theorem r24806 : OptReplay.Span certDb 24806 24807 :=
  OptReplay.advanceRup certDb 24806 [(1251,82), (21381,450), (20429,426), (22399,507), (7571,498), (2008,443), (102,419), (99,491), (188,459), (21284,501), (24804,493), (1260,106), (24805,59), (1245,444), (20110,477), (20087,453), (32,429), (33,413), (19019,389), (1254,90), (7533,404), (324,437), (1467,485), (1520,397), (22961,460), (24196,512)] (by decide +kernel)
private theorem r24807 : OptReplay.Span certDb 24807 24808 :=
  OptReplay.advanceRup certDb 24807 [(99,491), (1245,444), (20110,477), (1254,90), (23125,493), (20467,107), (1260,512)] (by decide +kernel)
private theorem r24808 : OptReplay.Span certDb 24808 24809 :=
  OptReplay.advanceRup certDb 24808 [(21381,450), (20429,426), (22399,507), (7571,498), (2008,443), (102,419), (99,491), (188,459), (1251,82), (24806,509), (24799,500), (24802,122), (1072,43), (24807,58), (6429,75), (6435,51), (1070,91), (22582,477), (1254,512)] (by decide +kernel)
private theorem r24809 : OptReplay.Span certDb 24809 24810 :=
  OptReplay.advanceRup certDb 24809 [(1070,91), (1075,27), (6429,75), (18185,512)] (by decide +kernel)
private theorem r24810 : OptReplay.Span certDb 24810 24811 :=
  OptReplay.advanceRup certDb 24810 [(1065,107), (1260,492), (1248,460), (23276,115), (19495,512)] (by decide +kernel)
private theorem r24811 : OptReplay.Span certDb 24811 24812 :=
  OptReplay.advanceRup certDb 24811 [(1065,107), (1260,492), (24343,421), (19495,114), (1239,34), (6349,512)] (by decide +kernel)
private theorem r24812 : OptReplay.Span certDb 24812 24813 :=
  OptReplay.advanceRup certDb 24812 [(24324,388), (2333,512)] (by decide +kernel)
private theorem r24813 : OptReplay.Span certDb 24813 24814 :=
  OptReplay.advanceRup certDb 24813 [(6349,35), (6350,19), (1239,420), (1233,404), (24812,512)] (by decide +kernel)
private theorem r24814 : OptReplay.Span certDb 24814 24815 :=
  OptReplay.advanceRup certDb 24814 [(1065,107), (1070,91), (1260,492), (1254,476), (24597,445), (24222,501), (24809,83), (24810,74), (6399,99), (6448,51), (6449,11), (24811,461), (24813,115), (7279,18), (19501,485), (7297,34), (8881,396), (22952,437), (23643,512)] (by decide +kernel)
private theorem r24815 : OptReplay.Span certDb 24815 24816 :=
  OptReplay.advanceRup certDb 24815 [(6677,19), (6664,43), (1233,404), (8888,428), (2330,413), (19571,512)] (by decide +kernel)
private theorem r24816 : OptReplay.Span certDb 24816 24817 :=
  OptReplay.advanceRup certDb 24816 [(1248,74), (24815,35), (1239,420), (24812,405), (17757,429), (1233,18), (8888,42), (6674,512)] (by decide +kernel)
private theorem r24817 : OptReplay.Span certDb 24817 24818 :=
  OptReplay.advanceRup certDb 24817 [(1254,476), (22520,83), (24597,445), (7329,114), (24222,501), (24816,460), (23507,389), (17093,436), (23455,512)] (by decide +kernel)
private theorem r24818 : OptReplay.Span certDb 24818 24819 :=
  OptReplay.advanceRup certDb 24818 [(1254,476), (24817,493), (1260,106), (17098,437), (1124,43), (8888,428), (24504,501), (17124,421), (260,461), (7554,484), (1239,34), (1248,74), (17909,512)] (by decide +kernel)
private theorem r24819 : OptReplay.Span certDb 24819 24820 :=
  OptReplay.advanceRup certDb 24819 [(1260,106), (17124,429), (1124,43), (8888,512)] (by decide +kernel)
private theorem r24820 : OptReplay.Span certDb 24820 24821 :=
  OptReplay.advanceRup certDb 24820 [(260,461), (2329,405), (1248,74), (1233,18), (7035,512)] (by decide +kernel)
private theorem r24821 : OptReplay.Span certDb 24821 24822 :=
  OptReplay.advanceRup certDb 24821 [(24818,90), (1163,35), (1239,420), (24819,492), (24820,429), (8888,42), (1206,51), (7019,83), (6636,115), (7034,75), (7297,98), (1248,460), (19496,512)] (by decide +kernel)
private theorem r24822 : OptReplay.Span certDb 24822 24823 :=
  OptReplay.advanceRup certDb 24822 [(24814,123), (24821,512)] (by decide +kernel)
private theorem r24823 : OptReplay.Span certDb 24823 24824 :=
  OptReplay.advanceRup certDb 24823 [(21381,450), (188,459), (7541,410), (24808,468), (20429,426), (22399,507), (7571,498), (2008,443), (102,419), (99,491), (24822,59), (1245,444), (20110,477), (24807,123), (1254,90), (23125,493), (1260,106), (17123,43), (8888,428), (17124,421), (260,461), (17839,501), (321,437), (7554,484), (1239,34), (1248,74), (17909,512)] (by decide +kernel)
private theorem r24824 : OptReplay.Span certDb 24824 24825 :=
  OptReplay.advanceRup certDb 24824 [(1496,405), (23601,421), (1233,18), (1239,34), (23190,512)] (by decide +kernel)
private theorem r24825 : OptReplay.Span certDb 24825 24826 :=
  OptReplay.advanceRup certDb 24825 [(27,477), (1254,90), (1163,35), (1239,420), (1161,67), (24824,445), (22399,507), (6637,115), (1209,51), (7054,11), (7297,98), (17117,453), (17107,493), (24390,512)] (by decide +kernel)
private theorem r24826 : OptReplay.Span certDb 24826 24827 :=
  OptReplay.advanceRup certDb 24826 [(22399,507), (21381,450), (7571,498), (20429,426), (188,459), (99,491), (102,419), (2008,443), (7541,410), (24808,468), (24823,508), (21284,501), (27,477), (1254,90), (24824,445), (1245,58), (1163,35), (1239,420), (24825,19), (1233,404), (1502,397), (21636,460), (16960,107), (23697,493), (1260,512)] (by decide +kernel)
private theorem r24827 : OptReplay.Span certDb 24827 24828 :=
  OptReplay.advanceRup certDb 24827 [(24826,466), (21380,426), (2339,491), (20056,451), (2603,411), (7540,498), (7553,442), (7541,458), (23491,512)] (by decide +kernel)
private theorem r24828 : OptReplay.Span certDb 24828 24829 :=
  OptReplay.advanceRup certDb 24828 [(27,477), (21,501), (1254,90), (1263,114), (6606,99), (6636,43), (23565,19), (1242,428), (1233,404), (260,461), (23510,485), (24,493), (1514,453), (7568,512)] (by decide +kernel)
private theorem r24829 : OptReplay.Span certDb 24829 24830 :=
  OptReplay.advanceRup certDb 24829 [(24828,509), (1070,123), (23437,74), (6636,43), (6581,107), (1242,428), (24241,444), (17969,512)] (by decide +kernel)
private theorem r24830 : OptReplay.Span certDb 24830 24831 :=
  OptReplay.advanceRup certDb 24830 [(1248,74), (1075,27), (6343,11), (16463,512)] (by decide +kernel)
private theorem r24831 : OptReplay.Span certDb 24831 24832 :=
  OptReplay.advanceRup certDb 24831 [(24827,418), (102,499), (24826,466), (2602,427), (2599,459), (7541,410), (7540,490), (2342,443), (94,501), (1263,114), (24829,91), (1254,476), (17098,437), (24828,509), (22399,507), (1242,428), (260,461), (2923,413), (2925,397), (1248,74), (17969,445), (24830,123), (16475,106), (6595,51), (6597,27), (18151,512)] (by decide +kernel)
private theorem r24832 : OptReplay.Span certDb 24832 24833 :=
  OptReplay.advanceRup certDb 24832 [(1206,51), (260,461), (2923,413), (1248,74), (18151,26), (7180,512)] (by decide +kernel)
private theorem r24833 : OptReplay.Span certDb 24833 24834 :=
  OptReplay.advanceRup certDb 24833 [(24827,418), (102,499), (94,501), (1263,114), (24826,466), (2602,427), (24828,509), (7540,490), (2342,443), (2599,459), (7541,410), (24829,91), (1254,476), (17098,437), (24831,42), (24832,429), (7563,444), (23624,512)] (by decide +kernel)
private theorem r24834 : OptReplay.Span certDb 24834 24835 :=
  OptReplay.advanceRup certDb 24834 [(24826,466), (24827,418), (2602,427), (102,499), (94,501), (1263,114), (24833,492), (19571,412), (2330,429), (367,389), (366,397), (1242,42), (24325,420), (6636,91), (2778,477), (1254,512)] (by decide +kernel)
private theorem r24835 : OptReplay.Span certDb 24835 24836 :=
  OptReplay.advanceRup certDb 24835 [(6674,115), (7181,75), (1263,500), (1248,460), (23079,512)] (by decide +kernel)
private theorem r24836 : OptReplay.Span certDb 24836 24837 :=
  OptReplay.advanceRup certDb 24836 [(1233,18), (23919,445), (24835,43), (1242,428), (23508,420), (19930,477), (24820,91), (1254,512)] (by decide +kernel)
private theorem r24837 : OptReplay.Span certDb 24837 24838 :=
  OptReplay.advanceRup certDb 24837 [(260,461), (19930,477), (1248,74), (1254,90), (7035,512)] (by decide +kernel)
private theorem r24838 : OptReplay.Span certDb 24838 24839 :=
  OptReplay.advanceRup certDb 24838 [(24826,466), (24827,418), (2599,459), (7541,410), (102,499), (7540,490), (2602,427), (24828,509), (24834,405), (1233,18), (1209,51), (1211,27), (24836,493), (24837,429), (7563,444), (24514,75), (23069,461), (1248,512)] (by decide +kernel)
private theorem r24839 : OptReplay.Span certDb 24839 24840 :=
  OptReplay.advanceRup certDb 24839 [(21480,420), (1416,512)] (by decide +kernel)
private theorem r24840 : OptReplay.Span certDb 24840 24841 :=
  OptReplay.advanceRup certDb 24840 [(24065,265), (7447,288), (4131,337), (4147,321), (7448,512)] (by decide +kernel)
private theorem r24841 : OptReplay.Span certDb 24841 24842 :=
  OptReplay.advanceRup certDb 24841 [(24840,329), (7448,320), (7489,304), (4155,313), (4084,361), (7490,512)] (by decide +kernel)
private theorem r24842 : OptReplay.Span certDb 24842 24843 :=
  OptReplay.advanceRup certDb 24842 [(4135,289), (4136,265), (7447,512)] (by decide +kernel)
private theorem r24843 : OptReplay.Span certDb 24843 24844 :=
  OptReplay.advanceRup certDb 24843 [(1716,441), (1719,417), (7551,512)] (by decide +kernel)
private theorem r24844 : OptReplay.Span certDb 24844 24845 :=
  OptReplay.advanceRup certDb 24844 [(62,473), (24843,512)] (by decide +kernel)
private theorem r24845 : OptReplay.Span certDb 24845 24846 :=
  OptReplay.advanceRup certDb 24845 [(7524,506), (23485,451), (24184,395), (7502,322), (7460,266), (649,339), (4055,371), (7512,512)] (by decide +kernel)
private theorem r24846 : OptReplay.Span certDb 24846 24847 :=
  OptReplay.advanceRup certDb 24846 [(4297,365), (4823,325), (8899,512)] (by decide +kernel)
private theorem r24847 : OptReplay.Span certDb 24847 24848 :=
  OptReplay.advanceRup certDb 24847 [(1242,426), (1257,482), (2609,419), (24604,508), (8893,436), (1415,512)] (by decide +kernel)
private theorem r24848 : OptReplay.Span certDb 24848 24849 :=
  OptReplay.advanceRup certDb 24848 [(1208,51), (1075,123), (1211,19), (86,405), (85,485), (1886,429), (1873,469), (1887,421), (1233,402), (19967,467), (1251,82), (7118,43), (1242,426), (24847,98), (18505,107), (6957,35), (1239,418), (2392,491), (23823,443), (21554,512)] (by decide +kernel)
private theorem r24849 : OptReplay.Span certDb 24849 24850 :=
  OptReplay.advanceRup certDb 24849 [(19967,467), (18505,107), (1260,490), (7279,10), (148,483), (2361,475), (23233,506), (1166,91), (1254,476), (16942,509), (24517,512)] (by decide +kernel)
private theorem r24850 : OptReplay.Span certDb 24850 24851 :=
  OptReplay.advanceRup certDb 24850 [(1257,484), (1908,429), (19,509), (23371,512)] (by decide +kernel)
private theorem r24851 : OptReplay.Span certDb 24851 24852 :=
  OptReplay.advanceRup certDb 24851 [(1263,500), (24848,493), (1208,51), (1075,123), (1211,19), (1233,402), (24849,99), (7297,34), (23602,491), (1163,91), (7240,11), (7329,82), (23629,43), (24850,482), (2610,395), (16462,396), (1912,485), (20472,444), (1962,413), (22136,429), (24847,512)] (by decide +kernel)
private theorem r24852 : OptReplay.Span certDb 24852 24853 :=
  OptReplay.advanceRup certDb 24852 [(1263,500), (1075,123), (24848,493), (24851,404), (94,469), (1927,477), (1423,509), (1969,429), (22409,475), (21322,82), (1254,90), (1163,35), (21945,512)] (by decide +kernel)
private theorem r24853 : OptReplay.Span certDb 24853 24854 :=
  OptReplay.advanceRup certDb 24853 [(1208,51), (1211,19), (1163,35), (1166,11), (7297,98), (7279,106), (18505,512)] (by decide +kernel)
private theorem r24854 : OptReplay.Span certDb 24854 24855 :=
  OptReplay.advanceRup certDb 24854 [(24062,103), (1047,127), (7273,512)] (by decide +kernel)
private theorem r24855 : OptReplay.Span certDb 24855 24856 :=
  OptReplay.advanceRup certDb 24855 [(377,351), (3233,287), (460,271), (7469,512)] (by decide +kernel)
private theorem r24856 : OptReplay.Span certDb 24856 24857 :=
  OptReplay.advanceRup certDb 24856 [(644,341), (4842,349), (3961,373), (7514,512)] (by decide +kernel)
private theorem r24857 : OptReplay.Span certDb 24857 24858 :=
  OptReplay.advanceRup certDb 24857 [(320,447), (1816,479), (7557,512)] (by decide +kernel)
private theorem r24858 : OptReplay.Span certDb 24858 24859 :=
  OptReplay.advanceRup certDb 24858 [(1263,498), (1075,123), (24853,91), (7329,82), (7101,75), (1248,458), (22526,403), (24244,419), (24647,491), (8881,10), (1239,34), (7240,512)] (by decide +kernel)
private theorem r24859 : OptReplay.Span certDb 24859 24860 :=
  OptReplay.advanceRup certDb 24859 [(1236,410), (1263,498), (22518,82), (23491,443), (24647,491), (2047,403), (2046,419), (8881,10), (8885,50), (1239,34), (7123,512)] (by decide +kernel)
private theorem r24860 : OptReplay.Span certDb 24860 24861 :=
  OptReplay.advanceRup certDb 24860 [(23651,107), (1236,410), (1263,498), (7102,19), (6429,123), (7100,35), (1177,51), (24029,3), (7279,10), (7270,98), (1239,418), (6915,91), (2057,403), (22354,466), (2034,443), (8885,512)] (by decide +kernel)
private theorem r24861 : OptReplay.Span certDb 24861 24862 :=
  OptReplay.advanceRup certDb 24861 [(1263,498), (24858,27), (1236,410), (24859,459), (1248,74), (24860,83), (1251,466), (18205,443), (2038,395), (103,475), (23119,490), (19501,90), (100,403), (7033,51), (8885,512)] (by decide +kernel)
private theorem r24862 : OptReplay.Span certDb 24862 24863 :=
  OptReplay.advanceRup certDb 24862 [(1263,498), (24861,59), (1245,442), (22942,403), (23491,459), (22399,507), (23619,451), (21381,466), (2035,411), (23351,483), (21382,512)] (by decide +kernel)
private theorem r24863 : OptReplay.Span certDb 24863 24864 :=
  OptReplay.advanceRup certDb 24863 [(23658,107), (7307,42), (1189,51), (6665,19), (6614,99), (1178,83), (6664,35), (17739,512)] (by decide +kernel)
private theorem r24864 : OptReplay.Span certDb 24864 24865 :=
  OptReplay.advanceRup certDb 24864 [(24863,122), (1063,83), (6340,51), (23967,512)] (by decide +kernel)
private theorem r24865 : OptReplay.Span certDb 24865 24866 :=
  OptReplay.advanceRup certDb 24865 [(1245,442), (23491,499), (1061,99), (24091,91), (1063,83), (21948,491), (1251,466), (19967,403), (2927,419), (7540,394), (1239,34), (231,475), (6345,67), (8897,512)] (by decide +kernel)
private theorem r24866 : OptReplay.Span certDb 24866 24867 :=
  OptReplay.advanceRup certDb 24866 [(7555,476), (1245,442), (24864,75), (1248,458), (23491,499), (24183,451), (24865,123), (21322,82), (1101,19), (1100,51), (7287,26), (22677,403), (6656,11), (19933,419), (21381,466), (22478,43), (1239,34), (2368,491), (23545,67), (7540,394), (8897,474), (231,512)] (by decide +kernel)
private theorem r24867 : OptReplay.Span certDb 24867 24868 :=
  OptReplay.advanceRup certDb 24867 [(23356,19), (23289,35), (23669,107), (23437,91), (1248,458), (21470,402), (24621,51), (22677,512)] (by decide +kernel)
private theorem r24868 : OptReplay.Span certDb 24868 24869 :=
  OptReplay.advanceRup certDb 24868 [(2927,467), (2377,491), (19933,402), (1251,82), (17803,410), (332,512)] (by decide +kernel)
private theorem r24869 : OptReplay.Span certDb 24869 24870 :=
  OptReplay.advanceRup certDb 24869 [(24868,419), (1239,34), (6651,83), (6349,123), (21322,512)] (by decide +kernel)
private theorem r24870 : OptReplay.Span certDb 24870 24871 :=
  OptReplay.advanceRup certDb 24870 [(6651,83), (1163,91), (6676,27), (6349,123), (7183,11), (1251,466), (1236,410), (22979,491), (2035,499), (23090,482), (8903,474), (2591,512)] (by decide +kernel)
private theorem r24871 : OptReplay.Span certDb 24871 24872 :=
  OptReplay.advanceRup certDb 24871 [(234,475), (1251,466), (2034,499), (8903,122), (18522,91), (1075,27), (24830,394), (1236,410), (3173,512)] (by decide +kernel)
private theorem r24872 : OptReplay.Span certDb 24872 24873 :=
  OptReplay.advanceRup certDb 24872 [(24867,74), (24869,459), (23619,451), (24870,35), (1239,418), (24871,82), (6652,27), (6609,99), (1100,51), (1236,410), (20389,491), (2616,483), (7567,512)] (by decide +kernel)
private theorem r24873 : OptReplay.Span certDb 24873 24874 :=
  OptReplay.advanceRup certDb 24873 [(6652,27), (6609,99), (6646,11), (6586,107), (1100,51), (1236,410), (20403,91), (8885,402), (2809,475), (16463,394), (22462,490), (158,512)] (by decide +kernel)
private theorem r24874 : OptReplay.Span certDb 24874 24875 :=
  OptReplay.advanceRup certDb 24874 [(1251,466), (8885,402), (18151,483), (2357,475), (23085,122), (2946,395), (18241,512)] (by decide +kernel)
private theorem r24875 : OptReplay.Span certDb 24875 24876 :=
  OptReplay.advanceRup certDb 24875 [(1251,466), (16463,394), (8903,498), (2038,512)] (by decide +kernel)
private theorem r24876 : OptReplay.Span certDb 24876 24877 :=
  OptReplay.advanceRup certDb 24876 [(7299,54), (23654,512)] (by decide +kernel)
private theorem r24877 : OptReplay.Span certDb 24877 24878 :=
  OptReplay.advanceRup certDb 24877 [(486,371), (724,283), (7464,330), (7512,378), (5140,323), (22752,512)] (by decide +kernel)
private theorem r24878 : OptReplay.Span certDb 24878 24879 :=
  OptReplay.advanceRup certDb 24878 [(478,371), (4644,339), (4633,347), (4665,275), (23914,512)] (by decide +kernel)
private theorem r24879 : OptReplay.Span certDb 24879 24880 :=
  OptReplay.advanceRup certDb 24879 [(447,359), (24370,263), (23567,343), (512,303), (7458,326), (19279,512)] (by decide +kernel)
private theorem r24880 : OptReplay.Span certDb 24880 24881 :=
  OptReplay.advanceRup certDb 24880 [(7086,47), (1175,7), (7087,39), (7271,512)] (by decide +kernel)
private theorem r24881 : OptReplay.Span certDb 24881 24882 :=
  OptReplay.advanceRup certDb 24881 [(460,271), (635,263), (18403,359), (24796,383), (633,311), (7459,286), (3815,319), (23540,326), (3849,295), (4968,303), (18939,512)] (by decide +kernel)
private theorem r24882 : OptReplay.Span certDb 24882 24883 :=
  OptReplay.advanceRup certDb 24882 [(2052,411), (102,483), (21382,512)] (by decide +kernel)
private theorem r24883 : OptReplay.Span certDb 24883 24884 :=
  OptReplay.advanceRup certDb 24883 [(22942,403), (24256,475), (1233,404), (1254,476), (24882,419), (1239,420), (24812,493), (2778,413), (1260,490), (1236,410), (23512,466), (2035,512)] (by decide +kernel)
private theorem r24884 : OptReplay.Span certDb 24884 24885 :=
  OptReplay.advanceRup certDb 24884 [(24221,477), (1245,442), (20086,483), (332,403), (21384,498), (24256,475), (2035,467), (21381,450), (23619,468), (94,405), (20273,492), (1878,453), (20391,66), (20073,512)] (by decide +kernel)
private theorem r24885 : OptReplay.Span certDb 24885 24886 :=
  OptReplay.advanceRup certDb 24885 [(22942,403), (23351,512)] (by decide +kernel)
private theorem r24886 : OptReplay.Span certDb 24886 24887 :=
  OptReplay.advanceRup certDb 24886 [(1233,18), (24884,411), (89,485), (1245,442), (23079,461), (20274,468), (1878,453), (1248,74), (93,437), (23249,67), (7298,90), (8897,474), (7037,51), (21720,98), (21392,26), (1138,512)] (by decide +kernel)
private theorem r24887 : OptReplay.Span certDb 24887 24888 :=
  OptReplay.advanceRup certDb 24887 [(22389,507), (21382,482), (103,499), (2334,491), (1260,106), (1123,67), (22835,99), (22832,91), (21669,50), (7298,34), (6844,512)] (by decide +kernel)
private theorem r24888 : OptReplay.Span certDb 24888 24889 :=
  OptReplay.advanceRup certDb 24888 [(24884,411), (1233,18), (24221,477), (1245,442), (20273,469), (23619,451), (21381,466), (24887,475), (1254,90), (22832,107), (1260,490), (22389,507), (21382,482), (22634,115), (24885,499), (89,485), (1406,509), (305,389), (24190,437), (24164,461), (1248,74), (23015,35), (7037,51), (7297,98), (21392,26), (24553,512)] (by decide +kernel)
private theorem r24889 : OptReplay.Span certDb 24889 24890 :=
  OptReplay.advanceRup certDb 24889 [(1233,18), (24884,411), (24221,477), (1245,442), (20273,469), (23619,451), (21381,466), (24887,475), (1254,90), (22634,115), (22832,107), (24888,453), (7533,388), (22980,66), (21917,27), (23503,437), (7044,51), (21392,512)] (by decide +kernel)
private theorem r24890 : OptReplay.Span certDb 24890 24891 :=
  OptReplay.advanceRup certDb 24890 [(22389,507), (24884,411), (21382,482), (89,485), (24221,477), (1245,442), (1233,18), (24889,492), (87,397), (20274,468), (24886,34), (93,437), (23023,115), (23042,98), (24885,499), (22834,512)] (by decide +kernel)
private theorem r24891 : OptReplay.Span certDb 24891 24892 :=
  OptReplay.advanceRup certDb 24891 [(24890,404), (86,493), (24221,477), (89,485), (1970,413), (22389,507), (24884,411), (21382,482), (98,397), (1245,442), (94,469), (23619,451), (21381,466), (1972,389), (7534,508), (7543,460), (1401,437), (24193,90), (1236,26), (1955,453), (6641,115), (24887,475), (21917,512)] (by decide +kernel)
private theorem r24892 : OptReplay.Span certDb 24892 24893 :=
  OptReplay.advanceRup certDb 24892 [(1970,413), (1236,26), (1166,11), (1955,453), (21917,474), (7279,106), (2782,427), (22833,512)] (by decide +kernel)
private theorem r24893 : OptReplay.Span certDb 24893 24894 :=
  OptReplay.advanceRup certDb 24893 [(24383,98), (6607,512)] (by decide +kernel)
private theorem r24894 : OptReplay.Span certDb 24894 24895 :=
  OptReplay.advanceRup certDb 24894 [(22389,507), (24884,411), (21382,482), (89,485), (24221,477), (1245,442), (24890,404), (86,493), (94,469), (98,397), (1972,389), (1970,413), (23619,451), (1236,26), (7543,460), (7534,508), (21381,466), (1401,437), (24193,90), (24891,19), (24892,114), (24893,512)] (by decide +kernel)
private theorem r24895 : OptReplay.Span certDb 24895 24896 :=
  OptReplay.advanceRup certDb 24895 [(22634,474), (22665,107), (24256,499), (234,419), (1260,490), (21384,482), (156,403), (23512,466), (2334,512)] (by decide +kernel)
private theorem r24896 : OptReplay.Span certDb 24896 24897 :=
  OptReplay.advanceRup certDb 24896 [(24221,477), (1245,442), (22399,507), (24894,458), (23491,499), (19934,466), (21384,482), (2368,491), (20086,411), (23291,18), (7540,394), (1260,106), (231,475), (293,427), (1254,90), (19942,509), (22833,405), (20467,123), (6794,83), (20273,469), (8903,512)] (by decide +kernel)
private theorem r24897 : OptReplay.Span certDb 24897 24898 :=
  OptReplay.advanceRup certDb 24897 [(21384,482), (89,485), (24221,477), (1254,90), (20082,453), (7568,460), (21917,27), (1950,413), (1236,512)] (by decide +kernel)
private theorem r24898 : OptReplay.Span certDb 24898 24899 :=
  OptReplay.advanceRup certDb 24898 [(1245,442), (24896,402), (156,491), (1260,106), (20467,123), (332,411), (22942,499), (21384,482), (2608,459), (22832,19), (24895,115), (24897,474), (2783,467), (22835,99), (1236,412), (7270,2), (1970,405), (24410,74), (6809,83), (20273,469), (1251,512)] (by decide +kernel)
private theorem r24899 : OptReplay.Span certDb 24899 24900 :=
  OptReplay.advanceRup certDb 24899 [(1245,442), (24896,402), (24895,115), (22942,499), (332,411), (156,491), (1260,106), (21384,482), (2608,459), (24897,474), (2783,467), (22835,99), (21669,50), (22832,19), (24898,26), (1190,75), (7023,83), (18272,429), (1251,468), (7563,508), (21,512)] (by decide +kernel)
private theorem r24900 : OptReplay.Span certDb 24900 24901 :=
  OptReplay.advanceRup certDb 24900 [(24221,477), (1190,75), (6846,11), (1248,460), (23043,396), (98,405), (23613,512)] (by decide +kernel)
private theorem r24901 : OptReplay.Span certDb 24901 24902 :=
  OptReplay.advanceRup certDb 24901 [(1245,442), (24895,115), (24896,402), (22942,499), (332,411), (156,491), (21384,482), (1260,106), (2608,459), (22835,99), (21669,50), (24897,474), (2783,467), (24899,91), (24900,27), (1236,412), (1970,405), (1950,461), (20273,469), (1248,74), (1251,82), (1177,512)] (by decide +kernel)
private theorem r24902 : OptReplay.Span certDb 24902 24903 :=
  OptReplay.advanceRup certDb 24902 [(7067,79), (6304,127), (1201,55), (7324,330), (7345,378), (7312,306), (3592,512)] (by decide +kernel)
private theorem r24903 : OptReplay.Span certDb 24903 24904 :=
  OptReplay.advanceRup certDb 24903 [(24540,275), (3505,371), (3609,307), (23461,512)] (by decide +kernel)
private theorem r24904 : OptReplay.Span certDb 24904 24905 :=
  OptReplay.advanceRup certDb 24904 [(7088,63), (7071,79), (7315,314), (7324,330), (3591,512)] (by decide +kernel)
private theorem r24905 : OptReplay.Span certDb 24905 24906 :=
  OptReplay.advanceRup certDb 24905 [(7533,468), (24169,508), (21,512)] (by decide +kernel)
private theorem r24906 : OptReplay.Span certDb 24906 24907 :=
  OptReplay.advanceRup certDb 24906 [(1420,509), (1939,469), (8903,512)] (by decide +kernel)
private theorem r24907 : OptReplay.Span certDb 24907 24908 :=
  OptReplay.advanceRup certDb 24907 [(89,485), (1245,444), (1881,493), (1410,509), (22497,413), (7534,388), (8885,436), (23503,512)] (by decide +kernel)
private theorem r24908 : OptReplay.Span certDb 24908 24909 :=
  OptReplay.advanceRup certDb 24908 [(7517,348), (23628,399), (4575,269), (7465,512)] (by decide +kernel)
private theorem r24909 : OptReplay.Span certDb 24909 24910 :=
  OptReplay.advanceRup certDb 24909 [(4574,285), (4575,269), (7477,414), (7465,398), (365,512)] (by decide +kernel)
private theorem r24910 : OptReplay.Span certDb 24910 24911 :=
  OptReplay.advanceRup certDb 24910 [(365,415), (2241,447), (7477,284), (7501,316), (4603,512)] (by decide +kernel)
private theorem r24911 : OptReplay.Span certDb 24911 24912 :=
  OptReplay.advanceRup certDb 24911 [(3101,447), (3107,439), (2234,495), (7501,316), (7499,308), (7521,364), (4267,512)] (by decide +kernel)
private theorem r24912 : OptReplay.Span certDb 24912 24913 :=
  OptReplay.advanceRup certDb 24912 [(5109,333), (5223,285), (7467,512)] (by decide +kernel)
private theorem r24913 : OptReplay.Span certDb 24913 24914 :=
  OptReplay.advanceRup certDb 24913 [(178,415), (2526,399), (171,463), (7545,512)] (by decide +kernel)
private theorem r24914 : OptReplay.Span certDb 24914 24915 :=
  OptReplay.advanceRup certDb 24914 [(515,365), (4608,269), (7521,494), (7465,398), (24910,512)] (by decide +kernel)
private theorem r24915 : OptReplay.Span certDb 24915 24916 :=
  OptReplay.advanceRup certDb 24915 [(174,455), (2486,399), (2483,447), (7505,324), (7465,268), (7501,316), (5216,512)] (by decide +kernel)
private theorem r24916 : OptReplay.Span certDb 24916 24917 :=
  OptReplay.advanceRup certDb 24916 [(174,455), (24915,479), (7505,324), (7517,348), (24913,439), (4819,309), (7499,512)] (by decide +kernel)
private theorem r24917 : OptReplay.Span certDb 24917 24918 :=
  OptReplay.advanceRup certDb 24917 [(210,447), (1345,511), (2715,399), (2711,431), (22424,438), (7565,494), (7465,268), (7493,300), (20415,332), (669,512)] (by decide +kernel)
private theorem r24918 : OptReplay.Span certDb 24918 24919 :=
  OptReplay.advanceRup certDb 24918 [(349,431), (2721,447), (24341,423), (78,503), (7493,300), (7501,316), (14111,292), (705,512)] (by decide +kernel)
private theorem r24919 : OptReplay.Span certDb 24919 24920 :=
  OptReplay.advanceRup certDb 24919 [(24914,285), (515,365), (7477,414), (7521,494), (365,399), (2249,431), (7465,268), (7493,300), (4606,512)] (by decide +kernel)
private theorem r24920 : OptReplay.Span certDb 24920 24921 :=
  OptReplay.advanceRup certDb 24920 [(16956,351), (510,319), (7487,294), (5098,287), (4253,279), (7475,512)] (by decide +kernel)
private theorem r24921 : OptReplay.Span certDb 24921 24922 :=
  OptReplay.advanceRup certDb 24921 [(7517,348), (596,333), (22678,439), (7499,308), (4818,301), (7493,430), (20063,463), (19954,399), (14102,414), (7465,268), (178,391), (4826,261), (7453,512)] (by decide +kernel)
private theorem r24922 : OptReplay.Span certDb 24922 24923 :=
  OptReplay.advanceRup certDb 24922 [(176,439), (2517,447), (7499,308), (7501,316), (5213,512)] (by decide +kernel)
private theorem r24923 : OptReplay.Span certDb 24923 24924 :=
  OptReplay.advanceRup certDb 24923 [(5109,333), (5213,317), (14102,462), (7501,446), (2699,512)] (by decide +kernel)
private theorem r24924 : OptReplay.Span certDb 24924 24925 :=
  OptReplay.advanceRup certDb 24924 [(686,277), (24922,415), (24923,309), (7499,438), (7474,316), (2522,399), (5218,269), (7465,512)] (by decide +kernel)
private theorem r24925 : OptReplay.Span certDb 24925 24926 :=
  OptReplay.advanceRup certDb 24925 [(24924,261), (7453,390), (178,415), (2518,447), (2478,463), (2523,439), (7501,316), (14102,332), (7499,308), (5103,512)] (by decide +kernel)
private theorem r24926 : OptReplay.Span certDb 24926 24927 :=
  OptReplay.advanceRup certDb 24926 [(178,415), (2483,447), (2486,399), (2478,463), (7501,316), (7465,268), (14102,332), (5106,512)] (by decide +kernel)
private theorem r24927 : OptReplay.Span certDb 24927 24928 :=
  OptReplay.advanceRup certDb 24927 [(24921,478), (24925,431), (7493,300), (24926,391), (7453,260), (4822,349), (732,269), (5112,333), (7467,512)] (by decide +kernel)
private theorem r24928 : OptReplay.Span certDb 24928 24929 :=
  OptReplay.advanceRup certDb 24928 [(24927,284), (24916,391), (7453,260), (748,269), (4824,349), (5223,309), (7465,398), (7517,478), (7499,438), (2484,512)] (by decide +kernel)
private theorem r24929 : OptReplay.Span certDb 24929 24930 :=
  OptReplay.advanceRup certDb 24929 [(4608,269), (4603,317), (4574,349), (7465,398), (7501,446), (7517,478), (2721,512)] (by decide +kernel)
private theorem r24930 : OptReplay.Span certDb 24930 24931 :=
  OptReplay.advanceRup certDb 24930 [(7519,356), (24929,285), (21484,373), (24918,399), (7465,268), (4606,301), (7493,430), (21834,463), (2728,415), (2718,447), (14102,332), (7501,316), (5106,512)] (by decide +kernel)
private theorem r24931 : OptReplay.Span certDb 24931 24932 :=
  OptReplay.advanceRup certDb 24931 [(7519,356), (21484,373), (515,365), (7517,348), (24908,495), (4573,309), (4575,269), (7499,438), (7465,398), (7466,276), (1858,503), (23587,423), (24361,512)] (by decide +kernel)
private theorem r24932 : OptReplay.Span certDb 24932 24933 :=
  OptReplay.advanceRup certDb 24932 [(4606,301), (4597,333), (4988,341), (561,309), (7494,512)] (by decide +kernel)
private theorem r24933 : OptReplay.Span certDb 24933 24934 :=
  OptReplay.advanceRup certDb 24933 [(1245,442), (23079,461), (86,405), (1248,458), (22677,403), (23441,499), (21392,410), (19933,419), (20086,483), (21384,512)] (by decide +kernel)
private theorem r24934 : OptReplay.Span certDb 24934 24935 :=
  OptReplay.advanceRup certDb 24934 [(1263,498), (23918,427), (18214,483), (20426,512)] (by decide +kernel)
private theorem r24935 : OptReplay.Span certDb 24935 24936 :=
  OptReplay.advanceRup certDb 24935 [(1245,442), (22942,403), (20391,418), (22399,507), (24882,512)] (by decide +kernel)
private theorem r24936 : OptReplay.Span certDb 24936 24937 :=
  OptReplay.advanceRup certDb 24936 [(7472,274), (7492,362), (535,512)] (by decide +kernel)
private theorem r24937 : OptReplay.Span certDb 24937 24938 :=
  OptReplay.advanceRup certDb 24937 [(673,299), (24282,354), (17734,512)] (by decide +kernel)
private theorem r24938 : OptReplay.Span certDb 24938 24939 :=
  OptReplay.advanceRup certDb 24938 [(19080,127), (1171,87), (1193,63), (21829,512)] (by decide +kernel)
private theorem r24939 : OptReplay.Span certDb 24939 24940 :=
  OptReplay.advanceRup certDb 24939 [(1245,442), (6844,51), (6372,83), (6847,43), (7306,74), (23967,115), (6383,11), (6385,27), (23190,509), (23655,461), (19885,99), (6805,91), (1123,67), (24935,499), (1263,500), (18219,493), (7568,484), (7563,428), (22978,477), (23139,512)] (by decide +kernel)
private theorem r24940 : OptReplay.Span certDb 24940 24941 :=
  OptReplay.advanceRup certDb 24940 [(20467,91), (7298,34), (24939,452), (1245,442), (6383,11), (23190,509), (23655,461), (19510,99), (6385,27), (1066,43), (6372,83), (6382,51), (18219,493), (7563,428), (23139,476), (22978,485), (23576,437), (1924,389), (23041,404), (7534,412), (2761,512)] (by decide +kernel)
private theorem r24941 : OptReplay.Span certDb 24941 24942 :=
  OptReplay.advanceRup certDb 24941 [(6382,51), (6372,83), (1066,43), (7306,74), (23967,115), (20467,91), (7298,34), (6383,11), (23190,509), (1245,442), (24939,452), (24940,501), (22926,476), (24934,396), (21712,493), (2759,429), (7563,512)] (by decide +kernel)
private theorem r24942 : OptReplay.Span certDb 24942 24943 :=
  OptReplay.advanceRup certDb 24942 [(23190,509), (221,477), (142,493), (1254,474), (24643,484), (2567,437), (1902,501), (24644,468), (1263,498), (2552,413), (22983,512)] (by decide +kernel)
private theorem r24943 : OptReplay.Span certDb 24943 24944 :=
  OptReplay.advanceRup certDb 24943 [(20414,485), (2904,453), (326,405), (7568,460), (7542,500), (24112,388), (1941,512)] (by decide +kernel)
private theorem r24944 : OptReplay.Span certDb 24944 24945 :=
  OptReplay.advanceRup certDb 24944 [(23677,99), (23565,512)] (by decide +kernel)
private theorem r24945 : OptReplay.Span certDb 24945 24946 :=
  OptReplay.advanceRup certDb 24945 [(19510,99), (7298,34), (23658,75), (1257,482), (6600,43), (1102,51), (1248,458), (18454,427), (1242,512)] (by decide +kernel)
private theorem r24946 : OptReplay.Span certDb 24946 24947 :=
  OptReplay.advanceRup certDb 24946 [(1065,123), (1124,43), (23669,74), (23392,10), (1121,512)] (by decide +kernel)
private theorem r24947 : OptReplay.Span certDb 24947 24948 :=
  OptReplay.advanceRup certDb 24947 [(224,477), (1254,474), (326,405), (323,437), (33,509), (22665,501), (20414,485), (7542,492), (7554,420), (23575,461), (325,429), (24946,59), (19510,99), (23658,75), (24945,66), (1257,482), (1248,458), (6592,51), (23706,419), (8893,498), (2016,512)] (by decide +kernel)
private theorem r24948 : OptReplay.Span certDb 24948 24949 :=
  OptReplay.advanceRup certDb 24948 [(1239,418), (22665,501), (23658,75), (1248,458), (24591,482), (23706,512)] (by decide +kernel)
private theorem r24949 : OptReplay.Span certDb 24949 24950 :=
  OptReplay.advanceRup certDb 24949 [(1118,99), (1123,19), (6592,51), (6593,35), (6594,3), (1233,402), (24948,58), (1065,123), (6597,27), (7270,512)] (by decide +kernel)
private theorem r24950 : OptReplay.Span certDb 24950 24951 :=
  OptReplay.advanceRup certDb 24950 [(1065,123), (1124,43), (6596,35), (1239,418), (234,443), (24226,512)] (by decide +kernel)
private theorem r24951 : OptReplay.Span certDb 24951 24952 :=
  OptReplay.advanceRup certDb 24951 [(224,477), (1254,474), (326,405), (323,437), (33,509), (3167,421), (290,461), (368,389), (3163,429), (24949,67), (24950,59), (23658,75), (7298,34), (1248,458), (6600,43), (1242,426), (16922,82), (2015,499), (2797,419), (1101,19), (1063,123), (21384,482), (1233,402), (24604,512)] (by decide +kernel)
private theorem r24952 : OptReplay.Span certDb 24952 24953 :=
  OptReplay.advanceRup certDb 24952 [(22665,501), (33,509), (224,477), (323,437), (326,405), (1254,474), (24951,397), (20414,485), (7542,492), (24947,403), (7554,420), (23575,461), (1233,18), (325,429), (1123,67), (24946,59), (24945,512)] (by decide +kernel)
private theorem r24953 : OptReplay.Span certDb 24953 24954 :=
  OptReplay.advanceRup certDb 24953 [(325,429), (23624,405), (24535,492), (24323,388), (2321,512)] (by decide +kernel)
private theorem r24954 : OptReplay.Span certDb 24954 24955 :=
  OptReplay.advanceRup certDb 24954 [(24953,477), (7572,468), (7543,460), (24339,493), (24350,512)] (by decide +kernel)
private theorem r24955 : OptReplay.Span certDb 24955 24956 :=
  OptReplay.advanceRup certDb 24955 [(2590,467), (18475,459), (24194,512)] (by decide +kernel)
private theorem r24956 : OptReplay.Span certDb 24956 24957 :=
  OptReplay.advanceRup certDb 24956 [(325,429), (24954,508), (16942,507), (24358,493), (23601,404), (1466,485), (1496,469), (324,437), (23624,477), (22961,460), (1257,482), (24204,418), (24955,475), (1254,512)] (by decide +kernel)
private theorem r24957 : OptReplay.Span certDb 24957 24958 :=
  OptReplay.advanceRup certDb 24957 [(19019,389), (32,429), (7532,512)] (by decide +kernel)
private theorem r24958 : OptReplay.Span certDb 24958 24959 :=
  OptReplay.advanceRup certDb 24958 [(21322,122), (23821,512)] (by decide +kernel)
private theorem r24959 : OptReplay.Span certDb 24959 24960 :=
  OptReplay.advanceRup certDb 24959 [(4985,325), (642,277), (14093,512)] (by decide +kernel)
private theorem r24960 : OptReplay.Span certDb 24960 24961 :=
  OptReplay.advanceRup certDb 24960 [(4586,325), (4591,277), (14093,512)] (by decide +kernel)
private theorem r24961 : OptReplay.Span certDb 24961 24962 :=
  OptReplay.advanceRup certDb 24961 [(4261,349), (24650,373), (397,381), (7514,512)] (by decide +kernel)
private theorem r24962 : OptReplay.Span certDb 24962 24963 :=
  OptReplay.advanceRup certDb 24962 [(7148,15), (24308,512)] (by decide +kernel)
private theorem r24963 : OptReplay.Span certDb 24963 24964 :=
  OptReplay.advanceRup certDb 24963 [(1169,87), (23783,127), (6556,119), (7330,512)] (by decide +kernel)
private theorem r24964 : OptReplay.Span certDb 24964 24965 :=
  OptReplay.advanceRup certDb 24964 [(712,283), (4654,355), (690,259), (3586,379), (7452,512)] (by decide +kernel)
private theorem r24965 : OptReplay.Span certDb 24965 24966 :=
  OptReplay.advanceRup certDb 24965 [(23486,15), (6531,119), (6705,111), (7281,512)] (by decide +kernel)
private theorem r24966 : OptReplay.Span certDb 24966 24967 :=
  OptReplay.advanceRup certDb 24966 [(671,307), (5164,283), (5165,275), (7472,512)] (by decide +kernel)
private theorem r24967 : OptReplay.Span certDb 24967 24968 :=
  OptReplay.advanceRup certDb 24967 [(1239,418), (19967,403), (2599,483), (19984,499), (2927,443), (1233,404), (18415,436), (1245,444), (324,512)] (by decide +kernel)
private theorem r24968 : OptReplay.Span certDb 24968 24969 :=
  OptReplay.advanceRup certDb 24968 [(1251,466), (102,499), (2590,475), (1254,476), (8903,508), (21449,512)] (by decide +kernel)
private theorem r24969 : OptReplay.Span certDb 24969 24970 :=
  OptReplay.advanceRup certDb 24969 [(1251,466), (102,499), (2604,403), (2590,475), (1233,404), (1254,476), (8903,508), (1486,512)] (by decide +kernel)
private theorem r24970 : OptReplay.Span certDb 24970 24971 :=
  OptReplay.advanceRup certDb 24970 [(23503,492), (21317,508), (1441,512)] (by decide +kernel)
private theorem r24971 : OptReplay.Span certDb 24971 24972 :=
  OptReplay.advanceRup certDb 24971 [(186,485), (1257,482), (23507,469), (1251,466), (24969,419), (24970,437), (8893,498), (103,475), (1254,476), (17797,508), (22432,404), (1486,512)] (by decide +kernel)
private theorem r24972 : OptReplay.Span certDb 24972 24973 :=
  OptReplay.advanceRup certDb 24972 [(186,485), (305,453), (1257,482), (24971,461), (1248,458), (7568,492), (19540,443), (2321,445), (1245,512)] (by decide +kernel)
private theorem r24973 : OptReplay.Span certDb 24973 24974 :=
  OptReplay.advanceRup certDb 24973 [(1248,458), (188,451), (148,491), (22677,403), (22399,507), (21381,466), (23291,476), (21323,469), (23920,509), (21322,512)] (by decide +kernel)
private theorem r24974 : OptReplay.Span certDb 24974 24975 :=
  OptReplay.advanceRup certDb 24974 [(24348,469), (24351,512)] (by decide +kernel)
private theorem r24975 : OptReplay.Span certDb 24975 24976 :=
  OptReplay.advanceRup certDb 24975 [(24956,396), (19952,512)] (by decide +kernel)
private theorem r24976 : OptReplay.Span certDb 24976 24977 :=
  OptReplay.advanceRup certDb 24976 [(1248,458), (22677,403), (24973,483), (23491,499), (19933,419), (21384,512)] (by decide +kernel)
private theorem r24977 : OptReplay.Span certDb 24977 24978 :=
  OptReplay.advanceRup certDb 24977 [(1239,418), (23669,59), (19510,99), (21338,469), (21449,477), (1251,466), (24968,483), (1254,474), (2790,403), (234,443), (19492,512)] (by decide +kernel)
private theorem r24978 : OptReplay.Span certDb 24978 24979 :=
  OptReplay.advanceRup certDb 24978 [(602,317), (404,381), (7521,494), (24332,293), (7495,300), (7483,422), (4839,261), (1777,391), (7453,512)] (by decide +kernel)
private theorem r24979 : OptReplay.Span certDb 24979 24980 :=
  OptReplay.advanceRup certDb 24979 [(242,393), (24290,504), (23599,512)] (by decide +kernel)
private theorem r24980 : OptReplay.Span certDb 24980 24981 :=
  OptReplay.advanceRup certDb 24980 [(446,257), (3738,297), (21386,512)] (by decide +kernel)
private theorem r24981 : OptReplay.Span certDb 24981 24982 :=
  OptReplay.advanceRup certDb 24981 [(19433,81), (12592,17), (12594,1), (12550,65), (7265,512)] (by decide +kernel)
private theorem r24982 : OptReplay.Span certDb 24982 24983 :=
  OptReplay.advanceRup certDb 24982 [(24277,368), (23610,512)] (by decide +kernel)
private theorem r24983 : OptReplay.Span certDb 24983 24984 :=
  OptReplay.advanceRup certDb 24983 [(10994,57), (24016,512)] (by decide +kernel)
private theorem r24984 : OptReplay.Span certDb 24984 24985 :=
  OptReplay.advanceRup certDb 24984 [(275,433), (276,425), (278,385), (24289,496), (19274,441), (19393,512)] (by decide +kernel)
private theorem r24985 : OptReplay.Span certDb 24985 24986 :=
  OptReplay.advanceRup certDb 24985 [(397,381), (21496,341), (557,309), (7514,348), (23525,512)] (by decide +kernel)
private theorem r24986 : OptReplay.Span certDb 24986 24987 :=
  OptReplay.advanceRup certDb 24986 [(12012,1), (11624,97), (9368,121), (12011,25), (7266,512)] (by decide +kernel)
private theorem r24987 : OptReplay.Span certDb 24987 24988 :=
  OptReplay.advanceRup certDb 24987 [(8938,121), (11234,1), (19265,512)] (by decide +kernel)
private theorem r24988 : OptReplay.Span certDb 24988 24989 :=
  OptReplay.advanceRup certDb 24988 [(12458,97), (19442,25), (9961,121), (12881,1), (7266,512)] (by decide +kernel)
private theorem r24989 : OptReplay.Span certDb 24989 24990 :=
  OptReplay.advanceRup certDb 24989 [(12762,57), (12756,65), (19920,33), (12523,89), (7295,512)] (by decide +kernel)
private theorem r24990 : OptReplay.Span certDb 24990 24991 :=
  OptReplay.advanceRup certDb 24990 [(2179,447), (24491,512)] (by decide +kernel)
private theorem r24991 : OptReplay.Span certDb 24991 24992 :=
  OptReplay.advanceRup certDb 24991 [(2183,423), (20203,512)] (by decide +kernel)
private theorem r24992 : OptReplay.Span certDb 24992 24993 :=
  OptReplay.advanceRup certDb 24992 [(24989,97), (24020,1), (10184,121), (13197,25), (7266,512)] (by decide +kernel)
private theorem r24993 : OptReplay.Span certDb 24993 24994 :=
  OptReplay.advanceRup certDb 24993 [(24992,65), (10229,33), (10207,57), (10005,89), (7295,512)] (by decide +kernel)
private theorem r24994 : OptReplay.Span certDb 24994 24995 :=
  OptReplay.advanceRup certDb 24994 [(24019,1), (19282,120), (9969,512)] (by decide +kernel)
private theorem r24995 : OptReplay.Span certDb 24995 24996 :=
  OptReplay.advanceRup certDb 24995 [(21743,80), (13181,512)] (by decide +kernel)
private theorem r24996 : OptReplay.Span certDb 24996 24997 :=
  OptReplay.advanceRup certDb 24996 [(24543,260), (4331,512)] (by decide +kernel)
private theorem r24997 : OptReplay.Span certDb 24997 24998 :=
  OptReplay.advanceRup certDb 24997 [(24996,317), (4325,325), (4806,349), (7485,512)] (by decide +kernel)
private theorem r24998 : OptReplay.Span certDb 24998 24999 :=
  OptReplay.advanceRup certDb 24998 [(24997,261), (24546,372), (3929,269), (3860,301), (7454,512)] (by decide +kernel)
private theorem r24999 : OptReplay.Span certDb 24999 25000 :=
  OptReplay.advanceRup certDb 24999 [(4315,333), (722,309), (4339,301), (7494,512)] (by decide +kernel)
private theorem r25000 : OptReplay.Span certDb 25000 25001 :=
  OptReplay.advanceRup certDb 25000 [(24189,349), (3864,373), (3382,381), (7514,512)] (by decide +kernel)
private theorem r25001 : OptReplay.Span certDb 25001 25002 :=
  OptReplay.advanceRup certDb 25001 [(371,393), (24397,505), (569,323), (24480,379), (7524,506), (23485,451), (24184,395), (7502,448), (7460,266), (3147,433), (4680,307), (21379,512)] (by decide +kernel)
private theorem r25002 : OptReplay.Span certDb 25002 25003 :=
  OptReplay.advanceRup certDb 25002 [(24184,395), (22399,402), (21868,467), (370,401), (278,465), (3147,433), (2454,489), (7510,338), (21379,306), (4348,363), (651,275), (7520,490), (14095,498), (100,512)] (by decide +kernel)
private theorem r25003 : OptReplay.Span certDb 25003 25004 :=
  OptReplay.advanceRup certDb 25003 [(25001,259), (371,393), (24397,505), (7524,506), (23485,451), (22389,458), (24184,395), (7460,266), (25002,449), (7502,322), (568,291), (4666,299), (23566,347), (526,363), (4002,371), (7492,314), (7512,338), (5015,307), (21379,432), (3202,425), (2160,497), (3206,417), (7522,498), (7478,418), (21397,426), (2044,512)] (by decide +kernel)
private theorem r25004 : OptReplay.Span certDb 25004 25005 :=
  OptReplay.advanceRup certDb 25004 [(371,393), (370,401), (21868,467), (23485,451), (24184,395), (25002,449), (7460,266), (7502,322), (3555,275), (3544,315), (3537,339), (21389,440), (7510,464), (2968,512)] (by decide +kernel)
private theorem r25005 : OptReplay.Span certDb 25005 25006 :=
  OptReplay.advanceRup certDb 25005 [(370,401), (3544,315), (568,291), (3545,299), (3546,275), (3537,339), (21389,440), (3141,449), (23626,425), (2968,465), (3182,417), (7510,466), (21391,458), (7478,418), (2599,512)] (by decide +kernel)
private theorem r25006 : OptReplay.Span certDb 25006 25007 :=
  OptReplay.advanceRup certDb 25006 [(25003,378), (412,371), (25004,507), (21382,482), (25005,323), (20431,307), (21379,432), (2160,497), (3147,449), (7522,498), (7502,450), (102,419), (22749,395), (1996,475), (2007,403), (24827,512)] (by decide +kernel)
private theorem r25007 : OptReplay.Span certDb 25007 25008 :=
  OptReplay.advanceRup certDb 25007 [(371,393), (370,401), (7502,450), (22749,395), (20429,426), (188,459), (7541,474), (7460,266), (20056,467), (2362,491), (1996,499), (21387,274), (488,371), (535,363), (7522,496), (7520,488), (2081,512)] (by decide +kernel)
private theorem r25008 : OptReplay.Span certDb 25008 25009 :=
  OptReplay.advanceRup certDb 25008 [(20429,426), (20056,512)] (by decide +kernel)
private theorem r25009 : OptReplay.Span certDb 25009 25010 :=
  OptReplay.advanceRup certDb 25009 [(3524,275), (416,315), (21389,512)] (by decide +kernel)
private theorem r25010 : OptReplay.Span certDb 25010 25011 :=
  OptReplay.advanceRup certDb 25010 [(371,393), (370,401), (25007,448), (3141,441), (2840,473), (3147,433), (2454,489), (21379,306), (25009,363), (7504,330), (7520,490), (22751,267), (3556,347), (148,459), (14098,512)] (by decide +kernel)
private theorem r25011 : OptReplay.Span certDb 25011 25012 :=
  OptReplay.advanceRup certDb 25011 [(370,401), (3141,441), (3147,433), (2454,489), (3078,457), (21379,306), (25009,363), (7520,490), (148,459), (7508,330), (3590,315), (5140,275), (21389,512)] (by decide +kernel)
private theorem r25012 : OptReplay.Span certDb 25012 25013 :=
  OptReplay.advanceRup certDb 25012 [(24397,505), (204,481), (7566,456), (7559,424), (3094,512)] (by decide +kernel)
private theorem r25013 : OptReplay.Span certDb 25013 25014 :=
  OptReplay.advanceRup certDb 25013 [(148,459), (99,499), (7508,330), (7522,370), (24314,512)] (by decide +kernel)
private theorem r25014 : OptReplay.Span certDb 25014 25015 :=
  OptReplay.advanceRup certDb 25014 [(3590,315), (5140,275), (21389,512)] (by decide +kernel)
private theorem r25015 : OptReplay.Span certDb 25015 25016 :=
  OptReplay.advanceRup certDb 25015 [(23626,425), (2968,465), (2460,489), (3182,417), (7520,490), (148,459), (18470,291), (7478,418), (2351,395), (2336,475), (7541,512)] (by decide +kernel)
private theorem r25016 : OptReplay.Span certDb 25016 25017 :=
  OptReplay.advanceRup certDb 25016 [(7508,458), (188,451), (14123,512)] (by decide +kernel)
private theorem r25017 : OptReplay.Span certDb 25017 25018 :=
  OptReplay.advanceRup certDb 25017 [(25011,449), (371,393), (24397,505), (204,481), (370,401), (25012,488), (2445,457), (2469,425), (2081,497), (25013,491), (25016,330), (24314,371), (645,339), (25014,307), (7522,498), (21379,432), (7481,290), (2972,465), (18470,458), (7510,466), (19984,512)] (by decide +kernel)
private theorem r25018 : OptReplay.Span certDb 25018 25019 :=
  OptReplay.advanceRup certDb 25018 [(25006,355), (21382,482), (25010,322), (25011,449), (25017,440), (23626,425), (2968,465), (2460,489), (3182,417), (25015,362), (23616,433), (23496,266), (3519,291), (21379,306), (22750,458), (7478,418), (24205,512)] (by decide +kernel)
private theorem r25019 : OptReplay.Span certDb 25019 25020 :=
  OptReplay.advanceRup certDb 25019 [(371,393), (7460,266), (370,401), (3141,449), (23626,425), (2968,465), (2460,489), (3182,417), (7502,322), (7510,338), (22388,259), (5022,291), (22783,299), (4388,363), (3585,275), (7478,418), (21397,426), (14095,498), (2044,512)] (by decide +kernel)
private theorem r25020 : OptReplay.Span certDb 25020 25021 :=
  OptReplay.advanceRup certDb 25020 [(3585,275), (3574,315), (21389,512)] (by decide +kernel)
private theorem r25021 : OptReplay.Span certDb 25021 25022 :=
  OptReplay.advanceRup certDb 25021 [(204,481), (370,401), (25020,339), (7510,464), (2972,433), (2135,497), (2952,457), (21379,306), (25014,331), (14123,490), (100,499), (7522,370), (488,275), (4052,315), (21389,512)] (by decide +kernel)
private theorem r25022 : OptReplay.Span certDb 25022 25023 :=
  OptReplay.advanceRup certDb 25022 [(25021,323), (7502,448), (278,465), (3147,433), (7510,338), (21379,306), (24023,512)] (by decide +kernel)
private theorem r25023 : OptReplay.Span certDb 25023 25024 :=
  OptReplay.advanceRup certDb 25023 [(7476,408), (25006,355), (371,393), (25018,506), (21868,467), (23485,451), (22389,458), (22399,402), (24184,395), (7460,266), (25019,441), (25022,512)] (by decide +kernel)
private theorem r25024 : OptReplay.Span certDb 25024 25025 :=
  OptReplay.advanceRup certDb 25024 [(371,393), (24397,505), (7524,506), (24184,395), (7460,266), (4881,347), (5271,307), (24845,448), (21379,432), (3147,512)] (by decide +kernel)
private theorem r25025 : OptReplay.Span certDb 25025 25026 :=
  OptReplay.advanceRup certDb 25025 [(7476,408), (370,401), (24397,505), (371,393), (25006,355), (25023,379), (7452,258), (7524,506), (21868,467), (24184,395), (7460,266), (24540,275), (25024,315), (21389,440), (3141,449), (2968,465), (22388,512)] (by decide +kernel)
private theorem r25026 : OptReplay.Span certDb 25026 25027 :=
  OptReplay.advanceRup certDb 25026 [(3141,449), (2968,465), (7502,322), (7510,338), (5023,512)] (by decide +kernel)
private theorem r25027 : OptReplay.Span certDb 25027 25028 :=
  OptReplay.advanceRup certDb 25027 [(19551,363), (5232,315), (7492,298), (21389,274), (5241,512)] (by decide +kernel)
private theorem r25028 : OptReplay.Span certDb 25028 25029 :=
  OptReplay.advanceRup certDb 25028 [(371,393), (24397,505), (370,401), (7524,506), (21868,467), (23485,451), (24184,395), (7460,266), (674,331), (25026,441), (25027,323), (7502,448), (7504,362), (3147,433), (4422,307), (21379,512)] (by decide +kernel)
private theorem r25029 : OptReplay.Span certDb 25029 25030 :=
  OptReplay.advanceRup certDb 25029 [(25025,282), (371,393), (25006,355), (25028,378), (25018,506), (21868,467), (23485,451), (22399,402), (24184,395), (7460,266), (25022,440), (25026,512)] (by decide +kernel)
private theorem r25030 : OptReplay.Span certDb 25030 25031 :=
  OptReplay.advanceRup certDb 25030 [(751,259), (3615,291), (3584,339), (3613,299), (3528,363), (7510,464), (2434,489), (281,425), (2967,417), (7520,490), (7478,418), (21397,426), (2392,512)] (by decide +kernel)
private theorem r25031 : OptReplay.Span certDb 25031 25032 :=
  OptReplay.advanceRup certDb 25031 [(5232,323), (709,307), (7502,448), (21379,432), (3137,512)] (by decide +kernel)
private theorem r25032 : OptReplay.Span certDb 25032 25033 :=
  OptReplay.advanceRup certDb 25032 [(5037,339), (5304,307), (7510,464), (21379,432), (2963,512)] (by decide +kernel)
private theorem r25033 : OptReplay.Span certDb 25033 25034 :=
  OptReplay.advanceRup certDb 25033 [(25032,299), (21381,402), (25030,379), (25031,315), (7492,362), (19551,323), (4422,307), (7502,448), (21379,432), (3137,512)] (by decide +kernel)
private theorem r25034 : OptReplay.Span certDb 25034 25035 :=
  OptReplay.advanceRup certDb 25034 [(25032,299), (23113,371), (674,331), (751,259), (25033,450), (23485,507), (21382,482), (20429,426), (188,459), (7508,456), (7541,474), (19518,402), (1996,499), (2362,491), (3135,419), (25030,379), (7522,496), (7524,504), (1629,433), (19550,465), (1657,489), (67,425), (21379,306), (22750,363), (7520,512)] (by decide +kernel)
private theorem r25035 : OptReplay.Span certDb 25035 25036 :=
  OptReplay.advanceRup certDb 25035 [(674,331), (25032,299), (25034,394), (22749,451), (24184,507), (21381,402), (21382,482), (158,491), (2610,459), (7508,456), (24399,339), (7510,464), (7491,306), (2434,489), (4422,363), (7520,512)] (by decide +kernel)
private theorem r25036 : OptReplay.Span certDb 25036 25037 :=
  OptReplay.advanceRup certDb 25036 [(2946,419), (2340,491), (19967,459), (7478,416), (7520,488), (7508,456), (2443,512)] (by decide +kernel)
private theorem r25037 : OptReplay.Span certDb 25037 25038 :=
  OptReplay.advanceRup certDb 25037 [(2434,465), (166,425), (2458,417), (21391,458), (7478,418), (24205,512)] (by decide +kernel)
private theorem r25038 : OptReplay.Span certDb 25038 25039 :=
  OptReplay.advanceRup certDb 25038 [(21868,507), (21382,482), (99,499), (7522,496), (25036,403), (21383,442), (2368,459), (2358,475), (2351,419), (7508,456), (7478,416), (118,473), (2129,465), (23744,505), (16833,512)] (by decide +kernel)
private theorem r25039 : OptReplay.Span certDb 25039 25040 :=
  OptReplay.advanceRup certDb 25039 [(21868,507), (21382,482), (674,331), (23113,371), (7492,378), (418,355), (3615,291), (3584,339), (7504,322), (7481,306), (4868,347), (25037,489), (7520,490), (25038,395), (148,459), (2334,475), (7541,512)] (by decide +kernel)
private theorem r25040 : OptReplay.Span certDb 25040 25041 :=
  OptReplay.advanceRup certDb 25040 [(3613,379), (23106,370), (5304,307), (7524,504), (488,275), (23325,512)] (by decide +kernel)
private theorem r25041 : OptReplay.Span certDb 25041 25042 :=
  OptReplay.advanceRup certDb 25041 [(21868,507), (21382,482), (25008,451), (25031,315), (25040,299), (25039,362), (535,275), (4422,307), (3528,379), (23325,505), (7524,512)] (by decide +kernel)
private theorem r25042 : OptReplay.Span certDb 25042 25043 :=
  OptReplay.advanceRup certDb 25042 [(25025,282), (674,331), (25041,467), (25032,299), (25035,392), (23113,371), (3177,433), (2461,489), (21379,306), (5032,339), (4422,363), (7510,464), (7520,490), (2954,457), (23969,497), (7508,458), (7522,498), (24647,512)] (by decide +kernel)
private theorem r25043 : OptReplay.Span certDb 25043 25044 :=
  OptReplay.advanceRup certDb 25043 [(709,315), (724,275), (7492,378), (7463,370), (3495,512)] (by decide +kernel)
private theorem r25044 : OptReplay.Span certDb 25044 25045 :=
  OptReplay.advanceRup certDb 25044 [(3177,393), (1738,505), (19457,449), (2963,465), (7460,394), (7510,338), (22749,451), (24184,507), (7502,322), (7524,378), (3576,512)] (by decide +kernel)
private theorem r25045 : OptReplay.Span certDb 25045 25046 :=
  OptReplay.advanceRup certDb 25045 [(25044,433), (21379,306), (724,275), (25043,298), (7463,370), (3606,379), (650,339), (7510,464), (66,505), (2434,489), (7524,506), (7520,490), (22389,458), (24184,395), (24647,499), (7460,392), (14095,400), (21876,512)] (by decide +kernel)
private theorem r25046 : OptReplay.Span certDb 25046 25047 :=
  OptReplay.advanceRup certDb 25046 [(25043,298), (723,291), (3606,379), (7524,504), (1742,401), (1743,393), (23597,417), (58,489), (7460,394), (7478,418), (7520,490), (2351,512)] (by decide +kernel)
private theorem r25047 : OptReplay.Span certDb 25047 25048 :=
  OptReplay.advanceRup certDb 25047 [(7508,456), (14098,472), (2825,512)] (by decide +kernel)
private theorem r25048 : OptReplay.Span certDb 25048 25049 :=
  OptReplay.advanceRup certDb 25048 [(25042,267), (25025,282), (25045,466), (21868,507), (21382,482), (25008,451), (25046,307), (21379,432), (2667,481), (3177,393), (1738,505), (19457,449), (7524,378), (7502,322), (418,355), (3588,331), (3599,275), (3598,291), (7463,370), (413,347), (25047,458), (24205,419), (148,491), (7478,416), (14123,456), (3088,512)] (by decide +kernel)
private theorem r25049 : OptReplay.Span certDb 25049 25050 :=
  OptReplay.advanceRup certDb 25049 [(3177,393), (1738,505), (19457,449), (24315,512)] (by decide +kernel)
private theorem r25050 : OptReplay.Span certDb 25050 25051 :=
  OptReplay.advanceRup certDb 25050 [(7460,394), (22749,451), (24184,507), (7502,448), (7524,504), (19060,512)] (by decide +kernel)
private theorem r25051 : OptReplay.Span certDb 25051 25052 :=
  OptReplay.advanceRup certDb 25051 [(25025,282), (25042,267), (25048,362), (25049,433), (21379,306), (3523,379), (4405,323), (25050,392), (1743,505), (3142,449), (7524,506), (7502,450), (23485,512)] (by decide +kernel)
private theorem r25052 : OptReplay.Span certDb 25052 25053 :=
  OptReplay.advanceRup certDb 25052 [(358,425), (362,417), (169,489), (125,497), (7559,504), (23194,433), (7550,480), (61,512)] (by decide +kernel)
private theorem r25053 : OptReplay.Span certDb 25053 25054 :=
  OptReplay.advanceRup certDb 25053 [(61,481), (19060,449), (1668,489), (1708,473), (7566,456), (7502,322), (24398,490), (4868,347), (148,459), (14098,512)] (by decide +kernel)
private theorem r25054 : OptReplay.Span certDb 25054 25055 :=
  OptReplay.advanceRup certDb 25054 [(709,315), (724,275), (21389,400), (25052,393), (7460,394), (22749,451), (24184,507), (21382,482), (25053,505), (7524,378), (3523,363), (3606,299), (25043,512)] (by decide +kernel)
private theorem r25055 : OptReplay.Span certDb 25055 25056 :=
  OptReplay.advanceRup certDb 25055 [(418,355), (426,315), (21379,432), (21389,400), (123,497), (23194,488), (2442,457), (7539,472), (2836,449), (7502,322), (3588,331), (25013,491), (23429,512)] (by decide +kernel)
private theorem r25056 : OptReplay.Span certDb 25056 25057 :=
  OptReplay.advanceRup certDb 25056 [(21382,482), (21379,432), (7524,378), (418,355), (25055,274), (3502,371), (3612,299), (3599,323), (3583,339), (7481,290), (7502,448), (20188,347), (278,465), (3144,425), (2148,497), (23413,466), (21391,458), (7522,498), (19984,512)] (by decide +kernel)
private theorem r25057 : OptReplay.Span certDb 25057 25058 :=
  OptReplay.advanceRup certDb 25057 [(5147,331), (4667,355), (14123,490), (7508,458), (148,512)] (by decide +kernel)
private theorem r25058 : OptReplay.Span certDb 25058 25059 :=
  OptReplay.advanceRup certDb 25058 [(25054,307), (21379,432), (7460,394), (22749,451), (24184,507), (21382,482), (25056,504), (1730,457), (1748,401), (61,481), (19060,449), (7502,322), (25057,275), (21389,314), (5137,331), (4663,355), (14123,490), (7508,458), (148,512)] (by decide +kernel)
private theorem r25059 : OptReplay.Span certDb 25059 25060 :=
  OptReplay.advanceRup certDb 25059 [(7508,330), (5152,299), (5007,339), (21391,512)] (by decide +kernel)
private theorem r25060 : OptReplay.Span certDb 25060 25061 :=
  OptReplay.advanceRup certDb 25060 [(21382,482), (188,451), (24205,419), (148,491), (7478,290), (711,299), (5154,331), (23346,339), (7491,512)] (by decide +kernel)
private theorem r25061 : OptReplay.Span certDb 25061 25062 :=
  OptReplay.advanceRup certDb 25061 [(613,347), (25059,458), (25060,506), (21868,467), (22399,402), (24184,395), (7510,338), (5007,331), (4035,371), (16767,474), (7522,498), (2016,512)] (by decide +kernel)
private theorem r25062 : OptReplay.Span certDb 25062 25063 :=
  OptReplay.advanceRup certDb 25062 [(21868,467), (23485,451), (22389,458), (22399,402), (24184,395), (7510,338), (21871,498), (5011,331), (4854,347), (2016,475), (16767,512)] (by decide +kernel)
private theorem r25063 : OptReplay.Span certDb 25063 25064 :=
  OptReplay.advanceRup certDb 25063 [(544,361), (24205,419), (188,451), (148,491), (7478,290), (7520,362), (4683,355), (4400,331), (24406,512)] (by decide +kernel)
private theorem r25064 : OptReplay.Span certDb 25064 25065 :=
  OptReplay.advanceRup certDb 25064 [(716,305), (692,321), (544,361), (7503,352), (3678,377), (4111,369), (7511,344), (7489,296), (4924,265), (4732,257), (4731,289), (25025,282), (25051,441), (25054,307), (21379,432), (25029,409), (25058,392), (3091,457), (2973,465), (2161,497), (2676,481), (362,417), (358,425), (1669,489), (1709,473), (25061,315), (23325,274), (25062,507), (21382,482), (25063,459), (7508,330), (5163,299), (5011,339), (21391,512)] (by decide +kernel)
private theorem r25065 : OptReplay.Span certDb 25065 25066 :=
  OptReplay.advanceRup certDb 25065 [(3599,323), (3612,299), (3583,339), (7502,450), (7510,466), (21391,458), (267,512)] (by decide +kernel)
private theorem r25066 : OptReplay.Span certDb 25066 25067 :=
  OptReplay.advanceRup certDb 25066 [(25065,379), (7524,506), (21868,467), (23485,451), (7510,338), (7502,322), (24629,512)] (by decide +kernel)
private theorem r25067 : OptReplay.Span certDb 25067 25068 :=
  OptReplay.advanceRup certDb 25067 [(716,305), (692,321), (544,361), (7503,352), (4111,369), (3678,377), (4732,257), (4731,289), (7511,344), (7489,296), (4924,265), (25051,441), (25029,409), (25025,282), (25054,307), (21379,432), (25058,392), (358,425), (25052,401), (2973,465), (25064,505), (24034,449), (25066,275), (21389,314), (426,379), (7524,506), (21868,467), (21387,322), (7510,338), (5017,512)] (by decide +kernel)
private theorem r25068 : OptReplay.Span certDb 25068 25069 :=
  OptReplay.advanceRup certDb 25068 [(22389,458), (23485,451), (362,417), (25052,401), (2161,497), (21389,314), (5232,323), (5276,291), (4060,371), (4415,363), (7502,448), (7478,418), (7522,498), (2455,489), (1983,491), (7520,512)] (by decide +kernel)
private theorem r25069 : OptReplay.Span certDb 25069 25070 :=
  OptReplay.advanceRup certDb 25069 [(24184,395), (22399,402), (22389,458), (23485,451), (751,259), (7502,448), (7451,338), (278,465), (19060,505), (3144,425), (2148,497), (5037,299), (4039,371), (7559,488), (7570,472), (7522,498), (2448,417), (2836,401), (23509,418), (2055,427), (21389,314), (21397,290), (5276,512)] (by decide +kernel)
private theorem r25070 : OptReplay.Span certDb 25070 25071 :=
  OptReplay.advanceRup certDb 25070 [(21868,467), (25068,393), (25069,322), (5232,315), (5023,339), (21389,400), (7510,464), (280,512)] (by decide +kernel)
private theorem r25071 : OptReplay.Span certDb 25071 25072 :=
  OptReplay.advanceRup certDb 25071 [(21868,467), (22389,458), (25070,433), (21379,306), (7546,400), (22862,489), (5032,339), (4422,363), (4063,371), (7520,490), (7510,464), (24647,499), (121,497), (7522,512)] (by decide +kernel)
private theorem r25072 : OptReplay.Span certDb 25072 25073 :=
  OptReplay.advanceRup certDb 25072 [(674,331), (21379,306), (7546,400), (22862,489), (4422,363), (4063,371), (7520,490), (148,459), (99,499), (7508,456), (7522,496), (3095,425), (19137,512)] (by decide +kernel)
private theorem r25073 : OptReplay.Span certDb 25073 25074 :=
  OptReplay.advanceRup certDb 25073 [(2675,481), (1748,505), (23194,488), (2442,457), (7524,378), (7508,458), (418,355), (148,491), (25016,512)] (by decide +kernel)
private theorem r25074 : OptReplay.Span certDb 25074 25075 :=
  OptReplay.advanceRup certDb 25074 [(25025,282), (674,331), (25051,441), (25029,409), (25071,507), (21382,482), (25072,432), (25073,401), (21389,314), (426,379), (709,307), (7524,504), (1730,457), (61,481), (1747,417), (7508,458), (25060,512)] (by decide +kernel)
private theorem r25075 : OptReplay.Span certDb 25075 25076 :=
  OptReplay.advanceRup certDb 25075 [(692,321), (544,361), (7503,352), (3678,377), (4111,369), (7511,344), (716,305), (7489,296), (4924,265), (4731,289), (4732,257), (25025,282), (25067,266), (674,331), (25074,274), (712,315), (488,371), (535,363), (724,307), (23106,299), (7491,338), (7492,378), (3584,512)] (by decide +kernel)
private theorem r25076 : OptReplay.Span certDb 25076 25077 :=
  OptReplay.advanceRup certDb 25076 [(674,331), (712,315), (488,371), (535,363), (724,307), (23106,299), (7491,338), (7492,378), (3584,512)] (by decide +kernel)
private theorem r25077 : OptReplay.Span certDb 25077 25078 :=
  OptReplay.advanceRup certDb 25077 [(7508,456), (295,425), (275,465), (21391,512)] (by decide +kernel)
private theorem r25078 : OptReplay.Span certDb 25078 25079 :=
  OptReplay.advanceRup certDb 25078 [(23296,425), (24286,465), (21391,512)] (by decide +kernel)
private theorem r25079 : OptReplay.Span certDb 25079 25080 :=
  OptReplay.advanceRup certDb 25079 [(751,259), (5032,339), (4063,371), (7512,346), (24176,512)] (by decide +kernel)
private theorem r25080 : OptReplay.Span certDb 25080 25081 :=
  OptReplay.advanceRup certDb 25080 [(751,259), (613,315), (23039,363), (7492,512)] (by decide +kernel)
private theorem r25081 : OptReplay.Span certDb 25081 25082 :=
  OptReplay.advanceRup certDb 25081 [(22389,507), (7508,456), (7524,504), (1730,512)] (by decide +kernel)
private theorem r25082 : OptReplay.Span certDb 25082 25083 :=
  OptReplay.advanceRup certDb 25082 [(213,415), (2168,487), (23584,511), (7537,512)] (by decide +kernel)
private theorem r25083 : OptReplay.Span certDb 25083 25084 :=
  OptReplay.advanceRup certDb 25083 [(299,423), (7535,430), (2508,487), (315,439), (7556,512)] (by decide +kernel)
private theorem r25084 : OptReplay.Span certDb 25084 25085 :=
  OptReplay.advanceRup certDb 25084 [(23546,79), (6499,95), (6513,31), (7282,512)] (by decide +kernel)
private theorem r25085 : OptReplay.Span certDb 25085 25086 :=
  OptReplay.advanceRup certDb 25085 [(1849,431), (1852,423), (7535,512)] (by decide +kernel)
private theorem r25086 : OptReplay.Span certDb 25086 25087 :=
  OptReplay.advanceRup certDb 25086 [(6564,47), (6567,39), (7271,512)] (by decide +kernel)
private theorem r25087 : OptReplay.Span certDb 25087 25088 :=
  OptReplay.advanceRup certDb 25087 [(1228,27), (6467,123), (7255,43), (21536,11), (6963,99), (7188,75), (7280,90), (7307,106), (1242,428), (1257,484), (24944,115), (18259,512)] (by decide +kernel)
private theorem r25088 : OptReplay.Span certDb 25088 25089 :=
  OptReplay.advanceRup certDb 25088 [(321,437), (3164,413), (8885,512)] (by decide +kernel)
private theorem r25089 : OptReplay.Span certDb 25089 25090 :=
  OptReplay.advanceRup certDb 25089 [(1257,484), (23565,115), (1906,501), (1263,512)] (by decide +kernel)
private theorem r25090 : OptReplay.Span certDb 25090 25091 :=
  OptReplay.advanceRup certDb 25090 [(1245,444), (24218,34), (23644,460), (23655,512)] (by decide +kernel)
private theorem r25091 : OptReplay.Span certDb 25091 25092 :=
  OptReplay.advanceRup certDb 25091 [(23655,461), (23911,91), (23644,477), (1254,512)] (by decide +kernel)
private theorem r25092 : OptReplay.Span certDb 25092 25093 :=
  OptReplay.advanceRup certDb 25092 [(6625,27), (1095,51), (8885,512)] (by decide +kernel)
private theorem r25093 : OptReplay.Span certDb 25093 25094 :=
  OptReplay.advanceRup certDb 25093 [(1209,51), (1263,114), (1101,83), (6350,123), (6637,91), (6622,99), (6674,43), (6677,35), (21322,468), (1254,476), (1242,428), (20168,405), (19930,512)] (by decide +kernel)
private theorem r25094 : OptReplay.Span certDb 25094 25095 :=
  OptReplay.advanceRup certDb 25094 [(24222,477), (89,421), (2552,453), (7555,512)] (by decide +kernel)
private theorem r25095 : OptReplay.Span certDb 25095 25096 :=
  OptReplay.advanceRup certDb 25095 [(635,343), (7328,86), (1086,55), (1048,127), (7312,310), (7345,382), (3340,512)] (by decide +kernel)
private theorem r25096 : OptReplay.Span certDb 25096 25097 :=
  OptReplay.advanceRup certDb 25096 [(1086,55), (1048,127), (6536,79), (7312,310), (7345,382), (7324,334), (3322,512)] (by decide +kernel)
private theorem r25097 : OptReplay.Span certDb 25097 25098 :=
  OptReplay.advanceRup certDb 25097 [(6217,127), (6510,103), (7273,512)] (by decide +kernel)
private theorem r25098 : OptReplay.Span certDb 25098 25099 :=
  OptReplay.advanceRup certDb 25098 [(631,327), (384,351), (7487,512)] (by decide +kernel)
private theorem r25099 : OptReplay.Span certDb 25099 25100 :=
  OptReplay.advanceRup certDb 25099 [(2778,413), (341,437), (8885,512)] (by decide +kernel)
private theorem r25100 : OptReplay.Span certDb 25100 25101 :=
  OptReplay.advanceRup certDb 25100 [(224,445), (29,509), (2330,493), (17750,512)] (by decide +kernel)
private theorem r25101 : OptReplay.Span certDb 25101 25102 :=
  OptReplay.advanceRup certDb 25101 [(24511,500), (24504,469), (1924,389), (24503,493), (20,509), (24221,421), (7533,452), (1239,418), (221,445), (24239,512)] (by decide +kernel)
private theorem r25102 : OptReplay.Span certDb 25102 25103 :=
  OptReplay.advanceRup certDb 25102 [(24511,500), (24504,469), (1924,389), (24503,493), (20,509), (22634,115), (24221,421), (7533,452), (221,445), (1245,58), (7100,35), (7102,19), (6429,123), (6807,107), (24029,3), (1239,418), (8876,482), (1260,490), (2350,512)] (by decide +kernel)
private theorem r25103 : OptReplay.Span certDb 25103 25104 :=
  OptReplay.advanceRup certDb 25103 [(25102,429), (1242,426), (18160,467), (7101,27), (6429,123), (1236,412), (224,445), (29,509), (22433,485), (7563,492), (8888,490), (1868,501), (100,499), (16880,507), (7571,512)] (by decide +kernel)
private theorem r25104 : OptReplay.Span certDb 25104 25105 :=
  OptReplay.advanceRup certDb 25104 [(25102,429), (1242,426), (18160,467), (25103,59), (1245,444), (224,413), (1236,26), (7105,19), (6430,123), (7307,106), (6809,3), (17183,459), (22389,507), (7541,394), (7571,498), (111,512)] (by decide +kernel)
private theorem r25105 : OptReplay.Span certDb 25105 25106 :=
  OptReplay.advanceRup certDb 25105 [(1178,43), (1177,51), (23222,99), (7287,26), (1257,484), (6430,123), (20469,509), (18155,512)] (by decide +kernel)
private theorem r25106 : OptReplay.Span certDb 25106 25107 :=
  OptReplay.advanceRup certDb 25106 [(1178,43), (25104,410), (1242,426), (3211,419), (2393,491), (7553,450), (2614,483), (18195,19), (25105,58), (7100,35), (6429,123), (6807,107), (1239,420), (18155,508), (1260,492), (22432,436), (1441,512)] (by decide +kernel)
private theorem r25107 : OptReplay.Span certDb 25107 25108 :=
  OptReplay.advanceRup certDb 25107 [(25104,410), (25106,428), (24511,500), (24504,469), (1924,389), (7533,452), (221,445), (1245,58), (7100,35), (6429,123), (6807,107), (25101,512)] (by decide +kernel)
private theorem r25108 : OptReplay.Span certDb 25108 25109 :=
  OptReplay.advanceRup certDb 25108 [(20,509), (24221,421), (86,493), (1239,418), (24239,512)] (by decide +kernel)
private theorem r25109 : OptReplay.Span certDb 25109 25110 :=
  OptReplay.advanceRup certDb 25109 [(6807,107), (6429,123), (7100,35), (1178,43), (1177,51), (2622,483), (2057,499), (24239,492), (1263,114), (2325,437), (2329,421), (6609,99), (18415,512)] (by decide +kernel)
private theorem r25110 : OptReplay.Span certDb 25110 25111 :=
  OptReplay.advanceRup certDb 25110 [(1178,43), (25107,404), (7100,35), (6429,123), (6807,107), (25108,501), (25109,419), (7553,450), (18196,490), (18082,493), (23485,507), (2393,427), (16475,512)] (by decide +kernel)
private theorem r25111 : OptReplay.Span certDb 25111 25112 :=
  OptReplay.advanceRup certDb 25111 [(6807,107), (6429,123), (7100,35), (7101,27), (1178,43), (25107,404), (25108,501), (25110,508), (27,469), (1483,421), (29,413), (1482,437), (24,493), (1514,453), (21485,397), (21449,461), (1239,418), (24860,114), (24873,458), (1260,490), (2382,512)] (by decide +kernel)
private theorem r25112 : OptReplay.Span certDb 25112 25113 :=
  OptReplay.advanceRup certDb 25112 [(1178,43), (25107,404), (1177,51), (7101,27), (7100,35), (25111,444), (324,437), (326,413), (1958,501), (325,421), (24860,114), (1239,418), (6609,99), (2622,483), (2057,499), (18415,512)] (by decide +kernel)
private theorem r25113 : OptReplay.Span certDb 25113 25114 :=
  OptReplay.advanceRup certDb 25113 [(23222,18), (6927,512)] (by decide +kernel)
private theorem r25114 : OptReplay.Span certDb 25114 25115 :=
  OptReplay.advanceRup certDb 25114 [(23603,422), (3105,512)] (by decide +kernel)
private theorem r25115 : OptReplay.Span certDb 25115 25116 :=
  OptReplay.advanceRup certDb 25115 [(17136,365), (5123,333), (7506,512)] (by decide +kernel)
private theorem r25116 : OptReplay.Span certDb 25116 25117 :=
  OptReplay.advanceRup certDb 25116 [(3879,349), (4593,333), (473,269), (7467,512)] (by decide +kernel)
private theorem r25117 : OptReplay.Span certDb 25117 25118 :=
  OptReplay.advanceRup certDb 25117 [(706,277), (602,349), (4269,365), (3894,373), (4613,293), (1232,16), (1253,88), (1259,104), (1262,112), (1238,32), (23414,512)] (by decide +kernel)
private theorem r25118 : OptReplay.Span certDb 25118 25119 :=
  OptReplay.advanceRup certDb 25118 [(18407,324), (23860,309), (4602,301), (5106,333), (7494,512)] (by decide +kernel)
private theorem r25119 : OptReplay.Span certDb 25119 25120 :=
  OptReplay.advanceRup certDb 25119 [(4965,263), (632,303), (7457,512)] (by decide +kernel)
private theorem r25120 : OptReplay.Span certDb 25120 25121 :=
  OptReplay.advanceRup certDb 25120 [(25119,311), (7486,358), (555,263), (4529,303), (7457,512)] (by decide +kernel)
private theorem r25121 : OptReplay.Span certDb 25121 25122 :=
  OptReplay.advanceRup certDb 25121 [(7543,476), (22347,43), (1242,426), (22475,459), (1248,74), (1192,27), (22446,490), (1236,410), (18482,451), (22468,467), (2393,403), (21381,512)] (by decide +kernel)
private theorem r25122 : OptReplay.Span certDb 25122 25123 :=
  OptReplay.advanceRup certDb 25122 [(618,321), (4913,257), (24982,281), (21378,258), (7476,282), (751,512)] (by decide +kernel)
private theorem r25123 : OptReplay.Span certDb 25123 25124 :=
  OptReplay.advanceRup certDb 25123 [(730,293), (18598,349), (4987,325), (7485,512)] (by decide +kernel)
private theorem r25124 : OptReplay.Span certDb 25124 25125 :=
  OptReplay.advanceRup certDb 25124 [(4928,305), (4934,257), (21379,306), (21378,258), (17188,512)] (by decide +kernel)
private theorem r25125 : OptReplay.Span certDb 25125 25126 :=
  OptReplay.advanceRup certDb 25125 [(614,347), (733,299), (751,283), (22087,339), (22674,363), (572,355), (24903,379), (7492,314), (23563,512)] (by decide +kernel)
private theorem r25126 : OptReplay.Span certDb 25126 25127 :=
  OptReplay.advanceRup certDb 25126 [(7512,370), (7452,354), (488,275), (4002,323), (7451,512)] (by decide +kernel)
private theorem r25127 : OptReplay.Span certDb 25127 25128 :=
  OptReplay.advanceRup certDb 25127 [(22749,451), (24184,507), (111,403), (21381,466), (21382,410), (2038,512)] (by decide +kernel)
private theorem r25128 : OptReplay.Span certDb 25128 25129 :=
  OptReplay.advanceRup certDb 25128 [(158,403), (22749,451), (21381,466), (2930,419), (148,483), (21384,512)] (by decide +kernel)
private theorem r25129 : OptReplay.Span certDb 25129 25130 :=
  OptReplay.advanceRup certDb 25129 [(23486,78), (24178,512)] (by decide +kernel)
private theorem r25130 : OptReplay.Span certDb 25130 25131 :=
  OptReplay.advanceRup certDb 25130 [(24611,87), (6996,47), (1147,79), (7308,512)] (by decide +kernel)
private theorem r25131 : OptReplay.Span certDb 25131 25132 :=
  OptReplay.advanceRup certDb 25131 [(1047,119), (6262,103), (7299,512)] (by decide +kernel)
private theorem r25132 : OptReplay.Span certDb 25132 25133 :=
  OptReplay.advanceRup certDb 25132 [(325,429), (24953,508), (23624,405), (23601,512)] (by decide +kernel)
private theorem r25133 : OptReplay.Span certDb 25133 25134 :=
  OptReplay.advanceRup certDb 25133 [(4578,349), (22821,293), (7485,512)] (by decide +kernel)
private theorem r25134 : OptReplay.Span certDb 25134 25135 :=
  OptReplay.advanceRup certDb 25134 [(25133,309), (7494,332), (670,285), (4598,277), (7474,512)] (by decide +kernel)
private theorem r25135 : OptReplay.Span certDb 25135 25136 :=
  OptReplay.advanceRup certDb 25135 [(19295,81), (11181,49), (18548,73), (7303,512)] (by decide +kernel)
private theorem r25136 : OptReplay.Span certDb 25136 25137 :=
  OptReplay.advanceRup certDb 25136 [(1241,296), (16947,273), (24300,512)] (by decide +kernel)
private theorem r25137 : OptReplay.Span certDb 25137 25138 :=
  OptReplay.advanceRup certDb 25137 [(494,345), (18171,360), (4131,329), (7462,264), (491,512)] (by decide +kernel)
private theorem r25138 : OptReplay.Span certDb 25138 25139 :=
  OptReplay.advanceRup certDb 25138 [(7532,428), (7533,468), (19930,512)] (by decide +kernel)
private theorem r25139 : OptReplay.Span certDb 25139 25140 :=
  OptReplay.advanceRup certDb 25139 [(24511,500), (1924,512)] (by decide +kernel)
private theorem r25140 : OptReplay.Span certDb 25140 25141 :=
  OptReplay.advanceRup certDb 25140 [(19402,86), (23559,78), (1145,512)] (by decide +kernel)
private theorem r25141 : OptReplay.Span certDb 25141 25142 :=
  OptReplay.advanceRup certDb 25141 [(1047,127), (1080,111), (25140,63), (7309,46), (6531,7), (6515,103), (24346,79), (6996,71), (7321,512)] (by decide +kernel)
private theorem r25142 : OptReplay.Span certDb 25142 25143 :=
  OptReplay.advanceRup certDb 25142 [(1152,39), (7299,54), (7002,15), (1200,47), (6984,79), (24308,6), (7281,22), (22127,512)] (by decide +kernel)
private theorem r25143 : OptReplay.Span certDb 25143 25144 :=
  OptReplay.advanceRup certDb 25143 [(24452,19), (24447,43), (1165,11), (1233,402), (7279,106), (24454,74), (6797,512)] (by decide +kernel)
private theorem r25144 : OptReplay.Span certDb 25144 25145 :=
  OptReplay.advanceRup certDb 25144 [(1242,426), (7268,2), (18155,411), (21602,82), (23612,27), (1236,512)] (by decide +kernel)
private theorem r25145 : OptReplay.Span certDb 25145 25146 :=
  OptReplay.advanceRup certDb 25145 [(1239,418), (7279,106), (20467,123), (25144,42), (18163,474), (6804,27), (2809,411), (1236,512)] (by decide +kernel)
private theorem r25146 : OptReplay.Span certDb 25146 25147 :=
  OptReplay.advanceRup certDb 25146 [(1233,402), (25145,10), (22115,3), (23246,99), (7269,82), (7297,50), (6815,107), (20403,512)] (by decide +kernel)
private theorem r25147 : OptReplay.Span certDb 25147 25148 :=
  OptReplay.advanceRup certDb 25147 [(7032,83), (20452,51), (6426,123), (1166,27), (21322,459), (7297,98), (6771,107), (1260,490), (8900,482), (18151,512)] (by decide +kernel)
private theorem r25148 : OptReplay.Span certDb 25148 25149 :=
  OptReplay.advanceRup certDb 25148 [(24534,59), (1260,490), (24567,482), (2350,403), (24554,411), (24555,512)] (by decide +kernel)
private theorem r25149 : OptReplay.Span certDb 25149 25150 :=
  OptReplay.advanceRup certDb 25149 [(218,453), (22432,509), (7548,444), (17093,493), (24534,59), (25143,35), (17797,421), (17718,67), (1239,418), (25146,18), (25148,106), (20467,123), (6798,75), (6794,83), (24537,483), (21322,459), (24589,51), (24587,512)] (by decide +kernel)
private theorem r25150 : OptReplay.Span certDb 25150 25151 :=
  OptReplay.advanceRup certDb 25150 [(7242,35), (7054,91), (24257,512)] (by decide +kernel)
private theorem r25151 : OptReplay.Span certDb 25151 25152 :=
  OptReplay.advanceRup certDb 25151 [(6543,63), (20164,95), (7300,512)] (by decide +kernel)
private theorem r25152 : OptReplay.Span certDb 25152 25153 :=
  OptReplay.advanceRup certDb 25152 [(569,323), (4010,275), (13939,512)] (by decide +kernel)
private theorem r25153 : OptReplay.Span certDb 25153 25154 :=
  OptReplay.advanceRup certDb 25153 [(23190,509), (7534,388), (25139,429), (24452,468), (24331,445), (23507,500), (24222,512)] (by decide +kernel)
private theorem r25154 : OptReplay.Span certDb 25154 25155 :=
  OptReplay.advanceRup certDb 25154 [(18954,389), (23576,501), (7542,396), (19002,512)] (by decide +kernel)
private theorem r25155 : OptReplay.Span certDb 25155 25156 :=
  OptReplay.advanceRup certDb 25155 [(210,455), (20439,463), (7569,512)] (by decide +kernel)
private theorem r25156 : OptReplay.Span certDb 25156 25157 :=
  OptReplay.advanceRup certDb 25156 [(4793,349), (469,373), (14130,512)] (by decide +kernel)
private theorem r25157 : OptReplay.Span certDb 25157 25158 :=
  OptReplay.advanceRup certDb 25157 [(564,261), (4611,301), (4613,293), (7454,512)] (by decide +kernel)
private theorem r25158 : OptReplay.Span certDb 25158 25159 :=
  OptReplay.advanceRup certDb 25158 [(132,455), (136,399), (1311,415), (7557,422), (7545,462), (17731,512)] (by decide +kernel)
private theorem r25159 : OptReplay.Span certDb 25159 25160 :=
  OptReplay.advanceRup certDb 25159 [(0,495), (21696,423), (79,439), (80,407), (23522,415), (7549,512)] (by decide +kernel)
private theorem r25160 : OptReplay.Span certDb 25160 25161 :=
  OptReplay.advanceRup certDb 25160 [(1270,455), (0,495), (1276,407), (7569,462), (22457,512)] (by decide +kernel)
private theorem r25161 : OptReplay.Span certDb 25161 25162 :=
  OptReplay.advanceRup certDb 25161 [(25160,503), (15,415), (134,407), (20269,470), (22457,463), (24121,398), (22817,423), (2236,439), (7556,512)] (by decide +kernel)
private theorem r25162 : OptReplay.Span certDb 25162 25163 :=
  OptReplay.advanceRup certDb 25162 [(4568,349), (3885,373), (14130,512)] (by decide +kernel)
private theorem r25163 : OptReplay.Span certDb 25163 25164 :=
  OptReplay.advanceRup certDb 25163 [(18768,365), (24332,512)] (by decide +kernel)
private theorem r25164 : OptReplay.Span certDb 25164 25165 :=
  OptReplay.advanceRup certDb 25164 [(25083,502), (1792,512)] (by decide +kernel)
private theorem r25165 : OptReplay.Span certDb 25165 25166 :=
  OptReplay.advanceRup certDb 25165 [(516,325), (3391,261), (3382,285), (21496,341), (7455,512)] (by decide +kernel)
private theorem r25166 : OptReplay.Span certDb 25166 25167 :=
  OptReplay.advanceRup certDb 25166 [(24114,373), (3466,269), (7466,512)] (by decide +kernel)
private theorem r25167 : OptReplay.Span certDb 25167 25168 :=
  OptReplay.advanceRup certDb 25167 [(706,285), (398,381), (521,301), (462,373), (23585,341), (18300,349), (7514,512)] (by decide +kernel)
private theorem r25168 : OptReplay.Span certDb 25168 25169 :=
  OptReplay.advanceRup certDb 25168 [(7,415), (23645,398), (19280,454), (1339,407), (2490,439), (7549,512)] (by decide +kernel)
private theorem r25169 : OptReplay.Span certDb 25169 25170 :=
  OptReplay.advanceRup certDb 25169 [(401,261), (24138,285), (3405,277), (3403,309), (7474,512)] (by decide +kernel)
private theorem r25170 : OptReplay.Span certDb 25170 25171 :=
  OptReplay.advanceRup certDb 25170 [(2981,415), (2979,439), (14106,512)] (by decide +kernel)
private theorem r25171 : OptReplay.Span certDb 25171 25172 :=
  OptReplay.advanceRup certDb 25171 [(3890,373), (4602,301), (7523,502), (7493,430), (1282,512)] (by decide +kernel)
private theorem r25172 : OptReplay.Span certDb 25172 25173 :=
  OptReplay.advanceRup certDb 25172 [(25171,325), (7505,454), (1381,431), (1272,503), (7493,300), (7523,372), (3893,512)] (by decide +kernel)
private theorem r25173 : OptReplay.Span certDb 25173 25174 :=
  OptReplay.advanceRup certDb 25173 [(7501,316), (25172,357), (7519,486), (7,415), (1,503), (8,391), (1330,455), (25168,471), (1335,439), (7523,372), (7505,324), (3920,341), (3941,309), (14090,260), (14106,284), (5217,512)] (by decide +kernel)
private theorem r25174 : OptReplay.Span certDb 25174 25175 :=
  OptReplay.advanceRup certDb 25174 [(706,285), (7519,486), (7456,260), (4,495), (1,503), (5266,301), (7544,398), (7493,430), (1337,512)] (by decide +kernel)
private theorem r25175 : OptReplay.Span certDb 25175 25176 :=
  OptReplay.advanceRup certDb 25175 [(7563,492), (17093,461), (22459,485), (24812,421), (7554,512)] (by decide +kernel)
private theorem r25176 : OptReplay.Span certDb 25176 25177 :=
  OptReplay.advanceRup certDb 25176 [(2761,453), (2330,493), (1260,490), (18523,482), (99,512)] (by decide +kernel)
private theorem r25177 : OptReplay.Span certDb 25177 25178 :=
  OptReplay.advanceRup certDb 25177 [(2,479), (1287,399), (14100,512)] (by decide +kernel)
private theorem r25178 : OptReplay.Span certDb 25178 25179 :=
  OptReplay.advanceRup certDb 25178 [(86,493), (23576,512)] (by decide +kernel)
private theorem r25179 : OptReplay.Span certDb 25179 25180 :=
  OptReplay.advanceRup certDb 25179 [(1260,490), (7563,428), (99,483), (3119,453), (18523,512)] (by decide +kernel)
private theorem r25180 : OptReplay.Span certDb 25180 25181 :=
  OptReplay.advanceRup certDb 25180 [(23624,428), (23136,493), (1958,501), (21544,461), (23147,512)] (by decide +kernel)
private theorem r25181 : OptReplay.Span certDb 25181 25182 :=
  OptReplay.advanceRup certDb 25181 [(6444,67), (7035,91), (25150,11), (1209,51), (1211,27), (1260,490), (7563,428), (25179,437), (99,483), (21544,461), (25176,413), (22983,475), (18523,452), (25127,395), (2759,397), (16463,512)] (by decide +kernel)
private theorem r25182 : OptReplay.Span certDb 25182 25183 :=
  OptReplay.advanceRup certDb 25182 [(7102,83), (22518,459), (1263,498), (7035,91), (7329,122), (6444,67), (1209,51), (1211,27), (21544,461), (2325,437), (25176,413), (2329,421), (23508,469), (23643,397), (7554,484), (24862,512)] (by decide +kernel)
private theorem r25183 : OptReplay.Span certDb 25183 25184 :=
  OptReplay.advanceRup certDb 25183 [(1211,27), (1209,51), (7102,83), (6939,99), (7035,91), (6677,115), (6819,107), (7329,122), (6444,67), (25180,445), (23190,509), (1263,498), (22518,459), (25181,492), (25182,429), (25175,436), (342,413), (2266,485), (19571,469), (22956,512)] (by decide +kernel)
private theorem r25184 : OptReplay.Span certDb 25184 25185 :=
  OptReplay.advanceRup certDb 25184 [(23190,509), (94,469), (86,493), (22931,484), (1903,453), (1906,445), (22429,421), (7555,512)] (by decide +kernel)
private theorem r25185 : OptReplay.Span certDb 25185 25186 :=
  OptReplay.advanceRup certDb 25185 [(1263,498), (1254,474), (2015,459), (19397,483), (8880,410), (19423,491), (24402,403), (8881,512)] (by decide +kernel)
private theorem r25186 : OptReplay.Span certDb 25186 25187 :=
  OptReplay.advanceRup certDb 25186 [(103,467), (21385,458), (2016,403), (22579,512)] (by decide +kernel)
private theorem r25187 : OptReplay.Span certDb 25187 25188 :=
  OptReplay.advanceRup certDb 25187 [(1260,490), (23148,512)] (by decide +kernel)
private theorem r25188 : OptReplay.Span certDb 25188 25189 :=
  OptReplay.advanceRup certDb 25188 [(1254,474), (25186,426), (2015,459), (25187,492), (85,485), (87,397), (1257,482), (19397,512)] (by decide +kernel)
private theorem r25189 : OptReplay.Span certDb 25189 25190 :=
  OptReplay.advanceRup certDb 25189 [(23043,443), (1260,492), (18217,445), (23079,461), (85,485), (7543,412), (1257,482), (1884,437), (23705,402), (8893,418), (17742,512)] (by decide +kernel)
private theorem r25190 : OptReplay.Span certDb 25190 25191 :=
  OptReplay.advanceRup certDb 25190 [(2334,467), (148,459), (21385,512)] (by decide +kernel)
private theorem r25191 : OptReplay.Span certDb 25191 25192 :=
  OptReplay.advanceRup certDb 25191 [(15,415), (24120,407), (24121,398), (18201,463), (1331,487), (2868,455), (2236,495), (7569,512)] (by decide +kernel)
private theorem r25192 : OptReplay.Span certDb 25192 25193 :=
  OptReplay.advanceRup certDb 25192 [(80,407), (79,439), (7549,414), (73,495), (23713,431), (7565,512)] (by decide +kernel)
private theorem r25193 : OptReplay.Span certDb 25193 25194 :=
  OptReplay.advanceRup certDb 25193 [(24979,449), (241,409), (7502,320), (7528,384), (2831,425), (2833,401), (7488,296), (7470,272), (3725,512)] (by decide +kernel)
private theorem r25194 : OptReplay.Span certDb 25194 25195 :=
  OptReplay.advanceRup certDb 25194 [(196,449), (19090,385), (7551,416), (23608,497), (24285,512)] (by decide +kernel)
private theorem r25195 : OptReplay.Span certDb 25195 25196 :=
  OptReplay.advanceRup certDb 25195 [(23949,73), (19452,81), (9791,17), (9792,1), (7265,64), (19161,48), (10024,512)] (by decide +kernel)
private theorem r25196 : OptReplay.Span certDb 25196 25197 :=
  OptReplay.advanceRup certDb 25196 [(22534,81), (11745,1), (11714,65), (7265,512)] (by decide +kernel)
private theorem r25197 : OptReplay.Span certDb 25197 25198 :=
  OptReplay.advanceRup certDb 25197 [(11864,73), (11938,9), (11936,25), (7277,512)] (by decide +kernel)
private theorem r25198 : OptReplay.Span certDb 25198 25199 :=
  OptReplay.advanceRup certDb 25198 [(21726,9), (11972,25), (11902,73), (7277,512)] (by decide +kernel)
private theorem r25199 : OptReplay.Span certDb 25199 25200 :=
  OptReplay.advanceRup certDb 25199 [(25196,89), (25197,65), (25198,1), (7265,80), (11837,9), (11782,73), (11836,25), (7277,512)] (by decide +kernel)
private theorem r25200 : OptReplay.Span certDb 25200 25201 :=
  OptReplay.advanceRup certDb 25200 [(22534,89), (12714,9), (7277,512)] (by decide +kernel)
private theorem r25201 : OptReplay.Span certDb 25201 25202 :=
  OptReplay.advanceRup certDb 25201 [(25200,57), (7285,48), (12456,89), (12730,9), (7277,512)] (by decide +kernel)
private theorem r25202 : OptReplay.Span certDb 25202 25203 :=
  OptReplay.advanceRup certDb 25202 [(490,361), (430,377), (4111,313), (7490,512)] (by decide +kernel)
private theorem r25203 : OptReplay.Span certDb 25203 25204 :=
  OptReplay.advanceRup certDb 25203 [(645,339), (4043,371), (607,347), (23409,512)] (by decide +kernel)
private theorem r25204 : OptReplay.Span certDb 25204 25205 :=
  OptReplay.advanceRup certDb 25204 [(3420,381), (24127,261), (8875,512)] (by decide +kernel)
private theorem r25205 : OptReplay.Span certDb 25205 25206 :=
  OptReplay.advanceRup certDb 25205 [(12473,105), (23966,57), (1259,364), (520,325), (25167,317), (8896,512)] (by decide +kernel)
private theorem r25206 : OptReplay.Span certDb 25206 25207 :=
  OptReplay.advanceRup certDb 25206 [(705,317), (5224,325), (8896,512)] (by decide +kernel)
private theorem r25207 : OptReplay.Span certDb 25207 25208 :=
  OptReplay.advanceRup certDb 25207 [(3462,381), (686,261), (8875,512)] (by decide +kernel)
private theorem r25208 : OptReplay.Span certDb 25208 25209 :=
  OptReplay.advanceRup certDb 25208 [(747,261), (404,381), (8875,512)] (by decide +kernel)
private theorem r25209 : OptReplay.Span certDb 25209 25210 :=
  OptReplay.advanceRup certDb 25209 [(22886,41), (11082,33), (7264,512)] (by decide +kernel)
private theorem r25210 : OptReplay.Span certDb 25210 25211 :=
  OptReplay.advanceRup certDb 25210 [(430,353), (429,361), (441,297), (19323,329), (24842,321), (7503,512)] (by decide +kernel)
private theorem r25211 : OptReplay.Span certDb 25211 25212 :=
  OptReplay.advanceRup certDb 25211 [(606,339), (20188,512)] (by decide +kernel)
private theorem r25212 : OptReplay.Span certDb 25212 25213 :=
  OptReplay.advanceRup certDb 25212 [(625,265), (23617,361), (23594,353), (22549,272), (7449,256), (5287,512)] (by decide +kernel)
private theorem r25213 : OptReplay.Span certDb 25213 25214 :=
  OptReplay.advanceRup certDb 25213 [(1672,505), (2636,393), (7524,506), (7460,394), (24184,512)] (by decide +kernel)
private theorem r25214 : OptReplay.Span certDb 25214 25215 :=
  OptReplay.advanceRup certDb 25214 [(25128,498), (24647,512)] (by decide +kernel)
private theorem r25215 : OptReplay.Span certDb 25215 25216 :=
  OptReplay.advanceRup certDb 25215 [(431,377), (24363,361), (23620,273), (22549,512)] (by decide +kernel)
private theorem r25216 : OptReplay.Span certDb 25216 25217 :=
  OptReplay.advanceRup certDb 25216 [(25215,369), (622,321), (625,265), (23594,353), (20216,329), (7503,512)] (by decide +kernel)
private theorem r25217 : OptReplay.Span certDb 25217 25218 :=
  OptReplay.advanceRup certDb 25217 [(119,393), (7460,266), (243,449), (2084,481), (23530,401), (2060,489), (7502,322), (7518,354), (526,363), (4669,275), (14095,512)] (by decide +kernel)
private theorem r25218 : OptReplay.Span certDb 25218 25219 :=
  OptReplay.advanceRup certDb 25218 [(23549,363), (23563,291), (7504,330), (7481,306), (5151,512)] (by decide +kernel)
private theorem r25219 : OptReplay.Span certDb 25219 25220 :=
  OptReplay.advanceRup certDb 25219 [(14110,346), (20183,259), (4636,307), (21378,384), (21379,432), (2148,512)] (by decide +kernel)
private theorem r25220 : OptReplay.Span certDb 25220 25221 :=
  OptReplay.advanceRup certDb 25220 [(20183,259), (25219,290), (21378,384), (708,307), (2148,433), (21379,512)] (by decide +kernel)
private theorem r25221 : OptReplay.Span certDb 25221 25222 :=
  OptReplay.advanceRup certDb 25221 [(2100,401), (23271,393), (14095,488), (23529,512)] (by decide +kernel)
private theorem r25222 : OptReplay.Span certDb 25222 25223 :=
  OptReplay.advanceRup certDb 25222 [(24469,32), (11361,512)] (by decide +kernel)
private theorem r25223 : OptReplay.Span certDb 25223 25224 :=
  OptReplay.advanceRup certDb 25223 [(22886,41), (11090,33), (11094,9), (11095,1), (7264,512)] (by decide +kernel)
private theorem r25224 : OptReplay.Span certDb 25224 25225 :=
  OptReplay.advanceRup certDb 25224 [(11427,49), (11373,73), (8890,512)] (by decide +kernel)
private theorem r25225 : OptReplay.Span certDb 25225 25226 :=
  OptReplay.advanceRup certDb 25225 [(3234,383), (3841,319), (7345,122), (7315,58), (1065,512)] (by decide +kernel)
private theorem r25226 : OptReplay.Span certDb 25226 25227 :=
  OptReplay.advanceRup certDb 25226 [(621,321), (434,361), (443,297), (438,337), (431,369), (20216,329), (7503,352), (7489,304), (23534,512)] (by decide +kernel)
private theorem r25227 : OptReplay.Span certDb 25227 25228 :=
  OptReplay.advanceRup certDb 25227 [(2147,449), (2151,433), (7502,322), (21379,306), (4386,512)] (by decide +kernel)
private theorem r25228 : OptReplay.Span certDb 25228 25229 :=
  OptReplay.advanceRup certDb 25228 [(2148,433), (2072,489), (21379,306), (7520,362), (4391,512)] (by decide +kernel)
private theorem r25229 : OptReplay.Span certDb 25229 25230 :=
  OptReplay.advanceRup certDb 25229 [(2382,411), (2361,475), (7476,280), (7516,344), (624,512)] (by decide +kernel)
private theorem r25230 : OptReplay.Span certDb 25230 25231 :=
  OptReplay.advanceRup certDb 25230 [(23485,507), (20056,467), (14127,512)] (by decide +kernel)
private theorem r25231 : OptReplay.Span certDb 25231 25232 :=
  OptReplay.advanceRup certDb 25231 [(1649,473), (58,441), (1664,417), (7551,512)] (by decide +kernel)
private theorem r25232 : OptReplay.Span certDb 25232 25233 :=
  OptReplay.advanceRup certDb 25232 [(7295,88), (5320,285), (3957,373), (5001,341), (5224,325), (4338,365), (1235,24), (1262,112), (1250,80), (8899,104), (24016,97), (24470,73), (1256,356), (1247,332), (4595,512)] (by decide +kernel)
private theorem r25233 : OptReplay.Span certDb 25233 25234 :=
  OptReplay.advanceRup certDb 25233 [(18549,97), (24373,113), (19442,49), (7294,512)] (by decide +kernel)
private theorem r25234 : OptReplay.Span certDb 25234 25235 :=
  OptReplay.advanceRup certDb 25234 [(7295,88), (25233,105), (7304,120), (17671,97), (7318,72), (24017,1), (10660,9), (7264,512)] (by decide +kernel)
private theorem r25235 : OptReplay.Span certDb 25235 25236 :=
  OptReplay.advanceRup certDb 25235 [(7295,88), (25234,81), (1250,340), (4588,357), (18576,284), (3926,373), (4986,325), (405,381), (1256,96), (5130,333), (24367,364), (1262,112), (1247,72), (4340,261), (23935,121), (11709,1), (8875,512)] (by decide +kernel)
private theorem r25236 : OptReplay.Span certDb 25236 25237 :=
  OptReplay.advanceRup certDb 25236 [(7264,8), (8875,120), (23997,512)] (by decide +kernel)
private theorem r25237 : OptReplay.Span certDb 25237 25238 :=
  OptReplay.advanceRup certDb 25237 [(4621,357), (1256,96), (3476,381), (3926,373), (4986,325), (24367,364), (1262,112), (4340,261), (25236,0), (11025,105), (23996,121), (7304,512)] (by decide +kernel)
private theorem r25238 : OptReplay.Span certDb 25238 25239 :=
  OptReplay.advanceRup certDb 25238 [(19075,120), (7264,8), (23958,512)] (by decide +kernel)
private theorem r25239 : OptReplay.Span certDb 25239 25240 :=
  OptReplay.advanceRup certDb 25239 [(7295,88), (1241,300), (25232,277), (1232,16), (25235,25), (1235,284), (4621,357), (5130,333), (1256,96), (1247,72), (25237,341), (1250,80), (21761,1), (25238,512)] (by decide +kernel)
private theorem r25240 : OptReplay.Span certDb 25240 25241 :=
  OptReplay.advanceRup certDb 25240 [(3365,381), (3960,261), (8875,512)] (by decide +kernel)
private theorem r25241 : OptReplay.Span certDb 25241 25242 :=
  OptReplay.advanceRup certDb 25241 [(23278,25), (23975,121), (1235,284), (25240,373), (1262,112), (23974,17), (11624,49), (7285,512)] (by decide +kernel)
private theorem r25242 : OptReplay.Span certDb 25242 25243 :=
  OptReplay.advanceRup certDb 25242 [(7232,63), (1216,47), (7309,512)] (by decide +kernel)
private theorem r25243 : OptReplay.Span certDb 25243 25244 :=
  OptReplay.advanceRup certDb 25243 [(438,377), (4903,257), (4687,353), (7449,512)] (by decide +kernel)
private theorem r25244 : OptReplay.Span certDb 25244 25245 :=
  OptReplay.advanceRup certDb 25244 [(7462,264), (19072,368), (19131,272), (502,512)] (by decide +kernel)
private theorem r25245 : OptReplay.Span certDb 25245 25246 :=
  OptReplay.advanceRup certDb 25245 [(23518,333), (595,325), (4568,357), (7506,512)] (by decide +kernel)
private theorem r25246 : OptReplay.Span certDb 25246 25247 :=
  OptReplay.advanceRup certDb 25246 [(21868,507), (103,475), (21382,482), (18160,403), (2008,443), (21383,512)] (by decide +kernel)
private theorem r25247 : OptReplay.Span certDb 25247 25248 :=
  OptReplay.advanceRup certDb 25247 [(6641,91), (1211,59), (6686,35), (1254,476), (7298,66), (20076,493), (1123,107), (1260,512)] (by decide +kernel)
private theorem r25248 : OptReplay.Span certDb 25248 25249 :=
  OptReplay.advanceRup certDb 25248 [(1099,91), (1105,19), (1254,476), (1233,404), (18183,461), (1248,74), (1192,27), (1121,107), (1191,43), (1236,412), (1260,492), (1242,428), (2330,512)] (by decide +kernel)
private theorem r25249 : OptReplay.Span certDb 25249 25250 :=
  OptReplay.advanceRup certDb 25249 [(342,437), (326,445), (22634,501), (1254,476), (7280,74), (29,509), (2778,421), (25175,428), (1239,34), (2330,493), (6590,107), (1260,512)] (by decide +kernel)
private theorem r25250 : OptReplay.Span certDb 25250 25251 :=
  OptReplay.advanceRup certDb 25250 [(417,379), (4375,347), (4387,339), (7512,512)] (by decide +kernel)
private theorem r25251 : OptReplay.Span certDb 25251 25252 :=
  OptReplay.advanceRup certDb 25251 [(1051,47), (19080,7), (6247,39), (7271,512)] (by decide +kernel)
private theorem r25252 : OptReplay.Span certDb 25252 25253 :=
  OptReplay.advanceRup certDb 25252 [(460,375), (3333,383), (4780,351), (7515,512)] (by decide +kernel)
private theorem r25253 : OptReplay.Span certDb 25253 25254 :=
  OptReplay.advanceRup certDb 25253 [(1050,127), (1108,79), (1193,39), (23917,46), (23915,54), (1200,512)] (by decide +kernel)
private theorem r25254 : OptReplay.Span certDb 25254 25255 :=
  OptReplay.advanceRup certDb 25254 [(19417,368), (4151,512)] (by decide +kernel)
private theorem r25255 : OptReplay.Span certDb 25255 25256 :=
  OptReplay.advanceRup certDb 25255 [(111,403), (25127,482), (21383,410), (2014,512)] (by decide +kernel)
private theorem r25256 : OptReplay.Span certDb 25256 25257 :=
  OptReplay.advanceRup certDb 25256 [(3315,343), (3285,359), (7328,86), (7336,102), (20463,512)] (by decide +kernel)
private theorem r25257 : OptReplay.Span certDb 25257 25258 :=
  OptReplay.advanceRup certDb 25257 [(1096,35), (1254,476), (20412,107), (7298,66), (20076,493), (1260,512)] (by decide +kernel)
private theorem r25258 : OptReplay.Span certDb 25258 25259 :=
  OptReplay.advanceRup certDb 25258 [(24256,475), (23491,459), (7541,512)] (by decide +kernel)
private theorem r25259 : OptReplay.Span certDb 25259 25260 :=
  OptReplay.advanceRup certDb 25259 [(23575,461), (24187,509), (24597,477), (8892,436), (323,413), (2319,397), (7543,512)] (by decide +kernel)
private theorem r25260 : OptReplay.Span certDb 25260 25261 :=
  OptReplay.advanceRup certDb 25260 [(296,433), (23297,496), (3094,425), (19137,512)] (by decide +kernel)
private theorem r25261 : OptReplay.Span certDb 25261 25262 :=
  OptReplay.advanceRup certDb 25261 [(682,327), (635,343), (23540,375), (22132,367), (555,359), (22527,335), (7507,512)] (by decide +kernel)
private theorem r25262 : OptReplay.Span certDb 25262 25263 :=
  OptReplay.advanceRup certDb 25262 [(4522,359), (4943,287), (7459,512)] (by decide +kernel)
private theorem r25263 : OptReplay.Span certDb 25263 25264 :=
  OptReplay.advanceRup certDb 25263 [(3824,327), (23540,287), (3778,359), (7459,512)] (by decide +kernel)
private theorem r25264 : OptReplay.Span certDb 25264 25265 :=
  OptReplay.advanceRup certDb 25264 [(22879,24), (22878,512)] (by decide +kernel)
private theorem r25265 : OptReplay.Span certDb 25265 25266 :=
  OptReplay.advanceRup certDb 25265 [(12479,25), (12450,57), (12481,17), (12464,49), (7285,512)] (by decide +kernel)
private theorem r25266 : OptReplay.Span certDb 25266 25267 :=
  OptReplay.advanceRup certDb 25266 [(698,319), (5203,327), (13973,512)] (by decide +kernel)
private theorem r25267 : OptReplay.Span certDb 25267 25268 :=
  OptReplay.advanceRup certDb 25267 [(19198,56), (13290,9), (11640,113), (7276,512)] (by decide +kernel)
private theorem r25268 : OptReplay.Span certDb 25268 25269 :=
  OptReplay.advanceRup certDb 25268 [(502,273), (491,361), (1232,276), (1259,364), (4338,512)] (by decide +kernel)
private theorem r25269 : OptReplay.Span certDb 25269 25270 :=
  OptReplay.advanceRup certDb 25269 [(399,381), (521,317), (19927,261), (7456,284), (24546,292), (5130,512)] (by decide +kernel)
private theorem r25270 : OptReplay.Span certDb 25270 25271 :=
  OptReplay.advanceRup certDb 25270 [(22518,459), (23507,461), (1248,512)] (by decide +kernel)
private theorem r25271 : OptReplay.Span certDb 25271 25272 :=
  OptReplay.advanceRup certDb 25271 [(25270,500), (93,437), (1941,413), (94,405), (7548,512)] (by decide +kernel)
private theorem r25272 : OptReplay.Span certDb 25272 25273 :=
  OptReplay.advanceRup certDb 25272 [(18244,483), (23491,499), (21384,512)] (by decide +kernel)
private theorem r25273 : OptReplay.Span certDb 25273 25274 :=
  OptReplay.advanceRup certDb 25273 [(1245,442), (20126,485), (1257,482), (20086,411), (23355,500), (23079,493), (1260,490), (156,403), (23512,466), (20125,512)] (by decide +kernel)
private theorem r25274 : OptReplay.Span certDb 25274 25275 :=
  OptReplay.advanceRup certDb 25274 [(7280,90), (20047,512)] (by decide +kernel)
private theorem r25275 : OptReplay.Span certDb 25275 25276 :=
  OptReplay.advanceRup certDb 25275 [(7307,122), (20047,10), (6426,19), (23246,99), (20159,67), (7320,512)] (by decide +kernel)
private theorem r25276 : OptReplay.Span certDb 25276 25277 :=
  OptReplay.advanceRup certDb 25276 [(25275,91), (7307,122), (20159,67), (7298,34), (7320,98), (6412,512)] (by decide +kernel)
private theorem r25277 : OptReplay.Span certDb 25277 25278 :=
  OptReplay.advanceRup certDb 25277 [(7307,122), (25275,91), (25276,11), (7280,26), (1067,99), (1077,3), (7320,66), (7268,34), (6455,512)] (by decide +kernel)
private theorem r25278 : OptReplay.Span certDb 25278 25279 :=
  OptReplay.advanceRup certDb 25278 [(25277,490), (7307,122), (6440,83), (6472,27), (23545,115), (7226,19), (18265,419), (20126,461), (21384,498), (1248,458), (24647,512)] (by decide +kernel)
private theorem r25279 : OptReplay.Span certDb 25279 25280 :=
  OptReplay.advanceRup certDb 25279 [(553,311), (20477,335), (4551,303), (7496,512)] (by decide +kernel)
private theorem r25280 : OptReplay.Span certDb 25280 25281 :=
  OptReplay.advanceRup certDb 25280 [(382,383), (547,327), (586,351), (21488,295), (7487,512)] (by decide +kernel)
private theorem r25281 : OptReplay.Span certDb 25281 25282 :=
  OptReplay.advanceRup certDb 25281 [(24136,261), (24327,301), (7454,512)] (by decide +kernel)
private theorem r25282 : OptReplay.Span certDb 25282 25283 :=
  OptReplay.advanceRup certDb 25282 [(23369,405), (7533,452), (24098,485), (3013,413), (7534,512)] (by decide +kernel)
private theorem r25283 : OptReplay.Span certDb 25283 25284 :=
  OptReplay.advanceRup certDb 25283 [(402,341), (23633,269), (395,373), (398,365), (24327,301), (7466,276), (18300,512)] (by decide +kernel)
private theorem r25284 : OptReplay.Span certDb 25284 25285 :=
  OptReplay.advanceRup certDb 25284 [(602,285), (17136,365), (705,301), (23514,309), (18300,277), (24442,512)] (by decide +kernel)
private theorem r25285 : OptReplay.Span certDb 25285 25286 :=
  OptReplay.advanceRup certDb 25285 [(1306,495), (1393,391), (21736,471), (7453,260), (7513,340), (4796,512)] (by decide +kernel)
private theorem r25286 : OptReplay.Span certDb 25286 25287 :=
  OptReplay.advanceRup certDb 25286 [(210,455), (2,503), (7536,390), (18302,512)] (by decide +kernel)
private theorem r25287 : OptReplay.Span certDb 25287 25288 :=
  OptReplay.advanceRup certDb 25287 [(15,415), (24120,407), (24121,512)] (by decide +kernel)
private theorem r25288 : OptReplay.Span certDb 25288 25289 :=
  OptReplay.advanceRup certDb 25288 [(398,365), (3465,309), (3470,269), (7521,494), (7499,438), (7465,398), (24513,512)] (by decide +kernel)
private theorem r25289 : OptReplay.Span certDb 25289 25290 :=
  OptReplay.advanceRup certDb 25289 [(1826,503), (23582,512)] (by decide +kernel)
private theorem r25290 : OptReplay.Span certDb 25290 25291 :=
  OptReplay.advanceRup certDb 25290 [(25282,461), (24323,477), (23650,501), (7572,512)] (by decide +kernel)
private theorem r25291 : OptReplay.Span certDb 25291 25292 :=
  OptReplay.advanceRup certDb 25291 [(3165,405), (3114,453), (7533,512)] (by decide +kernel)
private theorem r25292 : OptReplay.Span certDb 25292 25293 :=
  OptReplay.advanceRup certDb 25292 [(3166,405), (1924,501), (24511,512)] (by decide +kernel)
private theorem r25293 : OptReplay.Span certDb 25293 25294 :=
  OptReplay.advanceRup certDb 25293 [(5322,289), (726,305), (4728,353), (4160,369), (7479,512)] (by decide +kernel)
private theorem r25294 : OptReplay.Span certDb 25294 25295 :=
  OptReplay.advanceRup certDb 25294 [(3538,355), (3581,283), (21388,512)] (by decide +kernel)
private theorem r25295 : OptReplay.Span certDb 25295 25296 :=
  OptReplay.advanceRup certDb 25295 [(2950,457), (2967,441), (2970,433), (7508,330), (7500,314), (21379,306), (3590,512)] (by decide +kernel)
private theorem r25296 : OptReplay.Span certDb 25296 25297 :=
  OptReplay.advanceRup certDb 25296 [(3554,267), (20431,322), (24878,512)] (by decide +kernel)
private theorem r25297 : OptReplay.Span certDb 25297 25298 :=
  OptReplay.advanceRup certDb 25297 [(424,259), (423,299), (7450,512)] (by decide +kernel)
private theorem r25298 : OptReplay.Span certDb 25298 25299 :=
  OptReplay.advanceRup certDb 25298 [(414,371), (24177,290), (3582,267), (3508,363), (4852,275), (7463,512)] (by decide +kernel)
private theorem r25299 : OptReplay.Span certDb 25299 25300 :=
  OptReplay.advanceRup certDb 25299 [(3216,383), (3808,343), (13990,512)] (by decide +kernel)
private theorem r25300 : OptReplay.Span certDb 25300 25301 :=
  OptReplay.advanceRup certDb 25300 [(9121,113), (17755,97), (10254,49), (10265,33), (7294,512)] (by decide +kernel)
private theorem r25301 : OptReplay.Span certDb 25301 25302 :=
  OptReplay.advanceRup certDb 25301 [(25132,445), (222,453), (24221,501), (20391,499), (1263,512)] (by decide +kernel)
private theorem r25302 : OptReplay.Span certDb 25302 25303 :=
  OptReplay.advanceRup certDb 25302 [(24901,492), (20274,468), (1878,453), (93,437), (24933,512)] (by decide +kernel)
private theorem r25303 : OptReplay.Span certDb 25303 25304 :=
  OptReplay.advanceRup certDb 25303 [(21384,482), (1263,500), (89,485), (25302,444), (1410,509), (1961,405), (1960,413), (1881,493), (19952,397), (24349,469), (1236,410), (1260,490), (8903,474), (2337,512)] (by decide +kernel)
private theorem r25304 : OptReplay.Span certDb 25304 25305 :=
  OptReplay.advanceRup certDb 25304 [(24257,90), (1105,115), (89,485), (21284,509), (1961,405), (1960,413), (1881,493), (19952,397), (24349,469), (7534,388), (23503,437), (305,453), (25147,512)] (by decide +kernel)
private theorem r25305 : OptReplay.Span certDb 25305 25306 :=
  OptReplay.advanceRup certDb 25305 [(1260,490), (99,483), (24647,459), (8900,452), (1248,460), (17708,512)] (by decide +kernel)
private theorem r25306 : OptReplay.Span certDb 25306 25307 :=
  OptReplay.advanceRup certDb 25306 [(1105,115), (1227,27), (24257,90), (7049,67), (6426,123), (7061,51), (22115,3), (7270,98), (6942,75), (7032,83), (6771,107), (1239,420), (25303,498), (25301,477), (1245,444), (25304,501), (25305,492), (23575,461), (2321,389), (24358,509), (25290,468), (1248,458), (24647,491), (19984,467), (23109,475), (23580,507), (16485,512)] (by decide +kernel)
private theorem r25307 : OptReplay.Span certDb 25307 25308 :=
  OptReplay.advanceRup certDb 25307 [(1105,115), (22115,3), (1227,27), (24257,90), (6426,123), (7270,98), (6942,75), (7049,67), (7061,51), (7032,83), (6771,107), (1239,420), (25303,498), (25306,442), (23491,459), (1248,460), (139,453), (24935,444), (25304,501), (23575,512)] (by decide +kernel)
private theorem r25308 : OptReplay.Span certDb 25308 25309 :=
  OptReplay.advanceRup certDb 25308 [(24257,90), (1105,115), (22115,3), (1227,27), (6426,123), (7270,98), (6771,107), (6942,75), (7049,67), (7061,51), (7032,83), (1239,420), (25303,498), (25306,442), (23491,459), (22942,403), (22389,507), (25307,493), (1260,490), (99,483), (23512,466), (20426,426), (21382,410), (2937,512)] (by decide +kernel)
private theorem r25309 : OptReplay.Span certDb 25309 25310 :=
  OptReplay.advanceRup certDb 25309 [(102,483), (100,403), (24647,459), (1992,427), (1248,460), (20426,443), (1245,444), (24907,501), (25305,492), (23575,512)] (by decide +kernel)
private theorem r25310 : OptReplay.Span certDb 25310 25311 :=
  OptReplay.advanceRup certDb 25310 [(24257,90), (1105,115), (22115,3), (1227,27), (6426,123), (7270,98), (6771,107), (7061,51), (7049,67), (6942,75), (25308,418), (25309,491), (1260,492), (7032,83), (7306,42), (1245,444), (22950,467), (25304,501), (1251,468), (23575,461), (22342,459), (1248,512)] (by decide +kernel)
private theorem r25311 : OptReplay.Span certDb 25311 25312 :=
  OptReplay.advanceRup certDb 25311 [(24882,506), (1539,512)] (by decide +kernel)
private theorem r25312 : OptReplay.Span certDb 25312 25313 :=
  OptReplay.advanceRup certDb 25312 [(22616,477), (86,405), (85,485), (1882,413), (23830,437), (24463,512)] (by decide +kernel)
private theorem r25313 : OptReplay.Span certDb 25313 25314 :=
  OptReplay.advanceRup certDb 25313 [(25308,418), (24257,90), (7032,83), (7061,51), (1105,115), (22115,3), (1227,27), (6426,123), (7270,98), (6942,75), (7306,42), (6771,107), (7049,67), (102,483), (25311,443), (1245,444), (25310,421), (22343,469), (22347,500), (1251,466), (21284,509), (22950,490), (19984,459), (100,403), (1248,460), (25282,388), (25088,429), (25312,493), (8900,452), (1954,437), (3013,413), (8885,512)] (by decide +kernel)
private theorem r25314 : OptReplay.Span certDb 25314 25315 :=
  OptReplay.advanceRup certDb 25314 [(21299,485), (24648,474), (2336,483), (8900,452), (1952,437), (3013,413), (8885,512)] (by decide +kernel)
private theorem r25315 : OptReplay.Span certDb 25315 25316 :=
  OptReplay.advanceRup certDb 25315 [(7306,42), (22389,507), (1248,460), (25314,402), (2350,483), (8900,452), (21382,410), (1405,509), (258,469), (23085,512)] (by decide +kernel)
private theorem r25316 : OptReplay.Span certDb 25316 25317 :=
  OptReplay.advanceRup certDb 25316 [(22607,469), (19967,467), (1251,512)] (by decide +kernel)
private theorem r25317 : OptReplay.Span certDb 25317 25318 :=
  OptReplay.advanceRup certDb 25317 [(2360,475), (20040,437), (25316,403), (20042,397), (24648,484), (8885,412), (20414,512)] (by decide +kernel)
private theorem r25318 : OptReplay.Span certDb 25318 25319 :=
  OptReplay.advanceRup certDb 25318 [(1245,444), (1263,500), (7306,42), (25317,459), (1248,460), (25315,492), (22616,477), (1881,421), (142,453), (24358,509), (1882,413), (23830,437), (23424,388), (1236,410), (24334,469), (8885,402), (1886,429), (24458,512)] (by decide +kernel)
private theorem r25319 : OptReplay.Span certDb 25319 25320 :=
  OptReplay.advanceRup certDb 25319 [(1263,500), (1245,444), (25318,491), (1260,492), (1881,421), (142,453), (24358,509), (1882,413), (23650,460), (1880,437), (17093,477), (23424,388), (1236,410), (24334,469), (8885,402), (1886,429), (24458,512)] (by decide +kernel)
private theorem r25320 : OptReplay.Span certDb 25320 25321 :=
  OptReplay.advanceRup certDb 25320 [(3173,395), (332,403), (7540,512)] (by decide +kernel)
private theorem r25321 : OptReplay.Span certDb 25321 25322 :=
  OptReplay.advanceRup certDb 25321 [(1248,458), (19933,402), (22677,512)] (by decide +kernel)
private theorem r25322 : OptReplay.Span certDb 25322 25323 :=
  OptReplay.advanceRup certDb 25322 [(234,475), (1105,115), (22115,3), (1227,27), (1882,445), (1884,437), (1868,477), (23079,461), (1254,90), (6426,123), (7061,51), (25321,74), (7270,98), (6942,512)] (by decide +kernel)
private theorem r25323 : OptReplay.Span certDb 25323 25324 :=
  OptReplay.advanceRup certDb 25323 [(24223,34), (7132,512)] (by decide +kernel)
private theorem r25324 : OptReplay.Span certDb 25324 25325 :=
  OptReplay.advanceRup certDb 25324 [(1123,67), (1126,43), (1121,75), (20452,51), (7306,82), (19588,91), (25323,512)] (by decide +kernel)
private theorem r25325 : OptReplay.Span certDb 25325 25326 :=
  OptReplay.advanceRup certDb 25325 [(25311,499), (1105,115), (1263,500), (25324,107), (25150,59), (24257,34), (24249,43), (25323,83), (7226,67), (6968,99), (7258,51), (18224,512)] (by decide +kernel)
private theorem r25326 : OptReplay.Span certDb 25326 25327 :=
  OptReplay.advanceRup certDb 25326 [(25311,499), (234,475), (1260,490), (2342,483), (2377,459), (1248,460), (8900,452), (258,469), (8903,508), (1401,437), (1407,405), (24839,429), (1406,421), (1405,445), (1408,389), (7532,396), (7548,412), (23614,512)] (by decide +kernel)
private theorem r25327 : OptReplay.Span certDb 25327 25328 :=
  OptReplay.advanceRup certDb 25327 [(25311,499), (234,475), (1105,115), (1227,27), (25324,107), (1263,500), (25325,90), (1165,35), (7032,83), (6426,123), (7061,51), (7049,67), (7297,98), (6942,75), (25326,492), (86,405), (25322,413), (1236,410), (332,403), (25320,490), (19933,459), (22616,477), (1248,460), (139,453), (23079,444), (24905,388), (24358,509), (1873,469), (24045,512)] (by decide +kernel)
private theorem r25328 : OptReplay.Span certDb 25328 25329 :=
  OptReplay.advanceRup certDb 25328 [(124,497), (337,441), (345,433), (7546,400), (2974,465), (1752,505), (7570,512)] (by decide +kernel)
private theorem r25329 : OptReplay.Span certDb 25329 25330 :=
  OptReplay.advanceRup certDb 25329 [(20463,103), (1175,23), (1171,71), (17143,55), (7321,78), (7288,30), (7073,512)] (by decide +kernel)
private theorem r25330 : OptReplay.Span certDb 25330 25331 :=
  OptReplay.advanceRup certDb 25330 [(4252,367), (22135,512)] (by decide +kernel)
private theorem r25331 : OptReplay.Span certDb 25331 25332 :=
  OptReplay.advanceRup certDb 25331 [(7280,90), (7066,3), (23911,99), (20048,123), (7270,512)] (by decide +kernel)
private theorem r25332 : OptReplay.Span certDb 25332 25333 :=
  OptReplay.advanceRup certDb 25332 [(23565,115), (7297,512)] (by decide +kernel)
private theorem r25333 : OptReplay.Span certDb 25333 25334 :=
  OptReplay.advanceRup certDb 25333 [(628,343), (5095,279), (5097,263), (7458,512)] (by decide +kernel)
private theorem r25334 : OptReplay.Span certDb 25334 25335 :=
  OptReplay.advanceRup certDb 25334 [(20463,103), (17282,118), (22384,512)] (by decide +kernel)
private theorem r25335 : OptReplay.Span certDb 25335 25336 :=
  OptReplay.advanceRup certDb 25335 [(94,405), (93,437), (87,397), (85,485), (1873,389), (7534,412), (24325,420), (1882,445), (1950,461), (1245,442), (22677,403), (25321,419), (21392,410), (21384,482), (20086,512)] (by decide +kernel)
private theorem r25336 : OptReplay.Span certDb 25336 25337 :=
  OptReplay.advanceRup certDb 25336 [(1245,442), (7563,428), (20273,421), (156,403), (260,461), (1239,418), (19933,459), (1248,512)] (by decide +kernel)
private theorem r25337 : OptReplay.Span certDb 25337 25338 :=
  OptReplay.advanceRup certDb 25337 [(94,405), (1941,389), (224,477), (1905,485), (24642,453), (7568,460), (24905,512)] (by decide +kernel)
private theorem r25338 : OptReplay.Span certDb 25338 25339 :=
  OptReplay.advanceRup certDb 25338 [(2,503), (24341,399), (1292,495), (7544,512)] (by decide +kernel)
private theorem r25339 : OptReplay.Span certDb 25339 25340 :=
  OptReplay.advanceRup certDb 25339 [(215,415), (2717,447), (2723,439), (7549,512)] (by decide +kernel)
private theorem r25340 : OptReplay.Span certDb 25340 25341 :=
  OptReplay.advanceRup certDb 25340 [(473,373), (5269,317), (730,301), (24638,365), (7495,512)] (by decide +kernel)
private theorem r25341 : OptReplay.Span certDb 25341 25342 :=
  OptReplay.advanceRup certDb 25341 [(23583,391), (20201,471), (14090,512)] (by decide +kernel)
private theorem r25342 : OptReplay.Span certDb 25342 25343 :=
  OptReplay.advanceRup certDb 25342 [(21378,256), (658,321), (662,273), (14087,512)] (by decide +kernel)
private theorem r25343 : OptReplay.Span certDb 25343 25344 :=
  OptReplay.advanceRup certDb 25343 [(10836,73), (10863,65), (10507,97), (10157,105), (7318,512)] (by decide +kernel)
private theorem r25344 : OptReplay.Span certDb 25344 25345 :=
  OptReplay.advanceRup certDb 25344 [(491,361), (4108,353), (4156,313), (496,345), (1259,104), (1256,96), (1244,56), (1253,88), (18566,512)] (by decide +kernel)
private theorem r25345 : OptReplay.Span certDb 25345 25346 :=
  OptReplay.advanceRup certDb 25345 [(276,425), (2639,417), (7526,512)] (by decide +kernel)
private theorem r25346 : OptReplay.Span certDb 25346 25347 :=
  OptReplay.advanceRup certDb 25346 [(23278,41), (23880,121), (21761,1), (23930,57), (23285,33), (7304,104), (7264,8), (12419,512)] (by decide +kernel)
private theorem r25347 : OptReplay.Span certDb 25347 25348 :=
  OptReplay.advanceRup certDb 25347 [(24790,345), (578,321), (4117,369), (18297,377), (7511,512)] (by decide +kernel)
private theorem r25348 : OptReplay.Span certDb 25348 25349 :=
  OptReplay.advanceRup certDb 25348 [(25347,353), (24653,273), (742,289), (738,297), (754,281), (5181,329), (4158,369), (5246,313), (24678,113), (1262,512)] (by decide +kernel)
private theorem r25349 : OptReplay.Span certDb 25349 25350 :=
  OptReplay.advanceRup certDb 25349 [(730,269), (20247,349), (7467,332), (5110,325), (18576,341), (705,317), (19927,261), (7455,276), (3937,373), (25269,365), (24790,345), (754,281), (738,297), (742,289), (24653,273), (1253,88), (1235,24), (25348,321), (7480,312), (4495,361), (1259,104), (18569,57), (19466,113), (25206,64), (8879,8), (23306,512)] (by decide +kernel)
private theorem r25350 : OptReplay.Span certDb 25350 25351 :=
  OptReplay.advanceRup certDb 25350 [(7448,272), (546,361), (502,369), (1259,104), (7503,328), (1262,112), (678,281), (5187,313), (1235,24), (1244,56), (25223,512)] (by decide +kernel)
private theorem r25351 : OptReplay.Span certDb 25351 25352 :=
  OptReplay.advanceRup certDb 25351 [(20224,89), (25223,105), (1253,344), (1259,360), (4460,512)] (by decide +kernel)
private theorem r25352 : OptReplay.Span certDb 25352 25353 :=
  OptReplay.advanceRup certDb 25352 [(25226,345), (434,361), (1253,88), (1259,104), (19466,512)] (by decide +kernel)
private theorem r25353 : OptReplay.Span certDb 25353 25354 :=
  OptReplay.advanceRup certDb 25353 [(25344,369), (1262,112), (25351,57), (1244,312), (25352,377), (621,345), (7511,512)] (by decide +kernel)
private theorem r25354 : OptReplay.Span certDb 25354 25355 :=
  OptReplay.advanceRup certDb 25354 [(4163,369), (715,305), (7479,512)] (by decide +kernel)
private theorem r25355 : OptReplay.Span certDb 25355 25356 :=
  OptReplay.advanceRup certDb 25355 [(19245,0), (10997,512)] (by decide +kernel)
private theorem r25356 : OptReplay.Span certDb 25356 25357 :=
  OptReplay.advanceRup certDb 25356 [(730,269), (20247,349), (7467,332), (5110,325), (18576,341), (705,317), (19927,261), (7455,276), (3937,373), (7514,380), (3472,309), (25269,365), (1256,96), (25349,257), (25350,320), (25353,25), (1235,280), (4489,361), (5252,289), (626,345), (1259,104), (1253,88), (25354,313), (1244,56), (25355,113), (1262,368), (502,273), (8884,48), (8879,8), (12440,512)] (by decide +kernel)
private theorem r25357 : OptReplay.Span certDb 25357 25358 :=
  OptReplay.advanceRup certDb 25357 [(25347,257), (4108,321), (502,273), (7448,512)] (by decide +kernel)
private theorem r25358 : OptReplay.Span certDb 25358 25359 :=
  OptReplay.advanceRup certDb 25358 [(25357,369), (4735,305), (546,361), (4742,289), (3684,377), (4718,329), (7489,296), (1259,104), (7511,344), (4739,281), (4924,313), (1235,24), (1244,56), (25223,97), (19299,89), (8891,48), (8878,8), (11429,512)] (by decide +kernel)
private theorem r25359 : OptReplay.Span certDb 25359 25360 :=
  OptReplay.advanceRup certDb 25359 [(20247,349), (730,269), (705,317), (18576,341), (7467,332), (5110,325), (3937,373), (19927,261), (25269,365), (7514,380), (7455,276), (3472,309), (25356,352), (25347,257), (25357,369), (1262,112), (25358,273), (7448,320), (574,329), (4695,345), (4725,297), (19876,281), (1253,88), (7511,376), (7489,304), (1235,24), (3676,313), (433,361), (1244,56), (1259,104), (19299,512)] (by decide +kernel)
private theorem r25360 : OptReplay.Span certDb 25360 25361 :=
  OptReplay.advanceRup certDb 25360 [(25357,369), (574,329), (4695,345), (4726,273), (4725,297), (1247,72), (1253,88), (7511,376), (1232,16), (7489,304), (3676,313), (19040,120), (23982,57), (1244,512)] (by decide +kernel)
private theorem r25361 : OptReplay.Span certDb 25361 25362 :=
  OptReplay.advanceRup certDb 25361 [(9365,33), (9367,1), (9366,9), (9364,41), (7264,512)] (by decide +kernel)
private theorem r25362 : OptReplay.Span certDb 25362 25363 :=
  OptReplay.advanceRup certDb 25362 [(25361,121), (19040,17), (12001,41), (20245,512)] (by decide +kernel)
private theorem r25363 : OptReplay.Span certDb 25363 25364 :=
  OptReplay.advanceRup certDb 25363 [(23976,97), (25361,121), (25362,25), (7266,0), (11205,105), (12000,49), (1259,364), (8891,308), (4333,512)] (by decide +kernel)
private theorem r25364 : OptReplay.Span certDb 25364 25365 :=
  OptReplay.advanceRup certDb 25364 [(22547,17), (19097,41), (12407,33), (12408,9), (7264,512)] (by decide +kernel)
private theorem r25365 : OptReplay.Span certDb 25365 25366 :=
  OptReplay.advanceRup certDb 25365 [(25364,97), (8891,48), (19309,9), (24021,33), (7264,40), (22128,121), (23307,25), (7266,512)] (by decide +kernel)
private theorem r25366 : OptReplay.Span certDb 25366 25367 :=
  OptReplay.advanceRup certDb 25366 [(25365,0), (21761,97), (12806,49), (8891,512)] (by decide +kernel)
private theorem r25367 : OptReplay.Span certDb 25367 25368 :=
  OptReplay.advanceRup certDb 25367 [(621,321), (4926,273), (7448,512)] (by decide +kernel)
private theorem r25368 : OptReplay.Span certDb 25368 25369 :=
  OptReplay.advanceRup certDb 25368 [(1256,96), (25359,284), (5130,333), (5320,277), (20247,349), (705,317), (3627,369), (3731,257), (25367,345), (444,281), (3730,273), (3719,329), (443,297), (3728,289), (434,361), (1253,88), (1232,16), (7448,320), (1247,72), (21761,1), (23981,57), (22740,65), (25346,25), (25241,41), (25239,32), (8896,324), (19010,105), (4321,365), (1259,512)] (by decide +kernel)
private theorem r25369 : OptReplay.Span certDb 25369 25370 :=
  OptReplay.advanceRup certDb 25369 [(21761,1), (23976,113), (23981,17), (25364,105), (1232,272), (1259,360), (546,512)] (by decide +kernel)
private theorem r25370 : OptReplay.Span certDb 25370 25371 :=
  OptReplay.advanceRup certDb 25370 [(12438,41), (12440,9), (12441,1), (12439,33), (7264,512)] (by decide +kernel)
private theorem r25371 : OptReplay.Span certDb 25371 25372 :=
  OptReplay.advanceRup certDb 25371 [(25369,73), (1247,328), (677,297), (540,361), (8890,48), (1259,104), (25370,512)] (by decide +kernel)
private theorem r25372 : OptReplay.Span certDb 25372 25373 :=
  OptReplay.advanceRup certDb 25372 [(1256,96), (1253,344), (626,281), (625,289), (3696,273), (24160,329), (24794,368), (496,512)] (by decide +kernel)
private theorem r25373 : OptReplay.Span certDb 25373 25374 :=
  OptReplay.advanceRup certDb 25373 [(7466,372), (25371,308), (471,512)] (by decide +kernel)
private theorem r25374 : OptReplay.Span certDb 25374 25375 :=
  OptReplay.advanceRup certDb 25374 [(21761,1), (23976,113), (23981,17), (25364,105), (1262,368), (25268,512)] (by decide +kernel)
private theorem r25375 : OptReplay.Span certDb 25375 25376 :=
  OptReplay.advanceRup certDb 25375 [(11637,41), (21959,33), (11639,9), (11640,1), (7264,512)] (by decide +kernel)
private theorem r25376 : OptReplay.Span certDb 25376 25377 :=
  OptReplay.advanceRup certDb 25376 [(1256,96), (25359,284), (5130,333), (5320,277), (20247,349), (730,269), (705,317), (25368,313), (1244,56), (25372,88), (25373,364), (3873,373), (4333,309), (25374,73), (1247,328), (677,297), (3620,369), (8890,48), (1262,112), (25375,512)] (by decide +kernel)
private theorem r25377 : OptReplay.Span certDb 25377 25378 :=
  OptReplay.advanceRup certDb 25377 [(25376,377), (1256,96), (25359,284), (5130,333), (5320,277), (730,269), (25373,364), (4321,325), (3873,373), (4333,309), (25374,73), (1247,328), (677,297), (540,361), (7490,312), (8890,48), (5170,321), (5187,273), (25370,105), (25375,113), (16481,64), (8879,8), (13261,512)] (by decide +kernel)
private theorem r25378 : OptReplay.Span certDb 25378 25379 :=
  OptReplay.advanceRup certDb 25378 [(24790,257), (626,281), (7449,512)] (by decide +kernel)
private theorem r25379 : OptReplay.Span certDb 25379 25380 :=
  OptReplay.advanceRup certDb 25379 [(705,317), (19447,105), (1259,364), (19441,40), (4321,325), (19252,65), (8896,512)] (by decide +kernel)
private theorem r25380 : OptReplay.Span certDb 25380 25381 :=
  OptReplay.advanceRup certDb 25380 [(5130,333), (5320,277), (730,269), (705,317), (4321,325), (3873,373), (4333,309), (8896,64), (8879,8), (16466,24), (8890,72), (24002,512)] (by decide +kernel)
private theorem r25381 : OptReplay.Span certDb 25381 25382 :=
  OptReplay.advanceRup certDb 25381 [(5320,277), (1232,16), (730,269), (705,317), (25379,49), (25380,365), (7466,372), (1259,104), (471,309), (18549,25), (16466,512)] (by decide +kernel)
private theorem r25382 : OptReplay.Span certDb 25382 25383 :=
  OptReplay.advanceRup certDb 25382 [(25359,284), (5130,333), (5320,277), (20247,349), (705,317), (1256,96), (25376,377), (25378,345), (1253,88), (7511,368), (25377,57), (491,361), (502,273), (1244,312), (1232,16), (4156,321), (4163,281), (4159,305), (7448,256), (738,297), (742,289), (25381,112), (20437,105), (24010,121), (1259,364), (19040,73), (7304,40), (4321,325), (16481,64), (11636,512)] (by decide +kernel)
private theorem r25383 : OptReplay.Span certDb 25383 25384 :=
  OptReplay.advanceRup certDb 25383 [(25382,352), (25357,369), (25347,257), (25359,284), (5130,333), (705,317), (625,289), (4695,321), (4432,361), (25367,313), (7448,272), (1244,56), (4718,329), (1247,72), (25363,113), (1262,372), (3873,365), (471,309), (1259,104), (25366,512)] (by decide +kernel)
private theorem r25384 : OptReplay.Span certDb 25384 25385 :=
  OptReplay.advanceRup certDb 25384 [(25382,352), (25357,369), (25347,257), (25359,284), (5130,333), (5320,277), (20247,349), (705,317), (25383,345), (7511,376), (433,361), (3683,289), (3684,273), (3672,329), (7448,320), (1247,72), (25360,113), (3673,313), (1262,372), (1244,56), (3873,365), (471,309), (1259,104), (25366,512)] (by decide +kernel)
private theorem r25385 : OptReplay.Span certDb 25385 25386 :=
  OptReplay.advanceRup certDb 25385 [(23556,15), (1053,127), (24880,63), (6712,111), (7309,512)] (by decide +kernel)
private theorem r25386 : OptReplay.Span certDb 25386 25387 :=
  OptReplay.advanceRup certDb 25386 [(372,399), (364,415), (7545,512)] (by decide +kernel)
private theorem r25387 : OptReplay.Span certDb 25387 25388 :=
  OptReplay.advanceRup certDb 25387 [(7061,91), (7258,35), (24257,512)] (by decide +kernel)
private theorem r25388 : OptReplay.Span certDb 25388 25389 :=
  OptReplay.advanceRup certDb 25388 [(392,383), (25261,512)] (by decide +kernel)
private theorem r25389 : OptReplay.Span certDb 25389 25390 :=
  OptReplay.advanceRup certDb 25389 [(99,491), (23351,410), (20086,444), (20110,477), (1260,492), (20114,512)] (by decide +kernel)
private theorem r25390 : OptReplay.Span certDb 25390 25391 :=
  OptReplay.advanceRup certDb 25390 [(1257,484), (25278,512)] (by decide +kernel)
private theorem r25391 : OptReplay.Span certDb 25391 25392 :=
  OptReplay.advanceRup certDb 25391 [(1233,404), (25389,499), (1263,500), (86,493), (94,469), (1260,490), (1251,466), (148,459), (20125,461), (1248,512)] (by decide +kernel)
private theorem r25392 : OptReplay.Span certDb 25392 25393 :=
  OptReplay.advanceRup certDb 25392 [(1260,490), (148,459), (2352,411), (2340,467), (156,443), (1248,460), (1236,412), (1251,468), (1245,444), (260,429), (290,397), (24943,512)] (by decide +kernel)
private theorem r25393 : OptReplay.Span certDb 25393 25394 :=
  OptReplay.advanceRup certDb 25393 [(99,499), (2352,411), (156,443), (1263,500), (1236,412), (1245,444), (1882,512)] (by decide +kernel)
private theorem r25394 : OptReplay.Span certDb 25394 25395 :=
  OptReplay.advanceRup certDb 25394 [(25391,402), (1245,442), (25273,461), (2608,459), (1248,512)] (by decide +kernel)
private theorem r25395 : OptReplay.Span certDb 25395 25396 :=
  OptReplay.advanceRup certDb 25395 [(1165,91), (6845,107), (7123,83), (1141,99), (23652,75), (1102,115), (1214,43), (7269,66), (20399,59), (25390,482), (25391,402), (25392,492), (25394,444), (23136,477), (24640,461), (1254,474), (1248,458), (23650,501), (2016,499), (1263,512)] (by decide +kernel)
private theorem r25396 : OptReplay.Span certDb 25396 25397 :=
  OptReplay.advanceRup certDb 25396 [(24358,509), (325,421), (23508,469), (25290,388), (1886,501), (25292,477), (7572,512)] (by decide +kernel)
private theorem r25397 : OptReplay.Span certDb 25397 25398 :=
  OptReplay.advanceRup certDb 25397 [(23079,501), (1263,498), (2013,411), (1236,412), (1436,509), (288,437), (24142,476), (17093,512)] (by decide +kernel)
private theorem r25398 : OptReplay.Span certDb 25398 25399 :=
  OptReplay.advanceRup certDb 25398 [(19080,7), (20405,79), (24039,118), (7271,46), (7282,94), (6529,512)] (by decide +kernel)
private theorem r25399 : OptReplay.Span certDb 25399 25400 :=
  OptReplay.advanceRup certDb 25399 [(23496,363), (7463,370), (413,347), (3481,331), (7464,512)] (by decide +kernel)
private theorem r25400 : OptReplay.Span certDb 25400 25401 :=
  OptReplay.advanceRup certDb 25400 [(1245,442), (20086,411), (2617,419), (2608,459), (1236,412), (23355,500), (1239,420), (1248,460), (1950,512)] (by decide +kernel)
private theorem r25401 : OptReplay.Span certDb 25401 25402 :=
  OptReplay.advanceRup certDb 25401 [(25392,492), (25400,444), (23136,477), (1254,474), (22102,411), (1236,412), (1882,501), (1263,498), (23575,461), (2016,459), (1248,512)] (by decide +kernel)
private theorem r25402 : OptReplay.Span certDb 25402 25403 :=
  OptReplay.advanceRup certDb 25402 [(7287,50), (1214,35), (25401,403), (1233,404), (25389,499), (1263,500), (86,493), (94,469), (1260,490), (1251,466), (21525,442), (148,459), (2334,475), (2339,427), (2343,411), (2342,419), (1248,460), (1254,476), (17762,512)] (by decide +kernel)
private theorem r25403 : OptReplay.Span certDb 25403 25404 :=
  OptReplay.advanceRup certDb 25403 [(1245,444), (21521,469), (21525,512)] (by decide +kernel)
private theorem r25404 : OptReplay.Span certDb 25404 25405 :=
  OptReplay.advanceRup certDb 25404 [(7287,50), (1214,35), (22399,507), (25403,442), (18243,461), (24883,499), (1248,458), (21384,418), (19933,512)] (by decide +kernel)
private theorem r25405 : OptReplay.Span certDb 25405 25406 :=
  OptReplay.advanceRup certDb 25405 [(23602,491), (1260,492), (85,501), (23993,477), (1263,498), (1254,474), (2016,512)] (by decide +kernel)
private theorem r25406 : OptReplay.Span certDb 25406 25407 :=
  OptReplay.advanceRup certDb 25406 [(1126,107), (1191,75), (1074,59), (6411,99), (6424,91), (6357,115), (1072,83), (7320,66), (25402,483), (1257,484), (25404,402), (25405,459), (22389,507), (1248,460), (21382,410), (18243,443), (24402,475), (1245,444), (1254,476), (23544,512)] (by decide +kernel)
private theorem r25407 : OptReplay.Span certDb 25407 25408 :=
  OptReplay.advanceRup certDb 25407 [(181,413), (180,437), (21299,492), (85,501), (17093,477), (1263,498), (1254,474), (22983,512)] (by decide +kernel)
private theorem r25408 : OptReplay.Span certDb 25408 25409 :=
  OptReplay.advanceRup certDb 25408 [(2361,491), (2016,499), (1260,492), (1263,500), (85,512)] (by decide +kernel)
private theorem r25409 : OptReplay.Span certDb 25409 25410 :=
  OptReplay.advanceRup certDb 25409 [(24517,482), (148,512)] (by decide +kernel)
private theorem r25410 : OptReplay.Span certDb 25410 25411 :=
  OptReplay.advanceRup certDb 25410 [(85,493), (19,509), (1260,490), (25409,512)] (by decide +kernel)
private theorem r25411 : OptReplay.Span certDb 25411 25412 :=
  OptReplay.advanceRup certDb 25411 [(6623,115), (1126,107), (25408,475), (1254,476), (25410,501), (22347,420), (22526,444), (1466,509), (24953,512)] (by decide +kernel)
private theorem r25412 : OptReplay.Span certDb 25412 25413 :=
  OptReplay.advanceRup certDb 25412 [(231,395), (22399,507), (18475,419), (21380,426), (2015,499), (1263,500), (21384,482), (18000,410), (18251,512)] (by decide +kernel)
private theorem r25413 : OptReplay.Span certDb 25413 25414 :=
  OptReplay.advanceRup certDb 25413 [(173,423), (174,391), (7465,268), (7535,430), (25164,447), (2510,439), (7501,316), (7499,308), (5262,512)] (by decide +kernel)
private theorem r25414 : OptReplay.Span certDb 25414 25415 :=
  OptReplay.advanceRup certDb 25414 [(24928,325), (7505,454), (170,463), (174,391), (7453,260), (25413,398), (2481,479), (2514,415), (2512,431), (7517,348), (7493,300), (4839,285), (4815,333), (14102,512)] (by decide +kernel)
private theorem r25415 : OptReplay.Span certDb 25415 25416 :=
  OptReplay.advanceRup certDb 25415 [(7493,300), (4276,365), (3897,373), (4612,317), (4596,333), (560,325), (4617,309), (732,269), (7466,276), (7501,446), (7505,454), (7499,438), (644,341), (2868,471), (2982,463), (16822,512)] (by decide +kernel)
private theorem r25416 : OptReplay.Span certDb 25416 25417 :=
  OptReplay.advanceRup certDb 25416 [(365,415), (2994,463), (2715,479), (3102,447), (7517,348), (7501,316), (4570,333), (4828,269), (25157,285), (14102,512)] (by decide +kernel)
private theorem r25417 : OptReplay.Span certDb 25417 25418 :=
  OptReplay.advanceRup certDb 25417 [(25414,487), (7519,356), (7493,300), (25415,261), (7453,390), (25416,455), (7505,324), (24930,479), (24929,285), (24931,512)] (by decide +kernel)
private theorem r25418 : OptReplay.Span certDb 25418 25419 :=
  OptReplay.advanceRup certDb 25418 [(25414,487), (7519,356), (25417,430), (349,391), (7453,260), (560,325), (7505,454), (2710,479), (3098,447), (7517,348), (7501,316), (4577,512)] (by decide +kernel)
private theorem r25419 : OptReplay.Span certDb 25419 25420 :=
  OptReplay.advanceRup certDb 25419 [(560,325), (4620,309), (4580,349), (7505,454), (7499,438), (7517,478), (2707,512)] (by decide +kernel)
private theorem r25420 : OptReplay.Span certDb 25420 25421 :=
  OptReplay.advanceRup certDb 25420 [(2711,479), (3104,439), (3099,447), (7517,348), (7499,308), (7501,316), (4576,512)] (by decide +kernel)
private theorem r25421 : OptReplay.Span certDb 25421 25422 :=
  OptReplay.advanceRup certDb 25421 [(25414,487), (7519,356), (25419,261), (7453,390), (25420,455), (7505,324), (24930,479), (24929,285), (24931,512)] (by decide +kernel)
private theorem r25422 : OptReplay.Span certDb 25422 25423 :=
  OptReplay.advanceRup certDb 25422 [(1248,458), (86,405), (22329,436), (1868,413), (1233,402), (1877,453), (1236,410), (23492,451), (2382,491), (2622,483), (16482,512)] (by decide +kernel)
private theorem r25423 : OptReplay.Span certDb 25423 25424 :=
  OptReplay.advanceRup certDb 25423 [(1248,458), (7270,98), (23644,445), (24221,421), (20,509), (1239,418), (25422,493), (1260,490), (23576,437), (24233,475), (7563,428), (2377,443), (25409,403), (24238,410), (8885,412), (22107,512)] (by decide +kernel)
private theorem r25424 : OptReplay.Span certDb 25424 25425 :=
  OptReplay.advanceRup certDb 25424 [(17797,508), (17093,436), (1441,512)] (by decide +kernel)
private theorem r25425 : OptReplay.Span certDb 25425 25426 :=
  OptReplay.advanceRup certDb 25425 [(25416,399), (7465,268), (4616,309), (3896,373), (7499,438), (7523,502), (1845,512)] (by decide +kernel)
private theorem r25426 : OptReplay.Span certDb 25426 25427 :=
  OptReplay.advanceRup certDb 25426 [(7519,356), (25425,455), (7505,324), (24930,479), (24929,285), (24931,512)] (by decide +kernel)
private theorem r25427 : OptReplay.Span certDb 25427 25428 :=
  OptReplay.advanceRup certDb 25427 [(25414,487), (7519,356), (25426,391), (7453,260), (732,269), (3897,373), (4612,317), (4617,309), (7465,398), (7523,502), (7501,446), (7499,438), (1848,512)] (by decide +kernel)
private theorem r25428 : OptReplay.Span certDb 25428 25429 :=
  OptReplay.advanceRup certDb 25428 [(1260,490), (16997,35), (1950,413), (1236,410), (2367,403), (2337,483), (1233,404), (25412,459), (1955,453), (8900,512)] (by decide +kernel)
private theorem r25429 : OptReplay.Span certDb 25429 25430 :=
  OptReplay.advanceRup certDb 25429 [(24028,388), (306,512)] (by decide +kernel)
private theorem r25430 : OptReplay.Span certDb 25430 25431 :=
  OptReplay.advanceRup certDb 25430 [(1260,490), (16997,35), (25428,421), (1239,418), (2366,403), (2336,483), (2360,459), (1233,404), (8900,452), (98,397), (25429,512)] (by decide +kernel)
private theorem r25431 : OptReplay.Span certDb 25431 25432 :=
  OptReplay.advanceRup certDb 25431 [(16997,35), (25430,475), (1254,476), (218,453), (23576,437), (24221,421), (20,509), (1239,418), (21541,429), (24534,404), (7563,444), (23624,512)] (by decide +kernel)
private theorem r25432 : OptReplay.Span certDb 25432 25433 :=
  OptReplay.advanceRup certDb 25432 [(16997,35), (7287,58), (7052,91), (25406,123), (1126,107), (1191,75), (25431,492), (139,453), (86,405), (23079,444), (1233,402), (1882,413), (1880,437), (24358,509), (25396,429), (1881,421), (23428,388), (1236,410), (22329,477), (1239,418), (1873,469), (24458,512)] (by decide +kernel)
private theorem r25433 : OptReplay.Span certDb 25433 25434 :=
  OptReplay.advanceRup certDb 25433 [(7450,298), (7452,354), (23638,307), (7472,314), (22774,338), (23151,512)] (by decide +kernel)
private theorem r25434 : OptReplay.Span certDb 25434 25435 :=
  OptReplay.advanceRup certDb 25434 [(649,323), (4629,355), (7319,70), (7336,102), (1128,512)] (by decide +kernel)
private theorem r25435 : OptReplay.Span certDb 25435 25436 :=
  OptReplay.advanceRup certDb 25435 [(1168,55), (1169,47), (1167,71), (7312,306), (7305,298), (7319,322), (4867,512)] (by decide +kernel)
private theorem r25436 : OptReplay.Span certDb 25436 25437 :=
  OptReplay.advanceRup certDb 25436 [(20438,389), (23369,508), (24192,512)] (by decide +kernel)
private theorem r25437 : OptReplay.Span certDb 25437 25438 :=
  OptReplay.advanceRup certDb 25437 [(21284,509), (100,491), (22942,443), (8888,428), (22950,467), (260,469), (1251,512)] (by decide +kernel)
private theorem r25438 : OptReplay.Span certDb 25438 25439 :=
  OptReplay.advanceRup certDb 25438 [(1248,458), (21831,512)] (by decide +kernel)
private theorem r25439 : OptReplay.Span certDb 25439 25440 :=
  OptReplay.advanceRup certDb 25439 [(19,485), (1411,445), (1421,413), (1257,482), (1236,410), (20086,512)] (by decide +kernel)
private theorem r25440 : OptReplay.Span certDb 25440 25441 :=
  OptReplay.advanceRup certDb 25440 [(1242,426), (7563,444), (21602,419), (21531,421), (1239,512)] (by decide +kernel)
private theorem r25441 : OptReplay.Span certDb 25441 25442 :=
  OptReplay.advanceRup certDb 25441 [(86,493), (94,469), (25438,460), (1251,466), (1949,429), (1242,426), (25440,508), (19,485), (1421,413), (1257,482), (1236,410), (2603,512)] (by decide +kernel)
private theorem r25442 : OptReplay.Span certDb 25442 25443 :=
  OptReplay.advanceRup certDb 25442 [(21,469), (19,485), (1251,466), (1257,482), (19967,459), (2605,411), (2604,419), (1248,460), (1236,412), (1239,420), (1950,512)] (by decide +kernel)
private theorem r25443 : OptReplay.Span certDb 25443 25444 :=
  OptReplay.advanceRup certDb 25443 [(1251,466), (8903,474), (2357,491), (2783,443), (2790,419), (8888,428), (1239,420), (23666,512)] (by decide +kernel)
private theorem r25444 : OptReplay.Span certDb 25444 25445 :=
  OptReplay.advanceRup certDb 25444 [(25437,499), (25443,468), (260,429), (18155,411), (1236,412), (1950,421), (290,397), (1941,389), (7532,512)] (by decide +kernel)
private theorem r25445 : OptReplay.Span certDb 25445 25446 :=
  OptReplay.advanceRup certDb 25445 [(1242,426), (8888,442), (23823,512)] (by decide +kernel)
private theorem r25446 : OptReplay.Span certDb 25446 25447 :=
  OptReplay.advanceRup certDb 25446 [(18263,485), (19531,512)] (by decide +kernel)
private theorem r25447 : OptReplay.Span certDb 25447 25448 :=
  OptReplay.advanceRup certDb 25447 [(1206,43), (1233,402), (25444,461), (1248,458), (21322,468), (7280,90), (23437,115), (1239,418), (25445,428), (19930,477), (23508,493), (25446,443), (17852,482), (102,499), (2610,395), (18275,445), (16462,396), (7555,452), (2908,512)] (by decide +kernel)
private theorem r25448 : OptReplay.Span certDb 25448 25449 :=
  OptReplay.advanceRup certDb 25448 [(7280,90), (23437,115), (1206,43), (25441,405), (1233,402), (25442,509), (25444,461), (1248,458), (23602,491), (21322,468), (25447,420), (89,485), (23225,492), (1257,482), (1885,429), (24604,512)] (by decide +kernel)
private theorem r25449 : OptReplay.Span certDb 25449 25450 :=
  OptReplay.advanceRup certDb 25449 [(2045,427), (2047,411), (22513,413), (1236,512)] (by decide +kernel)
private theorem r25450 : OptReplay.Span certDb 25450 25451 :=
  OptReplay.advanceRup certDb 25450 [(23437,115), (1233,402), (100,491), (22942,443), (22950,467), (1251,468), (25449,459), (1248,460), (21385,426), (260,429), (2055,419), (8888,508), (1239,420), (24488,485), (21531,445), (1257,482), (25397,493), (20273,512)] (by decide +kernel)
private theorem r25451 : OptReplay.Span certDb 25451 25452 :=
  OptReplay.advanceRup certDb 25451 [(19984,459), (103,475), (23055,410), (1254,476), (2001,483), (218,453), (1257,484), (8900,492), (180,437), (17093,512)] (by decide +kernel)
private theorem r25452 : OptReplay.Span certDb 25452 25453 :=
  OptReplay.advanceRup certDb 25452 [(218,453), (1257,484), (8900,458), (23690,421), (21322,508), (21449,512)] (by decide +kernel)
private theorem r25453 : OptReplay.Span certDb 25453 25454 :=
  OptReplay.advanceRup certDb 25453 [(1251,466), (1260,490), (25452,482), (2334,475), (2339,427), (8903,508), (1242,428), (21449,420), (1483,512)] (by decide +kernel)
private theorem r25454 : OptReplay.Span certDb 25454 25455 :=
  OptReplay.advanceRup certDb 25454 [(25453,492), (17093,436), (3036,389), (23455,508), (1482,512)] (by decide +kernel)
private theorem r25455 : OptReplay.Span certDb 25455 25456 :=
  OptReplay.advanceRup certDb 25455 [(1251,466), (25451,499), (25454,477), (1254,474), (7572,508), (21450,443), (21383,410), (2591,483), (2788,427), (1257,484), (1242,428), (23510,512)] (by decide +kernel)
private theorem r25456 : OptReplay.Span certDb 25456 25457 :=
  OptReplay.advanceRup certDb 25456 [(1254,474), (24171,508), (1458,485), (1502,397), (1257,482), (23043,443), (19518,466), (2591,411), (21383,512)] (by decide +kernel)
private theorem r25457 : OptReplay.Span certDb 25457 25458 :=
  OptReplay.advanceRup certDb 25457 [(25455,468), (260,429), (23507,389), (25456,476), (20104,445), (27,509), (21317,437), (25175,512)] (by decide +kernel)
private theorem r25458 : OptReplay.Span certDb 25458 25459 :=
  OptReplay.advanceRup certDb 25458 [(260,429), (20104,445), (27,509), (21317,437), (25175,512)] (by decide +kernel)
private theorem r25459 : OptReplay.Span certDb 25459 25460 :=
  OptReplay.advanceRup certDb 25459 [(260,429), (23507,389), (1242,426), (25458,477), (1254,474), (24171,508), (21694,419), (1502,397), (1239,420), (19423,491), (23697,493), (1260,512)] (by decide +kernel)
private theorem r25460 : OptReplay.Span certDb 25460 25461 :=
  OptReplay.advanceRup certDb 25460 [(25457,402), (25459,469), (1251,466), (19967,459), (25451,499), (23055,410), (25454,477), (2792,475), (1254,512)] (by decide +kernel)
private theorem r25461 : OptReplay.Span certDb 25461 25462 :=
  OptReplay.advanceRup certDb 25461 [(103,499), (29,413), (23630,493), (1482,437), (1236,410), (1260,490), (7562,428), (2591,483), (1514,453), (21384,418), (8900,458), (2360,512)] (by decide +kernel)
private theorem r25462 : OptReplay.Span certDb 25462 25463 :=
  OptReplay.advanceRup certDb 25462 [(21868,507), (1260,490), (2358,395), (2356,427), (2334,483), (21380,418), (1242,428), (1257,484), (21382,410), (8900,452), (234,443), (24241,444), (2568,512)] (by decide +kernel)
private theorem r25463 : OptReplay.Span certDb 25463 25464 :=
  OptReplay.advanceRup certDb 25463 [(564,285), (560,325), (401,381), (7505,454), (7525,510), (1381,407), (1343,479), (18168,463), (1380,423), (7509,332), (557,309), (4599,277), (4572,349), (4583,341), (7474,316), (14112,292), (7514,372), (25116,512)] (by decide +kernel)
private theorem r25464 : OptReplay.Span certDb 25464 25465 :=
  OptReplay.advanceRup certDb 25464 [(7499,438), (315,447), (339,423), (3103,407), (14112,292), (5270,277), (3467,381), (5268,285), (16790,414), (7525,510), (1390,512)] (by decide +kernel)
private theorem r25465 : OptReplay.Span certDb 25465 25466 :=
  OptReplay.advanceRup certDb 25465 [(25464,308), (4990,341), (3465,381), (7514,372), (7525,510), (471,293), (1380,423), (14112,512)] (by decide +kernel)
private theorem r25466 : OptReplay.Span certDb 25466 25467 :=
  OptReplay.advanceRup certDb 25466 [(602,285), (25283,381), (7525,510), (1329,487), (1381,407), (18168,463), (14094,414), (7509,332), (1390,439), (4809,309), (7499,512)] (by decide +kernel)
private theorem r25467 : OptReplay.Span certDb 25467 25468 :=
  OptReplay.advanceRup certDb 25467 [(1343,511), (2707,439), (7525,380), (7499,308), (3465,512)] (by decide +kernel)
private theorem r25468 : OptReplay.Span certDb 25468 25469 :=
  OptReplay.advanceRup certDb 25468 [(25463,357), (25467,479), (25465,348), (25466,324), (19257,332), (596,512)] (by decide +kernel)
private theorem r25469 : OptReplay.Span certDb 25469 25470 :=
  OptReplay.advanceRup certDb 25469 [(25468,455), (7505,324), (5213,309), (3460,381), (7499,438), (7525,510), (315,447), (339,423), (1346,479), (7557,512)] (by decide +kernel)
private theorem r25470 : OptReplay.Span certDb 25470 25471 :=
  OptReplay.advanceRup certDb 25470 [(5109,333), (3943,373), (7509,462), (7523,502), (2699,479), (1840,407), (20063,487), (22457,512)] (by decide +kernel)
private theorem r25471 : OptReplay.Span certDb 25471 25472 :=
  OptReplay.advanceRup certDb 25471 [(7453,260), (25469,317), (7501,446), (319,423), (315,439), (7499,308), (25470,325), (7505,454), (2508,487), (2980,463), (7556,502), (7509,332), (25160,511), (3457,381), (7525,512)] (by decide +kernel)
private theorem r25472 : OptReplay.Span certDb 25472 25473 :=
  OptReplay.advanceRup certDb 25472 [(4819,349), (3463,293), (14112,512)] (by decide +kernel)
private theorem r25473 : OptReplay.Span certDb 25473 25474 :=
  OptReplay.advanceRup certDb 25473 [(16,511), (7525,380), (319,423), (315,439), (3155,415), (2718,479), (3099,455), (2518,487), (7499,308), (7505,324), (25472,285), (14094,356), (561,293), (3398,349), (14112,512)] (by decide +kernel)
private theorem r25474 : OptReplay.Span certDb 25474 25475 :=
  OptReplay.advanceRup certDb 25474 [(3406,333), (3409,325), (7509,462), (7505,454), (2988,512)] (by decide +kernel)
private theorem r25475 : OptReplay.Span certDb 25475 25476 :=
  OptReplay.advanceRup certDb 25475 [(3104,439), (2988,463), (7499,308), (7509,332), (3455,512)] (by decide +kernel)
private theorem r25476 : OptReplay.Span certDb 25476 25477 :=
  OptReplay.advanceRup certDb 25476 [(25471,390), (16,511), (7525,380), (25473,447), (7501,316), (25474,357), (25475,455), (7505,324), (21935,415), (23524,308), (5103,333), (703,285), (7509,462), (14094,486), (2502,512)] (by decide +kernel)
private theorem r25477 : OptReplay.Span certDb 25477 25478 :=
  OptReplay.advanceRup certDb 25477 [(3409,357), (23524,308), (5103,333), (4981,341), (3941,373), (703,285), (701,301), (7509,462), (7523,502), (14119,470), (23836,415), (1788,487), (14094,512)] (by decide +kernel)
private theorem r25478 : OptReplay.Span certDb 25478 25479 :=
  OptReplay.advanceRup certDb 25478 [(398,365), (7506,356), (7509,462), (3412,309), (2985,439), (7499,512)] (by decide +kernel)
private theorem r25479 : OptReplay.Span certDb 25479 25480 :=
  OptReplay.advanceRup certDb 25479 [(25477,325), (7505,454), (253,471), (25478,332), (3436,341), (24327,301), (14119,512)] (by decide +kernel)
private theorem r25480 : OptReplay.Span certDb 25480 25481 :=
  OptReplay.advanceRup certDb 25480 [(16838,348), (14119,300), (7455,260), (4829,512)] (by decide +kernel)
private theorem r25481 : OptReplay.Span certDb 25481 25482 :=
  OptReplay.advanceRup certDb 25481 [(3925,285), (3882,357), (14094,512)] (by decide +kernel)
private theorem r25482 : OptReplay.Span certDb 25482 25483 :=
  OptReplay.advanceRup certDb 25482 [(7525,510), (8,487), (17,415), (253,471), (1273,503), (1345,479), (1373,463), (7523,372), (7509,332), (25481,341), (16838,348), (14119,300), (4810,512)] (by decide +kernel)
private theorem r25483 : OptReplay.Span certDb 25483 25484 :=
  OptReplay.advanceRup certDb 25483 [(5106,269), (5104,301), (5105,285), (18445,357), (14094,512)] (by decide +kernel)
private theorem r25484 : OptReplay.Span certDb 25484 25485 :=
  OptReplay.advanceRup certDb 25484 [(7501,316), (25479,381), (7525,510), (17,415), (8,487), (25482,455), (7505,324), (25483,333), (7509,462), (1342,479), (1376,439), (7557,422), (7499,308), (7549,406), (1863,503), (3941,373), (7523,512)] (by decide +kernel)
private theorem r25485 : OptReplay.Span certDb 25485 25486 :=
  OptReplay.advanceRup certDb 25485 [(25479,381), (7525,510), (25482,455), (1384,439), (17,415), (1388,407), (1389,399), (7505,324), (7499,308), (24121,471), (701,301), (4981,341), (14119,512)] (by decide +kernel)
private theorem r25486 : OptReplay.Span certDb 25486 25487 :=
  OptReplay.advanceRup certDb 25486 [(14119,340), (7495,364), (4301,512)] (by decide +kernel)
private theorem r25487 : OptReplay.Span certDb 25487 25488 :=
  OptReplay.advanceRup certDb 25487 [(4604,357), (4818,349), (14094,284), (14112,292), (5221,512)] (by decide +kernel)
private theorem r25488 : OptReplay.Span certDb 25488 25489 :=
  OptReplay.advanceRup certDb 25488 [(1386,423), (1384,439), (8,487), (1388,407), (1379,455), (1389,399), (18302,502), (7499,308), (24121,471), (7505,324), (2,479), (25487,301), (14119,340), (25486,380), (25169,357), (3441,285), (14094,512)] (by decide +kernel)
private theorem r25489 : OptReplay.Span certDb 25489 25490 :=
  OptReplay.advanceRup certDb 25489 [(25488,511), (7525,380), (7564,462), (14119,340), (24482,502), (25169,357), (3445,293), (402,349), (3441,285), (14094,486), (1779,479), (2499,423), (14112,512)] (by decide +kernel)
private theorem r25490 : OptReplay.Span certDb 25490 25491 :=
  OptReplay.advanceRup certDb 25490 [(7523,372), (20207,512)] (by decide +kernel)
private theorem r25491 : OptReplay.Span certDb 25491 25492 :=
  OptReplay.advanceRup certDb 25491 [(25289,423), (22499,479), (25472,285), (25490,502), (1788,487), (14094,356), (561,293), (3398,349), (14112,512)] (by decide +kernel)
private theorem r25492 : OptReplay.Span certDb 25492 25493 :=
  OptReplay.advanceRup certDb 25492 [(25488,511), (7525,380), (25491,471), (7564,462), (25489,300), (24482,502), (3410,357), (3471,285), (3427,349), (3461,293), (14094,486), (1779,479), (2499,423), (14112,512)] (by decide +kernel)
private theorem r25493 : OptReplay.Span certDb 25493 25494 :=
  OptReplay.advanceRup certDb 25493 [(3410,357), (3471,285), (14094,512)] (by decide +kernel)
private theorem r25494 : OptReplay.Span certDb 25494 25495 :=
  OptReplay.advanceRup certDb 25494 [(4985,341), (3360,373), (14119,470), (7523,502), (79,512)] (by decide +kernel)
private theorem r25495 : OptReplay.Span certDb 25495 25496 :=
  OptReplay.advanceRup certDb 25495 [(25488,511), (7525,380), (25492,438), (2516,487), (25493,301), (25494,285), (14094,356), (3403,341), (21484,373), (14119,470), (7523,502), (79,512)] (by decide +kernel)
private theorem r25496 : OptReplay.Span certDb 25496 25497 :=
  OptReplay.advanceRup certDb 25496 [(25488,511), (7525,380), (25495,309), (20191,357), (7499,438), (2516,487), (14094,284), (404,349), (3463,293), (3453,333), (7509,462), (2218,495), (24409,479), (3002,423), (14112,512)] (by decide +kernel)
private theorem r25497 : OptReplay.Span certDb 25497 25498 :=
  OptReplay.advanceRup certDb 25497 [(404,349), (3473,293), (7485,512)] (by decide +kernel)
private theorem r25498 : OptReplay.Span certDb 25498 25499 :=
  OptReplay.advanceRup certDb 25498 [(25488,511), (7525,380), (25496,325), (7505,454), (174,487), (3097,439), (7499,308), (25497,285), (14094,356), (401,261), (3403,341), (3416,277), (7455,512)] (by decide +kernel)
private theorem r25499 : OptReplay.Span certDb 25499 25500 :=
  OptReplay.advanceRup certDb 25499 [(3403,341), (3415,301), (14119,512)] (by decide +kernel)
private theorem r25500 : OptReplay.Span certDb 25500 25501 :=
  OptReplay.advanceRup certDb 25500 [(3427,349), (3461,293), (14112,512)] (by decide +kernel)
private theorem r25501 : OptReplay.Span certDb 25501 25502 :=
  OptReplay.advanceRup certDb 25501 [(25498,414), (213,479), (3101,455), (2240,495), (17,511), (3159,423), (178,487), (317,439), (7505,324), (7569,462), (7525,380), (7499,308), (2860,471), (25500,301), (14119,340), (3445,293), (402,349), (14112,512)] (by decide +kernel)
private theorem r25502 : OptReplay.Span certDb 25502 25503 :=
  OptReplay.advanceRup certDb 25502 [(25484,446), (25485,317), (25501,512)] (by decide +kernel)
private theorem r25503 : OptReplay.Span certDb 25503 25504 :=
  OptReplay.advanceRup certDb 25503 [(15,511), (317,439), (7525,380), (7499,308), (406,341), (409,301), (3457,333), (14119,470), (7509,462), (2860,512)] (by decide +kernel)
private theorem r25504 : OptReplay.Span certDb 25504 25505 :=
  OptReplay.advanceRup certDb 25504 [(7453,260), (410,285), (401,357), (24139,373), (14094,486), (7523,502), (74,439), (75,423), (7499,308), (7535,398), (3457,333), (1791,463), (7509,512)] (by decide +kernel)
private theorem r25505 : OptReplay.Span certDb 25505 25506 :=
  OptReplay.advanceRup certDb 25505 [(668,285), (557,357), (5109,325), (14094,486), (7505,454), (1328,512)] (by decide +kernel)
private theorem r25506 : OptReplay.Span certDb 25506 25507 :=
  OptReplay.advanceRup certDb 25506 [(7525,510), (25503,415), (25505,333), (7509,462), (1370,455), (1375,399), (7505,324), (25287,471), (5220,301), (25486,512)] (by decide +kernel)
private theorem r25507 : OptReplay.Span certDb 25507 25508 :=
  OptReplay.advanceRup certDb 25507 [(25502,391), (7453,260), (25503,415), (25504,381), (7525,510), (25506,309), (7499,438), (25191,471), (1274,503), (318,407), (1374,463), (7536,454), (25286,479), (7523,372), (7509,332), (299,423), (17688,349), (14112,292), (16838,340), (4976,512)] (by decide +kernel)
private theorem r25508 : OptReplay.Span certDb 25508 25509 :=
  OptReplay.advanceRup certDb 25508 [(7525,510), (1331,487), (25191,471), (1274,503), (318,407), (1374,463), (25286,479), (7523,372), (7509,332), (25481,341), (25483,325), (18293,277), (25480,512)] (by decide +kernel)
private theorem r25509 : OptReplay.Span certDb 25509 25510 :=
  OptReplay.advanceRup certDb 25509 [(25503,415), (7525,510), (25508,439), (7499,308), (703,285), (4610,357), (25505,333), (24132,373), (14094,486), (7523,502), (1,512)] (by decide +kernel)
private theorem r25510 : OptReplay.Span certDb 25510 25511 :=
  OptReplay.advanceRup certDb 25510 [(25502,391), (7453,260), (25503,415), (25507,316), (25509,380), (406,341), (410,285), (409,301), (401,357), (3460,325), (3465,309), (14119,470), (14094,486), (7505,454), (7499,438), (2490,512)] (by decide +kernel)
private theorem r25511 : OptReplay.Span certDb 25511 25512 :=
  OptReplay.advanceRup certDb 25511 [(7501,316), (410,285), (401,357), (3469,277), (3460,325), (3465,309), (14094,486), (16790,406), (7505,454), (7499,438), (2511,512)] (by decide +kernel)
private theorem r25512 : OptReplay.Span certDb 25512 25513 :=
  OptReplay.advanceRup certDb 25512 [(5266,301), (644,341), (14119,512)] (by decide +kernel)
private theorem r25513 : OptReplay.Span certDb 25513 25514 :=
  OptReplay.advanceRup certDb 25513 [(7499,438), (7501,316), (25168,471), (1335,407), (171,463), (1317,479), (24797,423), (25512,277), (16790,284), (602,349), (5268,293), (14112,512)] (by decide +kernel)
private theorem r25514 : OptReplay.Span certDb 25514 25515 :=
  OptReplay.advanceRup certDb 25514 [(602,349), (5264,301), (5268,293), (4995,341), (5217,325), (14119,470), (7505,454), (255,407), (20179,399), (24121,512)] (by decide +kernel)
private theorem r25515 : OptReplay.Span certDb 25515 25516 :=
  OptReplay.advanceRup certDb 25515 [(25511,381), (7525,510), (7501,316), (25476,431), (7499,438), (25513,487), (25514,285), (14094,356), (560,325), (4615,277), (4577,349), (4612,301), (7505,454), (16790,406), (252,471), (3106,423), (2709,479), (1272,503), (14119,340), (14112,292), (7523,372), (3928,512)] (by decide +kernel)
private theorem r25516 : OptReplay.Span certDb 25516 25517 :=
  OptReplay.advanceRup certDb 25516 [(7501,316), (25476,431), (25511,381), (7525,510), (25515,308), (703,285), (701,301), (4610,357), (4990,341), (14094,486), (14119,470), (25168,512)] (by decide +kernel)
private theorem r25517 : OptReplay.Span certDb 25517 25518 :=
  OptReplay.advanceRup certDb 25517 [(701,301), (5213,325), (3465,381), (4990,341), (7505,454), (7525,510), (14119,470), (1382,423), (23522,512)] (by decide +kernel)
private theorem r25518 : OptReplay.Span certDb 25518 25519 :=
  OptReplay.advanceRup certDb 25518 [(25114,455), (23603,422), (7505,324), (1392,511), (23524,381), (7525,512)] (by decide +kernel)
private theorem r25519 : OptReplay.Span certDb 25519 25520 :=
  OptReplay.advanceRup certDb 25519 [(683,293), (596,349), (14112,512)] (by decide +kernel)
private theorem r25520 : OptReplay.Span certDb 25520 25521 :=
  OptReplay.advanceRup certDb 25520 [(3928,293), (4796,349), (14112,512)] (by decide +kernel)
private theorem r25521 : OptReplay.Span certDb 25521 25522 :=
  OptReplay.advanceRup certDb 25521 [(1260,490), (8900,482), (99,499), (8903,508), (29,413), (21485,397), (1236,410), (16463,394), (2353,512)] (by decide +kernel)
private theorem r25522 : OptReplay.Span certDb 25522 25523 :=
  OptReplay.advanceRup certDb 25522 [(705,293), (4829,349), (14112,512)] (by decide +kernel)
private theorem r25523 : OptReplay.Span certDb 25523 25524 :=
  OptReplay.advanceRup certDb 25523 [(25522,301), (7535,398), (14119,340), (1856,503), (25520,373), (7523,512)] (by decide +kernel)
private theorem r25524 : OptReplay.Span certDb 25524 25525 :=
  OptReplay.advanceRup certDb 25524 [(4314,293), (4287,349), (14112,512)] (by decide +kernel)
private theorem r25525 : OptReplay.Span certDb 25525 25526 :=
  OptReplay.advanceRup certDb 25525 [(3639,257), (3633,297), (21386,512)] (by decide +kernel)
private theorem r25526 : OptReplay.Span certDb 25526 25527 :=
  OptReplay.advanceRup certDb 25526 [(23598,449), (62,473), (66,385), (7551,440), (7526,424), (67,512)] (by decide +kernel)
private theorem r25527 : OptReplay.Span certDb 25527 25528 :=
  OptReplay.advanceRup certDb 25527 [(3639,257), (3627,313), (21378,384), (7500,440), (2967,512)] (by decide +kernel)
private theorem r25528 : OptReplay.Span certDb 25528 25529 :=
  OptReplay.advanceRup certDb 25528 [(25527,369), (7522,496), (2129,441), (2133,385), (7500,312), (21378,256), (3731,512)] (by decide +kernel)
private theorem r25529 : OptReplay.Span certDb 25529 25530 :=
  OptReplay.advanceRup certDb 25529 [(12892,105), (24009,512)] (by decide +kernel)
private theorem r25530 : OptReplay.Span certDb 25530 25531 :=
  OptReplay.advanceRup certDb 25530 [(1241,40), (25529,25), (1235,284), (23340,113), (23341,105), (1262,372), (1259,364), (24650,357), (3864,333), (24776,512)] (by decide +kernel)
private theorem r25531 : OptReplay.Span certDb 25531 25532 :=
  OptReplay.advanceRup certDb 25531 [(396,381), (3918,333), (3925,317), (1247,72), (7495,364), (24775,89), (3856,349), (1253,512)] (by decide +kernel)
private theorem r25532 : OptReplay.Span certDb 25532 25533 :=
  OptReplay.advanceRup certDb 25532 [(396,381), (1241,40), (25531,285), (23251,333), (7456,260), (640,325), (3861,365), (7506,512)] (by decide +kernel)
private theorem r25533 : OptReplay.Span certDb 25533 25534 :=
  OptReplay.advanceRup certDb 25533 [(1250,340), (3885,285), (1235,24), (3882,333), (1247,72), (396,381), (1241,40), (7495,316), (1259,104), (24712,113), (3895,277), (22796,17), (1232,512)] (by decide +kernel)
private theorem r25534 : OptReplay.Span certDb 25534 25535 :=
  OptReplay.advanceRup certDb 25534 [(1250,340), (469,309), (25532,356), (3885,285), (25533,364), (462,277), (3859,317), (7474,512)] (by decide +kernel)
private theorem r25535 : OptReplay.Span certDb 25535 25536 :=
  OptReplay.advanceRup certDb 25535 [(4258,349), (4266,261), (4265,277), (397,381), (24671,25), (1253,88), (1232,16), (1235,284), (4269,317), (24546,292), (1244,56), (4581,333), (21929,121), (1247,72), (8875,0), (12096,512)] (by decide +kernel)
private theorem r25536 : OptReplay.Span certDb 25536 25537 :=
  OptReplay.advanceRup certDb 25536 [(7495,380), (25169,512)] (by decide +kernel)
private theorem r25537 : OptReplay.Span certDb 25537 25538 :=
  OptReplay.advanceRup certDb 25537 [(25534,373), (1262,112), (1241,40), (1250,340), (25535,365), (1259,104), (25536,316), (25117,285), (1235,24), (23251,333), (22794,0), (1247,72), (24702,33), (11494,65), (11518,57), (21766,89), (7295,512)] (by decide +kernel)
private theorem r25538 : OptReplay.Span certDb 25538 25539 :=
  OptReplay.advanceRup certDb 25538 [(1256,96), (1235,24), (23251,333), (1247,72), (7506,324), (24704,512)] (by decide +kernel)
private theorem r25539 : OptReplay.Span certDb 25539 25540 :=
  OptReplay.advanceRup certDb 25539 [(25538,284), (23518,333), (4983,325), (7506,512)] (by decide +kernel)
private theorem r25540 : OptReplay.Span certDb 25540 25541 :=
  OptReplay.advanceRup certDb 25540 [(1256,96), (1241,40), (1259,104), (25539,317), (7495,380), (1244,56), (402,349), (24156,89), (1253,512)] (by decide +kernel)
private theorem r25541 : OptReplay.Span certDb 25541 25542 :=
  OptReplay.advanceRup certDb 25541 [(1250,340), (25534,373), (1262,112), (25537,357), (25540,364), (24671,25), (24776,332), (24759,512)] (by decide +kernel)
private theorem r25542 : OptReplay.Span certDb 25542 25543 :=
  OptReplay.advanceRup certDb 25542 [(1262,112), (405,381), (641,309), (1256,96), (23504,349), (7484,292), (17347,317), (1253,88), (5001,277), (730,269), (18576,284), (1244,56), (1232,16), (24782,0), (23945,512)] (by decide +kernel)
private theorem r25543 : OptReplay.Span certDb 25543 25544 :=
  OptReplay.advanceRup certDb 25543 [(25541,300), (1250,340), (1262,112), (25542,356), (4588,293), (4589,285), (4264,365), (1238,32), (1235,24), (23251,333), (1259,104), (22794,0), (1247,72), (22769,89), (11521,57), (1253,348), (1244,316), (4794,512)] (by decide +kernel)
private theorem r25544 : OptReplay.Span certDb 25544 25545 :=
  OptReplay.advanceRup certDb 25544 [(1250,340), (25541,300), (25543,372), (3923,317), (23513,324), (3926,293), (3860,365), (1244,56), (636,333), (639,277), (595,349), (1238,32), (1259,104), (1247,72), (1232,16), (1253,88), (21291,512)] (by decide +kernel)
private theorem r25545 : OptReplay.Span certDb 25545 25546 :=
  OptReplay.advanceRup certDb 25545 [(641,309), (405,381), (3923,317), (23513,324), (3884,357), (3860,365), (1244,56), (640,261), (636,333), (639,277), (595,349), (1256,96), (7456,284), (25371,89), (25372,512)] (by decide +kernel)
private theorem r25546 : OptReplay.Span certDb 25546 25547 :=
  OptReplay.advanceRup certDb 25546 [(1232,16), (18308,357), (22547,97), (1256,512)] (by decide +kernel)
private theorem r25547 : OptReplay.Span certDb 25547 25548 :=
  OptReplay.advanceRup certDb 25547 [(17688,333), (395,381), (3855,365), (3913,261), (1247,72), (1259,104), (25546,276), (3957,293), (3914,285), (1238,32), (1235,24), (24744,512)] (by decide +kernel)
private theorem r25548 : OptReplay.Span certDb 25548 25549 :=
  OptReplay.advanceRup certDb 25548 [(3957,293), (3958,261), (3363,381), (1238,32), (19129,121), (24744,25), (18588,512)] (by decide +kernel)
private theorem r25549 : OptReplay.Span certDb 25549 25550 :=
  OptReplay.advanceRup certDb 25549 [(25548,277), (1232,16), (25369,97), (21291,33), (19295,113), (12804,49), (7294,512)] (by decide +kernel)
private theorem r25550 : OptReplay.Span certDb 25550 25551 :=
  OptReplay.advanceRup certDb 25550 [(1244,56), (25547,349), (1253,88), (7462,264), (1259,104), (25549,73), (1247,332), (23251,284), (3940,277), (3939,293), (3887,357), (1232,16), (1238,32), (1256,96), (17648,512)] (by decide +kernel)
private theorem r25551 : OptReplay.Span certDb 25551 25552 :=
  OptReplay.advanceRup certDb 25551 [(1244,56), (25547,349), (1253,88), (25550,364), (462,277), (3873,293), (23515,324), (1232,16), (1238,32), (516,333), (515,357), (1247,72), (1256,96), (13244,512)] (by decide +kernel)
private theorem r25552 : OptReplay.Span certDb 25552 25553 :=
  OptReplay.advanceRup certDb 25552 [(25551,316), (705,293), (521,365), (701,309), (3947,277), (3893,357), (3909,349), (1238,32), (1259,104), (1232,16), (1256,96), (1253,88), (20182,49), (20180,73), (18549,25), (8890,332), (1235,284), (5120,512)] (by decide +kernel)
private theorem r25553 : OptReplay.Span certDb 25553 25554 :=
  OptReplay.advanceRup certDb 25553 [(705,293), (17347,356), (521,365), (22910,285), (1238,32), (4612,261), (4602,325), (4592,333), (1259,104), (1235,24), (1247,72), (11391,1), (9018,121), (11208,89), (8875,380), (1253,348), (24327,340), (402,512)] (by decide +kernel)
private theorem r25554 : OptReplay.Span certDb 25554 25555 :=
  OptReplay.advanceRup certDb 25554 [(9010,121), (11373,25), (11375,1), (11063,97), (7266,512)] (by decide +kernel)
private theorem r25555 : OptReplay.Span certDb 25555 25556 :=
  OptReplay.advanceRup certDb 25555 [(1259,104), (19295,17), (1232,276), (25554,33), (1238,292), (4840,285), (600,325), (1235,24), (24687,1), (18574,9), (11370,41), (7264,512)] (by decide +kernel)
private theorem r25556 : OptReplay.Span certDb 25556 25557 :=
  OptReplay.advanceRup certDb 25556 [(25552,373), (25553,317), (1244,56), (23299,333), (1247,72), (25555,364), (4295,285), (24671,25), (1235,512)] (by decide +kernel)
private theorem r25557 : OptReplay.Span certDb 25557 25558 :=
  OptReplay.advanceRup certDb 25557 [(25544,80), (25552,373), (1262,112), (25553,317), (1244,56), (25556,349), (24155,284), (22911,381), (7514,340), (25542,356), (4589,512)] (by decide +kernel)
private theorem r25558 : OptReplay.Span certDb 25558 25559 :=
  OptReplay.advanceRup certDb 25558 [(1241,40), (564,261), (24138,381), (7514,340), (7495,364), (25535,512)] (by decide +kernel)
private theorem r25559 : OptReplay.Span certDb 25559 25560 :=
  OptReplay.advanceRup certDb 25559 [(24759,333), (24776,512)] (by decide +kernel)
private theorem r25560 : OptReplay.Span certDb 25560 25561 :=
  OptReplay.advanceRup certDb 25560 [(1262,112), (25557,301), (1241,40), (25544,80), (1253,88), (24155,284), (23308,25), (25559,356), (25117,317), (25558,512)] (by decide +kernel)
private theorem r25561 : OptReplay.Span certDb 25561 25562 :=
  OptReplay.advanceRup certDb 25561 [(1262,112), (25557,301), (1241,40), (25544,80), (25560,348), (23299,333), (1247,72), (25555,364), (21848,17), (24671,25), (1232,276), (1235,284), (4285,341), (24999,512)] (by decide +kernel)
private theorem r25562 : OptReplay.Span certDb 25562 25563 :=
  OptReplay.advanceRup certDb 25562 [(1241,40), (23299,333), (18300,277), (1247,72), (1232,16), (21848,512)] (by decide +kernel)
private theorem r25563 : OptReplay.Span certDb 25563 25564 :=
  OptReplay.advanceRup certDb 25563 [(21848,17), (24986,49), (1232,276), (7285,24), (25167,365), (11207,105), (1259,512)] (by decide +kernel)
private theorem r25564 : OptReplay.Span certDb 25564 25565 :=
  OptReplay.advanceRup certDb 25564 [(25557,301), (1241,40), (25544,80), (1262,112), (25561,57), (1244,316), (25562,349), (1253,88), (25563,73), (1247,332), (23251,284), (23431,269), (706,277), (4311,365), (7466,512)] (by decide +kernel)
private theorem r25565 : OptReplay.Span certDb 25565 25566 :=
  OptReplay.advanceRup certDb 25565 [(3940,277), (3939,293), (1232,16), (1238,32), (25530,512)] (by decide +kernel)
private theorem r25566 : OptReplay.Span certDb 25566 25567 :=
  OptReplay.advanceRup certDb 25566 [(395,381), (23299,333), (20433,317), (7495,364), (462,277), (3856,285), (1232,16), (1235,24), (24657,512)] (by decide +kernel)
private theorem r25567 : OptReplay.Span certDb 25567 25568 :=
  OptReplay.advanceRup certDb 25567 [(1247,72), (1241,40), (25530,33), (23343,25), (1238,292), (1235,284), (24776,356), (561,309), (3885,341), (7494,512)] (by decide +kernel)
private theorem r25568 : OptReplay.Span certDb 25568 25569 :=
  OptReplay.advanceRup certDb 25568 [(25567,17), (1232,276), (472,309), (462,365), (7494,340), (396,381), (644,261), (7495,316), (24438,512)] (by decide +kernel)
private theorem r25569 : OptReplay.Span certDb 25569 25570 :=
  OptReplay.advanceRup certDb 25569 [(25544,80), (25557,301), (25564,372), (25566,349), (1253,88), (25568,332), (23251,284), (25565,512)] (by decide +kernel)
private theorem r25570 : OptReplay.Span certDb 25570 25571 :=
  OptReplay.advanceRup certDb 25570 [(446,281), (445,297), (658,337), (578,353), (693,289), (3723,313), (3717,329), (3690,345), (7462,264), (3660,361), (25569,512)] (by decide +kernel)
private theorem r25571 : OptReplay.Span certDb 25571 25572 :=
  OptReplay.advanceRup certDb 25571 [(24732,112), (24719,512)] (by decide +kernel)
private theorem r25572 : OptReplay.Span certDb 25572 25573 :=
  OptReplay.advanceRup certDb 25572 [(25571,25), (1235,284), (24764,356), (564,261), (23519,512)] (by decide +kernel)
private theorem r25573 : OptReplay.Span certDb 25573 25574 :=
  OptReplay.advanceRup certDb 25573 [(1247,72), (3885,341), (3894,317), (562,309), (3899,269), (24138,381), (1250,80), (1244,56), (7494,300), (24747,33), (22493,293), (1238,512)] (by decide +kernel)
private theorem r25574 : OptReplay.Span certDb 25574 25575 :=
  OptReplay.advanceRup certDb 25574 [(1256,96), (1247,72), (24795,89), (24794,512)] (by decide +kernel)
private theorem r25575 : OptReplay.Span certDb 25575 25576 :=
  OptReplay.advanceRup certDb 25575 [(1256,96), (1247,72), (25574,57), (1244,316), (24789,88), (24778,512)] (by decide +kernel)
private theorem r25576 : OptReplay.Span certDb 25576 25577 :=
  OptReplay.advanceRup certDb 25576 [(1235,284), (1247,72), (25573,357), (1256,96), (24776,300), (25575,81), (1250,340), (405,381), (3923,317), (3926,293), (5002,277), (24783,88), (1244,56), (1238,32), (1232,16), (23724,121), (13361,1), (8875,512)] (by decide +kernel)
private theorem r25577 : OptReplay.Span certDb 25577 25578 :=
  OptReplay.advanceRup certDb 25577 [(1235,284), (25576,260), (564,357), (3930,341), (24776,300), (1250,80), (25575,512)] (by decide +kernel)
private theorem r25578 : OptReplay.Span certDb 25578 25579 :=
  OptReplay.advanceRup certDb 25578 [(564,357), (747,277), (3930,341), (1256,96), (7506,324), (1232,16), (1250,80), (24735,512)] (by decide +kernel)
private theorem r25579 : OptReplay.Span certDb 25579 25580 :=
  OptReplay.advanceRup certDb 25579 [(1247,72), (25578,261), (25573,357), (1256,96), (7506,324), (24733,277), (1232,16), (24735,81), (1250,340), (3921,293), (3925,317), (3929,269), (1238,32), (7454,300), (1244,56), (24783,88), (24032,512)] (by decide +kernel)
private theorem r25580 : OptReplay.Span certDb 25580 25581 :=
  OptReplay.advanceRup certDb 25580 [(1256,96), (7456,380), (7506,324), (396,341), (3353,277), (1250,80), (1232,16), (24735,512)] (by decide +kernel)
private theorem r25581 : OptReplay.Span certDb 25581 25582 :=
  OptReplay.advanceRup certDb 25581 [(7467,268), (473,293), (1238,32), (1247,72), (25580,356), (21484,325), (3896,301), (7485,316), (1241,40), (24438,277), (24702,113), (24740,512)] (by decide +kernel)
private theorem r25582 : OptReplay.Span certDb 25582 25583 :=
  OptReplay.advanceRup certDb 25582 [(25572,333), (25577,24), (24672,365), (25579,285), (7467,268), (473,293), (25581,260), (24132,317), (3945,325), (7485,512)] (by decide +kernel)
private theorem r25583 : OptReplay.Span certDb 25583 25584 :=
  OptReplay.advanceRup certDb 25583 [(20433,317), (395,381), (7495,300), (3913,261), (3911,309), (1244,56), (1247,72), (7474,276), (25580,356), (3957,293), (3906,325), (3884,341), (1238,32), (1250,80), (24744,105), (8899,64), (12175,113), (21864,9), (13808,17), (7276,512)] (by decide +kernel)
private theorem r25584 : OptReplay.Span certDb 25584 25585 :=
  OptReplay.advanceRup certDb 25584 [(25582,348), (395,381), (25572,333), (20433,317), (24672,365), (7495,300), (25583,284), (4801,341), (3880,357), (1250,80), (25575,512)] (by decide +kernel)
private theorem r25585 : OptReplay.Span certDb 25585 25586 :=
  OptReplay.advanceRup certDb 25585 [(25572,333), (25582,348), (20433,317), (395,381), (25584,25), (1235,284), (3856,365), (3880,357), (7495,300), (25245,341), (25575,81), (1250,512)] (by decide +kernel)
private theorem r25586 : OptReplay.Span certDb 25586 25587 :=
  OptReplay.advanceRup certDb 25586 [(1235,284), (404,381), (602,317), (7495,300), (25245,341), (24332,293), (4833,309), (1250,80), (1238,32), (18476,276), (7484,356), (25554,105), (23266,97), (24846,64), (12176,1), (9498,121), (7266,512)] (by decide +kernel)
private theorem r25587 : OptReplay.Span certDb 25587 25588 :=
  OptReplay.advanceRup certDb 25587 [(1235,284), (1247,72), (1262,112), (602,317), (1244,56), (25586,364), (4295,301), (4261,357), (24776,512)] (by decide +kernel)
private theorem r25588 : OptReplay.Span certDb 25588 25589 :=
  OptReplay.advanceRup certDb 25588 [(1235,284), (1247,72), (1256,96), (24776,300), (25575,81), (4339,277), (1250,340), (1232,16), (24783,88), (19054,512)] (by decide +kernel)
private theorem r25589 : OptReplay.Span certDb 25589 25590 :=
  OptReplay.advanceRup certDb 25589 [(1235,284), (1247,72), (25588,356), (23627,277), (564,261), (397,381), (4280,269), (4275,301), (1232,16), (1241,40), (24212,9), (8878,88), (21929,121), (12096,1), (8875,512)] (by decide +kernel)
private theorem r25590 : OptReplay.Span certDb 25590 25591 :=
  OptReplay.advanceRup certDb 25590 [(1235,284), (25589,57), (1244,316), (521,301), (4269,357), (24776,512)] (by decide +kernel)
private theorem r25591 : OptReplay.Span certDb 25591 25592 :=
  OptReplay.advanceRup certDb 25591 [(25585,373), (1262,112), (25587,349), (25590,365), (1235,284), (1247,72), (22910,301), (706,277), (703,309), (1241,40), (24776,356), (1232,16), (7466,268), (7494,340), (564,261), (4613,293), (4603,325), (3449,381), (1238,32), (24752,57), (24753,1), (8875,120), (23998,89), (24000,65), (16478,512)] (by decide +kernel)
private theorem r25592 : OptReplay.Span certDb 25592 25593 :=
  OptReplay.advanceRup certDb 25592 [(23627,277), (562,309), (17142,341), (17628,301), (7494,512)] (by decide +kernel)
private theorem r25593 : OptReplay.Span certDb 25593 25594 :=
  OptReplay.advanceRup certDb 25593 [(25585,373), (1262,112), (1235,284), (25587,349), (25590,365), (25591,317), (25592,357), (24776,300), (7506,324), (25575,81), (1250,340), (5002,277), (4989,269), (7466,512)] (by decide +kernel)
private theorem r25594 : OptReplay.Span certDb 25594 25595 :=
  OptReplay.advanceRup certDb 25594 [(1256,96), (7506,324), (16944,81), (1250,340), (639,277), (4989,269), (7466,512)] (by decide +kernel)
private theorem r25595 : OptReplay.Span certDb 25595 25596 :=
  OptReplay.advanceRup certDb 25595 [(1247,72), (1244,56), (25594,356), (564,261), (17142,341), (24138,381), (25592,348), (1250,80), (24332,293), (4574,325), (1238,32), (24687,1), (24689,121), (8875,512)] (by decide +kernel)
private theorem r25596 : OptReplay.Span certDb 25596 25597 :=
  OptReplay.advanceRup certDb 25596 [(24671,365), (1247,72), (25595,316), (22910,301), (706,277), (703,309), (7494,340), (7466,268), (4995,261), (4983,325), (5267,293), (3449,381), (24694,33), (1238,512)] (by decide +kernel)
private theorem r25597 : OptReplay.Span certDb 25597 25598 :=
  OptReplay.advanceRup certDb 25597 [(7506,356), (1247,72), (24694,276), (4992,301), (1241,40), (24702,512)] (by decide +kernel)
private theorem r25598 : OptReplay.Span certDb 25598 25599 :=
  OptReplay.advanceRup certDb 25598 [(7506,356), (1247,72), (25597,33), (1238,292), (705,301), (4614,277), (1241,40), (1232,16), (22791,105), (24414,121), (8899,64), (8875,0), (12319,512)] (by decide +kernel)
private theorem r25599 : OptReplay.Span certDb 25599 25600 :=
  OptReplay.advanceRup certDb 25599 [(4994,293), (4612,301), (1238,32), (1241,40), (24702,512)] (by decide +kernel)
private theorem r25600 : OptReplay.Span certDb 25600 25601 :=
  OptReplay.advanceRup certDb 25600 [(7506,356), (25599,261), (25598,380), (3443,293), (405,301), (1238,32), (1241,40), (24702,512)] (by decide +kernel)
private theorem r25601 : OptReplay.Span certDb 25601 25602 :=
  OptReplay.advanceRup certDb 25601 [(25600,324), (19257,261), (683,293), (4982,301), (3439,381), (7456,356), (1238,32), (1241,40), (24702,512)] (by decide +kernel)
private theorem r25602 : OptReplay.Span certDb 25602 25603 :=
  OptReplay.advanceRup certDb 25602 [(25596,285), (24671,365), (1247,72), (25601,341), (1250,80), (18307,17), (1232,276), (23586,269), (7467,348), (25284,293), (18300,300), (4831,261), (1238,32), (17347,356), (4602,325), (3414,381), (24695,121), (8875,0), (24687,57), (24468,105), (12225,41), (7304,512)] (by decide +kernel)
private theorem r25603 : OptReplay.Span certDb 25603 25604 :=
  OptReplay.advanceRup certDb 25603 [(24695,33), (23096,9), (23100,41), (7264,512)] (by decide +kernel)
private theorem r25604 : OptReplay.Span certDb 25604 25605 :=
  OptReplay.advanceRup certDb 25604 [(12175,65), (11373,105), (8899,512)] (by decide +kernel)
private theorem r25605 : OptReplay.Span certDb 25605 25606 :=
  OptReplay.advanceRup certDb 25605 [(1247,72), (16944,97), (1256,356), (24687,1), (25603,121), (25204,269), (25604,33), (7467,348), (1238,292), (4842,261), (3399,381), (8875,512)] (by decide +kernel)
private theorem r25606 : OptReplay.Span certDb 25606 25607 :=
  OptReplay.advanceRup certDb 25606 [(1247,72), (1250,80), (18307,17), (16944,97), (1232,276), (1256,356), (25605,324), (4605,309), (7494,300), (5224,293), (1238,32), (12210,1), (9524,121), (25207,512)] (by decide +kernel)
private theorem r25607 : OptReplay.Span certDb 25607 25608 :=
  OptReplay.advanceRup certDb 25607 [(595,349), (639,277), (7467,268), (1232,16), (4988,293), (4987,301), (1238,32), (1241,40), (12337,512)] (by decide +kernel)
private theorem r25608 : OptReplay.Span certDb 25608 25609 :=
  OptReplay.advanceRup certDb 25608 [(25585,373), (1262,112), (1247,72), (25593,24), (24671,365), (25596,285), (25602,317), (1244,56), (25606,340), (25607,325), (7506,356), (25169,381), (25536,300), (18576,293), (1238,32), (7485,348), (24689,121), (4569,261), (8875,0), (12298,65), (11521,105), (8899,512)] (by decide +kernel)
private theorem r25609 : OptReplay.Span certDb 25609 25610 :=
  OptReplay.advanceRup certDb 25609 [(22826,97), (11441,105), (12245,65), (7318,512)] (by decide +kernel)
private theorem r25610 : OptReplay.Span certDb 25610 25611 :=
  OptReplay.advanceRup certDb 25610 [(24671,365), (24673,285), (24678,356), (24684,300), (3407,381), (4596,261), (4595,293), (557,309), (4592,317), (1238,32), (7474,276), (1244,56), (5111,325), (4582,341), (1250,80), (25604,73), (25609,1), (8875,120), (9555,65), (9039,105), (17363,512)] (by decide +kernel)
private theorem r25611 : OptReplay.Span certDb 25611 25612 :=
  OptReplay.advanceRup certDb 25611 [(25585,373), (1262,112), (25608,332), (25610,25), (1235,284), (24764,356), (24189,349), (670,269), (564,261), (23627,277), (7466,364), (25000,340), (24546,292), (4581,512)] (by decide +kernel)
private theorem r25612 : OptReplay.Span certDb 25612 25613 :=
  OptReplay.advanceRup certDb 25612 [(446,281), (445,297), (25570,321), (18297,265), (7461,360), (434,313), (433,353), (3657,289), (3652,329), (17615,337), (25611,512)] (by decide +kernel)
private theorem r25613 : OptReplay.Span certDb 25613 25614 :=
  OptReplay.advanceRup certDb 25613 [(23462,17), (25199,512)] (by decide +kernel)
private theorem r25614 : OptReplay.Span certDb 25614 25615 :=
  OptReplay.advanceRup certDb 25614 [(8875,120), (9193,65), (9164,81), (7265,512)] (by decide +kernel)
private theorem r25615 : OptReplay.Span certDb 25615 25616 :=
  OptReplay.advanceRup certDb 25615 [(2858,385), (2856,409), (1707,505), (2681,481), (7528,512)] (by decide +kernel)
private theorem r25616 : OptReplay.Span certDb 25616 25617 :=
  OptReplay.advanceRup certDb 25616 [(22763,115), (23127,493), (221,453), (8900,512)] (by decide +kernel)
private theorem r25617 : OptReplay.Span certDb 25617 25618 :=
  OptReplay.advanceRup certDb 25617 [(2030,443), (24466,512)] (by decide +kernel)
private theorem r25618 : OptReplay.Span certDb 25618 25619 :=
  OptReplay.advanceRup certDb 25618 [(649,259), (24057,512)] (by decide +kernel)
private theorem r25619 : OptReplay.Span certDb 25619 25620 :=
  OptReplay.advanceRup certDb 25619 [(25618,339), (23566,347), (25079,283), (7512,370), (25126,258), (4065,512)] (by decide +kernel)
private theorem r25620 : OptReplay.Span certDb 25620 25621 :=
  OptReplay.advanceRup certDb 25620 [(2038,411), (25127,482), (7476,282), (99,491), (4405,363), (7520,512)] (by decide +kernel)
private theorem r25621 : OptReplay.Span certDb 25621 25622 :=
  OptReplay.advanceRup certDb 25621 [(2670,481), (23530,512)] (by decide +kernel)
private theorem r25622 : OptReplay.Span certDb 25622 25623 :=
  OptReplay.advanceRup certDb 25622 [(73,503), (20204,471), (2246,439), (20319,487), (7556,512)] (by decide +kernel)
private theorem r25623 : OptReplay.Span certDb 25623 25624 :=
  OptReplay.advanceRup certDb 25623 [(1190,51), (1138,99), (24853,59), (7297,34), (6797,107), (23235,18), (7064,512)] (by decide +kernel)
private theorem r25624 : OptReplay.Span certDb 25624 25625 :=
  OptReplay.advanceRup certDb 25624 [(20103,35), (25132,421), (1239,512)] (by decide +kernel)
private theorem r25625 : OptReplay.Span certDb 25625 25626 :=
  OptReplay.advanceRup certDb 25625 [(23992,54), (20160,512)] (by decide +kernel)
private theorem r25626 : OptReplay.Span certDb 25626 25627 :=
  OptReplay.advanceRup certDb 25626 [(430,369), (19876,512)] (by decide +kernel)
private theorem r25627 : OptReplay.Span certDb 25627 25628 :=
  OptReplay.advanceRup certDb 25627 [(446,257), (3653,321), (3658,273), (7448,512)] (by decide +kernel)
private theorem r25628 : OptReplay.Span certDb 25628 25629 :=
  OptReplay.advanceRup certDb 25628 [(188,451), (102,419), (19984,467), (23509,403), (21381,512)] (by decide +kernel)
private theorem r25629 : OptReplay.Span certDb 25629 25630 :=
  OptReplay.advanceRup certDb 25629 [(2633,449), (2638,385), (2681,401), (2626,465), (7527,512)] (by decide +kernel)
private theorem r25630 : OptReplay.Span certDb 25630 25631 :=
  OptReplay.advanceRup certDb 25630 [(24189,333), (23931,113), (1262,372), (3880,357), (1256,96), (22547,73), (7277,8), (8890,48), (12711,512)] (by decide +kernel)
private theorem r25631 : OptReplay.Span certDb 25631 25632 :=
  OptReplay.advanceRup certDb 25631 [(1052,103), (6298,79), (6302,71), (7321,512)] (by decide +kernel)
private theorem r25632 : OptReplay.Span certDb 25632 25633 :=
  OptReplay.advanceRup certDb 25632 [(7089,63), (25329,512)] (by decide +kernel)
private theorem r25633 : OptReplay.Span certDb 25633 25634 :=
  OptReplay.advanceRup certDb 25633 [(1102,51), (1096,99), (1163,59), (21514,107), (23565,19), (20403,83), (24435,43), (23235,75), (7306,512)] (by decide +kernel)
private theorem r25634 : OptReplay.Span certDb 25634 25635 :=
  OptReplay.advanceRup certDb 25634 [(1135,103), (7199,71), (7321,512)] (by decide +kernel)
private theorem r25635 : OptReplay.Span certDb 25635 25636 :=
  OptReplay.advanceRup certDb 25635 [(2704,479), (18398,502), (1776,512)] (by decide +kernel)
private theorem r25636 : OptReplay.Span certDb 25636 25637 :=
  OptReplay.advanceRup certDb 25636 [(2424,425), (19286,393), (244,417), (7526,512)] (by decide +kernel)
private theorem r25637 : OptReplay.Span certDb 25637 25638 :=
  OptReplay.advanceRup certDb 25637 [(434,377), (489,369), (4429,345), (7511,512)] (by decide +kernel)
private theorem r25638 : OptReplay.Span certDb 25638 25639 :=
  OptReplay.advanceRup certDb 25638 [(22389,507), (7508,330), (7524,378), (3592,512)] (by decide +kernel)
private theorem r25639 : OptReplay.Span certDb 25639 25640 :=
  OptReplay.advanceRup certDb 25639 [(22387,354), (7524,378), (24480,512)] (by decide +kernel)
private theorem r25640 : OptReplay.Span certDb 25640 25641 :=
  OptReplay.advanceRup certDb 25640 [(283,431), (2995,447), (7565,512)] (by decide +kernel)
private theorem r25641 : OptReplay.Span certDb 25641 25642 :=
  OptReplay.advanceRup certDb 25641 [(18168,406), (24443,512)] (by decide +kernel)
private theorem r25642 : OptReplay.Span certDb 25642 25643 :=
  OptReplay.advanceRup certDb 25642 [(1080,15), (6488,7), (6487,39), (7271,512)] (by decide +kernel)
private theorem r25643 : OptReplay.Span certDb 25643 25644 :=
  OptReplay.advanceRup certDb 25643 [(11960,113), (13552,81), (10605,121), (7327,512)] (by decide +kernel)
private theorem r25644 : OptReplay.Span certDb 25644 25645 :=
  OptReplay.advanceRup certDb 25644 [(2098,441), (2089,465), (19056,385), (7527,512)] (by decide +kernel)
private theorem r25645 : OptReplay.Span certDb 25645 25646 :=
  OptReplay.advanceRup certDb 25645 [(25628,499), (148,491), (7540,512)] (by decide +kernel)
private theorem r25646 : OptReplay.Span certDb 25646 25647 :=
  OptReplay.advanceRup certDb 25646 [(19542,257), (23534,377), (21388,512)] (by decide +kernel)
private theorem r25647 : OptReplay.Span certDb 25647 25648 :=
  OptReplay.advanceRup certDb 25647 [(23867,72), (24317,512)] (by decide +kernel)
private theorem r25648 : OptReplay.Span certDb 25648 25649 :=
  OptReplay.advanceRup certDb 25648 [(427,299), (751,267), (3523,363), (25043,512)] (by decide +kernel)
private theorem r25649 : OptReplay.Span certDb 25649 25650 :=
  OptReplay.advanceRup certDb 25649 [(1102,51), (6686,27), (1105,11), (6688,3), (1101,83), (6677,59), (1096,99), (7280,74), (7270,122), (23967,512)] (by decide +kernel)
private theorem r25650 : OptReplay.Span certDb 25650 25651 :=
  OptReplay.advanceRup certDb 25650 [(25132,421), (18954,437), (24494,512)] (by decide +kernel)
private theorem r25651 : OptReplay.Span certDb 25651 25652 :=
  OptReplay.advanceRup certDb 25651 [(1330,407), (7,415), (7549,512)] (by decide +kernel)
private theorem r25652 : OptReplay.Span certDb 25652 25653 :=
  OptReplay.advanceRup certDb 25652 [(564,285), (18951,332), (3888,277), (7474,512)] (by decide +kernel)
private theorem r25653 : OptReplay.Span certDb 25653 25654 :=
  OptReplay.advanceRup certDb 25653 [(21449,509), (17093,436), (23455,512)] (by decide +kernel)
private theorem r25654 : OptReplay.Span certDb 25654 25655 :=
  OptReplay.advanceRup certDb 25654 [(3273,359), (3215,375), (7486,512)] (by decide +kernel)
private theorem r25655 : OptReplay.Span certDb 25655 25656 :=
  OptReplay.advanceRup certDb 25655 [(24492,446), (75,503), (23582,512)] (by decide +kernel)
private theorem r25656 : OptReplay.Span certDb 25656 25657 :=
  OptReplay.advanceRup certDb 25656 [(25497,316), (703,512)] (by decide +kernel)
private theorem r25657 : OptReplay.Span certDb 25657 25658 :=
  OptReplay.advanceRup certDb 25657 [(398,365), (3455,333), (7506,512)] (by decide +kernel)
private theorem r25658 : OptReplay.Span certDb 25658 25659 :=
  OptReplay.advanceRup certDb 25658 [(1257,482), (23042,58), (1163,91), (25150,11), (1209,51), (7329,122), (1254,474), (7280,74), (1065,107), (25188,499), (1074,43), (2334,491), (25189,512)] (by decide +kernel)
private theorem r25659 : OptReplay.Span certDb 25659 25660 :=
  OptReplay.advanceRup certDb 25659 [(1251,466), (1257,482), (7572,500), (25658,35), (1239,418), (7297,50), (102,499), (2590,475), (24046,91), (1254,512)] (by decide +kernel)
private theorem r25660 : OptReplay.Span certDb 25660 25661 :=
  OptReplay.advanceRup certDb 25660 [(1257,482), (1251,466), (25659,19), (1233,402), (19967,459), (2604,419), (1248,74), (1239,34), (23652,51), (7287,58), (20399,106), (23651,512)] (by decide +kernel)
private theorem r25661 : OptReplay.Span certDb 25661 25662 :=
  OptReplay.advanceRup certDb 25661 [(1251,466), (22665,107), (22634,474), (22673,419), (19967,459), (2357,491), (2792,411), (1260,492), (23374,35), (20274,421), (1239,512)] (by decide +kernel)
private theorem r25662 : OptReplay.Span certDb 25662 25663 :=
  OptReplay.advanceRup certDb 25662 [(19984,499), (19967,403), (148,491), (2599,419), (19637,485), (8893,512)] (by decide +kernel)
private theorem r25663 : OptReplay.Span certDb 25663 25664 :=
  OptReplay.advanceRup certDb 25663 [(21868,507), (21382,482), (25008,451), (1236,412), (7553,442), (24885,499), (8893,484), (19873,445), (1909,405), (85,493), (21392,402), (1260,490), (2340,512)] (by decide +kernel)
private theorem r25664 : OptReplay.Span certDb 25664 25665 :=
  OptReplay.advanceRup certDb 25664 [(1236,412), (21868,507), (21382,482), (1254,90), (23565,115), (7035,59), (7037,51), (6798,107), (7297,34), (25662,459), (23190,509), (23655,461), (7541,394), (7572,500), (25663,418), (2604,403), (2351,491), (1260,492), (23650,445), (86,405), (21392,512)] (by decide +kernel)
private theorem r25665 : OptReplay.Span certDb 25665 25666 :=
  OptReplay.advanceRup certDb 25665 [(1251,466), (21868,507), (21382,482), (1254,90), (23565,115), (102,499), (2604,403), (2599,459), (2602,427), (1263,500), (21383,442), (1248,460), (2342,491), (25327,11), (181,485), (18062,493), (20048,123), (23034,35), (1260,106), (8903,508), (7297,50), (6843,43), (24839,429), (1242,512)] (by decide +kernel)
private theorem r25666 : OptReplay.Span certDb 25666 25667 :=
  OptReplay.advanceRup certDb 25666 [(7060,35), (1239,420), (24046,508), (1419,512)] (by decide +kernel)
private theorem r25667 : OptReplay.Span certDb 25667 25668 :=
  OptReplay.advanceRup certDb 25667 [(1254,90), (23565,115), (1251,466), (21868,507), (21382,482), (1236,412), (25008,451), (25664,75), (25665,419), (7553,442), (24885,499), (23355,500), (25666,51), (7297,34), (7306,42), (24435,512)] (by decide +kernel)
private theorem r25668 : OptReplay.Span certDb 25668 25669 :=
  OptReplay.advanceRup certDb 25668 [(1254,90), (23565,115), (1263,500), (7553,442), (20094,445), (23647,453), (20086,58), (7555,420), (1209,51), (21669,512)] (by decide +kernel)
private theorem r25669 : OptReplay.Span certDb 25669 25670 :=
  OptReplay.advanceRup certDb 25669 [(405,301), (406,261), (7454,512)] (by decide +kernel)
private theorem r25670 : OptReplay.Span certDb 25670 25671 :=
  OptReplay.advanceRup certDb 25670 [(5082,335), (23640,382), (7496,302), (3326,512)] (by decide +kernel)
private theorem r25671 : OptReplay.Span certDb 25671 25672 :=
  OptReplay.advanceRup certDb 25671 [(222,421), (24509,429), (2285,397), (7532,512)] (by decide +kernel)
private theorem r25672 : OptReplay.Span certDb 25672 25673 :=
  OptReplay.advanceRup certDb 25672 [(25671,453), (25653,461), (7532,396), (7562,436), (19002,512)] (by decide +kernel)
private theorem r25673 : OptReplay.Span certDb 25673 25674 :=
  OptReplay.advanceRup certDb 25673 [(25424,461), (24812,512)] (by decide +kernel)
private theorem r25674 : OptReplay.Span certDb 25674 25675 :=
  OptReplay.advanceRup certDb 25674 [(365,415), (7477,284), (602,317), (7501,446), (3153,439), (3102,455), (7499,308), (7505,324), (4819,512)] (by decide +kernel)
private theorem r25675 : OptReplay.Span certDb 25675 25676 :=
  OptReplay.advanceRup certDb 25675 [(4819,325), (722,277), (4798,341), (7455,512)] (by decide +kernel)
private theorem r25676 : OptReplay.Span certDb 25676 25677 :=
  OptReplay.advanceRup certDb 25676 [(25284,293), (701,301), (4827,269), (7454,512)] (by decide +kernel)
private theorem r25677 : OptReplay.Span certDb 25677 25678 :=
  OptReplay.advanceRup certDb 25677 [(602,285), (4796,341), (7477,414), (7513,470), (79,503), (25114,455), (7523,372), (7505,324), (3907,512)] (by decide +kernel)
private theorem r25678 : OptReplay.Span certDb 25678 25679 :=
  OptReplay.advanceRup certDb 25678 [(25677,317), (7501,446), (317,415), (7477,284), (3915,373), (4806,341), (7523,502), (7513,470), (79,512)] (by decide +kernel)
private theorem r25679 : OptReplay.Span certDb 25679 25680 :=
  OptReplay.advanceRup certDb 25679 [(3915,373), (4806,341), (4824,325), (7523,502), (7513,470), (7505,454), (1826,423), (1825,431), (253,391), (1844,399), (7535,512)] (by decide +kernel)
private theorem r25680 : OptReplay.Span certDb 25680 25681 :=
  OptReplay.advanceRup certDb 25680 [(2860,463), (1851,423), (1853,399), (1825,431), (7535,390), (22915,512)] (by decide +kernel)
private theorem r25681 : OptReplay.Span certDb 25681 25682 :=
  OptReplay.advanceRup certDb 25681 [(25680,503), (7523,372), (3905,325), (7505,454), (253,391), (25083,398), (3100,512)] (by decide +kernel)
private theorem r25682 : OptReplay.Span certDb 25682 25683 :=
  OptReplay.advanceRup certDb 25682 [(5033,259), (3513,379), (13946,512)] (by decide +kernel)
private theorem r25683 : OptReplay.Span certDb 25683 25684 :=
  OptReplay.advanceRup certDb 25683 [(1145,79), (6852,55), (13977,512)] (by decide +kernel)
private theorem r25684 : OptReplay.Span certDb 25684 25685 :=
  OptReplay.advanceRup certDb 25684 [(645,331), (606,347), (7464,512)] (by decide +kernel)
private theorem r25685 : OptReplay.Span certDb 25685 25686 :=
  OptReplay.advanceRup certDb 25685 [(59,489), (1734,449), (1691,481), (7566,512)] (by decide +kernel)
private theorem r25686 : OptReplay.Span certDb 25686 25687 :=
  OptReplay.advanceRup certDb 25686 [(480,371), (614,291), (4371,363), (4848,307), (4851,299), (7481,354), (7339,110), (17734,331), (7305,46), (6742,55), (1108,79), (13977,512)] (by decide +kernel)
private theorem r25687 : OptReplay.Span certDb 25687 25688 :=
  OptReplay.advanceRup certDb 25687 [(25686,267), (4626,307), (4627,291), (4629,259), (4343,363), (7450,298), (7339,110), (647,331), (1108,79), (13977,512)] (by decide +kernel)
private theorem r25688 : OptReplay.Span certDb 25688 25689 :=
  OptReplay.advanceRup certDb 25688 [(10150,25), (10151,9), (9959,89), (7277,512)] (by decide +kernel)
private theorem r25689 : OptReplay.Span certDb 25689 25690 :=
  OptReplay.advanceRup certDb 25689 [(613,315), (25298,379), (4850,299), (4847,307), (4855,259), (4628,355), (25686,267), (7305,46), (7450,290), (7492,362), (7336,102), (4373,331), (1128,79), (6889,55), (13977,512)] (by decide +kernel)
private theorem r25690 : OptReplay.Span certDb 25690 25691 :=
  OptReplay.advanceRup certDb 25690 [(25689,339), (7328,86), (24612,30), (1167,79), (7079,55), (6871,103), (7336,354), (20442,307), (567,331), (13977,512)] (by decide +kernel)
private theorem r25691 : OptReplay.Span certDb 25691 25692 :=
  OptReplay.advanceRup certDb 25691 [(25690,71), (7319,322), (606,339), (607,331), (4634,355), (4868,307), (4376,363), (7328,86), (7336,102), (7339,110), (1106,79), (6694,55), (13977,512)] (by decide +kernel)
private theorem r25692 : OptReplay.Span certDb 25692 25693 :=
  OptReplay.advanceRup certDb 25692 [(7320,74), (7269,2), (1236,410), (21322,459), (24875,10), (21536,51), (21679,34), (7183,512)] (by decide +kernel)
private theorem r25693 : OptReplay.Span certDb 25693 25694 :=
  OptReplay.advanceRup certDb 25693 [(1236,410), (6349,35), (6340,51), (1239,418), (8885,402), (2057,499), (2604,483), (18415,512)] (by decide +kernel)
private theorem r25694 : OptReplay.Span certDb 25694 25695 :=
  OptReplay.advanceRup certDb 25694 [(24875,458), (21322,512)] (by decide +kernel)
private theorem r25695 : OptReplay.Span certDb 25695 25696 :=
  OptReplay.advanceRup certDb 25695 [(1239,418), (103,499), (2590,483), (18415,512)] (by decide +kernel)
private theorem r25696 : OptReplay.Span certDb 25696 25697 :=
  OptReplay.advanceRup certDb 25696 [(1172,47), (6869,103), (6727,111), (7078,39), (1086,119), (7305,298), (7336,354), (7339,362), (475,371), (4359,291), (13971,512)] (by decide +kernel)
private theorem r25697 : OptReplay.Span certDb 25697 25698 :=
  OptReplay.advanceRup certDb 25697 [(7460,264), (21386,256), (3722,512)] (by decide +kernel)
private theorem r25698 : OptReplay.Span certDb 25698 25699 :=
  OptReplay.advanceRup certDb 25698 [(677,265), (5184,273), (4908,345), (7470,400), (14096,408), (23348,512)] (by decide +kernel)
private theorem r25699 : OptReplay.Span certDb 25699 25700 :=
  OptReplay.advanceRup certDb 25699 [(7279,114), (7268,34), (6666,27), (23235,58), (6349,123), (1096,99), (7270,512)] (by decide +kernel)
private theorem r25700 : OptReplay.Span certDb 25700 25701 :=
  OptReplay.advanceRup certDb 25700 [(527,323), (4401,259), (4400,275), (7451,512)] (by decide +kernel)
private theorem r25701 : OptReplay.Span certDb 25701 25702 :=
  OptReplay.advanceRup certDb 25701 [(738,257), (443,377), (5281,281), (7449,512)] (by decide +kernel)
private theorem r25702 : OptReplay.Span certDb 25702 25703 :=
  OptReplay.advanceRup certDb 25702 [(7451,322), (25203,331), (20473,363), (7491,306), (7492,378), (25043,283), (25399,512)] (by decide +kernel)
private theorem r25703 : OptReplay.Span certDb 25703 25704 :=
  OptReplay.advanceRup certDb 25703 [(18505,27), (19878,413), (1236,512)] (by decide +kernel)
private theorem r25704 : OptReplay.Span certDb 25704 25705 :=
  OptReplay.advanceRup certDb 25704 [(22399,402), (22389,458), (6922,59), (6914,83), (1245,444), (23247,18), (25316,26), (1228,512)] (by decide +kernel)
private theorem r25705 : OptReplay.Span certDb 25705 25706 :=
  OptReplay.advanceRup certDb 25705 [(451,375), (554,263), (7342,118), (7267,6), (6482,512)] (by decide +kernel)
private theorem r25706 : OptReplay.Span certDb 25706 25707 :=
  OptReplay.advanceRup certDb 25706 [(4668,323), (418,379), (4682,299), (7482,346), (25080,512)] (by decide +kernel)
private theorem r25707 : OptReplay.Span certDb 25707 25708 :=
  OptReplay.advanceRup certDb 25707 [(25076,275), (3584,339), (23461,370), (3503,512)] (by decide +kernel)
private theorem r25708 : OptReplay.Span certDb 25708 25709 :=
  OptReplay.advanceRup certDb 25708 [(1882,493), (33,509), (25337,469), (8903,512)] (by decide +kernel)
private theorem r25709 : OptReplay.Span certDb 25709 25710 :=
  OptReplay.advanceRup certDb 25709 [(234,419), (2782,427), (2783,403), (21384,482), (2591,411), (2334,491), (1236,412), (19940,405), (19939,512)] (by decide +kernel)
private theorem r25710 : OptReplay.Span certDb 25710 25711 :=
  OptReplay.advanceRup certDb 25710 [(16942,507), (20,477), (21,469), (19,485), (1251,466), (25709,443), (1245,444), (1409,437), (33,413), (1411,405), (24358,493), (32,429), (1405,453), (1236,410), (2788,427), (2792,403), (2591,483), (7561,490), (1242,42), (8885,50), (1233,18), (21384,418), (1257,98), (2360,459), (6949,67), (6780,107), (8900,512)] (by decide +kernel)
private theorem r25711 : OptReplay.Span certDb 25711 25712 :=
  OptReplay.advanceRup certDb 25711 [(677,329), (3682,377), (4733,305), (25081,433), (21379,512)] (by decide +kernel)
private theorem r25712 : OptReplay.Span certDb 25712 25713 :=
  OptReplay.advanceRup certDb 25712 [(677,329), (545,361), (738,257), (7508,456), (21378,384), (25711,353), (7518,480), (7503,320), (2658,393), (24284,496), (2105,401), (5250,273), (7470,512)] (by decide +kernel)
private theorem r25713 : OptReplay.Span certDb 25713 25714 :=
  OptReplay.advanceRup certDb 25713 [(21382,410), (18475,419), (294,395), (21384,498), (21380,426), (2015,512)] (by decide +kernel)
private theorem r25714 : OptReplay.Span certDb 25714 25715 :=
  OptReplay.advanceRup certDb 25714 [(23079,444), (1881,421), (1880,437), (1239,34), (17093,477), (24457,512)] (by decide +kernel)
private theorem r25715 : OptReplay.Span certDb 25715 25716 :=
  OptReplay.advanceRup certDb 25715 [(1248,460), (23334,437), (23575,445), (24106,508), (24,429), (1436,413), (22407,468), (7548,404), (19571,512)] (by decide +kernel)
private theorem r25716 : OptReplay.Span certDb 25716 25717 :=
  OptReplay.advanceRup certDb 25716 [(1248,460), (25424,477), (23334,437), (23697,469), (2329,429), (1251,82), (6650,43), (1100,51), (21394,512)] (by decide +kernel)
private theorem r25717 : OptReplay.Span certDb 25717 25718 :=
  OptReplay.advanceRup certDb 25717 [(25424,477), (23334,437), (23575,445), (7548,412), (23613,397), (1436,509), (181,485), (23666,429), (23364,512)] (by decide +kernel)
private theorem r25718 : OptReplay.Span certDb 25718 25719 :=
  OptReplay.advanceRup certDb 25718 [(748,285), (732,301), (7477,414), (7493,430), (2497,407), (24991,495), (2517,447), (7544,502), (24356,512)] (by decide +kernel)
private theorem r25719 : OptReplay.Span certDb 25719 25720 :=
  OptReplay.advanceRup certDb 25719 [(2497,407), (7544,502), (1796,447), (24356,512)] (by decide +kernel)
private theorem r25720 : OptReplay.Span certDb 25720 25721 :=
  OptReplay.advanceRup certDb 25720 [(4616,309), (4606,325), (4622,285), (7499,438), (7505,454), (7477,414), (2229,512)] (by decide +kernel)
private theorem r25721 : OptReplay.Span certDb 25721 25722 :=
  OptReplay.advanceRup certDb 25721 [(24513,439), (2189,415), (24991,431), (2171,479), (7499,308), (7477,284), (7493,300), (7517,348), (4833,512)] (by decide +kernel)
private theorem r25722 : OptReplay.Span certDb 25722 25723 :=
  OptReplay.advanceRup certDb 25722 [(4818,325), (4833,285), (7505,454), (7477,414), (2514,512)] (by decide +kernel)
private theorem r25723 : OptReplay.Span certDb 25723 25724 :=
  OptReplay.advanceRup certDb 25723 [(25722,301), (7493,430), (2512,455), (2528,415), (7505,324), (7477,284), (4819,512)] (by decide +kernel)
private theorem r25724 : OptReplay.Span certDb 25724 25725 :=
  OptReplay.advanceRup certDb 25724 [(178,415), (2475,479), (1788,503), (7545,462), (23578,512)] (by decide +kernel)
private theorem r25725 : OptReplay.Span certDb 25725 25726 :=
  OptReplay.advanceRup certDb 25725 [(1346,511), (2722,415), (7537,512)] (by decide +kernel)
private theorem r25726 : OptReplay.Span certDb 25726 25727 :=
  OptReplay.advanceRup certDb 25726 [(19474,317), (25123,512)] (by decide +kernel)
private theorem r25727 : OptReplay.Span certDb 25727 25728 :=
  OptReplay.advanceRup certDb 25727 [(4808,261), (18598,316), (402,381), (602,285), (7456,512)] (by decide +kernel)
private theorem r25728 : OptReplay.Span certDb 25728 25729 :=
  OptReplay.advanceRup certDb 25728 [(2522,439), (2512,455), (2528,415), (7499,308), (7505,324), (7477,284), (4985,512)] (by decide +kernel)
private theorem r25729 : OptReplay.Span certDb 25729 25730 :=
  OptReplay.advanceRup certDb 25729 [(641,309), (4585,325), (4588,293), (3884,373), (4589,285), (7499,438), (7505,454), (7477,414), (1856,503), (3105,423), (14111,512)] (by decide +kernel)
private theorem r25730 : OptReplay.Span certDb 25730 25731 :=
  OptReplay.advanceRup certDb 25730 [(3185,415), (2723,479), (7477,284), (7517,348), (23574,512)] (by decide +kernel)
private theorem r25731 : OptReplay.Span certDb 25731 25732 :=
  OptReplay.advanceRup certDb 25731 [(662,257), (441,297), (3713,265), (3708,289), (7447,512)] (by decide +kernel)
private theorem r25732 : OptReplay.Span certDb 25732 25733 :=
  OptReplay.advanceRup certDb 25732 [(662,257), (25731,377), (716,313), (726,281), (19864,353), (7449,512)] (by decide +kernel)
private theorem r25733 : OptReplay.Span certDb 25733 25734 :=
  OptReplay.advanceRup certDb 25733 [(25612,368), (3630,512)] (by decide +kernel)
private theorem r25734 : OptReplay.Span certDb 25734 25735 :=
  OptReplay.advanceRup certDb 25734 [(25347,353), (4168,369), (25378,345), (7511,512)] (by decide +kernel)
private theorem r25735 : OptReplay.Span certDb 25735 25736 :=
  OptReplay.advanceRup certDb 25735 [(5037,339), (5304,307), (7510,464), (21379,432), (280,512)] (by decide +kernel)
private theorem r25736 : OptReplay.Span certDb 25736 25737 :=
  OptReplay.advanceRup certDb 25736 [(3736,273), (25733,512)] (by decide +kernel)
private theorem r25737 : OptReplay.Span certDb 25737 25738 :=
  OptReplay.advanceRup certDb 25737 [(24343,477), (258,453), (23693,445), (25714,501), (23697,405), (23334,437), (25271,389), (7548,412), (25717,59), (23424,508), (1436,512)] (by decide +kernel)
private theorem r25738 : OptReplay.Span certDb 25738 25739 :=
  OptReplay.advanceRup certDb 25738 [(260,429), (258,453), (24343,477), (1254,90), (25737,493), (24350,445), (1260,106), (7563,508), (19675,484), (24488,512)] (by decide +kernel)
private theorem r25739 : OptReplay.Span certDb 25739 25740 :=
  OptReplay.advanceRup certDb 25739 [(1239,34), (258,453), (23821,123), (7329,90), (16982,444), (6805,19), (1233,404), (94,501), (25436,512)] (by decide +kernel)
private theorem r25740 : OptReplay.Span certDb 25740 25741 :=
  OptReplay.advanceRup certDb 25740 [(18198,83), (22399,507), (21382,410), (1248,460), (258,453), (25738,421), (25739,107), (1260,492), (25714,501), (23575,445), (23507,389), (7555,476), (25653,512)] (by decide +kernel)
private theorem r25741 : OptReplay.Span certDb 25741 25742 :=
  OptReplay.advanceRup certDb 25741 [(17282,118), (1090,512)] (by decide +kernel)
private theorem r25742 : OptReplay.Span certDb 25742 25743 :=
  OptReplay.advanceRup certDb 25742 [(1080,119), (17282,512)] (by decide +kernel)
private theorem r25743 : OptReplay.Span certDb 25743 25744 :=
  OptReplay.advanceRup certDb 25743 [(3786,359), (3838,319), (7336,102), (7315,62), (23547,512)] (by decide +kernel)
private theorem r25744 : OptReplay.Span certDb 25744 25745 :=
  OptReplay.advanceRup certDb 25744 [(6751,63), (6702,103), (7315,318), (7336,358), (4186,512)] (by decide +kernel)
private theorem r25745 : OptReplay.Span certDb 25745 25746 :=
  OptReplay.advanceRup certDb 25745 [(1254,476), (19510,107), (1139,67), (1260,492), (25616,445), (20393,452), (262,389), (25671,512)] (by decide +kernel)
private theorem r25746 : OptReplay.Span certDb 25746 25747 :=
  OptReplay.advanceRup certDb 25746 [(471,373), (3387,381), (7514,512)] (by decide +kernel)
private theorem r25747 : OptReplay.Span certDb 25747 25748 :=
  OptReplay.advanceRup certDb 25747 [(18288,33), (1238,292), (4614,317), (4623,285), (1244,56), (1235,24), (24419,512)] (by decide +kernel)
private theorem r25748 : OptReplay.Span certDb 25748 25749 :=
  OptReplay.advanceRup certDb 25748 [(582,281), (25347,265), (7462,512)] (by decide +kernel)
private theorem r25749 : OptReplay.Span certDb 25749 25750 :=
  OptReplay.advanceRup certDb 25749 [(56,465), (59,425), (24150,385), (23590,449), (23591,457), (25231,393), (22748,409), (7558,432), (19329,512)] (by decide +kernel)
private theorem r25750 : OptReplay.Span certDb 25750 25751 :=
  OptReplay.advanceRup certDb 25750 [(3994,299), (19548,291), (7450,512)] (by decide +kernel)
private theorem r25751 : OptReplay.Span certDb 25751 25752 :=
  OptReplay.advanceRup certDb 25751 [(19542,353), (7503,320), (4157,369), (22416,273), (7461,512)] (by decide +kernel)
private theorem r25752 : OptReplay.Span certDb 25752 25753 :=
  OptReplay.advanceRup certDb 25752 [(25736,377), (5066,337), (25734,512)] (by decide +kernel)
private theorem r25753 : OptReplay.Span certDb 25753 25754 :=
  OptReplay.advanceRup certDb 25753 [(25752,257), (4735,353), (726,281), (7449,512)] (by decide +kernel)
private theorem r25754 : OptReplay.Span certDb 25754 25755 :=
  OptReplay.advanceRup certDb 25754 [(4698,345), (25357,369), (7511,512)] (by decide +kernel)
private theorem r25755 : OptReplay.Span certDb 25755 25756 :=
  OptReplay.advanceRup certDb 25755 [(25752,257), (25754,353), (25378,345), (7449,280), (7511,368), (4166,512)] (by decide +kernel)
private theorem r25756 : OptReplay.Span certDb 25756 25757 :=
  OptReplay.advanceRup certDb 25756 [(7478,418), (21386,426), (2392,512)] (by decide +kernel)
private theorem r25757 : OptReplay.Span certDb 25757 25758 :=
  OptReplay.advanceRup certDb 25757 [(568,323), (4066,275), (7451,512)] (by decide +kernel)
private theorem r25758 : OptReplay.Span certDb 25758 25759 :=
  OptReplay.advanceRup certDb 25758 [(19967,459), (7520,360), (23090,482), (4499,289), (2604,419), (7478,512)] (by decide +kernel)
private theorem r25759 : OptReplay.Span certDb 25759 25760 :=
  OptReplay.advanceRup certDb 25759 [(25736,257), (435,297), (3654,289), (7447,512)] (by decide +kernel)
private theorem r25760 : OptReplay.Span certDb 25760 25761 :=
  OptReplay.advanceRup certDb 25760 [(21378,256), (25752,265), (25736,377), (7520,490), (25751,328), (5172,321), (24055,297), (23305,368), (24083,312), (497,337), (716,273), (7510,466), (19448,427), (21868,507), (14116,512)] (by decide +kernel)
private theorem r25761 : OptReplay.Span certDb 25761 25762 :=
  OptReplay.advanceRup certDb 25761 [(662,273), (658,321), (7471,280), (7480,344), (4905,512)] (by decide +kernel)
private theorem r25762 : OptReplay.Span certDb 25762 25763 :=
  OptReplay.advanceRup certDb 25762 [(5056,337), (25736,377), (4157,369), (621,345), (7511,512)] (by decide +kernel)
private theorem r25763 : OptReplay.Span certDb 25763 25764 :=
  OptReplay.advanceRup certDb 25763 [(1118,99), (1123,19), (1257,484), (7297,50), (1233,404), (6810,83), (1906,445), (7329,122), (1245,58), (1065,512)] (by decide +kernel)
private theorem r25764 : OptReplay.Span certDb 25764 25765 :=
  OptReplay.advanceRup certDb 25764 [(7212,43), (7167,75), (1242,428), (1248,460), (1949,512)] (by decide +kernel)
private theorem r25765 : OptReplay.Span certDb 25765 25766 :=
  OptReplay.advanceRup certDb 25765 [(25764,11), (7279,18), (23249,75), (1211,27), (7280,512)] (by decide +kernel)
private theorem r25766 : OptReplay.Span certDb 25766 25767 :=
  OptReplay.advanceRup certDb 25766 [(25765,59), (1245,444), (1906,485), (1958,429), (1257,98), (1242,42), (24608,19), (6950,11), (7279,512)] (by decide +kernel)
private theorem r25767 : OptReplay.Span certDb 25767 25768 :=
  OptReplay.advanceRup certDb 25767 [(25763,107), (25766,405), (1233,18), (24608,99), (24257,11), (1199,3), (7297,50), (7268,42), (7217,512)] (by decide +kernel)
private theorem r25768 : OptReplay.Span certDb 25768 25769 :=
  OptReplay.advanceRup certDb 25768 [(24608,99), (1209,51), (7297,512)] (by decide +kernel)
private theorem r25769 : OptReplay.Span certDb 25769 25770 :=
  OptReplay.advanceRup certDb 25769 [(98,397), (8900,452), (7279,10), (22115,3), (1903,485), (306,389), (1407,509), (25429,461), (1955,421), (7269,82), (1257,98), (7532,428), (1248,74), (1178,43), (1958,445), (6401,123), (24241,512)] (by decide +kernel)
private theorem r25770 : OptReplay.Span certDb 25770 25771 :=
  OptReplay.advanceRup certDb 25770 [(25767,67), (7298,58), (25768,19), (1233,404), (25769,106), (1124,43), (23651,75), (1242,428), (1248,460), (1949,512)] (by decide +kernel)
private theorem r25771 : OptReplay.Span certDb 25771 25772 :=
  OptReplay.advanceRup certDb 25771 [(20467,123), (6796,75), (24853,27), (6792,83), (6768,99), (1124,43), (25441,512)] (by decide +kernel)
private theorem r25772 : OptReplay.Span certDb 25772 25773 :=
  OptReplay.advanceRup certDb 25772 [(25769,106), (25771,59), (1245,444), (1906,485), (1958,429), (1257,98), (1242,42), (6773,83), (6785,3), (7269,512)] (by decide +kernel)
private theorem r25773 : OptReplay.Span certDb 25773 25774 :=
  OptReplay.advanceRup certDb 25773 [(1906,485), (1411,509), (326,413), (1958,429), (324,437), (25089,98), (7534,388), (1242,42), (306,453), (8900,106), (17962,27), (6780,51), (8885,512)] (by decide +kernel)
private theorem r25774 : OptReplay.Span certDb 25774 25775 :=
  OptReplay.advanceRup certDb 25774 [(1263,500), (25770,90), (98,397), (25772,18), (25773,445), (1245,58), (7035,75), (1070,123), (7055,3), (24853,27), (1248,460), (7270,98), (25429,453), (6768,107), (8900,512)] (by decide +kernel)
private theorem r25775 : OptReplay.Span certDb 25775 25776 :=
  OptReplay.advanceRup certDb 25775 [(7563,508), (1408,389), (1406,421), (7532,512)] (by decide +kernel)
private theorem r25776 : OptReplay.Span certDb 25776 25777 :=
  OptReplay.advanceRup certDb 25776 [(4225,311), (4214,343), (7486,358), (7515,382), (20122,512)] (by decide +kernel)
private theorem r25777 : OptReplay.Span certDb 25777 25778 :=
  OptReplay.advanceRup certDb 25777 [(23554,383), (4220,343), (7515,512)] (by decide +kernel)
private theorem r25778 : OptReplay.Span certDb 25778 25779 :=
  OptReplay.advanceRup certDb 25778 [(1105,115), (6942,99), (7297,512)] (by decide +kernel)
private theorem r25779 : OptReplay.Span certDb 25779 25780 :=
  OptReplay.advanceRup certDb 25779 [(1217,47), (25741,15), (7305,298), (7278,266), (4666,512)] (by decide +kernel)
private theorem r25780 : OptReplay.Span certDb 25780 25781 :=
  OptReplay.advanceRup certDb 25780 [(671,307), (4863,291), (4013,371), (7481,512)] (by decide +kernel)
private theorem r25781 : OptReplay.Span certDb 25781 25782 :=
  OptReplay.advanceRup certDb 25781 [(532,315), (4425,283), (7472,512)] (by decide +kernel)
private theorem r25782 : OptReplay.Span certDb 25782 25783 :=
  OptReplay.advanceRup certDb 25782 [(168,425), (2416,409), (19326,512)] (by decide +kernel)
private theorem r25783 : OptReplay.Span certDb 25783 25784 :=
  OptReplay.advanceRup certDb 25783 [(18298,465), (24034,408), (7570,472), (2835,512)] (by decide +kernel)
private theorem r25784 : OptReplay.Span certDb 25784 25785 :=
  OptReplay.advanceRup certDb 25784 [(7527,384), (19407,481), (3091,457), (7566,512)] (by decide +kernel)
private theorem r25785 : OptReplay.Span certDb 25785 25786 :=
  OptReplay.advanceRup certDb 25785 [(2342,419), (156,403), (24827,474), (21381,466), (24651,512)] (by decide +kernel)
private theorem r25786 : OptReplay.Span certDb 25786 25787 :=
  OptReplay.advanceRup certDb 25786 [(438,337), (618,329), (3688,297), (7489,512)] (by decide +kernel)
private theorem r25787 : OptReplay.Span certDb 25787 25788 :=
  OptReplay.advanceRup certDb 25787 [(23485,507), (2363,411), (21382,512)] (by decide +kernel)
private theorem r25788 : OptReplay.Span certDb 25788 25789 :=
  OptReplay.advanceRup certDb 25788 [(3074,457), (2838,473), (358,393), (7539,512)] (by decide +kernel)
private theorem r25789 : OptReplay.Span certDb 25789 25790 :=
  OptReplay.advanceRup certDb 25789 [(103,467), (100,403), (21381,512)] (by decide +kernel)
private theorem r25790 : OptReplay.Span certDb 25790 25791 :=
  OptReplay.advanceRup certDb 25790 [(7488,296), (677,329), (4733,305), (21391,512)] (by decide +kernel)
private theorem r25791 : OptReplay.Span certDb 25791 25792 :=
  OptReplay.advanceRup certDb 25791 [(25525,369), (3684,273), (3682,297), (25612,257), (21386,512)] (by decide +kernel)
private theorem r25792 : OptReplay.Span certDb 25792 25793 :=
  OptReplay.advanceRup certDb 25792 [(7339,110), (6237,127), (6720,47), (13983,512)] (by decide +kernel)
private theorem r25793 : OptReplay.Span certDb 25793 25794 :=
  OptReplay.advanceRup certDb 25793 [(4217,343), (23632,263), (7328,86), (13939,22), (6979,512)] (by decide +kernel)
private theorem r25794 : OptReplay.Span certDb 25794 25795 :=
  OptReplay.advanceRup certDb 25794 [(7333,94), (25793,367), (7339,110), (25792,318), (6722,23), (4947,343), (5197,263), (13939,512)] (by decide +kernel)
private theorem r25795 : OptReplay.Span certDb 25795 25796 :=
  OptReplay.advanceRup certDb 25795 [(25794,350), (4768,303), (584,343), (7305,46), (7328,86), (1216,15), (7095,23), (7278,270), (13939,262), (4776,512)] (by decide +kernel)
private theorem r25796 : OptReplay.Span certDb 25796 25797 :=
  OptReplay.advanceRup certDb 25796 [(25795,70), (1151,95), (7333,350), (4768,303), (584,343), (7305,46), (7328,86), (7080,512)] (by decide +kernel)
private theorem r25797 : OptReplay.Span certDb 25797 25798 :=
  OptReplay.advanceRup certDb 25797 [(7082,15), (7080,47), (7278,270), (7305,302), (4784,512)] (by decide +kernel)
private theorem r25798 : OptReplay.Span certDb 25798 25799 :=
  OptReplay.advanceRup certDb 25798 [(25796,327), (7319,70), (1151,95), (7333,350), (25797,87), (7328,342), (632,303), (4749,271), (7305,46), (7278,14), (1216,512)] (by decide +kernel)
private theorem r25799 : OptReplay.Span certDb 25799 25800 :=
  OptReplay.advanceRup certDb 25799 [(632,303), (4749,271), (4743,319), (7305,46), (7278,14), (13973,94), (6996,512)] (by decide +kernel)
private theorem r25800 : OptReplay.Span certDb 25800 25801 :=
  OptReplay.advanceRup certDb 25800 [(7319,70), (25799,343), (7328,86), (1170,23), (24611,95), (13973,318), (4777,271), (21315,366), (3744,375), (7278,14), (13950,110), (6729,512)] (by decide +kernel)
private theorem r25801 : OptReplay.Span certDb 25801 25802 :=
  OptReplay.advanceRup certDb 25801 [(25800,326), (4768,303), (584,343), (4769,287), (3795,375), (7305,46), (7328,86), (7291,30), (22803,111), (7096,23), (7339,366), (13950,270), (4208,512)] (by decide +kernel)
private theorem r25802 : OptReplay.Span certDb 25802 25803 :=
  OptReplay.advanceRup certDb 25802 [(7328,86), (20164,31), (24611,71), (7291,286), (4235,367), (5207,263), (7339,110), (13939,22), (6712,512)] (by decide +kernel)
private theorem r25803 : OptReplay.Span certDb 25803 25804 :=
  OptReplay.advanceRup certDb 25803 [(25802,342), (632,303), (631,263), (4217,367), (7305,46), (13938,14), (7339,110), (17722,7), (6693,103), (24347,512)] (by decide +kernel)
private theorem r25804 : OptReplay.Span certDb 25804 25805 :=
  OptReplay.advanceRup certDb 25804 [(25798,39), (25801,351), (7333,94), (25803,327), (7319,70), (24611,87), (7328,342), (632,303), (7305,46), (6717,111), (6996,15), (7339,366), (7278,270), (4222,512)] (by decide +kernel)
private theorem r25805 : OptReplay.Span certDb 25805 25806 :=
  OptReplay.advanceRup certDb 25805 [(24611,87), (6996,15), (6286,127), (7278,270), (23144,359), (13992,374), (23567,512)] (by decide +kernel)
private theorem r25806 : OptReplay.Span certDb 25806 25807 :=
  OptReplay.advanceRup certDb 25806 [(1147,79), (24611,87), (25805,47), (7305,302), (7308,54), (512,271), (18446,375), (6995,23), (7278,14), (13950,110), (24078,512)] (by decide +kernel)
private theorem r25807 : OptReplay.Span certDb 25807 25808 :=
  OptReplay.advanceRup certDb 25807 [(7319,70), (24611,87), (7328,342), (25806,367), (7339,110), (6717,47), (6236,127), (7305,302), (13992,374), (18446,512)] (by decide +kernel)
private theorem r25808 : OptReplay.Span certDb 25808 25809 :=
  OptReplay.advanceRup certDb 25808 [(7305,302), (4953,271), (4948,319), (7278,14), (13983,126), (6239,512)] (by decide +kernel)
private theorem r25809 : OptReplay.Span certDb 25809 25810 :=
  OptReplay.advanceRup certDb 25809 [(7339,110), (25808,46), (1051,127), (22803,87), (13992,374), (3812,271), (7278,14), (25742,7), (6693,103), (24347,512)] (by decide +kernel)
private theorem r25810 : OptReplay.Span certDb 25810 25811 :=
  OptReplay.advanceRup certDb 25810 [(25809,366), (3748,375), (4219,271), (4218,303), (7278,14), (7305,46), (6292,127), (6978,87), (13992,512)] (by decide +kernel)
private theorem r25811 : OptReplay.Span certDb 25811 25812 :=
  OptReplay.advanceRup certDb 25811 [(24611,71), (23632,263), (4239,271), (13939,22), (7278,14), (6983,512)] (by decide +kernel)
private theorem r25812 : OptReplay.Span certDb 25812 25813 :=
  OptReplay.advanceRup certDb 25812 [(7333,94), (25807,326), (25810,343), (7328,86), (20164,31), (1053,127), (7291,286), (25811,367), (7339,110), (22803,47), (6713,15), (23140,271), (7278,512)] (by decide +kernel)
private theorem r25813 : OptReplay.Span certDb 25813 25814 :=
  OptReplay.advanceRup certDb 25813 [(589,295), (584,343), (588,319), (23501,271), (7328,86), (18939,302), (7278,14), (4206,367), (7339,110), (22803,47), (6243,127), (13983,512)] (by decide +kernel)
private theorem r25814 : OptReplay.Span certDb 25814 25815 :=
  OptReplay.advanceRup certDb 25814 [(24611,95), (1167,79), (13973,318), (22816,367), (7339,110), (6729,15), (25625,31), (7282,512)] (by decide +kernel)
private theorem r25815 : OptReplay.Span certDb 25815 25816 :=
  OptReplay.advanceRup certDb 25815 [(583,335), (7339,110), (7507,358), (4508,287), (4509,263), (7291,30), (6718,95), (6748,15), (13973,318), (13938,302), (4744,512)] (by decide +kernel)
private theorem r25816 : OptReplay.Span certDb 25816 25817 :=
  OptReplay.advanceRup certDb 25816 [(25804,311), (25812,350), (25813,327), (7319,70), (25814,87), (7328,342), (25815,366), (4199,319), (4200,303), (4202,271), (13973,94), (7305,46), (7278,14), (6996,512)] (by decide +kernel)
private theorem r25817 : OptReplay.Span certDb 25817 25818 :=
  OptReplay.advanceRup certDb 25817 [(4200,303), (4202,271), (7305,46), (7278,14), (1216,512)] (by decide +kernel)
private theorem r25818 : OptReplay.Span certDb 25818 25819 :=
  OptReplay.advanceRup certDb 25818 [(25817,367), (7339,110), (6745,47), (6247,127), (7305,302), (13983,318), (4744,512)] (by decide +kernel)
private theorem r25819 : OptReplay.Span certDb 25819 25820 :=
  OptReplay.advanceRup certDb 25819 [(25818,343), (7328,86), (7082,15), (7080,47), (6301,127), (7278,270), (7305,302), (512,367), (4778,319), (13983,512)] (by decide +kernel)
private theorem r25820 : OptReplay.Span certDb 25820 25821 :=
  OptReplay.advanceRup certDb 25820 [(25819,71), (7319,326), (589,295), (584,343), (588,319), (23501,271), (18939,302), (7328,86), (7278,14), (4772,263), (7099,23), (13939,512)] (by decide +kernel)
private theorem r25821 : OptReplay.Span certDb 25821 25822 :=
  OptReplay.advanceRup certDb 25821 [(1151,71), (7328,86), (6976,47), (1145,79), (6853,103), (6979,23), (7305,302), (7321,110), (13939,262), (6713,15), (729,271), (7278,512)] (by decide +kernel)
private theorem r25822 : OptReplay.Span certDb 25822 25823 :=
  OptReplay.advanceRup certDb 25822 [(4948,319), (4218,367), (25792,512)] (by decide +kernel)
private theorem r25823 : OptReplay.Span certDb 25823 25824 :=
  OptReplay.advanceRup certDb 25823 [(25804,311), (25816,38), (25820,351), (7333,94), (1151,71), (7319,326), (25821,342), (23500,383), (25822,303), (7305,46), (1216,15), (6720,111), (7278,270), (7339,366), (23538,512)] (by decide +kernel)
private theorem r25824 : OptReplay.Span certDb 25824 25825 :=
  OptReplay.advanceRup certDb 25824 [(23632,263), (512,303), (13938,512)] (by decide +kernel)
private theorem r25825 : OptReplay.Span certDb 25825 25826 :=
  OptReplay.advanceRup certDb 25825 [(509,367), (3290,383), (7339,110), (7345,126), (6243,512)] (by decide +kernel)
private theorem r25826 : OptReplay.Span certDb 25826 25827 :=
  OptReplay.advanceRup certDb 25826 [(1170,87), (6322,127), (7328,342), (7345,382), (384,512)] (by decide +kernel)
private theorem r25827 : OptReplay.Span certDb 25827 25828 :=
  OptReplay.advanceRup certDb 25827 [(6660,115), (1263,500), (7329,122), (1904,445), (6444,59), (1245,512)] (by decide +kernel)
private theorem r25828 : OptReplay.Span certDb 25828 25829 :=
  OptReplay.advanceRup certDb 25828 [(7100,59), (1178,43), (1245,444), (1242,428), (18043,512)] (by decide +kernel)
private theorem r25829 : OptReplay.Span certDb 25829 25830 :=
  OptReplay.advanceRup certDb 25829 [(1158,67), (1904,501), (2568,453), (25396,493), (1263,114), (8900,106), (6579,512)] (by decide +kernel)
private theorem r25830 : OptReplay.Span certDb 25830 25831 :=
  OptReplay.advanceRup certDb 25830 [(21384,418), (1158,67), (23543,99), (1257,484), (25829,445), (1245,58), (7035,19), (6796,107), (7033,51), (1233,404), (23242,114), (20120,27), (22672,501), (19511,421), (18415,436), (2265,493), (2569,453), (8900,512)] (by decide +kernel)
private theorem r25831 : OptReplay.Span certDb 25831 25832 :=
  OptReplay.advanceRup certDb 25831 [(21384,418), (22672,501), (1242,428), (8900,452), (182,421), (1463,509), (2569,437), (16475,122), (18415,50), (23685,2), (6354,512)] (by decide +kernel)
private theorem r25832 : OptReplay.Span certDb 25832 25833 :=
  OptReplay.advanceRup certDb 25832 [(2269,413), (24,509), (2265,437), (24874,512)] (by decide +kernel)
private theorem r25833 : OptReplay.Span certDb 25833 25834 :=
  OptReplay.advanceRup certDb 25833 [(1138,27), (1095,51), (8885,512)] (by decide +kernel)
private theorem r25834 : OptReplay.Span certDb 25834 25835 :=
  OptReplay.advanceRup certDb 25834 [(25396,493), (321,437), (22961,512)] (by decide +kernel)
private theorem r25835 : OptReplay.Span certDb 25835 25836 :=
  OptReplay.advanceRup certDb 25835 [(21384,418), (6609,115), (24608,19), (1263,500), (25770,492), (1233,404), (86,512)] (by decide +kernel)
private theorem r25836 : OptReplay.Span certDb 25836 25837 :=
  OptReplay.advanceRup certDb 25836 [(1120,107), (2265,493), (321,445), (2569,453), (1245,58), (8900,66), (7165,512)] (by decide +kernel)
private theorem r25837 : OptReplay.Span certDb 25837 25838 :=
  OptReplay.advanceRup certDb 25837 [(182,453), (2329,493), (17748,67), (8900,512)] (by decide +kernel)
private theorem r25838 : OptReplay.Span certDb 25838 25839 :=
  OptReplay.advanceRup certDb 25838 [(1189,51), (1178,83), (1191,11), (1120,107), (103,499), (21384,418), (234,443), (21868,507), (25713,459), (25836,437), (25837,421), (18415,500), (21568,476), (22643,26), (24218,58), (7180,512)] (by decide +kernel)
private theorem r25839 : OptReplay.Span certDb 25839 25840 :=
  OptReplay.advanceRup certDb 25839 [(22640,421), (98,397), (1911,389), (7532,512)] (by decide +kernel)
private theorem r25840 : OptReplay.Span certDb 25840 25841 :=
  OptReplay.advanceRup certDb 25840 [(1189,51), (2577,445), (19511,26), (1245,58), (7180,512)] (by decide +kernel)
private theorem r25841 : OptReplay.Span certDb 25841 25842 :=
  OptReplay.advanceRup certDb 25841 [(1189,51), (1191,11), (103,499), (21384,418), (234,443), (21868,507), (25713,459), (6630,91), (6341,123), (6665,19), (6614,99), (1233,404), (25838,429), (25839,501), (25840,421), (18415,436), (180,461), (2581,397), (342,413), (7543,476), (22459,512)] (by decide +kernel)
private theorem r25842 : OptReplay.Span certDb 25842 25843 :=
  OptReplay.advanceRup certDb 25842 [(1189,51), (1191,11), (1120,107), (103,499), (21384,418), (234,443), (21868,507), (25713,459), (25841,115), (7297,98), (1263,500), (7279,18), (6937,59), (85,493), (23249,67), (1245,444), (8900,452), (1902,512)] (by decide +kernel)
private theorem r25843 : OptReplay.Span certDb 25843 25844 :=
  OptReplay.advanceRup certDb 25843 [(587,335), (592,295), (593,287), (7296,38), (7291,30), (6321,127), (7345,382), (3241,367), (3266,359), (7507,512)] (by decide +kernel)
private theorem r25844 : OptReplay.Span certDb 25844 25845 :=
  OptReplay.advanceRup certDb 25844 [(6747,111), (7209,31), (7339,366), (13950,374), (7291,286), (3746,512)] (by decide +kernel)
private theorem r25845 : OptReplay.Span certDb 25845 25846 :=
  OptReplay.advanceRup certDb 25845 [(25844,39), (7296,294), (590,319), (13973,94), (6719,111), (25130,54), (7339,366), (13950,374), (6994,31), (3746,287), (7291,512)] (by decide +kernel)
private theorem r25846 : OptReplay.Span certDb 25846 25847 :=
  OptReplay.advanceRup certDb 25846 [(25845,22), (7000,95), (7210,39), (13973,318), (7296,294), (590,512)] (by decide +kernel)
private theorem r25847 : OptReplay.Span certDb 25847 25848 :=
  OptReplay.advanceRup certDb 25847 [(7319,70), (25843,271), (7278,14), (25846,512)] (by decide +kernel)
private theorem r25848 : OptReplay.Span certDb 25848 25849 :=
  OptReplay.advanceRup certDb 25848 [(584,343), (7099,23), (7082,71), (6308,127), (13939,262), (7345,382), (3291,512)] (by decide +kernel)
private theorem r25849 : OptReplay.Span certDb 25849 25850 :=
  OptReplay.advanceRup certDb 25849 [(7095,47), (6255,127), (13983,512)] (by decide +kernel)
private theorem r25850 : OptReplay.Span certDb 25850 25851 :=
  OptReplay.advanceRup certDb 25850 [(25847,326), (589,295), (584,343), (588,319), (7296,38), (7328,86), (25848,15), (7278,270), (593,287), (4776,263), (4208,367), (7291,30), (7339,110), (25849,23), (13939,70), (6728,47), (6301,127), (13983,512)] (by decide +kernel)
private theorem r25851 : OptReplay.Span certDb 25851 25852 :=
  OptReplay.advanceRup certDb 25851 [(595,349), (636,333), (639,277), (640,261), (7517,478), (7509,462), (7473,406), (7453,390), (2706,512)] (by decide +kernel)
private theorem r25852 : OptReplay.Span certDb 25852 25853 :=
  OptReplay.advanceRup certDb 25852 [(23520,333), (23585,277), (17136,317), (7467,268), (7474,308), (4336,512)] (by decide +kernel)
private theorem r25853 : OptReplay.Span certDb 25853 25854 :=
  OptReplay.advanceRup certDb 25853 [(19464,40), (8943,512)] (by decide +kernel)
private theorem r25854 : OptReplay.Span certDb 25854 25855 :=
  OptReplay.advanceRup certDb 25854 [(10055,105), (10766,65), (7318,96), (21775,1), (13310,81), (10421,17), (7265,512)] (by decide +kernel)
private theorem r25855 : OptReplay.Span certDb 25855 25856 :=
  OptReplay.advanceRup certDb 25855 [(22902,65), (10327,81), (10416,1), (10414,17), (7265,512)] (by decide +kernel)
private theorem r25856 : OptReplay.Span certDb 25856 25857 :=
  OptReplay.advanceRup certDb 25856 [(25855,97), (10057,105), (10767,65), (7318,512)] (by decide +kernel)
private theorem r25857 : OptReplay.Span certDb 25857 25858 :=
  OptReplay.advanceRup certDb 25857 [(636,325), (396,381), (23513,301), (3857,365), (7495,512)] (by decide +kernel)
private theorem r25858 : OptReplay.Span certDb 25858 25859 :=
  OptReplay.advanceRup certDb 25858 [(23495,303), (547,327), (7493,428), (7458,262), (24508,397), (4540,271), (7465,512)] (by decide +kernel)
private theorem r25859 : OptReplay.Span certDb 25859 25860 :=
  OptReplay.advanceRup certDb 25859 [(22433,413), (221,445), (183,389), (7548,436), (25671,493), (2569,429), (19786,512)] (by decide +kernel)
private theorem r25860 : OptReplay.Span certDb 25860 25861 :=
  OptReplay.advanceRup certDb 25860 [(25859,453), (7533,388), (7505,326), (25139,429), (7493,302), (20469,509), (3317,383), (7525,512)] (by decide +kernel)
private theorem r25861 : OptReplay.Span certDb 25861 25862 :=
  OptReplay.advanceRup certDb 25861 [(19930,429), (27,509), (7493,302), (7525,382), (665,271), (3215,375), (663,311), (3317,327), (7468,366), (24920,512)] (by decide +kernel)
private theorem r25862 : OptReplay.Span certDb 25862 25863 :=
  OptReplay.advanceRup certDb 25862 [(25861,469), (25860,485), (7519,358), (23495,303), (25858,342), (7493,428), (3267,383), (24511,500), (7525,508), (20,512)] (by decide +kernel)
private theorem r25863 : OptReplay.Span certDb 25863 25864 :=
  OptReplay.advanceRup certDb 25863 [(23495,303), (4538,271), (7493,428), (7465,396), (24508,512)] (by decide +kernel)
private theorem r25864 : OptReplay.Span certDb 25864 25865 :=
  OptReplay.advanceRup certDb 25864 [(25862,278), (25863,359), (7519,484), (22433,413), (25860,468), (19930,429), (27,509), (2535,389), (7493,302), (7525,382), (3342,287), (5101,263), (16752,512)] (by decide +kernel)
private theorem r25865 : OptReplay.Span certDb 25865 25866 :=
  OptReplay.advanceRup certDb 25865 [(7465,396), (2572,453), (3195,437), (1471,509), (7505,326), (7499,310), (7525,382), (3318,287), (5077,263), (17728,512)] (by decide +kernel)
private theorem r25866 : OptReplay.Span certDb 25866 25867 :=
  OptReplay.advanceRup certDb 25866 [(1904,501), (325,421), (14113,512)] (by decide +kernel)
private theorem r25867 : OptReplay.Span certDb 25867 25868 :=
  OptReplay.advanceRup certDb 25867 [(507,367), (25333,326), (5093,295), (3822,375), (5087,319), (25866,445), (14120,492), (2329,421), (85,501), (14113,512)] (by decide +kernel)
private theorem r25868 : OptReplay.Span certDb 25868 25869 :=
  OptReplay.advanceRup certDb 25868 [(22459,428), (25865,270), (507,367), (25867,311), (7499,436), (2265,493), (321,445), (2569,453), (1468,509), (14120,318), (7505,326), (7525,382), (20197,512)] (by decide +kernel)
private theorem r25869 : OptReplay.Span certDb 25869 25870 :=
  OptReplay.advanceRup certDb 25869 [(25864,404), (25868,485), (7519,358), (23495,303), (547,327), (7493,428), (7505,452), (1514,509), (306,389), (2761,413), (7534,512)] (by decide +kernel)
private theorem r25870 : OptReplay.Span certDb 25870 25871 :=
  OptReplay.advanceRup certDb 25870 [(1514,509), (306,389), (2761,413), (7534,512)] (by decide +kernel)
private theorem r25871 : OptReplay.Span certDb 25871 25872 :=
  OptReplay.advanceRup certDb 25871 [(25870,453), (7568,492), (86,501), (2329,421), (2325,437), (7554,512)] (by decide +kernel)
private theorem r25872 : OptReplay.Span certDb 25872 25873 :=
  OptReplay.advanceRup certDb 25872 [(7568,492), (7505,326), (23630,509), (3276,383), (7525,512)] (by decide +kernel)
private theorem r25873 : OptReplay.Span certDb 25873 25874 :=
  OptReplay.advanceRup certDb 25873 [(7519,358), (25871,429), (7493,302), (25872,452), (143,493), (261,469), (22266,437), (7562,512)] (by decide +kernel)
private theorem r25874 : OptReplay.Span certDb 25874 25875 :=
  OptReplay.advanceRup certDb 25874 [(22459,428), (143,493), (221,445), (3125,397), (3119,437), (1514,509), (2571,413), (7465,270), (7499,310), (7525,382), (14100,286), (25330,326), (5200,319), (3251,367), (14120,512)] (by decide +kernel)
private theorem r25875 : OptReplay.Span certDb 25875 25876 :=
  OptReplay.advanceRup certDb 25875 [(392,263), (3251,367), (3226,375), (3328,295), (3336,303), (7457,270), (25866,445), (5200,319), (14120,512)] (by decide +kernel)
private theorem r25876 : OptReplay.Span certDb 25876 25877 :=
  OptReplay.advanceRup certDb 25876 [(3832,375), (3331,295), (14113,512)] (by decide +kernel)
private theorem r25877 : OptReplay.Span certDb 25877 25878 :=
  OptReplay.advanceRup certDb 25877 [(7517,476), (25873,484), (25874,453), (7505,326), (22459,428), (25875,287), (17729,270), (14100,412), (2586,421), (23700,445), (1909,501), (25876,319), (14120,366), (16808,294), (4238,512)] (by decide +kernel)
private theorem r25878 : OptReplay.Span certDb 25878 25879 :=
  OptReplay.advanceRup certDb 25878 [(7517,476), (25873,484), (25874,453), (7505,326), (25877,383), (7525,508), (21485,397), (29,413), (7465,270), (14100,286), (5200,319), (5288,303), (23538,367), (7497,512)] (by decide +kernel)
private theorem r25879 : OptReplay.Span certDb 25879 25880 :=
  OptReplay.advanceRup certDb 25879 [(7499,436), (2581,397), (342,413), (1468,509), (7465,270), (14100,286), (7525,382), (5200,319), (5211,295), (3343,303), (18939,512)] (by decide +kernel)
private theorem r25880 : OptReplay.Span certDb 25880 25881 :=
  OptReplay.advanceRup certDb 25880 [(7517,476), (25873,484), (22459,428), (25874,453), (7505,326), (25879,310), (25878,492), (85,501), (2269,413), (24,509), (2268,421), (14100,286), (7525,382), (3226,375), (3328,295), (14113,512)] (by decide +kernel)
private theorem r25881 : OptReplay.Span certDb 25881 25882 :=
  OptReplay.advanceRup certDb 25881 [(382,359), (7519,484), (2253,445), (85,501), (23506,397), (24511,429), (7465,270), (7493,302), (3343,512)] (by decide +kernel)
private theorem r25882 : OptReplay.Span certDb 25882 25883 :=
  OptReplay.advanceRup certDb 25882 [(7517,476), (25881,287), (7469,270), (14100,412), (2255,485), (1868,501), (7519,358), (24511,429), (3283,303), (7493,512)] (by decide +kernel)
private theorem r25883 : OptReplay.Span certDb 25883 25884 :=
  OptReplay.advanceRup certDb 25883 [(7517,476), (25882,383), (7525,508), (21485,397), (24,429), (29,413), (7465,270), (20469,485), (14100,286), (4548,359), (7519,512)] (by decide +kernel)
private theorem r25884 : OptReplay.Span certDb 25884 25885 :=
  OptReplay.advanceRup certDb 25884 [(7517,476), (7505,326), (25883,493), (24535,421), (7568,484), (25154,437), (22433,413), (7548,444), (7499,310), (22432,509), (14100,286), (1891,501), (7525,382), (3328,295), (14113,374), (3226,512)] (by decide +kernel)
private theorem r25885 : OptReplay.Span certDb 25885 25886 :=
  OptReplay.advanceRup certDb 25885 [(221,445), (7525,382), (7563,428), (24511,500), (19930,469), (24508,397), (23576,437), (25859,485), (7465,270), (7499,310), (7519,358), (22219,367), (17709,326), (3275,319), (14120,512)] (by decide +kernel)
private theorem r25886 : OptReplay.Span certDb 25886 25887 :=
  OptReplay.advanceRup certDb 25886 [(221,445), (25885,508), (27,469), (29,413), (20,501), (25859,485), (14100,286), (24511,429), (7519,358), (7493,302), (4551,319), (4191,367), (14120,512)] (by decide +kernel)
private theorem r25887 : OptReplay.Span certDb 25887 25888 :=
  OptReplay.advanceRup certDb 25887 [(7517,476), (25869,335), (25880,405), (25884,452), (25886,492), (23646,436), (2313,413), (2285,397), (25882,383), (18479,509), (7525,512)] (by decide +kernel)
private theorem r25888 : OptReplay.Span certDb 25888 25889 :=
  OptReplay.advanceRup certDb 25888 [(17093,436), (25424,421), (25653,388), (180,485), (3037,397), (21449,509), (25139,429), (7519,358), (7465,270), (7525,382), (7493,302), (3283,512)] (by decide +kernel)
private theorem r25889 : OptReplay.Span certDb 25889 25890 :=
  OptReplay.advanceRup certDb 25889 [(24535,421), (21449,509), (23455,388), (23576,501), (3037,397), (7542,512)] (by decide +kernel)
private theorem r25890 : OptReplay.Span certDb 25890 25891 :=
  OptReplay.advanceRup certDb 25890 [(24535,421), (7542,500), (7465,270), (25138,388), (25139,429), (7493,302), (7563,444), (4556,359), (1891,485), (7519,512)] (by decide +kernel)
private theorem r25891 : OptReplay.Span certDb 25891 25892 :=
  OptReplay.advanceRup certDb 25891 [(218,453), (25888,493), (24535,421), (21449,509), (25889,437), (7499,310), (25890,396), (290,413), (24508,429), (24441,501), (7548,444), (20104,512)] (by decide +kernel)
private theorem r25892 : OptReplay.Span certDb 25892 25893 :=
  OptReplay.advanceRup certDb 25892 [(98,501), (2564,485), (7554,512)] (by decide +kernel)
private theorem r25893 : OptReplay.Span certDb 25893 25894 :=
  OptReplay.advanceRup certDb 25893 [(22167,367), (7525,382), (17797,421), (20104,445), (25876,319), (14120,512)] (by decide +kernel)
private theorem r25894 : OptReplay.Span certDb 25894 25895 :=
  OptReplay.advanceRup certDb 25894 [(17797,421), (25891,404), (7465,270), (25893,500), (1927,389), (1949,429), (7532,512)] (by decide +kernel)
private theorem r25895 : OptReplay.Span certDb 25895 25896 :=
  OptReplay.advanceRup certDb 25895 [(25891,404), (218,453), (17797,421), (25894,396), (373,389), (19002,437), (25892,512)] (by decide +kernel)
private theorem r25896 : OptReplay.Span certDb 25896 25897 :=
  OptReplay.advanceRup certDb 25896 [(25891,404), (218,453), (25895,508), (21485,397), (21449,420), (7465,270), (25132,445), (23690,485), (1483,429), (22167,367), (14120,318), (7519,358), (7493,302), (4542,512)] (by decide +kernel)
private theorem r25897 : OptReplay.Span certDb 25897 25898 :=
  OptReplay.advanceRup certDb 25897 [(7517,476), (25887,460), (218,453), (7505,326), (25891,404), (25896,492), (17093,436), (25673,421), (25653,388), (3036,512)] (by decide +kernel)
private theorem r25898 : OptReplay.Span certDb 25898 25899 :=
  OptReplay.advanceRup certDb 25898 [(218,453), (25891,404), (7505,326), (25896,492), (17093,436), (25673,421), (25653,388), (3036,512)] (by decide +kernel)
private theorem r25899 : OptReplay.Span certDb 25899 25900 :=
  OptReplay.advanceRup certDb 25899 [(23334,437), (139,453), (7499,310), (7555,444), (7505,326), (4768,303), (25396,429), (7493,512)] (by decide +kernel)
private theorem r25900 : OptReplay.Span certDb 25900 25901 :=
  OptReplay.advanceRup certDb 25900 [(589,295), (4768,303), (3795,375), (4513,359), (7493,428), (14113,500), (7519,484), (1904,512)] (by decide +kernel)
private theorem r25901 : OptReplay.Span certDb 25901 25902 :=
  OptReplay.advanceRup certDb 25901 [(7555,444), (7505,326), (589,295), (25900,311), (23501,271), (7499,436), (7465,396), (180,485), (1957,501), (7519,358), (14113,374), (3768,512)] (by decide +kernel)
private theorem r25902 : OptReplay.Span certDb 25902 25903 :=
  OptReplay.advanceRup certDb 25902 [(588,319), (589,295), (3263,383), (4515,271), (504,367), (3768,375), (7525,508), (7465,396), (14120,444), (14113,500), (1412,512)] (by decide +kernel)
private theorem r25903 : OptReplay.Span certDb 25903 25904 :=
  OptReplay.advanceRup certDb 25903 [(181,413), (180,437), (24098,445), (23577,405), (7548,512)] (by decide +kernel)
private theorem r25904 : OptReplay.Span certDb 25904 25905 :=
  OptReplay.advanceRup certDb 25904 [(7499,310), (7554,500), (4518,271), (7465,396), (98,405), (290,413), (7548,512)] (by decide +kernel)
private theorem r25905 : OptReplay.Span certDb 25905 25906 :=
  OptReplay.advanceRup certDb 25905 [(288,413), (1954,389), (1401,509), (7534,512)] (by decide +kernel)
private theorem r25906 : OptReplay.Span certDb 25906 25907 :=
  OptReplay.advanceRup certDb 25906 [(447,367), (3769,319), (14120,512)] (by decide +kernel)
private theorem r25907 : OptReplay.Span certDb 25907 25908 :=
  OptReplay.advanceRup certDb 25907 [(25903,485), (7519,358), (258,469), (25904,436), (25905,501), (7572,508), (21480,429), (7493,302), (25906,375), (14113,294), (590,319), (4190,367), (14120,512)] (by decide +kernel)
private theorem r25908 : OptReplay.Span certDb 25908 25909 :=
  OptReplay.advanceRup certDb 25908 [(25898,477), (25899,493), (25901,452), (25903,485), (7519,358), (25907,444), (17708,500), (1953,397), (1952,437), (7465,270), (7499,310), (4518,512)] (by decide +kernel)
private theorem r25909 : OptReplay.Span certDb 25909 25910 :=
  OptReplay.advanceRup certDb 25909 [(325,429), (19952,397), (24352,453), (7493,302), (7465,270), (7505,326), (4771,512)] (by decide +kernel)
private theorem r25910 : OptReplay.Span certDb 25910 25911 :=
  OptReplay.advanceRup certDb 25910 [(588,319), (504,367), (14120,512)] (by decide +kernel)
private theorem r25911 : OptReplay.Span certDb 25911 25912 :=
  OptReplay.advanceRup certDb 25911 [(1950,413), (23079,493), (25910,327), (7505,452), (1955,405), (25905,437), (7548,512)] (by decide +kernel)
private theorem r25912 : OptReplay.Span certDb 25912 25913 :=
  OptReplay.advanceRup certDb 25912 [(139,493), (258,469), (3022,397), (7572,508), (7542,404), (7465,270), (18477,437), (4518,311), (7499,512)] (by decide +kernel)
private theorem r25913 : OptReplay.Span certDb 25913 25914 :=
  OptReplay.advanceRup certDb 25913 [(25908,420), (25898,477), (7519,358), (25909,445), (25911,501), (25912,453), (7505,326), (4513,311), (25910,492), (7499,436), (23334,512)] (by decide +kernel)
private theorem r25914 : OptReplay.Span certDb 25914 25915 :=
  OptReplay.advanceRup certDb 25914 [(25898,477), (25908,420), (25913,484), (182,453), (181,413), (180,437), (186,389), (24974,445), (7505,326), (7499,310), (7548,404), (24097,508), (4768,303), (23510,429), (7493,512)] (by decide +kernel)
private theorem r25915 : OptReplay.Span certDb 25915 25916 :=
  OptReplay.advanceRup certDb 25915 [(182,453), (184,437), (7505,326), (7499,310), (588,319), (4768,303), (4769,287), (7493,428), (2268,493), (325,445), (2584,413), (14120,366), (14100,334), (505,512)] (by decide +kernel)
private theorem r25916 : OptReplay.Span certDb 25916 25917 :=
  OptReplay.advanceRup certDb 25916 [(7505,326), (7568,492), (3263,383), (4515,271), (7525,508), (7465,396), (20064,512)] (by decide +kernel)
private theorem r25917 : OptReplay.Span certDb 25917 25918 :=
  OptReplay.advanceRup certDb 25917 [(4515,271), (25910,492), (7465,396), (2315,512)] (by decide +kernel)
private theorem r25918 : OptReplay.Span certDb 25918 25919 :=
  OptReplay.advanceRup certDb 25918 [(2314,429), (2315,397), (1438,509), (7493,302), (7465,270), (7525,382), (3283,512)] (by decide +kernel)
private theorem r25919 : OptReplay.Span certDb 25919 25920 :=
  OptReplay.advanceRup certDb 25919 [(222,477), (7465,270), (7543,412), (4518,311), (3121,437), (7499,512)] (by decide +kernel)
private theorem r25920 : OptReplay.Span certDb 25920 25921 :=
  OptReplay.advanceRup certDb 25920 [(4211,287), (24920,335), (14100,512)] (by decide +kernel)
private theorem r25921 : OptReplay.Span certDb 25921 25922 :=
  OptReplay.advanceRup certDb 25921 [(4760,335), (4551,287), (14100,512)] (by decide +kernel)
private theorem r25922 : OptReplay.Span certDb 25922 25923 :=
  OptReplay.advanceRup certDb 25922 [(25921,319), (25918,493), (25917,327), (14120,366), (4187,311), (25920,512)] (by decide +kernel)
private theorem r25923 : OptReplay.Span certDb 25923 25924 :=
  OptReplay.advanceRup certDb 25923 [(25914,461), (25915,485), (7519,358), (25916,452), (25919,396), (18481,436), (18947,508), (350,429), (3127,413), (7493,302), (25922,444), (1518,512)] (by decide +kernel)
private theorem r25924 : OptReplay.Span certDb 25924 25925 :=
  OptReplay.advanceRup certDb 25924 [(4519,295), (3770,375), (14113,512)] (by decide +kernel)
private theorem r25925 : OptReplay.Span certDb 25925 25926 :=
  OptReplay.advanceRup certDb 25925 [(25924,287), (14100,334), (23497,375), (4511,295), (14113,512)] (by decide +kernel)
private theorem r25926 : OptReplay.Span certDb 25926 25927 :=
  OptReplay.advanceRup certDb 25926 [(25921,319), (25925,500), (87,493), (1953,445), (25902,327), (14120,366), (4187,311), (25920,512)] (by decide +kernel)
private theorem r25927 : OptReplay.Span certDb 25927 25928 :=
  OptReplay.advanceRup certDb 25927 [(25926,303), (7493,428), (22136,501), (25924,287), (25925,318), (14100,334), (4510,512)] (by decide +kernel)
private theorem r25928 : OptReplay.Span certDb 25928 25929 :=
  OptReplay.advanceRup certDb 25928 [(590,319), (4176,367), (14120,512)] (by decide +kernel)
private theorem r25929 : OptReplay.Span certDb 25929 25930 :=
  OptReplay.advanceRup certDb 25929 [(25927,412), (3116,445), (2316,493), (25906,375), (25928,295), (14113,500), (1965,437), (1422,509), (7499,310), (7525,382), (3264,512)] (by decide +kernel)
private theorem r25930 : OptReplay.Span certDb 25930 25931 :=
  OptReplay.advanceRup certDb 25930 [(25929,397), (7465,270), (587,335), (592,295), (454,375), (593,287), (4518,311), (3266,383), (14113,500), (14100,412), (7499,436), (7525,508), (1414,512)] (by decide +kernel)
private theorem r25931 : OptReplay.Span certDb 25931 25932 :=
  OptReplay.advanceRup certDb 25931 [(7519,484), (183,389), (7465,270), (7532,428), (592,295), (454,375), (1463,509), (25866,445), (14113,500), (7486,310), (7525,382), (85,493), (4777,319), (3241,367), (14120,512)] (by decide +kernel)
private theorem r25932 : OptReplay.Span certDb 25932 25933 :=
  OptReplay.advanceRup certDb 25932 [(2570,429), (87,493), (1953,445), (19,509), (7563,512)] (by decide +kernel)
private theorem r25933 : OptReplay.Span certDb 25933 25934 :=
  OptReplay.advanceRup certDb 25933 [(7525,382), (18947,437), (3292,311), (7499,512)] (by decide +kernel)
private theorem r25934 : OptReplay.Span certDb 25934 25935 :=
  OptReplay.advanceRup certDb 25934 [(18599,327), (7507,334), (14120,318), (4760,512)] (by decide +kernel)
private theorem r25935 : OptReplay.Span certDb 25935 25936 :=
  OptReplay.advanceRup certDb 25935 [(25930,359), (7519,484), (25931,396), (2570,429), (7493,302), (25932,501), (25933,508), (1462,445), (23506,493), (25934,366), (3745,375), (4210,295), (14113,512)] (by decide +kernel)
private theorem r25936 : OptReplay.Span certDb 25936 25937 :=
  OptReplay.advanceRup certDb 25936 [(589,295), (19,501), (21485,477), (14113,374), (7555,444), (3795,311), (1465,437), (7499,512)] (by decide +kernel)
private theorem r25937 : OptReplay.Span certDb 25937 25938 :=
  OptReplay.advanceRup certDb 25937 [(589,295), (25936,509), (7525,382), (3289,303), (377,375), (7493,428), (14113,500), (1907,512)] (by decide +kernel)
private theorem r25938 : OptReplay.Span certDb 25938 25939 :=
  OptReplay.advanceRup certDb 25938 [(589,295), (25935,453), (25937,397), (7465,270), (587,335), (454,375), (593,287), (23501,310), (14113,500), (14100,412), (25900,445), (1909,405), (22433,477), (7555,512)] (by decide +kernel)
private theorem r25939 : OptReplay.Span certDb 25939 25940 :=
  OptReplay.advanceRup certDb 25939 [(25897,350), (25914,461), (25923,421), (25935,453), (7505,326), (25938,485), (7519,358), (25916,512)] (by decide +kernel)
private theorem r25940 : OptReplay.Span certDb 25940 25941 :=
  OptReplay.advanceRup certDb 25940 [(1818,479), (372,399), (1863,423), (25386,462), (3009,431), (3004,439), (1288,511), (1836,455), (25939,512)] (by decide +kernel)
private theorem r25941 : OptReplay.Span certDb 25941 25942 :=
  OptReplay.advanceRup certDb 25941 [(377,375), (3295,295), (3292,311), (7486,512)] (by decide +kernel)
private theorem r25942 : OptReplay.Span certDb 25942 25943 :=
  OptReplay.advanceRup certDb 25942 [(7328,82), (6584,75), (1100,51), (13981,512)] (by decide +kernel)
private theorem r25943 : OptReplay.Span certDb 25943 25944 :=
  OptReplay.advanceRup certDb 25943 [(21947,90), (20403,512)] (by decide +kernel)
private theorem r25944 : OptReplay.Span certDb 25944 25945 :=
  OptReplay.advanceRup certDb 25944 [(1100,51), (6650,59), (6611,99), (6587,107), (6653,35), (25943,512)] (by decide +kernel)
private theorem r25945 : OptReplay.Span certDb 25945 25946 :=
  OptReplay.advanceRup certDb 25945 [(22749,451), (7502,322), (5239,283), (5141,331), (7476,410), (7508,458), (294,512)] (by decide +kernel)
private theorem r25946 : OptReplay.Span certDb 25946 25947 :=
  OptReplay.advanceRup certDb 25946 [(21868,507), (25008,483), (2933,411), (21382,512)] (by decide +kernel)
private theorem r25947 : OptReplay.Span certDb 25947 25948 :=
  OptReplay.advanceRup certDb 25947 [(32,429), (1242,42), (6674,19), (6620,99), (1233,404), (1257,484), (1467,512)] (by decide +kernel)
private theorem r25948 : OptReplay.Span certDb 25948 25949 :=
  OptReplay.advanceRup certDb 25948 [(1074,123), (6650,83), (6674,19), (6636,91), (6620,99), (8903,468), (1233,404), (1254,476), (1257,484), (23828,429), (23624,512)] (by decide +kernel)
private theorem r25949 : OptReplay.Span certDb 25949 25950 :=
  OptReplay.advanceRup certDb 25949 [(377,375), (384,343), (24328,512)] (by decide +kernel)
private theorem r25950 : OptReplay.Span certDb 25950 25951 :=
  OptReplay.advanceRup certDb 25950 [(6582,107), (6630,75), (24091,123), (13990,82), (6611,99), (20403,512)] (by decide +kernel)
private theorem r25951 : OptReplay.Span certDb 25951 25952 :=
  OptReplay.advanceRup certDb 25951 [(590,295), (24511,404), (1483,421), (1482,437), (14113,374), (7499,310), (3798,512)] (by decide +kernel)
private theorem r25952 : OptReplay.Span certDb 25952 25953 :=
  OptReplay.advanceRup certDb 25952 [(1242,42), (20469,485), (6636,59), (6582,107), (6630,75), (1257,98), (1248,460), (6605,67), (21449,420), (218,453), (25424,493), (22980,512)] (by decide +kernel)
private theorem r25953 : OptReplay.Span certDb 25953 25954 :=
  OptReplay.advanceRup certDb 25953 [(2429,465), (2423,473), (7570,512)] (by decide +kernel)
private theorem r25954 : OptReplay.Span certDb 25954 25955 :=
  OptReplay.advanceRup certDb 25954 [(24511,404), (25871,484), (2268,421), (2269,413), (23508,469), (2265,437), (23506,397), (24872,512)] (by decide +kernel)
private theorem r25955 : OptReplay.Span certDb 25955 25956 :=
  OptReplay.advanceRup certDb 25955 [(695,303), (696,295), (23554,326), (3330,263), (7457,270), (25876,512)] (by decide +kernel)
private theorem r25956 : OptReplay.Span certDb 25956 25957 :=
  OptReplay.advanceRup certDb 25956 [(234,475), (22634,501), (25132,421), (221,453), (224,413), (20104,461), (20092,493), (22757,397), (1248,74), (7568,484), (25650,389), (24957,509), (7532,428), (24864,58), (17969,469), (17779,99), (24434,437), (24870,35), (24871,82), (18415,50), (1100,512)] (by decide +kernel)
private theorem r25957 : OptReplay.Span certDb 25957 25958 :=
  OptReplay.advanceRup certDb 25957 [(1233,18), (24511,429), (6674,43), (1242,512)] (by decide +kernel)
private theorem r25958 : OptReplay.Span certDb 25958 25959 :=
  OptReplay.advanceRup certDb 25958 [(9948,89), (10134,9), (10133,25), (7277,512)] (by decide +kernel)
private theorem r25959 : OptReplay.Span certDb 25959 25960 :=
  OptReplay.advanceRup certDb 25959 [(3888,373), (4582,341), (24985,284), (24999,512)] (by decide +kernel)
private theorem r25960 : OptReplay.Span certDb 25960 25961 :=
  OptReplay.advanceRup certDb 25960 [(25958,33), (7264,0), (9951,89), (10137,25), (7277,512)] (by decide +kernel)
private theorem r25961 : OptReplay.Span certDb 25961 25962 :=
  OptReplay.advanceRup certDb 25961 [(80,471), (84,399), (1,511), (24124,512)] (by decide +kernel)
private theorem r25962 : OptReplay.Span certDb 25962 25963 :=
  OptReplay.advanceRup certDb 25962 [(22389,458), (148,491), (2609,419), (23580,512)] (by decide +kernel)
private theorem r25963 : OptReplay.Span certDb 25963 25964 :=
  OptReplay.advanceRup certDb 25963 [(24205,483), (3060,411), (21382,512)] (by decide +kernel)
private theorem r25964 : OptReplay.Span certDb 25964 25965 :=
  OptReplay.advanceRup certDb 25964 [(25214,395), (148,483), (7460,266), (7518,354), (3553,512)] (by decide +kernel)
private theorem r25965 : OptReplay.Span certDb 25965 25966 :=
  OptReplay.advanceRup certDb 25965 [(3576,283), (3575,291), (24629,275), (7476,410), (7478,418), (7470,402), (3211,512)] (by decide +kernel)
private theorem r25966 : OptReplay.Span certDb 25966 25967 :=
  OptReplay.advanceRup certDb 25966 [(10085,41), (10089,1), (7264,512)] (by decide +kernel)
private theorem r25967 : OptReplay.Span certDb 25967 25968 :=
  OptReplay.advanceRup certDb 25967 [(25960,40), (9947,89), (10130,25), (7277,512)] (by decide +kernel)
private theorem r25968 : OptReplay.Span certDb 25968 25969 :=
  OptReplay.advanceRup certDb 25968 [(25967,72), (10086,33), (25966,512)] (by decide +kernel)
private theorem r25969 : OptReplay.Span certDb 25969 25970 :=
  OptReplay.advanceRup certDb 25969 [(10276,25), (17635,512)] (by decide +kernel)
private theorem r25970 : OptReplay.Span certDb 25970 25971 :=
  OptReplay.advanceRup certDb 25970 [(24333,284), (24189,512)] (by decide +kernel)
private theorem r25971 : OptReplay.Span certDb 25971 25972 :=
  OptReplay.advanceRup certDb 25971 [(9954,89), (10147,9), (10144,25), (10093,73), (7277,512)] (by decide +kernel)
private theorem r25972 : OptReplay.Span certDb 25972 25973 :=
  OptReplay.advanceRup certDb 25972 [(25633,35), (1242,428), (7268,2), (32,509), (6643,19), (24365,405), (1233,512)] (by decide +kernel)
private theorem r25973 : OptReplay.Span certDb 25973 25974 :=
  OptReplay.advanceRup certDb 25973 [(22634,501), (1254,90), (25972,42), (6630,75), (6582,107), (1248,460), (1260,492), (23575,512)] (by decide +kernel)
private theorem r25974 : OptReplay.Span certDb 25974 25975 :=
  OptReplay.advanceRup certDb 25974 [(89,485), (24221,477), (20274,493), (1254,90), (1260,106), (20082,453), (22833,405), (20467,123), (7568,460), (7533,388), (18056,83), (24906,512)] (by decide +kernel)
private theorem r25975 : OptReplay.Span certDb 25975 25976 :=
  OptReplay.advanceRup certDb 25975 [(20467,123), (7037,75), (1182,83), (6843,43), (1248,460), (8903,508), (1242,428), (1504,512)] (by decide +kernel)
private theorem r25976 : OptReplay.Span certDb 25976 25977 :=
  OptReplay.advanceRup certDb 25976 [(1254,90), (7555,452), (19539,493), (1260,106), (20467,123), (25975,19), (1233,404), (1407,509), (98,397), (25429,461), (8903,82), (1248,74), (1177,512)] (by decide +kernel)
private theorem r25977 : OptReplay.Span certDb 25977 25978 :=
  OptReplay.advanceRup certDb 25977 [(19539,493), (1260,106), (20467,123), (8903,82), (1177,75), (18056,461), (1248,512)] (by decide +kernel)
private theorem r25978 : OptReplay.Span certDb 25978 25979 :=
  OptReplay.advanceRup certDb 25978 [(9037,41), (9042,1), (7264,512)] (by decide +kernel)
private theorem r25979 : OptReplay.Span certDb 25979 25980 :=
  OptReplay.advanceRup certDb 25979 [(22128,89), (9009,73), (7277,512)] (by decide +kernel)
private theorem r25980 : OptReplay.Span certDb 25980 25981 :=
  OptReplay.advanceRup certDb 25980 [(25978,25), (25979,41), (7264,0), (9012,73), (8937,89), (7277,512)] (by decide +kernel)
private theorem r25981 : OptReplay.Span certDb 25981 25982 :=
  OptReplay.advanceRup certDb 25981 [(9830,41), (9835,1), (7264,512)] (by decide +kernel)
private theorem r25982 : OptReplay.Span certDb 25982 25983 :=
  OptReplay.advanceRup certDb 25982 [(25980,113), (7294,96), (25981,25), (7264,40), (19253,89), (22535,73), (7277,512)] (by decide +kernel)
private theorem r25983 : OptReplay.Span certDb 25983 25984 :=
  OptReplay.advanceRup certDb 25983 [(1128,79), (6511,15), (6498,95), (7282,512)] (by decide +kernel)
private theorem r25984 : OptReplay.Span certDb 25984 25985 :=
  OptReplay.advanceRup certDb 25984 [(19920,97), (12955,25), (12957,1), (7266,512)] (by decide +kernel)
private theorem r25985 : OptReplay.Span certDb 25985 25986 :=
  OptReplay.advanceRup certDb 25985 [(210,447), (211,423), (252,407), (20201,495), (22560,399), (7544,512)] (by decide +kernel)
private theorem r25986 : OptReplay.Span certDb 25986 25987 :=
  OptReplay.advanceRup certDb 25986 [(1250,340), (3925,373), (19454,512)] (by decide +kernel)
private theorem r25987 : OptReplay.Span certDb 25987 25988 :=
  OptReplay.advanceRup certDb 25987 [(11288,1), (11263,65), (7265,512)] (by decide +kernel)
private theorem r25988 : OptReplay.Span certDb 25988 25989 :=
  OptReplay.advanceRup certDb 25988 [(11208,25), (19010,512)] (by decide +kernel)
private theorem r25989 : OptReplay.Span certDb 25989 25990 :=
  OptReplay.advanceRup certDb 25989 [(19010,24), (12416,512)] (by decide +kernel)
private theorem r25990 : OptReplay.Span certDb 25990 25991 :=
  OptReplay.advanceRup certDb 25990 [(701,309), (3909,373), (521,365), (18476,512)] (by decide +kernel)
private theorem r25991 : OptReplay.Span certDb 25991 25992 :=
  OptReplay.advanceRup certDb 25991 [(402,341), (395,373), (25281,324), (3426,512)] (by decide +kernel)
private theorem r25992 : OptReplay.Span certDb 25992 25993 :=
  OptReplay.advanceRup certDb 25992 [(12656,49), (12663,25), (7285,512)] (by decide +kernel)
private theorem r25993 : OptReplay.Span certDb 25993 25994 :=
  OptReplay.advanceRup certDb 25993 [(25142,95), (7281,22), (7330,86), (24880,512)] (by decide +kernel)
private theorem r25994 : OptReplay.Span certDb 25994 25995 :=
  OptReplay.advanceRup certDb 25994 [(590,295), (4759,311), (4510,359), (7486,512)] (by decide +kernel)
private theorem r25995 : OptReplay.Span certDb 25995 25996 :=
  OptReplay.advanceRup certDb 25995 [(708,291), (707,299), (5151,267), (3590,379), (24101,259), (7450,512)] (by decide +kernel)
private theorem r25996 : OptReplay.Span certDb 25996 25997 :=
  OptReplay.advanceRup certDb 25996 [(13985,102), (1133,55), (6704,47), (7308,512)] (by decide +kernel)
private theorem r25997 : OptReplay.Span certDb 25997 25998 :=
  OptReplay.advanceRup certDb 25997 [(6645,27), (1236,412), (6584,107), (6609,99), (20403,91), (6646,11), (1101,19), (22399,507), (21383,442), (1233,404), (21382,482), (367,389), (366,397), (23043,476), (17874,418), (2778,421), (2342,491), (7532,428), (17803,512)] (by decide +kernel)
private theorem r25998 : OptReplay.Span certDb 25998 25999 :=
  OptReplay.advanceRup certDb 25998 [(6584,107), (1260,492), (25997,402), (6645,27), (1236,412), (6609,99), (1178,43), (1063,123), (29,509), (17803,429), (2255,485), (8888,442), (1257,482), (2617,512)] (by decide +kernel)
private theorem r25999 : OptReplay.Span certDb 25999 26000 :=
  OptReplay.advanceRup certDb 25999 [(1254,474), (234,443), (17742,396), (2593,459), (2316,453), (20064,509), (19641,468), (18296,426), (23226,512)] (by decide +kernel)
private theorem r26000 : OptReplay.Span certDb 26000 26001 :=
  OptReplay.advanceRup certDb 26000 [(25997,402), (6645,27), (1236,412), (6584,107), (6609,99), (20403,91), (6646,11), (1178,43), (1063,123), (1260,492), (25998,477), (1254,474), (25999,483), (21382,506), (23511,427), (1257,484), (1242,428), (2269,512)] (by decide +kernel)
private theorem r26001 : OptReplay.Span certDb 26001 26002 :=
  OptReplay.advanceRup certDb 26001 [(25997,402), (6609,99), (26000,490), (158,395), (23602,459), (2366,475), (7541,512)] (by decide +kernel)
private theorem r26002 : OptReplay.Span certDb 26002 26003 :=
  OptReplay.advanceRup certDb 26002 [(2587,485), (3197,437), (8893,512)] (by decide +kernel)
private theorem r26003 : OptReplay.Span certDb 26003 26004 :=
  OptReplay.advanceRup certDb 26003 [(100,499), (23602,459), (26002,397), (8880,476), (2773,437), (2778,405), (8893,484), (22433,512)] (by decide +kernel)
private theorem r26004 : OptReplay.Span certDb 26004 26005 :=
  OptReplay.advanceRup certDb 26004 [(6584,107), (1100,51), (6609,99), (6646,11), (20403,91), (6645,27), (1236,412), (25997,402), (26001,419), (6644,35), (1239,420), (26003,491), (1260,492), (1178,43), (1063,123), (29,509), (17803,429), (2773,437), (2255,485), (8888,442), (24614,512)] (by decide +kernel)
private theorem r26005 : OptReplay.Span certDb 26005 26006 :=
  OptReplay.advanceRup certDb 26005 [(6584,107), (1100,51), (6609,99), (6646,11), (20403,91), (6645,27), (1236,412), (25997,402), (26001,419), (6644,35), (1239,420), (26003,491), (1260,492), (1178,43), (1063,123), (22389,507), (21382,482), (26004,477), (20263,443), (8880,396), (18095,509), (350,429), (8888,512)] (by decide +kernel)
private theorem r26006 : OptReplay.Span certDb 26006 26007 :=
  OptReplay.advanceRup certDb 26006 [(17894,469), (21814,512)] (by decide +kernel)
private theorem r26007 : OptReplay.Span certDb 26007 26008 :=
  OptReplay.advanceRup certDb 26007 [(6584,107), (6609,99), (20403,91), (6646,11), (1178,43), (6644,35), (6645,27), (1063,123), (1100,51), (1101,19), (1236,412), (25997,402), (26001,419), (1239,420), (26003,491), (1260,492), (26005,458), (25272,443), (23509,499), (22120,501), (21384,482), (26004,477), (26006,509), (7572,468), (8888,428), (17743,512)] (by decide +kernel)
private theorem r26008 : OptReplay.Span certDb 26008 26009 :=
  OptReplay.advanceRup certDb 26008 [(332,443), (2809,419), (2025,499), (24402,482), (2802,451), (1239,420), (24400,508), (20260,445), (1441,437), (26006,413), (7548,404), (8893,484), (2271,512)] (by decide +kernel)
private theorem r26009 : OptReplay.Span certDb 26009 26010 :=
  OptReplay.advanceRup certDb 26009 [(332,443), (20403,91), (1178,43), (1260,492), (26008,475), (1254,476), (25112,429), (25107,404), (1242,426), (8888,508), (1446,413), (25673,421), (22441,512)] (by decide +kernel)
private theorem r26010 : OptReplay.Span certDb 26010 26011 :=
  OptReplay.advanceRup certDb 26010 [(20403,91), (1178,43), (332,443), (26009,490), (2393,427), (2367,475), (1242,428), (1254,476), (25112,512)] (by decide +kernel)
private theorem r26011 : OptReplay.Span certDb 26011 26012 :=
  OptReplay.advanceRup certDb 26011 [(2325,437), (2330,413), (8885,512)] (by decide +kernel)
private theorem r26012 : OptReplay.Span certDb 26012 26013 :=
  OptReplay.advanceRup certDb 26012 [(1469,509), (324,445), (24241,512)] (by decide +kernel)
private theorem r26013 : OptReplay.Span certDb 26013 26014 :=
  OptReplay.advanceRup certDb 26013 [(26012,437), (8885,412), (25,509), (224,445), (24241,512)] (by decide +kernel)
private theorem r26014 : OptReplay.Span certDb 26014 26015 :=
  OptReplay.advanceRup certDb 26014 [(22399,507), (21544,461), (25871,484), (25099,421), (1239,418), (23230,466), (26011,493), (26013,426), (2339,483), (25963,459), (1992,499), (8900,452), (18415,436), (3119,512)] (by decide +kernel)
private theorem r26015 : OptReplay.Span certDb 26015 26016 :=
  OptReplay.advanceRup certDb 26015 [(26014,429), (1242,426), (23624,445), (2348,483), (1257,484), (20469,509), (22459,460), (25175,436), (180,512)] (by decide +kernel)
private theorem r26016 : OptReplay.Span certDb 26016 26017 :=
  OptReplay.advanceRup certDb 26016 [(1101,19), (1100,51), (1063,123), (6644,35), (6584,107), (6609,99), (6646,11), (6645,27), (7287,58), (26007,410), (26010,403), (1233,404), (20402,67), (1178,43), (26015,500), (22634,474), (22672,419), (17815,482), (2337,512)] (by decide +kernel)
private theorem r26017 : OptReplay.Span certDb 26017 26018 :=
  OptReplay.advanceRup certDb 26017 [(1101,19), (1100,51), (1063,123), (6644,35), (6584,107), (6609,99), (6646,11), (6645,27), (7287,58), (26007,410), (26010,403), (1233,404), (20402,67), (20403,91), (1178,43), (26016,442), (21470,459), (24403,483), (23512,466), (1257,484), (2035,499), (2937,427), (21384,418), (1242,428), (22672,501), (21544,461), (25837,421), (18415,436), (342,413), (2581,397), (22979,512)] (by decide +kernel)
private theorem r26018 : OptReplay.Span certDb 26018 26019 :=
  OptReplay.advanceRup certDb 26018 [(1101,19), (1100,51), (1063,123), (6644,35), (6584,107), (6609,99), (6646,11), (6645,27), (7287,58), (26007,410), (26010,403), (1233,404), (22399,507), (20403,91), (1178,43), (26017,477), (1254,474), (2337,483), (2363,451), (2365,427), (25713,459), (1257,484), (21381,466), (1242,428), (21568,420), (25837,512)] (by decide +kernel)
private theorem r26019 : OptReplay.Span certDb 26019 26020 :=
  OptReplay.advanceRup certDb 26019 [(22399,507), (25713,459), (1257,484), (7567,450), (2273,413), (2266,437), (232,443), (8885,512)] (by decide +kernel)
private theorem r26020 : OptReplay.Span certDb 26020 26021 :=
  OptReplay.advanceRup certDb 26020 [(26019,482), (19518,466), (2591,512)] (by decide +kernel)
private theorem r26021 : OptReplay.Span certDb 26021 26022 :=
  OptReplay.advanceRup certDb 26021 [(2616,443), (102,499), (23705,512)] (by decide +kernel)
private theorem r26022 : OptReplay.Span certDb 26022 26023 :=
  OptReplay.advanceRup certDb 26022 [(1101,19), (1100,51), (1063,123), (6645,27), (6644,35), (6584,107), (6609,99), (6646,11), (7287,58), (20403,91), (26007,410), (26010,403), (22399,507), (1233,404), (26018,491), (1260,492), (26020,475), (1254,476), (18196,418), (23570,459), (26021,483), (23090,467), (1257,484), (7571,498), (21385,426), (2255,413), (2266,437), (23133,512)] (by decide +kernel)
private theorem r26023 : OptReplay.Span certDb 26023 26024 :=
  OptReplay.advanceRup certDb 26023 [(1260,492), (25673,421), (1239,418), (23570,459), (26021,483), (23090,467), (1257,484), (1251,468), (2255,413), (19571,512)] (by decide +kernel)
private theorem r26024 : OptReplay.Span certDb 26024 26025 :=
  OptReplay.advanceRup certDb 26024 [(1145,95), (6478,119), (13990,512)] (by decide +kernel)
private theorem r26025 : OptReplay.Span certDb 26025 26026 :=
  OptReplay.advanceRup certDb 26025 [(24430,327), (554,263), (552,311), (451,375), (4193,279), (4184,319), (24545,286), (25280,335), (382,383), (25476,431), (25502,391), (25510,447), (7453,260), (7501,316), (25516,414), (25517,309), (7499,438), (25518,471), (340,407), (7536,454), (3105,423), (2708,479), (25523,512)] (by decide +kernel)
private theorem r26026 : OptReplay.Span certDb 26026 26027 :=
  OptReplay.advanceRup certDb 26026 [(1109,79), (1107,103), (13985,512)] (by decide +kernel)
private theorem r26027 : OptReplay.Span certDb 26027 26028 :=
  OptReplay.advanceRup certDb 26027 [(22399,507), (2630,481), (1697,505), (25193,377), (7524,512)] (by decide +kernel)
private theorem r26028 : OptReplay.Span certDb 26028 26029 :=
  OptReplay.advanceRup certDb 26028 [(3689,273), (3688,297), (7470,400), (7488,424), (3095,512)] (by decide +kernel)
private theorem r26029 : OptReplay.Span certDb 26029 26030 :=
  OptReplay.advanceRup certDb 26029 [(23296,496), (1622,512)] (by decide +kernel)
private theorem r26030 : OptReplay.Span certDb 26030 26031 :=
  OptReplay.advanceRup certDb 26030 [(19299,89), (23319,9), (8878,512)] (by decide +kernel)
private theorem r26031 : OptReplay.Span certDb 26031 26032 :=
  OptReplay.advanceRup certDb 26031 [(618,329), (3688,377), (7508,456), (7524,504), (1732,512)] (by decide +kernel)
private theorem r26032 : OptReplay.Span certDb 26032 26033 :=
  OptReplay.advanceRup certDb 26032 [(11687,113), (13362,9), (13361,17), (19177,105), (7276,512)] (by decide +kernel)
private theorem r26033 : OptReplay.Span certDb 26033 26034 :=
  OptReplay.advanceRup certDb 26033 [(22399,507), (618,321), (4913,297), (3687,377), (4915,273), (7502,448), (7488,424), (7524,504), (7470,400), (1735,512)] (by decide +kernel)
private theorem r26034 : OptReplay.Span certDb 26034 26035 :=
  OptReplay.advanceRup certDb 26034 [(12210,73), (25609,512)] (by decide +kernel)
private theorem r26035 : OptReplay.Span certDb 26035 26036 :=
  OptReplay.advanceRup certDb 26035 [(25554,73), (26034,25), (11227,89), (11442,9), (7277,512)] (by decide +kernel)
private theorem r26036 : OptReplay.Span certDb 26036 26037 :=
  OptReplay.advanceRup certDb 26036 [(1135,103), (1148,79), (6999,71), (7321,512)] (by decide +kernel)
private theorem r26037 : OptReplay.Span certDb 26037 26038 :=
  OptReplay.advanceRup certDb 26037 [(7453,260), (20269,495), (25085,407), (644,277), (14101,512)] (by decide +kernel)
private theorem r26038 : OptReplay.Span certDb 26038 26039 :=
  OptReplay.advanceRup certDb 26038 [(4802,301), (595,325), (25727,356), (7493,430), (7505,454), (25420,512)] (by decide +kernel)
private theorem r26039 : OptReplay.Span certDb 26039 26040 :=
  OptReplay.advanceRup certDb 26039 [(5214,301), (5216,285), (7493,430), (7477,414), (21935,512)] (by decide +kernel)
private theorem r26040 : OptReplay.Span certDb 26040 26041 :=
  OptReplay.advanceRup certDb 26040 [(76,503), (25985,455), (2684,407), (25082,495), (7523,372), (7505,324), (3867,365), (686,277), (14101,512)] (by decide +kernel)
private theorem r26041 : OptReplay.Span certDb 26041 26042 :=
  OptReplay.advanceRup certDb 26041 [(21932,455), (7505,324), (596,333), (19257,512)] (by decide +kernel)
private theorem r26042 : OptReplay.Span certDb 26042 26043 :=
  OptReplay.advanceRup certDb 26042 [(139,493), (25903,485), (1260,490), (1257,482), (2340,512)] (by decide +kernel)
private theorem r26043 : OptReplay.Span certDb 26043 26044 :=
  OptReplay.advanceRup certDb 26043 [(20064,509), (87,501), (7572,512)] (by decide +kernel)
private theorem r26044 : OptReplay.Span certDb 26044 26045 :=
  OptReplay.advanceRup certDb 26044 [(21470,443), (21383,512)] (by decide +kernel)
private theorem r26045 : OptReplay.Span certDb 26045 26046 :=
  OptReplay.advanceRup certDb 26045 [(23602,491), (22942,499), (23291,506), (332,411), (2608,483), (16942,509), (21384,418), (19893,426), (23823,512)] (by decide +kernel)
private theorem r26046 : OptReplay.Span certDb 26046 26047 :=
  OptReplay.advanceRup certDb 26046 [(22399,507), (23491,499), (19933,419), (19934,466), (1239,420), (21384,482), (2368,491), (24972,389), (25645,394), (23291,476), (231,475), (293,427), (294,411), (24320,437), (18172,461), (24976,512)] (by decide +kernel)
private theorem r26047 : OptReplay.Span certDb 26047 26048 :=
  OptReplay.advanceRup certDb 26047 [(1233,404), (26046,443), (21383,410), (1245,444), (294,395), (21521,469), (25645,483), (21322,508), (1257,484), (1467,512)] (by decide +kernel)
private theorem r26048 : OptReplay.Span certDb 26048 26049 :=
  OptReplay.advanceRup certDb 26048 [(20110,477), (21285,512)] (by decide +kernel)
private theorem r26049 : OptReplay.Span certDb 26049 26050 :=
  OptReplay.advanceRup certDb 26049 [(24952,413), (22665,501), (24975,421), (7554,436), (24977,509), (21321,512)] (by decide +kernel)
private theorem r26050 : OptReplay.Span certDb 26050 26051 :=
  OptReplay.advanceRup certDb 26050 [(4331,365), (5264,301), (7521,494), (7493,430), (2227,512)] (by decide +kernel)
private theorem r26051 : OptReplay.Span certDb 26051 26052 :=
  OptReplay.advanceRup certDb 26051 [(26050,285), (7477,414), (2229,495), (3105,423), (7521,364), (4329,293), (521,301), (4332,269), (7493,430), (14092,398), (3185,512)] (by decide +kernel)
private theorem r26052 : OptReplay.Span certDb 26052 26053 :=
  OptReplay.advanceRup certDb 26052 [(701,301), (7493,430), (703,285), (7477,414), (3465,381), (4610,357), (4990,341), (4329,293), (3868,373), (7514,348), (21842,487), (21835,463), (20209,512)] (by decide +kernel)
private theorem r26053 : OptReplay.Span certDb 26053 26054 :=
  OptReplay.advanceRup certDb 26053 [(7505,454), (26051,439), (7499,308), (5262,269), (703,285), (701,301), (4610,357), (7477,414), (7493,430), (26052,365), (7506,332), (7521,494), (5126,293), (2230,423), (2233,399), (14092,512)] (by decide +kernel)
private theorem r26054 : OptReplay.Span certDb 26054 26055 :=
  OptReplay.advanceRup certDb 26054 [(26053,324), (5213,309), (5217,285), (5215,301), (19257,332), (7499,438), (7477,414), (7493,430), (516,365), (2242,495), (7521,512)] (by decide +kernel)
private theorem r26055 : OptReplay.Span certDb 26055 26056 :=
  OptReplay.advanceRup certDb 26055 [(668,333), (562,357), (7453,390), (24544,365), (7521,494), (2179,487), (2241,399), (2238,423), (14126,462), (14092,268), (25635,431), (5296,301), (7493,512)] (by decide +kernel)
private theorem r26056 : OptReplay.Span certDb 26056 26057 :=
  OptReplay.advanceRup certDb 26056 [(26055,260), (748,269), (5297,301), (5223,325), (7493,430), (7505,454), (3098,399), (319,423), (14092,512)] (by decide +kernel)
private theorem r26057 : OptReplay.Span certDb 26057 26058 :=
  OptReplay.advanceRup certDb 26057 [(26056,292), (5301,512)] (by decide +kernel)
private theorem r26058 : OptReplay.Span certDb 26058 26059 :=
  OptReplay.advanceRup certDb 26058 [(24407,349), (5126,333), (740,269), (7467,512)] (by decide +kernel)
private theorem r26059 : OptReplay.Span certDb 26059 26060 :=
  OptReplay.advanceRup certDb 26059 [(1853,399), (1851,423), (14092,512)] (by decide +kernel)
private theorem r26060 : OptReplay.Span certDb 26060 26061 :=
  OptReplay.advanceRup certDb 26060 [(15,511), (213,479), (7523,372), (7573,470), (3943,325), (25681,349), (7485,512)] (by decide +kernel)
private theorem r26061 : OptReplay.Span certDb 26061 26062 :=
  OptReplay.advanceRup certDb 26061 [(3101,455), (3155,431), (2240,495), (7505,324), (7493,300), (7521,364), (4318,512)] (by decide +kernel)
private theorem r26062 : OptReplay.Span certDb 26062 26063 :=
  OptReplay.advanceRup certDb 26062 [(1236,410), (18155,403), (7563,444), (1233,404), (8885,442), (20094,483), (2577,421), (24528,512)] (by decide +kernel)
private theorem r26063 : OptReplay.Span certDb 26063 26064 :=
  OptReplay.advanceRup certDb 26063 [(1236,410), (2057,403), (25311,443), (8885,512)] (by decide +kernel)
private theorem r26064 : OptReplay.Span certDb 26064 26065 :=
  OptReplay.advanceRup certDb 26064 [(1236,410), (1239,418), (26063,499), (18415,482), (18151,491), (2622,403), (26021,512)] (by decide +kernel)
private theorem r26065 : OptReplay.Span certDb 26065 26066 :=
  OptReplay.advanceRup certDb 26065 [(1236,410), (1121,11), (26062,428), (23666,461), (350,397), (17124,469), (25694,474), (1251,466), (21322,459), (2591,483), (2792,403), (23090,490), (8885,442), (22979,512)] (by decide +kernel)
private theorem r26066 : OptReplay.Span certDb 26066 26067 :=
  OptReplay.advanceRup certDb 26066 [(1236,410), (7270,2), (6826,19), (6819,35), (26064,420), (26065,492), (2268,429), (2271,405), (18155,403), (1233,512)] (by decide +kernel)
private theorem r26067 : OptReplay.Span certDb 26067 26068 :=
  OptReplay.advanceRup certDb 26067 [(3876,365), (3960,293), (7521,494), (2237,423), (2202,479), (14112,512)] (by decide +kernel)
private theorem r26068 : OptReplay.Span certDb 26068 26069 :=
  OptReplay.advanceRup certDb 26068 [(748,269), (747,277), (410,381), (25679,349), (7465,398), (26067,373), (7523,502), (7466,364), (1277,511), (1850,431), (4340,301), (14120,512)] (by decide +kernel)
private theorem r26069 : OptReplay.Span certDb 26069 26070 :=
  OptReplay.advanceRup certDb 26069 [(25680,471), (1853,399), (1772,495), (7513,340), (7465,268), (7521,364), (4308,512)] (by decide +kernel)
private theorem r26070 : OptReplay.Span certDb 26070 26071 :=
  OptReplay.advanceRup certDb 26070 [(15,511), (732,301), (463,365), (3370,381), (7521,494), (14120,430), (20204,422), (319,512)] (by decide +kernel)
private theorem r26071 : OptReplay.Span certDb 26071 26072 :=
  OptReplay.advanceRup certDb 26071 [(26068,285), (7477,414), (213,479), (15,511), (26069,503), (7523,372), (7573,470), (26070,269), (7465,398), (3100,455), (2239,495), (7505,324), (7521,364), (3867,512)] (by decide +kernel)
private theorem r26072 : OptReplay.Span certDb 26072 26073 :=
  OptReplay.advanceRup certDb 26072 [(320,407), (3101,455), (2240,495), (365,399), (7505,324), (7521,364), (7465,268), (7544,502), (4303,341), (25680,471), (7513,512)] (by decide +kernel)
private theorem r26073 : OptReplay.Span certDb 26073 26074 :=
  OptReplay.advanceRup certDb 26073 [(4324,325), (523,301), (3393,381), (7505,454), (3099,431), (1379,511), (14120,512)] (by decide +kernel)
private theorem r26074 : OptReplay.Span certDb 26074 26075 :=
  OptReplay.advanceRup certDb 26074 [(210,479), (23583,512)] (by decide +kernel)
private theorem r26075 : OptReplay.Span certDb 26075 26076 :=
  OptReplay.advanceRup certDb 26075 [(670,333), (26073,365), (7521,494), (24366,293), (2238,423), (2179,487), (26074,455), (7505,324), (24914,357), (24318,349), (14126,462), (14112,478), (2196,512)] (by decide +kernel)
private theorem r26076 : OptReplay.Span certDb 26076 26077 :=
  OptReplay.advanceRup certDb 26076 [(398,381), (515,357), (683,293), (7456,284), (24996,512)] (by decide +kernel)
private theorem r26077 : OptReplay.Span certDb 26077 26078 :=
  OptReplay.advanceRup certDb 26077 [(7501,316), (25167,277), (26076,325), (7505,454), (7455,340), (3859,373), (4283,349), (7523,502), (23527,399), (19450,423), (1809,479), (7465,268), (14112,292), (4328,512)] (by decide +kernel)
private theorem r26078 : OptReplay.Span certDb 26078 26079 :=
  OptReplay.advanceRup certDb 26078 [(2235,399), (2234,415), (1769,503), (7465,268), (7477,284), (7523,372), (3951,512)] (by decide +kernel)
private theorem r26079 : OptReplay.Span certDb 26079 26080 :=
  OptReplay.advanceRup certDb 26079 [(3942,373), (5216,285), (7523,502), (7477,414), (1778,512)] (by decide +kernel)
private theorem r26080 : OptReplay.Span certDb 26080 26081 :=
  OptReplay.advanceRup certDb 26080 [(7501,316), (7453,390), (26077,365), (7521,494), (26078,455), (7505,324), (683,293), (26079,269), (7465,398), (7454,300), (24910,357), (2191,487), (23628,478), (19477,462), (209,512)] (by decide +kernel)
private theorem r26081 : OptReplay.Span certDb 26081 26082 :=
  OptReplay.advanceRup certDb 26081 [(7501,316), (7505,324), (640,341), (5218,269), (5217,285), (7513,470), (7465,398), (7477,414), (19280,511), (20335,431), (24191,512)] (by decide +kernel)
private theorem r26082 : OptReplay.Span certDb 26082 26083 :=
  OptReplay.advanceRup certDb 26082 [(342,405), (3193,397), (7542,512)] (by decide +kernel)
private theorem r26083 : OptReplay.Span certDb 26083 26084 :=
  OptReplay.advanceRup certDb 26083 [(7501,316), (2233,495), (215,479), (3111,423), (2514,487), (7521,364), (25524,333), (4305,341), (4270,357), (14126,462), (7513,470), (22559,512)] (by decide +kernel)
private theorem r26084 : OptReplay.Span certDb 26084 26085 :=
  OptReplay.advanceRup certDb 26084 [(3097,439), (3102,399), (26074,495), (253,471), (7499,308), (7465,268), (7521,364), (7513,340), (4306,512)] (by decide +kernel)
private theorem r26085 : OptReplay.Span certDb 26085 26086 :=
  OptReplay.advanceRup certDb 26085 [(463,373), (4303,341), (4323,293), (4292,349), (7523,502), (7513,470), (1826,423), (76,479), (14112,512)] (by decide +kernel)
private theorem r26086 : OptReplay.Span certDb 26086 26087 :=
  OptReplay.advanceRup certDb 26086 [(2241,399), (2207,463), (7545,478), (2682,439), (22499,512)] (by decide +kernel)
private theorem r26087 : OptReplay.Span certDb 26087 26088 :=
  OptReplay.advanceRup certDb 26087 [(26085,365), (7521,494), (2238,423), (26086,471), (7513,340), (595,349), (3922,373), (4988,293), (14112,478), (7523,502), (1756,512)] (by decide +kernel)
private theorem r26088 : OptReplay.Span certDb 26088 26089 :=
  OptReplay.advanceRup certDb 26088 [(299,423), (20201,512)] (by decide +kernel)
private theorem r26089 : OptReplay.Span certDb 26089 26090 :=
  OptReplay.advanceRup certDb 26089 [(24511,404), (2761,512)] (by decide +kernel)
private theorem r26090 : OptReplay.Span certDb 26090 26091 :=
  OptReplay.advanceRup certDb 26090 [(24,429), (1436,461), (1442,437), (7562,512)] (by decide +kernel)
private theorem r26091 : OptReplay.Span certDb 26091 26092 :=
  OptReplay.advanceRup certDb 26091 [(1251,466), (26090,413), (1236,410), (2788,475), (2943,403), (2937,443), (1254,476), (1233,404), (8885,436), (1482,512)] (by decide +kernel)
private theorem r26092 : OptReplay.Span certDb 26092 26093 :=
  OptReplay.advanceRup certDb 26092 [(7542,396), (20273,421), (2910,453), (7555,512)] (by decide +kernel)
private theorem r26093 : OptReplay.Span certDb 26093 26094 :=
  OptReplay.advanceRup certDb 26093 [(27,477), (22665,501), (24952,445), (25,485), (26092,404), (342,437), (23696,421), (7554,512)] (by decide +kernel)
private theorem r26094 : OptReplay.Span certDb 26094 26095 :=
  OptReplay.advanceRup certDb 26094 [(1233,402), (2792,475), (2943,427), (1254,476), (1242,428), (24511,512)] (by decide +kernel)
private theorem r26095 : OptReplay.Span certDb 26095 26096 :=
  OptReplay.advanceRup certDb 26095 [(35,413), (19019,445), (1236,410), (26094,404), (373,397), (1486,477), (306,453), (7543,460), (7555,420), (24971,512)] (by decide +kernel)
private theorem r26096 : OptReplay.Span certDb 26096 26097 :=
  OptReplay.advanceRup certDb 26096 [(6819,35), (7270,2), (6826,19), (26095,509), (1236,410), (26094,404), (20438,445), (306,453), (7563,428), (18629,461), (3196,437), (7568,484), (26066,512)] (by decide +kernel)
private theorem r26097 : OptReplay.Span certDb 26097 26098 :=
  OptReplay.advanceRup certDb 26097 [(22665,501), (26022,83), (6591,27), (6819,35), (7270,2), (6826,19), (1251,466), (26095,509), (7572,476), (26096,412), (24952,445), (367,405), (7563,428), (25139,512)] (by decide +kernel)
private theorem r26098 : OptReplay.Span certDb 26098 26099 :=
  OptReplay.advanceRup certDb 26098 [(2331,429), (2779,421), (21629,419), (1239,512)] (by decide +kernel)
private theorem r26099 : OptReplay.Span certDb 26099 26100 :=
  OptReplay.advanceRup certDb 26099 [(6591,27), (7270,2), (6826,19), (6819,35), (26022,83), (22665,501), (1251,466), (26095,509), (7572,476), (26097,492), (26098,413), (1236,410), (26094,404), (373,397), (24368,512)] (by decide +kernel)
private theorem r26100 : OptReplay.Span certDb 26100 26101 :=
  OptReplay.advanceRup certDb 26100 [(27,477), (21,501), (23507,461), (262,453), (35,413), (19019,445), (22430,405), (7555,420), (7548,436), (2918,512)] (by decide +kernel)
private theorem r26101 : OptReplay.Span certDb 26101 26102 :=
  OptReplay.advanceRup certDb 26101 [(27,477), (1502,405), (1233,402), (7548,436), (1497,421), (1239,418), (7555,452), (3211,427), (2908,429), (1242,512)] (by decide +kernel)
private theorem r26102 : OptReplay.Span certDb 26102 26103 :=
  OptReplay.advanceRup certDb 26102 [(26100,389), (27,477), (21,501), (26101,397), (7543,460), (260,429), (7532,420), (1497,437), (24488,485), (7548,404), (1257,482), (19571,493), (24394,512)] (by decide +kernel)
private theorem r26103 : OptReplay.Span certDb 26103 26104 :=
  OptReplay.advanceRup certDb 26103 [(21,501), (1236,410), (26102,444), (1494,437), (1496,405), (23601,421), (26064,512)] (by decide +kernel)
private theorem r26104 : OptReplay.Span certDb 26104 26105 :=
  OptReplay.advanceRup certDb 26104 [(33,445), (25,485), (27,477), (21,501), (7554,436), (7555,452), (1442,493), (342,405), (2910,397), (7542,512)] (by decide +kernel)
private theorem r26105 : OptReplay.Span certDb 26105 26106 :=
  OptReplay.advanceRup certDb 26105 [(21,501), (27,477), (26100,389), (26103,412), (25,485), (33,445), (26104,420), (1528,429), (1515,453), (1497,437), (1530,397), (25427,301), (7493,430), (25421,269), (7465,398), (25418,460), (1436,493), (20273,404), (23696,512)] (by decide +kernel)
private theorem r26106 : OptReplay.Span certDb 26106 26107 :=
  OptReplay.advanceRup certDb 26106 [(94,501), (342,437), (366,397), (2923,429), (261,453), (23696,492), (367,389), (2271,485), (2778,477), (23406,461), (25427,301), (25418,399), (7493,430), (7465,268), (25421,512)] (by decide +kernel)
private theorem r26107 : OptReplay.Span certDb 26107 26108 :=
  OptReplay.advanceRup certDb 26107 [(1776,503), (2231,455), (7523,372), (7505,324), (3942,512)] (by decide +kernel)
private theorem r26108 : OptReplay.Span certDb 26108 26109 :=
  OptReplay.advanceRup certDb 26108 [(25419,357), (5218,325), (5262,309), (4832,349), (7519,486), (7505,454), (7499,438), (7517,478), (2479,512)] (by decide +kernel)
private theorem r26109 : OptReplay.Span certDb 26109 26110 :=
  OptReplay.advanceRup certDb 26109 [(174,487), (25420,357), (7519,512)] (by decide +kernel)
private theorem r26110 : OptReplay.Span certDb 26110 26111 :=
  OptReplay.advanceRup certDb 26110 [(7501,316), (26108,261), (7453,390), (26107,495), (26109,455), (7505,324), (21935,415), (3942,373), (7523,502), (21495,439), (1860,407), (7549,512)] (by decide +kernel)
private theorem r26111 : OptReplay.Span certDb 26111 26112 :=
  OptReplay.advanceRup certDb 26111 [(315,439), (7499,308), (3099,455), (2718,479), (2518,487), (7505,324), (7517,348), (24931,284), (4819,512)] (by decide +kernel)
private theorem r26112 : OptReplay.Span certDb 26112 26113 :=
  OptReplay.advanceRup certDb 26112 [(26110,446), (315,439), (7499,308), (26111,391), (7453,260), (25419,357), (3956,373), (7519,486), (7523,502), (1795,512)] (by decide +kernel)
private theorem r26113 : OptReplay.Span certDb 26113 26114 :=
  OptReplay.advanceRup certDb 26113 [(560,357), (3945,373), (7519,486), (7523,502), (75,512)] (by decide +kernel)
private theorem r26114 : OptReplay.Span certDb 26114 26115 :=
  OptReplay.advanceRup certDb 26114 [(7465,268), (26113,325), (7505,454), (25413,487), (211,479), (7519,356), (7517,348), (4580,512)] (by decide +kernel)
private theorem r26115 : OptReplay.Span certDb 26115 26116 :=
  OptReplay.advanceRup certDb 26115 [(560,325), (3901,373), (4620,309), (7505,454), (7523,502), (7499,438), (1845,512)] (by decide +kernel)
private theorem r26116 : OptReplay.Span certDb 26116 26117 :=
  OptReplay.advanceRup certDb 26116 [(7465,268), (748,285), (26114,423), (7535,390), (26115,357), (7519,486), (25413,455), (7505,324), (4826,349), (24926,479), (7517,512)] (by decide +kernel)
private theorem r26117 : OptReplay.Span certDb 26117 26118 :=
  OptReplay.advanceRup certDb 26117 [(7465,268), (25655,423), (25724,471), (8,511), (174,455), (24916,285), (7505,324), (24926,479), (7517,348), (7557,446), (24124,407), (4825,277), (4292,365), (2179,495), (14101,512)] (by decide +kernel)
private theorem r26118 : OptReplay.Span certDb 26118 26119 :=
  OptReplay.advanceRup certDb 26118 [(7519,356), (24929,285), (21484,373), (4609,277), (515,365), (24931,478), (7523,502), (1818,407), (1817,415), (14101,494), (1756,447), (1754,463), (7501,316), (14102,332), (5106,512)] (by decide +kernel)
private theorem r26119 : OptReplay.Span certDb 26119 26120 :=
  OptReplay.advanceRup certDb 26119 [(210,447), (2713,415), (1345,511), (1809,503), (7501,316), (7565,494), (22424,438), (7523,372), (25118,340), (3894,285), (20415,332), (3919,512)] (by decide +kernel)
private theorem r26120 : OptReplay.Span certDb 26120 26121 :=
  OptReplay.advanceRup certDb 26120 [(7465,268), (26112,431), (26116,261), (7453,390), (26117,487), (7519,356), (26118,325), (7505,454), (302,407), (26119,479), (7517,348), (23583,495), (4262,365), (14101,276), (25425,301), (20276,512)] (by decide +kernel)
private theorem r26121 : OptReplay.Span certDb 26121 26122 :=
  OptReplay.advanceRup certDb 26121 [(22892,470), (2526,439), (2475,479), (174,455), (1803,503), (7499,308), (7517,348), (7505,324), (7523,372), (3905,512)] (by decide +kernel)
private theorem r26122 : OptReplay.Span certDb 26122 26123 :=
  OptReplay.advanceRup certDb 26122 [(3879,317), (3877,333), (3878,325), (3880,285), (7501,446), (7505,454), (14102,462), (2982,512)] (by decide +kernel)
private theorem r26123 : OptReplay.Span certDb 26123 26124 :=
  OptReplay.advanceRup certDb 26123 [(26121,487), (7519,356), (365,415), (7517,348), (26122,373), (7523,502), (1847,455), (7505,324), (24929,285), (24931,512)] (by decide +kernel)
private theorem r26124 : OptReplay.Span certDb 26124 26125 :=
  OptReplay.advanceRup certDb 26124 [(26121,487), (7519,356), (26123,478), (2721,447), (2715,455), (78,503), (7501,316), (7505,324), (7523,372), (3890,512)] (by decide +kernel)
private theorem r26125 : OptReplay.Span certDb 26125 26126 :=
  OptReplay.advanceRup certDb 26125 [(564,285), (209,463), (2201,495), (215,415), (2714,407), (210,447), (14102,332), (7501,316), (4594,277), (4270,365), (14101,512)] (by decide +kernel)
private theorem r26126 : OptReplay.Span certDb 26126 26127 :=
  OptReplay.advanceRup certDb 26126 [(560,325), (564,285), (7505,454), (26125,479), (7517,348), (4572,333), (3881,373), (4577,317), (23281,463), (7523,502), (7501,446), (14102,414), (1853,512)] (by decide +kernel)
private theorem r26127 : OptReplay.Span certDb 26127 26128 :=
  OptReplay.advanceRup certDb 26127 [(1794,503), (2514,415), (2515,407), (170,463), (7523,372), (3915,285), (3916,277), (14102,332), (23849,365), (3902,309), (14101,494), (7499,438), (2182,512)] (by decide +kernel)
private theorem r26128 : OptReplay.Span certDb 26128 26129 :=
  OptReplay.advanceRup certDb 26128 [(26127,455), (7505,324), (596,333), (4824,285), (3907,373), (19257,317), (7523,502), (7501,446), (1796,415), (1791,463), (14102,512)] (by decide +kernel)
private theorem r26129 : OptReplay.Span certDb 26129 26130 :=
  OptReplay.advanceRup certDb 26129 [(26128,349), (7517,478), (78,503), (2484,439), (2481,455), (7523,372), (7499,308), (7505,324), (3943,512)] (by decide +kernel)
private theorem r26130 : OptReplay.Span certDb 26130 26131 :=
  OptReplay.advanceRup certDb 26130 [(26120,398), (26124,391), (7453,260), (26126,357), (7519,486), (26129,512)] (by decide +kernel)
private theorem r26131 : OptReplay.Span certDb 26131 26132 :=
  OptReplay.advanceRup certDb 26131 [(24618,428), (2314,453), (2331,389), (26130,512)] (by decide +kernel)
private theorem r26132 : OptReplay.Span certDb 26132 26133 :=
  OptReplay.advanceRup certDb 26132 [(23714,454), (78,503), (210,447), (2201,495), (2710,431), (2714,407), (7523,372), (7501,316), (7493,300), (3874,365), (5266,277), (14101,512)] (by decide +kernel)
private theorem r26133 : OptReplay.Span certDb 26133 26134 :=
  OptReplay.advanceRup certDb 26133 [(7523,372), (3913,301), (3916,277), (7493,430), (3098,447), (2874,471), (3109,407), (7501,316), (7573,510), (3854,365), (6,495), (14101,512)] (by decide +kernel)
private theorem r26134 : OptReplay.Span certDb 26134 26135 :=
  OptReplay.advanceRup certDb 26134 [(7517,348), (26133,502), (83,423), (1844,447), (7501,316), (25522,301), (4832,269), (4796,341), (25284,293), (25991,381), (7493,430), (2874,471), (1283,511), (14129,512)] (by decide +kernel)
private theorem r26135 : OptReplay.Span certDb 26135 26136 :=
  OptReplay.advanceRup certDb 26135 [(7517,348), (26134,455), (7505,324), (596,333), (3907,373), (4822,301), (19257,317), (7523,502), (7493,430), (7501,446), (1850,512)] (by decide +kernel)
private theorem r26136 : OptReplay.Span certDb 26136 26137 :=
  OptReplay.advanceRup certDb 26136 [(26135,478), (26132,390), (349,431), (2721,447), (2715,455), (7493,300), (7501,316), (7505,324), (5215,512)] (by decide +kernel)
private theorem r26137 : OptReplay.Span certDb 26137 26138 :=
  OptReplay.advanceRup certDb 26137 [(78,503), (2721,447), (2715,455), (1354,511), (7523,372), (7501,316), (22560,471), (7505,324), (3923,341), (3351,381), (14129,512)] (by decide +kernel)
private theorem r26138 : OptReplay.Span certDb 26138 26139 :=
  OptReplay.advanceRup certDb 26138 [(7505,324), (7569,462), (20194,471), (595,341), (3424,381), (1378,511), (14129,512)] (by decide +kernel)
private theorem r26139 : OptReplay.Span certDb 26139 26140 :=
  OptReplay.advanceRup certDb 26139 [(26136,261), (7453,390), (349,431), (7493,300), (26137,479), (7517,348), (23628,495), (26138,454), (3102,447), (1847,503), (7501,316), (7523,372), (3909,512)] (by decide +kernel)
private theorem r26140 : OptReplay.Span certDb 26140 26141 :=
  OptReplay.advanceRup certDb 26140 [(7517,348), (7465,268), (302,407), (253,471), (23583,495), (20448,439), (7544,502), (7499,308), (1273,511), (4837,277), (14129,380), (14101,364), (3375,512)] (by decide +kernel)
private theorem r26141 : OptReplay.Span certDb 26141 26142 :=
  OptReplay.advanceRup certDb 26141 [(7465,268), (7517,348), (26038,341), (26140,455), (7505,324), (596,333), (600,293), (4821,301), (4575,357), (4825,277), (4292,365), (7493,430), (24318,285), (24355,317), (19955,439), (18398,502), (21935,415), (1860,407), (16792,512)] (by decide +kernel)
private theorem r26142 : OptReplay.Span certDb 26142 26143 :=
  OptReplay.advanceRup certDb 26142 [(2718,447), (1815,503), (7501,316), (7523,372), (3942,512)] (by decide +kernel)
private theorem r26143 : OptReplay.Span certDb 26143 26144 :=
  OptReplay.advanceRup certDb 26143 [(213,415), (7493,300), (669,333), (26086,471), (1756,503), (2196,463), (7523,372), (16822,308), (3952,512)] (by decide +kernel)
private theorem r26144 : OptReplay.Span certDb 26144 26145 :=
  OptReplay.advanceRup certDb 26144 [(26142,431), (7493,300), (5214,317), (4987,341), (7501,446), (2720,407), (26143,495), (5225,277), (14101,364), (523,512)] (by decide +kernel)
private theorem r26145 : OptReplay.Span certDb 26145 26146 :=
  OptReplay.advanceRup certDb 26145 [(7465,268), (26141,478), (26144,325), (7505,454), (210,447), (2713,415), (2711,431), (7501,316), (24917,284), (7493,300), (5263,512)] (by decide +kernel)
private theorem r26146 : OptReplay.Span certDb 26146 26147 :=
  OptReplay.advanceRup certDb 26146 [(748,285), (25725,439), (21834,463), (7499,308), (5262,317), (5129,333), (7501,446), (14102,414), (213,512)] (by decide +kernel)
private theorem r26147 : OptReplay.Span certDb 26147 26148 :=
  OptReplay.advanceRup certDb 26147 [(20273,492), (26131,484), (181,461), (2552,453), (2269,429), (186,389), (25414,487), (26139,399), (7465,268), (26145,391), (7453,260), (732,301), (7493,430), (26146,479), (7517,348), (4832,317), (4808,341), (4826,325), (3435,381), (7501,446), (7505,454), (25083,502), (1825,471), (25160,511), (14129,512)] (by decide +kernel)
private theorem r26148 : OptReplay.Span certDb 26148 26149 :=
  OptReplay.advanceRup certDb 26148 [(290,461), (2910,453), (2587,485), (350,429), (24619,512)] (by decide +kernel)
private theorem r26149 : OptReplay.Span certDb 26149 26150 :=
  OptReplay.advanceRup certDb 26149 [(20273,492), (26148,397), (26147,476), (23692,429), (22433,485), (222,453), (17797,461), (24620,512)] (by decide +kernel)
private theorem r26150 : OptReplay.Span certDb 26150 26151 :=
  OptReplay.advanceRup certDb 26150 [(20273,492), (26149,500), (89,485), (1885,429), (24618,512)] (by decide +kernel)
private theorem r26151 : OptReplay.Span certDb 26151 26152 :=
  OptReplay.advanceRup certDb 26151 [(4580,357), (4832,317), (4826,325), (7519,486), (7501,446), (7505,454), (25164,512)] (by decide +kernel)
private theorem r26152 : OptReplay.Span certDb 26152 26153 :=
  OptReplay.advanceRup certDb 26152 [(7517,478), (740,293), (748,285), (7501,446), (7485,324), (213,415), (2699,463), (5118,333), (14102,512)] (by decide +kernel)
private theorem r26153 : OptReplay.Span certDb 26153 26154 :=
  OptReplay.advanceRup certDb 26153 [(748,285), (20363,463), (14102,332), (7549,406), (4980,341), (252,471), (14129,512)] (by decide +kernel)
private theorem r26154 : OptReplay.Span certDb 26154 26155 :=
  OptReplay.advanceRup certDb 26154 [(7517,478), (17194,365), (26152,316), (5218,325), (3470,381), (7505,454), (210,447), (2707,439), (2199,495), (1343,511), (26153,414), (2480,487), (2712,407), (7519,356), (14101,276), (4615,512)] (by decide +kernel)
private theorem r26155 : OptReplay.Span certDb 26155 26156 :=
  OptReplay.advanceRup certDb 26155 [(7465,268), (732,301), (7493,430), (26154,348), (4580,357), (4826,325), (26151,390), (7519,486), (7505,454), (174,512)] (by decide +kernel)
private theorem r26156 : OptReplay.Span certDb 26156 26157 :=
  OptReplay.advanceRup certDb 26156 [(302,407), (2711,479), (3099,447), (2231,495), (7517,348), (7501,316), (26077,365), (14101,276), (4830,512)] (by decide +kernel)
private theorem r26157 : OptReplay.Span certDb 26157 26158 :=
  OptReplay.advanceRup certDb 26157 [(253,471), (174,487), (7519,356), (26156,431), (7493,300), (26119,479), (3418,381), (3896,373), (7517,348), (7523,502), (4802,341), (1273,511), (14129,512)] (by decide +kernel)
private theorem r26158 : OptReplay.Span certDb 26158 26159 :=
  OptReplay.advanceRup certDb 26158 [(5214,317), (4821,349), (4606,357), (7501,446), (7517,478), (7519,486), (2483,512)] (by decide +kernel)
private theorem r26159 : OptReplay.Span certDb 26159 26160 :=
  OptReplay.advanceRup certDb 26159 [(7465,268), (26155,261), (7453,390), (26157,455), (7505,324), (26158,301), (7493,430), (21935,415), (26142,479), (7545,462), (7517,348), (20063,487), (4575,357), (7519,512)] (by decide +kernel)
private theorem r26160 : OptReplay.Span certDb 26160 26161 :=
  OptReplay.advanceRup certDb 26160 [(349,431), (365,415), (372,407), (2191,495), (2486,479), (174,455), (1803,503), (7493,300), (7517,348), (7505,324), (7523,372), (4290,365), (26122,357), (17687,277), (14101,512)] (by decide +kernel)
private theorem r26161 : OptReplay.Span certDb 26161 26162 :=
  OptReplay.advanceRup certDb 26161 [(26139,486), (26160,391), (7453,260), (26135,478), (78,503), (2481,455), (1319,511), (7523,372), (7505,324), (3354,381), (640,341), (14129,470), (22560,446), (26040,512)] (by decide +kernel)
private theorem r26162 : OptReplay.Span certDb 26162 26163 :=
  OptReplay.advanceRup certDb 26162 [(26159,398), (26161,512)] (by decide +kernel)
private theorem r26163 : OptReplay.Span certDb 26163 26164 :=
  OptReplay.advanceRup certDb 26163 [(26150,436), (93,501), (3197,397), (3121,453), (2773,477), (184,485), (3198,389), (341,429), (26162,512)] (by decide +kernel)
private theorem r26164 : OptReplay.Span certDb 26164 26165 :=
  OptReplay.advanceRup certDb 26164 [(7033,51), (26106,405), (1233,402), (26163,512)] (by decide +kernel)
private theorem r26165 : OptReplay.Span certDb 26165 26166 :=
  OptReplay.advanceRup certDb 26165 [(7555,452), (26092,492), (21712,397), (262,389), (24325,512)] (by decide +kernel)
private theorem r26166 : OptReplay.Span certDb 26166 26167 :=
  OptReplay.advanceRup certDb 26166 [(1239,418), (26165,476), (19930,429), (21629,512)] (by decide +kernel)
private theorem r26167 : OptReplay.Span certDb 26167 26168 :=
  OptReplay.advanceRup certDb 26167 [(26166,404), (366,397), (2923,429), (367,389), (7532,512)] (by decide +kernel)
private theorem r26168 : OptReplay.Span certDb 26168 26169 :=
  OptReplay.advanceRup certDb 26168 [(25633,35), (1099,11), (7268,2), (6642,27), (6643,19), (6608,99), (7307,58), (6634,67), (7320,74), (7033,51), (26105,509), (20403,83), (26164,421), (1239,418), (22672,501), (26167,512)] (by decide +kernel)
private theorem r26169 : OptReplay.Span certDb 26169 26170 :=
  OptReplay.advanceRup certDb 26169 [(323,437), (1239,418), (22672,501), (7554,484), (23826,493), (2574,429), (20414,396), (1260,490), (1242,426), (23226,442), (156,512)] (by decide +kernel)
private theorem r26170 : OptReplay.Span certDb 26170 26171 :=
  OptReplay.advanceRup certDb 26170 [(25633,35), (1099,11), (7268,2), (6642,27), (6643,19), (6608,99), (7307,58), (6634,67), (7320,74), (7033,51), (26105,509), (26168,444), (326,405), (323,437), (1233,402), (26169,420), (2576,485), (325,429), (24618,512)] (by decide +kernel)
private theorem r26171 : OptReplay.Span certDb 26171 26172 :=
  OptReplay.advanceRup certDb 26171 [(25132,477), (325,429), (24339,493), (24350,461), (18155,403), (23228,405), (1233,512)] (by decide +kernel)
private theorem r26172 : OptReplay.Span certDb 26172 26173 :=
  OptReplay.advanceRup certDb 26172 [(1236,410), (26171,421), (1239,418), (22672,501), (26064,436), (324,405), (321,429), (1233,402), (18155,512)] (by decide +kernel)
private theorem r26173 : OptReplay.Span certDb 26173 26174 :=
  OptReplay.advanceRup certDb 26173 [(1233,402), (2622,483), (18155,428), (1257,484), (19930,477), (23572,512)] (by decide +kernel)
private theorem r26174 : OptReplay.Span certDb 26174 26175 :=
  OptReplay.advanceRup certDb 26174 [(26172,445), (1236,410), (1239,418), (22672,501), (26064,436), (26173,404), (19571,493), (261,453), (17098,477), (7555,512)] (by decide +kernel)
private theorem r26175 : OptReplay.Span certDb 26175 26176 :=
  OptReplay.advanceRup certDb 26175 [(7563,428), (17124,512)] (by decide +kernel)
private theorem r26176 : OptReplay.Span certDb 26176 26177 :=
  OptReplay.advanceRup certDb 26176 [(1099,11), (25633,35), (7268,2), (6634,67), (6608,99), (7320,74), (7307,58), (7033,51), (6643,19), (6642,27), (26105,509), (26170,413), (1236,410), (26172,445), (26174,420), (26175,492), (19571,405), (1233,402), (7548,436), (18155,428), (341,512)] (by decide +kernel)
private theorem r26177 : OptReplay.Span certDb 26177 26178 :=
  OptReplay.advanceRup certDb 26177 [(21322,459), (1251,466), (23085,491), (2605,483), (23090,512)] (by decide +kernel)
private theorem r26178 : OptReplay.Span certDb 26178 26179 :=
  OptReplay.advanceRup certDb 26178 [(7320,74), (1257,484), (22429,476), (2271,493), (21299,461), (22459,428), (25837,512)] (by decide +kernel)
private theorem r26179 : OptReplay.Span certDb 26179 26180 :=
  OptReplay.advanceRup certDb 26179 [(20403,83), (1251,466), (7320,74), (7033,51), (21322,459), (26177,403), (1233,404), (26178,482), (2001,499), (2591,475), (18522,512)] (by decide +kernel)
private theorem r26180 : OptReplay.Span certDb 26180 26181 :=
  OptReplay.advanceRup certDb 26180 [(1236,410), (24403,443), (2603,427), (8885,436), (1242,428), (341,512)] (by decide +kernel)
private theorem r26181 : OptReplay.Span certDb 26181 26182 :=
  OptReplay.advanceRup certDb 26181 [(1469,437), (2271,493), (21299,461), (1470,429), (7562,512)] (by decide +kernel)
private theorem r26182 : OptReplay.Span certDb 26182 26183 :=
  OptReplay.advanceRup certDb 26182 [(1236,410), (26181,485), (1257,482), (2605,403), (26180,512)] (by decide +kernel)
private theorem r26183 : OptReplay.Span certDb 26183 26184 :=
  OptReplay.advanceRup certDb 26183 [(1236,410), (20403,83), (1251,466), (7320,74), (7307,58), (7033,51), (26179,508), (26182,405), (1233,402), (23601,445), (2605,483), (7548,436), (1257,484), (184,512)] (by decide +kernel)
private theorem r26184 : OptReplay.Span certDb 26184 26185 :=
  OptReplay.advanceRup certDb 26184 [(1251,466), (1233,402), (2943,427), (2605,483), (26177,508), (1242,428), (1257,484), (23510,476), (24511,512)] (by decide +kernel)
private theorem r26185 : OptReplay.Span certDb 26185 26186 :=
  OptReplay.advanceRup certDb 26185 [(1257,484), (1469,509), (18944,453), (2266,493), (21322,459), (8900,512)] (by decide +kernel)
private theorem r26186 : OptReplay.Span certDb 26186 26187 :=
  OptReplay.advanceRup certDb 26186 [(1099,11), (25633,35), (7268,2), (6608,99), (20403,83), (1251,466), (6634,67), (7320,74), (7307,58), (7033,51), (6643,19), (6642,27), (1236,410), (26183,421), (1239,418), (22672,501), (26064,436), (26184,404), (26185,482), (2001,499), (2603,427), (2591,475), (1242,428), (18522,508), (1524,512)] (by decide +kernel)
private theorem r26187 : OptReplay.Span certDb 26187 26188 :=
  OptReplay.advanceRup certDb 26187 [(326,445), (367,389), (366,397), (342,437), (1421,501), (25,485), (29,477), (1516,453), (26130,512)] (by decide +kernel)
private theorem r26188 : OptReplay.Span certDb 26188 26189 :=
  OptReplay.advanceRup certDb 26188 [(326,445), (342,437), (20403,83), (1251,466), (7307,58), (7033,51), (7572,476), (2778,421), (25175,428), (1239,418), (25695,475), (17739,443), (25100,499), (18522,512)] (by decide +kernel)
private theorem r26189 : OptReplay.Span certDb 26189 26190 :=
  OptReplay.advanceRup certDb 26189 [(26186,412), (1099,11), (25633,35), (7268,2), (6608,99), (20403,83), (1251,466), (6634,67), (7320,74), (6643,19), (26187,509), (21322,459), (26188,500), (22634,474), (86,493), (25462,512)] (by decide +kernel)
private theorem r26190 : OptReplay.Span certDb 26190 26191 :=
  OptReplay.advanceRup certDb 26190 [(1233,402), (16942,507), (33,445), (26090,493), (35,389), (1260,490), (7533,452), (100,499), (20127,483), (1263,500), (21382,410), (1422,397), (25775,428), (2382,459), (24839,461), (1248,512)] (by decide +kernel)
private theorem r26191 : OptReplay.Span certDb 26191 26192 :=
  OptReplay.advanceRup certDb 26191 [(1260,490), (20127,483), (2382,459), (2393,427), (8900,452), (1248,460), (1242,428), (1504,512)] (by decide +kernel)
private theorem r26192 : OptReplay.Span certDb 26192 26193 :=
  OptReplay.advanceRup certDb 26192 [(7307,58), (24853,27), (1163,35), (1161,67), (7056,3), (25150,19), (7270,98), (1233,402), (6915,75), (26190,413), (1236,410), (26191,492), (24358,445), (24,429), (7548,436), (1242,426), (1441,421), (3211,419), (1239,512)] (by decide +kernel)
private theorem r26193 : OptReplay.Span certDb 26193 26194 :=
  OptReplay.advanceRup certDb 26193 [(1163,35), (7279,18), (7268,2), (7055,512)] (by decide +kernel)
private theorem r26194 : OptReplay.Span certDb 26194 26195 :=
  OptReplay.advanceRup certDb 26194 [(25396,445), (23079,512)] (by decide +kernel)
private theorem r26195 : OptReplay.Span certDb 26195 26196 :=
  OptReplay.advanceRup certDb 26195 [(1236,410), (332,443), (18155,428), (25101,477), (7572,500), (22136,397), (7543,460), (23666,421), (1239,418), (2622,483), (26194,493), (1260,490), (24239,444), (2382,459), (25282,388), (8900,452), (3115,512)] (by decide +kernel)
private theorem r26196 : OptReplay.Span certDb 26196 26197 :=
  OptReplay.advanceRup certDb 26196 [(1260,490), (100,499), (21384,418), (156,443), (2382,459), (24239,444), (1248,460), (8900,452), (3013,512)] (by decide +kernel)
private theorem r26197 : OptReplay.Span certDb 26197 26198 :=
  OptReplay.advanceRup certDb 26197 [(1260,490), (100,499), (20127,483), (1263,500), (21384,418), (2392,427), (1242,428), (26196,411), (8876,388), (21382,506), (19521,466), (21868,512)] (by decide +kernel)
private theorem r26198 : OptReplay.Span certDb 26198 26199 :=
  OptReplay.advanceRup certDb 26198 [(8876,388), (21382,506), (1888,501), (2331,429), (22389,458), (1263,498), (1242,426), (2045,512)] (by decide +kernel)
private theorem r26199 : OptReplay.Span certDb 26199 26200 :=
  OptReplay.advanceRup certDb 26199 [(2617,443), (102,499), (23328,428), (1263,500), (2324,437), (26194,461), (20416,512)] (by decide +kernel)
private theorem r26200 : OptReplay.Span certDb 26200 26201 :=
  OptReplay.advanceRup certDb 26200 [(7307,58), (1161,67), (1163,35), (24853,27), (26193,10), (7056,3), (25150,19), (7051,51), (7270,98), (6915,75), (26192,509), (1233,402), (26195,412), (26197,492), (26198,482), (20127,491), (26199,419), (1239,420), (20274,501), (7572,476), (23355,443), (24511,429), (23328,512)] (by decide +kernel)
private theorem r26201 : OptReplay.Span certDb 26201 26202 :=
  OptReplay.advanceRup certDb 26201 [(7307,58), (24853,27), (26193,10), (7056,3), (7270,98), (6915,75), (7051,51), (25150,19), (1163,35), (1161,67), (26192,509), (1233,402), (26195,412), (26197,492), (26200,410), (332,443), (18155,428), (25101,477), (25396,445), (7572,500), (23079,461), (1248,458), (19967,467), (3061,427), (19522,512)] (by decide +kernel)
private theorem r26202 : OptReplay.Span certDb 26202 26203 :=
  OptReplay.advanceRup certDb 26202 [(7572,500), (24365,445), (23896,421), (7555,452), (98,397), (25429,461), (7543,512)] (by decide +kernel)
private theorem r26203 : OptReplay.Span certDb 26203 26204 :=
  OptReplay.advanceRup certDb 26203 [(1121,75), (21564,3), (6771,99), (1166,27), (7270,512)] (by decide +kernel)
private theorem r26204 : OptReplay.Span certDb 26204 26205 :=
  OptReplay.advanceRup certDb 26204 [(7268,34), (7270,98), (19885,512)] (by decide +kernel)
private theorem r26205 : OptReplay.Span certDb 26205 26206 :=
  OptReplay.advanceRup certDb 26205 [(1245,442), (24935,66), (2035,467), (6810,83), (1251,512)] (by decide +kernel)
private theorem r26206 : OptReplay.Span certDb 26206 26207 :=
  OptReplay.advanceRup certDb 26206 [(19984,459), (25617,451), (103,475), (25246,410), (2937,443), (2943,403), (7553,418), (22465,490), (1992,512)] (by decide +kernel)
private theorem r26207 : OptReplay.Span certDb 26207 26208 :=
  OptReplay.advanceRup certDb 26207 [(26206,499), (1263,500), (20,477), (1407,453), (19,485), (1411,445), (7555,420), (1257,482), (24901,418), (2602,512)] (by decide +kernel)
private theorem r26208 : OptReplay.Span certDb 26208 26209 :=
  OptReplay.advanceRup certDb 26208 [(16942,507), (20,477), (1407,453), (21284,499), (1411,445), (7555,420), (7571,474), (1245,442), (24901,418), (234,512)] (by decide +kernel)
private theorem r26209 : OptReplay.Span certDb 26209 26210 :=
  OptReplay.advanceRup certDb 26209 [(18232,483), (24935,452), (1257,484), (1464,512)] (by decide +kernel)
private theorem r26210 : OptReplay.Span certDb 26210 26211 :=
  OptReplay.advanceRup certDb 26210 [(1233,402), (21284,499), (24839,429), (1242,426), (2943,411), (2942,419), (2375,491), (2945,395), (1236,412), (25714,493), (16462,396), (290,512)] (by decide +kernel)
private theorem r26211 : OptReplay.Span certDb 26211 26212 :=
  OptReplay.advanceRup certDb 26211 [(21284,499), (19,485), (1251,466), (1233,402), (19967,459), (26210,461), (1248,74), (23543,99), (23651,59), (1257,482), (25710,475), (2605,411), (2604,419), (18160,427), (18067,512)] (by decide +kernel)
private theorem r26212 : OptReplay.Span certDb 26212 26213 :=
  OptReplay.advanceRup certDb 26212 [(25008,451), (2599,419), (148,491), (25668,411), (19939,512)] (by decide +kernel)
private theorem r26213 : OptReplay.Span certDb 26213 26214 :=
  OptReplay.advanceRup certDb 26213 [(1251,466), (20,477), (19,485), (21284,499), (26211,18), (6798,75), (7055,59), (23190,35), (19588,50), (6963,99), (25710,475), (25442,403), (1257,482), (26212,459), (1248,460), (24839,429), (1401,437), (1242,426), (25667,410), (2603,512)] (by decide +kernel)
private theorem r26214 : OptReplay.Span certDb 26214 26215 :=
  OptReplay.advanceRup certDb 26214 [(24312,495), (21776,512)] (by decide +kernel)
private theorem r26215 : OptReplay.Span certDb 26215 26216 :=
  OptReplay.advanceRup certDb 26215 [(644,277), (4990,317), (5000,269), (469,373), (4587,357), (4999,285), (7501,446), (7466,364), (7477,414), (23520,333), (20327,512)] (by decide +kernel)
private theorem r26216 : OptReplay.Span certDb 26216 26217 :=
  OptReplay.advanceRup certDb 26216 [(3097,391), (25083,502), (1843,512)] (by decide +kernel)
private theorem r26217 : OptReplay.Span certDb 26217 26218 :=
  OptReplay.advanceRup certDb 26217 [(253,471), (3107,415), (26216,447), (1845,503), (7513,340), (7477,284), (7501,316), (7523,372), (3925,512)] (by decide +kernel)
private theorem r26218 : OptReplay.Span certDb 26218 26219 :=
  OptReplay.advanceRup certDb 26218 [(3100,415), (1844,503), (3102,391), (7477,284), (7523,372), (7453,260), (25679,349), (26067,512)] (by decide +kernel)
private theorem r26219 : OptReplay.Span certDb 26219 26220 :=
  OptReplay.advanceRup certDb 26219 [(7501,316), (26083,415), (7477,284), (602,349), (4995,341), (5268,293), (7513,470), (20179,512)] (by decide +kernel)
private theorem r26220 : OptReplay.Span certDb 26220 26221 :=
  OptReplay.advanceRup certDb 26220 [(26218,447), (26219,261), (7453,390), (365,415), (372,407), (2235,495), (1847,503), (7477,284), (7521,364), (7523,372), (20205,512)] (by decide +kernel)
private theorem r26221 : OptReplay.Span certDb 26221 26222 :=
  OptReplay.advanceRup certDb 26221 [(23079,493), (7563,428), (1949,405), (18629,389), (7533,452), (218,477), (25903,485), (21492,397), (24068,499), (24070,475), (8903,512)] (by decide +kernel)
private theorem r26222 : OptReplay.Span certDb 26222 26223 :=
  OptReplay.advanceRup certDb 26222 [(1251,466), (1242,426), (26206,499), (8903,474), (2356,491), (2782,443), (8888,512)] (by decide +kernel)
private theorem r26223 : OptReplay.Span certDb 26223 26224 :=
  OptReplay.advanceRup certDb 26223 [(3223,375), (3321,271), (13950,512)] (by decide +kernel)
private theorem r26224 : OptReplay.Span certDb 26224 26225 :=
  OptReplay.advanceRup certDb 26224 [(258,453), (1163,35), (22112,477), (23334,437), (23575,445), (7555,420), (23458,404), (23697,512)] (by decide +kernel)
private theorem r26225 : OptReplay.Span certDb 26225 26226 :=
  OptReplay.advanceRup certDb 26225 [(258,453), (26224,493), (1260,490), (24390,506), (100,403), (22399,512)] (by decide +kernel)
private theorem r26226 : OptReplay.Span certDb 26226 26227 :=
  OptReplay.advanceRup certDb 26226 [(94,405), (21284,509), (1233,402), (100,491), (22942,443), (8888,512)] (by decide +kernel)
private theorem r26227 : OptReplay.Span certDb 26227 26228 :=
  OptReplay.advanceRup certDb 26227 [(1242,426), (7307,58), (24853,27), (26193,10), (7056,3), (7270,98), (23543,75), (25150,19), (1163,35), (1161,67), (26226,501), (26225,461), (1248,458), (23491,443), (24647,491), (2044,419), (2015,475), (2045,403), (1260,492), (8888,508), (24824,445), (1239,420), (17107,512)] (by decide +kernel)
private theorem r26228 : OptReplay.Span certDb 26228 26229 :=
  OptReplay.advanceRup certDb 26228 [(7307,58), (24853,27), (26193,10), (7056,3), (7270,98), (23543,75), (7051,51), (25150,19), (1163,35), (1161,67), (1242,426), (26227,499), (1263,500), (94,405), (21,509), (1233,402), (18155,411), (1236,412), (26197,492), (1941,389), (87,397), (26198,482), (7532,420), (20127,491), (18271,443), (22120,512)] (by decide +kernel)
private theorem r26229 : OptReplay.Span certDb 26229 26230 :=
  OptReplay.advanceRup certDb 26229 [(260,461), (1248,458), (94,405), (93,437), (21,509), (1233,402), (22607,445), (7548,412), (26197,492), (23508,420), (23694,512)] (by decide +kernel)
private theorem r26230 : OptReplay.Span certDb 26230 26231 :=
  OptReplay.advanceRup certDb 26230 [(260,461), (1248,458), (23491,443), (19984,467), (19790,426), (2015,475), (2044,419), (2045,403), (1254,476), (1239,420), (1233,404), (25099,512)] (by decide +kernel)
private theorem r26231 : OptReplay.Span certDb 26231 26232 :=
  OptReplay.advanceRup certDb 26231 [(260,461), (1248,458), (26230,499), (1263,500), (94,405), (24504,477), (1233,402), (1254,474), (19967,467), (19790,426), (2797,419), (1239,420), (17124,492), (1885,512)] (by decide +kernel)
private theorem r26232 : OptReplay.Span certDb 26232 26233 :=
  OptReplay.advanceRup certDb 26232 [(1242,426), (94,405), (21,509), (1233,402), (18155,411), (1236,412), (1941,389), (24602,482), (20127,491), (18271,443), (8888,512)] (by decide +kernel)
private theorem r26233 : OptReplay.Span certDb 26233 26234 :=
  OptReplay.advanceRup certDb 26233 [(1242,426), (22942,443), (2045,459), (2055,419), (100,491), (1248,460), (1239,420), (8888,508), (24343,477), (1497,437), (1254,474), (22983,412), (21337,445), (1436,493), (26092,404), (23696,512)] (by decide +kernel)
private theorem r26234 : OptReplay.Span certDb 26234 26235 :=
  OptReplay.advanceRup certDb 26234 [(261,453), (27,477), (1502,397), (7555,420), (21636,460), (23697,493), (1497,437), (23696,413), (8885,512)] (by decide +kernel)
private theorem r26235 : OptReplay.Span certDb 26235 26236 :=
  OptReplay.advanceRup certDb 26235 [(1242,426), (26206,467), (21381,450), (1233,404), (22399,507), (21521,445), (26234,509), (8888,490), (7563,492), (99,483), (24647,459), (2362,475), (1248,460), (17913,512)] (by decide +kernel)
private theorem r26236 : OptReplay.Span certDb 26236 26237 :=
  OptReplay.advanceRup certDb 26236 [(7306,82), (26231,429), (1242,426), (26232,501), (1263,498), (26206,467), (26233,403), (26235,442), (19934,459), (23512,491), (18271,483), (25311,419), (24256,475), (18198,512)] (by decide +kernel)
private theorem r26237 : OptReplay.Span certDb 26237 26238 :=
  OptReplay.advanceRup certDb 26237 [(26071,447), (26081,512)] (by decide +kernel)
private theorem r26238 : OptReplay.Span certDb 26238 26239 :=
  OptReplay.advanceRup certDb 26238 [(349,431), (2721,479), (2241,495), (7493,300), (7521,364), (4321,293), (4290,349), (14112,512)] (by decide +kernel)
private theorem r26239 : OptReplay.Span certDb 26239 26240 :=
  OptReplay.advanceRup certDb 26239 [(7505,324), (26237,261), (7453,390), (26080,446), (26072,415), (24919,357), (26087,269), (7519,486), (25655,423), (26238,399), (7465,512)] (by decide +kernel)
private theorem r26240 : OptReplay.Span certDb 26240 26241 :=
  OptReplay.advanceRup certDb 26240 [(7453,390), (26080,446), (26072,415), (3102,399), (7477,284), (7465,268), (26075,512)] (by decide +kernel)
private theorem r26241 : OptReplay.Span certDb 26241 26242 :=
  OptReplay.advanceRup certDb 26241 [(26239,454), (26240,260), (26071,447), (7501,316), (26219,399), (26041,349), (7465,268), (748,285), (732,301), (740,293), (17194,365), (7477,414), (7493,430), (7521,494), (2200,479), (2230,423), (14112,512)] (by decide +kernel)
private theorem r26242 : OptReplay.Span certDb 26242 26243 :=
  OptReplay.advanceRup certDb 26242 [(1242,426), (21381,450), (22364,443), (21383,410), (7306,82), (1248,460), (21394,436), (24805,474), (288,413), (1443,493), (1469,485), (3036,389), (324,445), (2808,419), (1239,420), (3122,453), (3199,397), (26241,512)] (by decide +kernel)
private theorem r26243 : OptReplay.Span certDb 26243 26244 :=
  OptReplay.advanceRup certDb 26243 [(1242,426), (26206,467), (21381,450), (22364,443), (7306,82), (8888,508), (26242,458), (25628,483), (2015,475), (18078,461), (1254,476), (7562,436), (1482,512)] (by decide +kernel)
private theorem r26244 : OptReplay.Span certDb 26244 26245 :=
  OptReplay.advanceRup certDb 26244 [(1242,426), (26206,467), (1233,404), (21381,450), (26243,490), (24647,459), (1992,419), (2362,475), (1248,460), (21394,436), (1239,420), (1254,476), (3036,389), (24320,512)] (by decide +kernel)
private theorem r26245 : OptReplay.Span certDb 26245 26246 :=
  OptReplay.advanceRup certDb 26245 [(1242,426), (1263,498), (26206,467), (26244,402), (22942,443), (2045,459), (2055,419), (100,491), (1248,460), (21394,436), (1239,420), (8888,508), (288,413), (1526,389), (24320,477), (1236,410), (1254,474), (2025,512)] (by decide +kernel)
private theorem r26246 : OptReplay.Span certDb 26246 26247 :=
  OptReplay.advanceRup certDb 26246 [(1401,509), (288,413), (23455,388), (1236,410), (3036,405), (18155,403), (1233,512)] (by decide +kernel)
private theorem r26247 : OptReplay.Span certDb 26247 26248 :=
  OptReplay.advanceRup certDb 26247 [(98,397), (342,413), (25178,477), (7543,512)] (by decide +kernel)
private theorem r26248 : OptReplay.Span certDb 26248 26249 :=
  OptReplay.advanceRup certDb 26248 [(1242,426), (26246,461), (1248,458), (23642,445), (26247,405), (1233,402), (3061,411), (1236,412), (1414,509), (1884,493), (7563,512)] (by decide +kernel)
private theorem r26249 : OptReplay.Span certDb 26249 26250 :=
  OptReplay.advanceRup certDb 26249 [(1422,397), (1950,421), (35,389), (7532,512)] (by decide +kernel)
private theorem r26250 : OptReplay.Span certDb 26250 26251 :=
  OptReplay.advanceRup certDb 26250 [(7562,460), (1242,426), (18158,508), (26249,413), (1236,410), (2943,467), (3061,459), (21394,512)] (by decide +kernel)
private theorem r26251 : OptReplay.Span certDb 26251 26252 :=
  OptReplay.advanceRup certDb 26251 [(1236,410), (8885,442), (22364,451), (2937,467), (21381,512)] (by decide +kernel)
private theorem r26252 : OptReplay.Span certDb 26252 26253 :=
  OptReplay.advanceRup certDb 26252 [(1242,426), (26245,500), (26248,437), (26250,403), (1233,404), (86,493), (26251,412), (326,445), (1421,509), (7563,512)] (by decide +kernel)
private theorem r26253 : OptReplay.Span certDb 26253 26254 :=
  OptReplay.advanceRup certDb 26253 [(22399,507), (1233,404), (1968,421), (1949,461), (1239,418), (1248,458), (25321,443), (23570,490), (18475,475), (21383,410), (8885,412), (22107,477), (1254,512)] (by decide +kernel)
private theorem r26254 : OptReplay.Span certDb 26254 26255 :=
  OptReplay.advanceRup certDb 26254 [(1968,421), (1949,461), (1909,485), (1239,418), (1248,458), (25871,477), (19967,467), (1254,474), (8892,426), (2797,512)] (by decide +kernel)
private theorem r26255 : OptReplay.Span certDb 26255 26256 :=
  OptReplay.advanceRup certDb 26255 [(1248,458), (3061,411), (25963,506), (2609,483), (2392,491), (16942,509), (8876,388), (23261,476), (1924,512)] (by decide +kernel)
private theorem r26256 : OptReplay.Span certDb 26256 26257 :=
  OptReplay.advanceRup certDb 26256 [(7465,268), (25413,487), (740,293), (5262,309), (4332,365), (7519,356), (7499,438), (7521,494), (3901,373), (2228,423), (1767,503), (14111,512)] (by decide +kernel)
private theorem r26257 : OptReplay.Span certDb 26257 26258 :=
  OptReplay.advanceRup certDb 26257 [(740,293), (5262,309), (4332,365), (7499,438), (7521,494), (2245,423), (73,503), (2182,487), (14111,372), (7519,356), (3901,512)] (by decide +kernel)
private theorem r26258 : OptReplay.Span certDb 26258 26259 :=
  OptReplay.advanceRup certDb 26258 [(2233,415), (136,407), (73,503), (20201,471), (7549,438), (14111,372), (7513,340), (2182,487), (3886,357), (7519,512)] (by decide +kernel)
private theorem r26259 : OptReplay.Span certDb 26259 26260 :=
  OptReplay.advanceRup certDb 26259 [(7501,316), (4305,341), (521,301), (4270,357), (398,381), (7513,470), (7519,486), (2874,431), (25168,511), (14120,512)] (by decide +kernel)
private theorem r26260 : OptReplay.Span certDb 26260 26261 :=
  OptReplay.advanceRup certDb 26260 [(20201,471), (26258,292), (7513,340), (4994,512)] (by decide +kernel)
private theorem r26261 : OptReplay.Span certDb 26261 26262 :=
  OptReplay.advanceRup certDb 26261 [(26260,422), (2232,512)] (by decide +kernel)
private theorem r26262 : OptReplay.Span certDb 26262 26263 :=
  OptReplay.advanceRup certDb 26262 [(7501,316), (26256,398), (26259,365), (7521,494), (26261,512)] (by decide +kernel)
private theorem r26263 : OptReplay.Span certDb 26263 26264 :=
  OptReplay.advanceRup certDb 26263 [(20269,470), (26088,512)] (by decide +kernel)
private theorem r26264 : OptReplay.Span certDb 26264 26265 :=
  OptReplay.advanceRup certDb 26264 [(521,301), (398,381), (14120,512)] (by decide +kernel)
private theorem r26265 : OptReplay.Span certDb 26265 26266 :=
  OptReplay.advanceRup certDb 26265 [(24186,269), (3391,293), (18714,373), (14111,512)] (by decide +kernel)
private theorem r26266 : OptReplay.Span certDb 26266 26267 :=
  OptReplay.advanceRup certDb 26266 [(3100,415), (1844,503), (3098,431), (299,423), (252,407), (2868,439), (7499,308), (7556,486), (1328,511), (26264,317), (26265,381), (14120,300), (5297,285), (4334,277), (16792,512)] (by decide +kernel)
private theorem r26267 : OptReplay.Span certDb 26267 26268 :=
  OptReplay.advanceRup certDb 26267 [(3098,431), (2982,463), (26266,471), (7513,340), (7564,438), (4266,357), (2507,487), (7519,512)] (by decide +kernel)
private theorem r26268 : OptReplay.Span certDb 26268 26269 :=
  OptReplay.advanceRup certDb 26268 [(26262,446), (26084,391), (26263,495), (7521,364), (26267,399), (7465,268), (25413,487), (4282,357), (7519,512)] (by decide +kernel)
private theorem r26269 : OptReplay.Span certDb 26269 26270 :=
  OptReplay.advanceRup certDb 26269 [(7521,364), (7565,510), (4268,293), (3859,373), (22099,512)] (by decide +kernel)
private theorem r26270 : OptReplay.Span certDb 26270 26271 :=
  OptReplay.advanceRup certDb 26270 [(3948,301), (396,381), (14120,512)] (by decide +kernel)
private theorem r26271 : OptReplay.Span certDb 26271 26272 :=
  OptReplay.advanceRup certDb 26271 [(26268,261), (7453,390), (26084,447), (174,487), (253,471), (302,407), (7501,316), (7519,356), (7513,340), (24911,415), (7549,438), (1845,503), (3104,431), (26269,494), (2228,423), (2235,399), (1305,511), (7465,268), (26270,373), (14111,292), (3466,381), (705,301), (14120,512)] (by decide +kernel)
private theorem r26272 : OptReplay.Span certDb 26272 26273 :=
  OptReplay.advanceRup certDb 26272 [(705,301), (3443,381), (14120,512)] (by decide +kernel)
private theorem r26273 : OptReplay.Span certDb 26273 26274 :=
  OptReplay.advanceRup certDb 26273 [(396,373), (3439,325), (25669,268), (3450,277), (14093,406), (72,503), (2244,423), (14111,512)] (by decide +kernel)
private theorem r26274 : OptReplay.Span certDb 26274 26275 :=
  OptReplay.advanceRup certDb 26274 [(26272,293), (26273,381), (14120,300), (4982,325), (23513,373), (4992,277), (14093,406), (72,503), (2244,423), (14111,512)] (by decide +kernel)
private theorem r26275 : OptReplay.Span certDb 26275 26276 :=
  OptReplay.advanceRup certDb 26275 [(3901,261), (3942,325), (24438,277), (14093,512)] (by decide +kernel)
private theorem r26276 : OptReplay.Span certDb 26276 26277 :=
  OptReplay.advanceRup certDb 26276 [(26274,510), (1394,407), (8,487), (1314,399), (7519,356), (7465,268), (26275,373), (22099,292), (683,325), (4993,277), (14093,512)] (by decide +kernel)
private theorem r26277 : OptReplay.Span certDb 26277 26278 :=
  OptReplay.advanceRup certDb 26277 [(7501,316), (26276,341), (7513,470), (24491,487), (24513,399), (7519,356), (7465,268), (25118,512)] (by decide +kernel)
private theorem r26278 : OptReplay.Span certDb 26278 26279 :=
  OptReplay.advanceRup certDb 26278 [(701,301), (4601,325), (4618,277), (3412,381), (14093,406), (14120,510), (1313,512)] (by decide +kernel)
private theorem r26279 : OptReplay.Span certDb 26279 26280 :=
  OptReplay.advanceRup certDb 26279 [(7501,316), (4827,349), (26278,357), (7519,486), (22820,324), (24491,471), (4981,341), (7513,512)] (by decide +kernel)
private theorem r26280 : OptReplay.Span certDb 26280 26281 :=
  OptReplay.advanceRup certDb 26280 [(26277,439), (7499,308), (26279,269), (7465,398), (365,415), (136,407), (7549,512)] (by decide +kernel)
private theorem r26281 : OptReplay.Span certDb 26281 26282 :=
  OptReplay.advanceRup certDb 26281 [(7501,316), (26280,430), (349,399), (2250,407), (2185,487), (24322,423), (1776,503), (7465,268), (7519,356), (25118,340), (26275,373), (14111,292), (683,325), (4993,277), (14093,512)] (by decide +kernel)
private theorem r26282 : OptReplay.Span certDb 26282 26283 :=
  OptReplay.advanceRup certDb 26282 [(2242,415), (6,511), (2180,487), (7537,512)] (by decide +kernel)
private theorem r26283 : OptReplay.Span certDb 26283 26284 :=
  OptReplay.advanceRup certDb 26283 [(732,301), (5262,309), (3470,381), (26257,399), (7499,438), (26282,431), (14120,510), (7535,422), (1306,512)] (by decide +kernel)
private theorem r26284 : OptReplay.Span certDb 26284 26285 :=
  OptReplay.advanceRup certDb 26284 [(7501,316), (26281,391), (7453,260), (26283,269), (7465,398), (136,407), (7536,470), (24513,439), (25288,381), (19280,511), (7499,308), (7549,414), (701,301), (20335,431), (14120,512)] (by decide +kernel)
private theorem r26285 : OptReplay.Span certDb 26285 26286 :=
  OptReplay.advanceRup certDb 26285 [(4305,341), (4332,269), (7513,470), (7465,398), (22560,479), (19280,511), (7557,422), (7565,430), (347,512)] (by decide +kernel)
private theorem r26286 : OptReplay.Span certDb 26286 26287 :=
  OptReplay.advanceRup certDb 26286 [(7501,316), (26284,495), (7521,364), (25167,277), (26285,261), (7453,390), (26076,325), (7455,340), (14093,406), (4304,309), (3859,373), (372,399), (7499,438), (7465,268), (23587,423), (21495,503), (4328,293), (14111,512)] (by decide +kernel)
private theorem r26287 : OptReplay.Span certDb 26287 26288 :=
  OptReplay.advanceRup certDb 26287 [(523,301), (463,373), (24638,277), (4332,261), (4327,309), (26076,325), (7499,438), (14093,406), (318,512)] (by decide +kernel)
private theorem r26288 : OptReplay.Span certDb 26288 26289 :=
  OptReplay.advanceRup certDb 26288 [(523,301), (463,373), (24638,277), (21776,471), (318,407), (7513,340), (14093,324), (4303,512)] (by decide +kernel)
private theorem r26289 : OptReplay.Span certDb 26289 26290 :=
  OptReplay.advanceRup certDb 26289 [(26288,439), (7499,308), (4273,357), (4306,341), (7519,486), (7513,470), (25724,512)] (by decide +kernel)
private theorem r26290 : OptReplay.Span certDb 26290 26291 :=
  OptReplay.advanceRup certDb 26290 [(7521,364), (463,373), (523,301), (24638,277), (26287,317), (26289,398), (1389,511), (3153,439), (365,415), (349,431), (372,407), (14120,380), (7499,308), (16792,284), (3388,512)] (by decide +kernel)
private theorem r26291 : OptReplay.Span certDb 26291 26292 :=
  OptReplay.advanceRup certDb 26291 [(7499,308), (14093,324), (16792,284), (4320,512)] (by decide +kernel)
private theorem r26292 : OptReplay.Span certDb 26292 26293 :=
  OptReplay.advanceRup certDb 26292 [(26271,455), (26286,446), (7521,364), (26290,269), (7465,398), (1389,511), (3153,439), (365,415), (349,431), (372,407), (7499,308), (26264,317), (26291,276), (24122,381), (4334,301), (14120,512)] (by decide +kernel)
private theorem r26293 : OptReplay.Span certDb 26293 26294 :=
  OptReplay.advanceRup certDb 26293 [(26287,317), (4273,309), (23585,277), (7474,512)] (by decide +kernel)
private theorem r26294 : OptReplay.Span certDb 26294 26295 :=
  OptReplay.advanceRup certDb 26294 [(25123,301), (25536,512)] (by decide +kernel)
private theorem r26295 : OptReplay.Span certDb 26295 26296 :=
  OptReplay.advanceRup certDb 26295 [(26286,446), (2241,399), (7465,268), (2179,487), (7519,356), (2240,415), (26086,471), (7513,340), (134,407), (24960,285), (26293,365), (26294,316), (315,431), (26276,512)] (by decide +kernel)
private theorem r26296 : OptReplay.Span certDb 26296 26297 :=
  OptReplay.advanceRup certDb 26296 [(26271,455), (26286,446), (26292,494), (2241,399), (2238,423), (2179,487), (2240,415), (134,407), (7465,268), (7519,356), (26086,471), (7513,340), (24960,285), (26293,365), (26294,316), (26295,439), (7499,308), (7556,502), (26278,430), (1776,512)] (by decide +kernel)
private theorem r26297 : OptReplay.Span certDb 26297 26298 :=
  OptReplay.advanceRup certDb 26297 [(4305,365), (640,325), (644,277), (7521,494), (14093,406), (134,512)] (by decide +kernel)
private theorem r26298 : OptReplay.Span certDb 26298 26299 :=
  OptReplay.advanceRup certDb 26298 [(25288,381), (26283,269), (7465,398), (73,503), (2237,423), (2236,439), (20203,431), (7499,308), (7556,486), (701,301), (4,511), (14120,512)] (by decide +kernel)
private theorem r26299 : OptReplay.Span certDb 26299 26300 :=
  OptReplay.advanceRup certDb 26299 [(7521,364), (25167,277), (4270,357), (5213,325), (4309,333), (14093,406), (16828,462), (3000,512)] (by decide +kernel)
private theorem r26300 : OptReplay.Span certDb 26300 26301 :=
  OptReplay.advanceRup certDb 26300 [(7453,260), (26286,446), (26297,341), (7513,470), (26298,495), (7521,364), (26287,269), (4270,357), (4329,293), (521,301), (7465,398), (26299,309), (7499,438), (7494,332), (7484,372), (315,431), (25191,511), (24649,512)] (by decide +kernel)
private theorem r26301 : OptReplay.Span certDb 26301 26302 :=
  OptReplay.advanceRup certDb 26301 [(516,325), (4317,277), (14093,512)] (by decide +kernel)
private theorem r26302 : OptReplay.Span certDb 26302 26303 :=
  OptReplay.advanceRup certDb 26302 [(686,277), (4325,285), (7474,512)] (by decide +kernel)
private theorem r26303 : OptReplay.Span certDb 26303 26304 :=
  OptReplay.advanceRup certDb 26303 [(7521,364), (26301,333), (14093,276), (16828,356), (4342,293), (18866,512)] (by decide +kernel)
private theorem r26304 : OptReplay.Span certDb 26304 26305 :=
  OptReplay.advanceRup certDb 26304 [(7521,364), (7453,260), (315,431), (318,407), (19277,503), (7536,470), (7544,398), (21736,423), (25191,511), (2995,463), (26303,324), (3386,381), (4322,301), (14120,512)] (by decide +kernel)
private theorem r26305 : OptReplay.Span certDb 26305 26306 :=
  OptReplay.advanceRup certDb 26305 [(26069,503), (3158,423), (14111,512)] (by decide +kernel)
private theorem r26306 : OptReplay.Span certDb 26306 26307 :=
  OptReplay.advanceRup certDb 26306 [(7499,308), (26296,391), (7453,260), (26271,455), (26286,446), (686,277), (4326,269), (515,357), (3867,373), (16958,293), (7465,398), (7519,486), (26305,415), (26291,406), (3160,423), (1797,503), (14111,512)] (by decide +kernel)
private theorem r26307 : OptReplay.Span certDb 26307 26308 :=
  OptReplay.advanceRup certDb 26307 [(7521,364), (3160,423), (1387,511), (3156,431), (84,503), (3000,463), (26265,381), (14120,300), (4271,357), (19927,333), (16828,512)] (by decide +kernel)
private theorem r26308 : OptReplay.Span certDb 26308 26309 :=
  OptReplay.advanceRup certDb 26308 [(7521,364), (26307,399), (7465,268), (25085,503), (4282,357), (4308,341), (24186,422), (7519,486), (7513,470), (2487,463), (18703,512)] (by decide +kernel)
private theorem r26309 : OptReplay.Span certDb 26309 26310 :=
  OptReplay.advanceRup certDb 26309 [(26271,455), (26296,391), (26300,317), (7453,260), (26286,446), (7521,364), (26304,439), (7499,308), (26306,325), (26308,407), (26301,333), (14093,276), (3475,381), (4272,357), (4334,301), (7519,486), (16828,462), (2476,479), (1325,511), (20063,431), (14120,512)] (by decide +kernel)
private theorem r26310 : OptReplay.Span certDb 26310 26311 :=
  OptReplay.advanceRup certDb 26310 [(3394,381), (4281,357), (4341,301), (7519,486), (24991,431), (4,511), (14120,512)] (by decide +kernel)
private theorem r26311 : OptReplay.Span certDb 26311 26312 :=
  OptReplay.advanceRup certDb 26311 [(26271,455), (26286,446), (134,407), (26296,391), (20269,470), (7453,260), (26310,277), (14093,324), (4326,269), (26306,438), (7465,398), (2236,512)] (by decide +kernel)
private theorem r26312 : OptReplay.Span certDb 26312 26313 :=
  OptReplay.advanceRup certDb 26312 [(134,407), (686,277), (560,357), (7519,486), (2176,439), (2178,415), (7499,308), (16792,284), (5223,512)] (by decide +kernel)
private theorem r26313 : OptReplay.Span certDb 26313 26314 :=
  OptReplay.advanceRup certDb 26313 [(3475,381), (5299,301), (7495,512)] (by decide +kernel)
private theorem r26314 : OptReplay.Span certDb 26314 26315 :=
  OptReplay.advanceRup certDb 26314 [(26254,405), (1248,458), (19967,467), (8892,426), (26255,419), (1239,420), (20274,493), (350,397), (325,445), (2584,485), (1971,389), (26271,455), (26286,446), (26296,391), (7453,260), (26300,317), (26309,494), (20269,470), (134,407), (25082,479), (2207,463), (26311,365), (26312,325), (14093,276), (26313,309), (7499,438), (2236,399), (317,415), (7545,512)] (by decide +kernel)
private theorem r26315 : OptReplay.Span certDb 26315 26316 :=
  OptReplay.advanceRup certDb 26315 [(26296,391), (7453,260), (26271,455), (26286,446), (25082,479), (2207,463), (26298,317), (26311,365), (26313,309), (7499,438), (2236,399), (317,415), (7545,512)] (by decide +kernel)
private theorem r26316 : OptReplay.Span certDb 26316 26317 :=
  OptReplay.advanceRup certDb 26316 [(315,431), (21736,423), (16756,512)] (by decide +kernel)
private theorem r26317 : OptReplay.Span certDb 26317 26318 :=
  OptReplay.advanceRup certDb 26317 [(7465,398), (16756,422), (14120,510), (1338,512)] (by decide +kernel)
private theorem r26318 : OptReplay.Span certDb 26318 26319 :=
  OptReplay.advanceRup certDb 26318 [(26296,391), (7453,260), (26271,455), (26286,446), (7536,470), (14093,276), (26315,495), (7521,364), (462,373), (4342,293), (3394,381), (4281,357), (4341,301), (7519,486), (24638,269), (7465,398), (26317,430), (347,423), (1850,503), (14111,512)] (by decide +kernel)
private theorem r26319 : OptReplay.Span certDb 26319 26320 :=
  OptReplay.advanceRup certDb 26319 [(134,495), (7521,364), (318,439), (7499,308), (3160,423), (1387,511), (3156,431), (84,503), (26265,381), (14120,512)] (by decide +kernel)
private theorem r26320 : OptReplay.Span certDb 26320 26321 :=
  OptReplay.advanceRup certDb 26320 [(318,439), (7499,308), (134,495), (7465,268), (25085,503), (4282,357), (4308,341), (24186,422), (7519,486), (7513,470), (2487,463), (18703,512)] (by decide +kernel)
private theorem r26321 : OptReplay.Span certDb 26321 26322 :=
  OptReplay.advanceRup certDb 26321 [(318,439), (134,495), (7499,308), (7521,364), (26320,398), (3160,423), (84,503), (26319,300), (26265,381), (3874,373), (4271,357), (641,341), (7514,348), (14111,292), (20247,512)] (by decide +kernel)
private theorem r26322 : OptReplay.Span certDb 26322 26323 :=
  OptReplay.advanceRup certDb 26322 [(26296,391), (7453,260), (26271,455), (26286,446), (26321,407), (26318,324), (640,341), (7536,470), (26301,333), (4326,269), (3867,373), (3386,381), (4322,301), (19257,317), (7514,348), (26312,495), (26306,438), (600,293), (26316,512)] (by decide +kernel)
private theorem r26323 : OptReplay.Span certDb 26323 26324 :=
  OptReplay.advanceRup certDb 26323 [(26254,405), (26314,460), (24839,509), (23666,421), (26194,493), (181,485), (290,397), (23829,389), (25282,445), (26271,455), (26296,391), (26286,446), (7453,260), (26321,407), (7536,470), (26318,324), (26322,365), (7521,494), (26298,317), (26312,512)] (by decide +kernel)
private theorem r26324 : OptReplay.Span certDb 26324 26325 :=
  OptReplay.advanceRup certDb 26324 [(1968,421), (1949,461), (1239,418), (1248,458), (26255,427), (19967,467), (8892,512)] (by decide +kernel)
private theorem r26325 : OptReplay.Span certDb 26325 26326 :=
  OptReplay.advanceRup certDb 26325 [(26253,402), (26323,413), (1236,410), (26324,405), (7548,444), (32,509), (325,421), (1904,485), (1239,418), (7534,388), (2809,475), (1924,477), (1254,512)] (by decide +kernel)
private theorem r26326 : OptReplay.Span certDb 26326 26327 :=
  OptReplay.advanceRup certDb 26326 [(25150,19), (21564,3), (26325,436), (341,421), (1883,493), (1413,509), (1964,389), (1963,397), (1239,418), (23576,477), (23455,461), (1254,474), (1248,458), (26247,405), (7543,412), (234,443), (2797,427), (18475,506), (2360,491), (2593,483), (1233,402), (25186,499), (21868,467), (19525,410), (24402,512)] (by decide +kernel)
private theorem r26327 : OptReplay.Span certDb 26327 26328 :=
  OptReplay.advanceRup certDb 26327 [(1263,498), (1239,418), (22354,466), (102,483), (26206,427), (103,475), (22346,477), (1254,512)] (by decide +kernel)
private theorem r26328 : OptReplay.Span certDb 26328 26329 :=
  OptReplay.advanceRup certDb 26328 [(341,437), (325,445), (1263,498), (24244,459), (26063,412), (1248,460), (1528,509), (23666,512)] (by decide +kernel)
private theorem r26329 : OptReplay.Span certDb 26329 26330 :=
  OptReplay.advanceRup certDb 26329 [(1528,509), (3210,405), (7572,476), (24511,512)] (by decide +kernel)
private theorem r26330 : OptReplay.Span certDb 26330 26331 :=
  OptReplay.advanceRup certDb 26330 [(1065,59), (20467,91), (19510,99), (1066,43), (6378,27), (1123,19), (6377,35), (6370,83), (7287,50), (1251,466), (6374,75), (6592,115), (21868,507), (23821,482), (18274,443), (20127,491), (1245,444), (7561,426), (21531,421), (18276,419), (1239,512)] (by decide +kernel)
private theorem r26331 : OptReplay.Span certDb 26331 26332 :=
  OptReplay.advanceRup certDb 26331 [(25311,499), (234,475), (1263,500), (1254,476), (23644,512)] (by decide +kernel)
private theorem r26332 : OptReplay.Span certDb 26332 26333 :=
  OptReplay.advanceRup certDb 26332 [(377,383), (3797,263), (7459,512)] (by decide +kernel)
private theorem r26333 : OptReplay.Span certDb 26333 26334 :=
  OptReplay.advanceRup certDb 26333 [(1066,43), (1065,59), (20467,91), (1063,83), (23658,75), (16922,512)] (by decide +kernel)
private theorem r26334 : OptReplay.Span certDb 26334 26335 :=
  OptReplay.advanceRup certDb 26334 [(24185,422), (23897,494), (2224,512)] (by decide +kernel)
private theorem r26335 : OptReplay.Span certDb 26335 26336 :=
  OptReplay.advanceRup certDb 26335 [(17193,447), (20261,479), (7557,512)] (by decide +kernel)
private theorem r26336 : OptReplay.Span certDb 26336 26337 :=
  OptReplay.advanceRup certDb 26336 [(2223,423), (253,455), (23578,502), (2207,447), (76,479), (7557,512)] (by decide +kernel)
private theorem r26337 : OptReplay.Span certDb 26337 26338 :=
  OptReplay.advanceRup certDb 26337 [(25165,365), (24114,373), (7466,268), (740,261), (3447,341), (5114,325), (7455,512)] (by decide +kernel)
private theorem r26338 : OptReplay.Span certDb 26338 26339 :=
  OptReplay.advanceRup certDb 26338 [(582,281), (742,265), (23594,313), (693,321), (5189,305), (23301,369), (24288,512)] (by decide +kernel)
private theorem r26339 : OptReplay.Span certDb 26339 26340 :=
  OptReplay.advanceRup certDb 26339 [(738,297), (25752,305), (7489,336), (7479,368), (23662,512)] (by decide +kernel)
private theorem r26340 : OptReplay.Span certDb 26340 26341 :=
  OptReplay.advanceRup certDb 26340 [(540,265), (539,297), (7447,512)] (by decide +kernel)
private theorem r26341 : OptReplay.Span certDb 26341 26342 :=
  OptReplay.advanceRup certDb 26341 [(3730,265), (443,297), (7447,512)] (by decide +kernel)
private theorem r26342 : OptReplay.Span certDb 26342 26343 :=
  OptReplay.advanceRup certDb 26342 [(4152,369), (24055,305), (7479,512)] (by decide +kernel)
private theorem r26343 : OptReplay.Span certDb 26343 26344 :=
  OptReplay.advanceRup certDb 26343 [(26342,297), (7447,264), (502,369), (5190,305), (7479,512)] (by decide +kernel)
private theorem r26344 : OptReplay.Span certDb 26344 26345 :=
  OptReplay.advanceRup certDb 26344 [(9164,113), (10320,9), (22128,105), (10319,17), (7276,512)] (by decide +kernel)
private theorem r26345 : OptReplay.Span certDb 26345 26346 :=
  OptReplay.advanceRup certDb 26345 [(23966,25), (19249,1), (22534,33), (1235,284), (1238,292), (26344,121), (25240,373), (1262,112), (24156,105), (19091,17), (1259,364), (1232,276), (3392,381), (4342,261), (8875,512)] (by decide +kernel)
private theorem r26346 : OptReplay.Span certDb 26346 26347 :=
  OptReplay.advanceRup certDb 26346 [(397,381), (462,373), (4265,341), (7514,512)] (by decide +kernel)
private theorem r26347 : OptReplay.Span certDb 26347 26348 :=
  OptReplay.advanceRup certDb 26347 [(23264,25), (7266,0), (13699,49), (19170,73), (8890,332), (17640,512)] (by decide +kernel)
private theorem r26348 : OptReplay.Span certDb 26348 26349 :=
  OptReplay.advanceRup certDb 26348 [(26346,277), (1232,16), (23264,25), (1235,284), (562,309), (24650,373), (1262,112), (26347,120), (21929,512)] (by decide +kernel)
private theorem r26349 : OptReplay.Span certDb 26349 26350 :=
  OptReplay.advanceRup certDb 26349 [(26345,97), (1256,356), (26348,365), (1259,104), (23307,25), (22128,121), (1235,284), (7266,0), (23627,277), (12869,17), (1232,512)] (by decide +kernel)
private theorem r26350 : OptReplay.Span certDb 26350 26351 :=
  OptReplay.advanceRup certDb 26350 [(1253,88), (26349,41), (1241,300), (23627,285), (23251,333), (24155,113), (7467,268), (1262,372), (5265,317), (25123,341), (20178,512)] (by decide +kernel)
private theorem r26351 : OptReplay.Span certDb 26351 26352 :=
  OptReplay.advanceRup certDb 26351 [(1253,88), (26349,41), (1241,300), (7461,264), (1256,356), (22493,293), (1238,32), (26350,277), (1232,16), (23313,25), (1235,284), (17628,372), (4275,365), (1259,104), (19437,49), (25549,73), (12873,1), (25971,121), (24429,512)] (by decide +kernel)
private theorem r26352 : OptReplay.Span certDb 26352 26353 :=
  OptReplay.advanceRup certDb 26352 [(17702,113), (23927,105), (23932,25), (23981,73), (1262,372), (1259,364), (1235,284), (3876,261), (399,381), (3873,293), (1238,32), (10321,121), (21856,512)] (by decide +kernel)
private theorem r26353 : OptReplay.Span certDb 26353 26354 :=
  OptReplay.advanceRup certDb 26353 [(4339,365), (5131,333), (24795,73), (722,309), (1259,104), (8890,48), (25370,512)] (by decide +kernel)
private theorem r26354 : OptReplay.Span certDb 26354 26355 :=
  OptReplay.advanceRup certDb 26354 [(7461,264), (1253,88), (26349,41), (1241,300), (26351,96), (26352,17), (1232,276), (26350,357), (25384,293), (1238,32), (26353,285), (1235,24), (18566,105), (25346,73), (18933,512)] (by decide +kernel)
private theorem r26355 : OptReplay.Span certDb 26355 26356 :=
  OptReplay.advanceRup certDb 26355 [(1253,88), (706,285), (25167,365), (23251,333), (1235,24), (1259,104), (7467,268), (25346,73), (19433,49), (23586,340), (8890,308), (642,512)] (by decide +kernel)
private theorem r26356 : OptReplay.Span certDb 26356 26357 :=
  OptReplay.advanceRup certDb 26356 [(1235,24), (18549,105), (1259,364), (24015,33), (17136,293), (1238,512)] (by decide +kernel)
private theorem r26357 : OptReplay.Span certDb 26357 26358 :=
  OptReplay.advanceRup certDb 26357 [(521,301), (4331,261), (398,381), (3870,373), (1241,40), (1262,112), (9173,121), (11671,1), (8875,512)] (by decide +kernel)
private theorem r26358 : OptReplay.Span certDb 26358 26359 :=
  OptReplay.advanceRup certDb 26358 [(26354,57), (1244,316), (1253,88), (26355,277), (1232,16), (26356,284), (703,309), (26357,365), (1259,104), (19447,49), (20437,113), (1262,372), (3949,293), (1238,32), (19254,41), (20180,73), (1241,300), (8890,332), (5120,512)] (by decide +kernel)
private theorem r26359 : OptReplay.Span certDb 26359 26360 :=
  OptReplay.advanceRup certDb 26359 [(20437,113), (19442,49), (1262,372), (7294,32), (3893,301), (25529,41), (1241,512)] (by decide +kernel)
private theorem r26360 : OptReplay.Span certDb 26360 26361 :=
  OptReplay.advanceRup certDb 26360 [(1259,364), (521,301), (17136,293), (1241,40), (1238,32), (24009,512)] (by decide +kernel)
private theorem r26361 : OptReplay.Span certDb 26361 26362 :=
  OptReplay.advanceRup certDb 26361 [(1256,356), (1253,88), (1232,276), (26346,365), (23627,285), (1259,104), (23251,333), (1235,24), (7467,268), (22760,293), (4609,325), (1238,32), (7485,316), (3895,373), (5265,301), (1262,112), (1241,40), (17703,81), (11348,1), (11314,65), (7265,512)] (by decide +kernel)
private theorem r26362 : OptReplay.Span certDb 26362 26363 :=
  OptReplay.advanceRup certDb 26362 [(26359,317), (20437,113), (19442,49), (1244,56), (7294,32), (12870,512)] (by decide +kernel)
private theorem r26363 : OptReplay.Span certDb 26363 26364 :=
  OptReplay.advanceRup certDb 26363 [(397,381), (4259,317), (4260,293), (1244,56), (1238,32), (18299,41), (1241,300), (24428,121), (3855,373), (4276,261), (8875,0), (1262,112), (26034,512)] (by decide +kernel)
private theorem r26364 : OptReplay.Span certDb 26364 26365 :=
  OptReplay.advanceRup certDb 26364 [(1256,356), (26363,365), (1244,56), (19295,113), (1262,372), (395,381), (18951,261), (18308,276), (7495,300), (3957,293), (1238,32), (19438,49), (25971,121), (13170,1), (13081,73), (24429,512)] (by decide +kernel)
private theorem r26365 : OptReplay.Span certDb 26365 26366 :=
  OptReplay.advanceRup certDb 26365 [(1256,356), (26363,365), (1259,104), (26364,316), (4577,261), (25284,293), (25676,309), (20433,373), (1238,32), (1262,112), (11389,73), (24022,49), (8890,512)] (by decide +kernel)
private theorem r26366 : OptReplay.Span certDb 26366 26367 :=
  OptReplay.advanceRup certDb 26366 [(1256,356), (26365,25), (1235,284), (602,317), (23574,300), (3880,373), (4275,365), (1244,56), (1262,112), (1259,104), (19295,512)] (by decide +kernel)
private theorem r26367 : OptReplay.Span certDb 26367 26368 :=
  OptReplay.advanceRup certDb 26367 [(602,317), (23574,300), (4579,293), (3880,373), (4275,365), (562,309), (1244,56), (1238,32), (1262,112), (1259,104), (26035,1), (25554,73), (25208,120), (8890,48), (25958,512)] (by decide +kernel)
private theorem r26368 : OptReplay.Span certDb 26368 26369 :=
  OptReplay.advanceRup certDb 26368 [(25224,308), (26035,1), (9039,121), (3416,381), (26313,261), (8875,512)] (by decide +kernel)
private theorem r26369 : OptReplay.Span certDb 26369 26370 :=
  OptReplay.advanceRup certDb 26369 [(25982,48), (25968,512)] (by decide +kernel)
private theorem r26370 : OptReplay.Span certDb 26370 26371 :=
  OptReplay.advanceRup certDb 26370 [(8875,120), (9041,9), (26369,512)] (by decide +kernel)
private theorem r26371 : OptReplay.Span certDb 26371 26372 :=
  OptReplay.advanceRup certDb 26371 [(11430,49), (24468,73), (8890,512)] (by decide +kernel)
private theorem r26372 : OptReplay.Span certDb 26372 26373 :=
  OptReplay.advanceRup certDb 26372 [(26368,33), (1238,292), (561,309), (24335,261), (26371,1), (3399,381), (26370,512)] (by decide +kernel)
private theorem r26373 : OptReplay.Span certDb 26373 26374 :=
  OptReplay.advanceRup certDb 26373 [(26372,113), (1262,372), (395,381), (18951,261), (472,309), (24741,293), (1238,32), (24744,73), (8890,48), (13156,1), (10133,121), (8875,512)] (by decide +kernel)
private theorem r26374 : OptReplay.Span certDb 26374 26375 :=
  OptReplay.advanceRup certDb 26374 [(26373,364), (4260,293), (462,373), (4272,309), (1238,32), (1262,112), (25224,512)] (by decide +kernel)
private theorem r26375 : OptReplay.Span certDb 26375 26376 :=
  OptReplay.advanceRup certDb 26375 [(1244,56), (26374,512)] (by decide +kernel)
private theorem r26376 : OptReplay.Span certDb 26376 26377 :=
  OptReplay.advanceRup certDb 26376 [(9018,73), (17130,49), (8890,512)] (by decide +kernel)
private theorem r26377 : OptReplay.Span certDb 26377 26378 :=
  OptReplay.advanceRup certDb 26377 [(26375,316), (4577,261), (25284,293), (25676,309), (20433,373), (3414,381), (1238,32), (1262,112), (26376,121), (8875,0), (22893,41), (11453,49), (24468,73), (22802,512)] (by decide +kernel)
private theorem r26378 : OptReplay.Span certDb 26378 26379 :=
  OptReplay.advanceRup certDb 26378 [(1256,356), (26366,17), (1232,276), (26367,285), (1235,24), (26377,105), (1259,364), (397,381), (4259,317), (4260,293), (462,373), (4272,309), (4281,261), (1244,56), (1238,32), (1262,112), (24666,73), (26034,1), (7318,64), (8890,48), (8875,120), (9682,512)] (by decide +kernel)
private theorem r26379 : OptReplay.Span certDb 26379 26380 :=
  OptReplay.advanceRup certDb 26379 [(24419,17), (1232,276), (4296,293), (3374,381), (1238,32), (25613,41), (26034,1), (9261,121), (1241,300), (8875,260), (4341,512)] (by decide +kernel)
private theorem r26380 : OptReplay.Span certDb 26380 26381 :=
  OptReplay.advanceRup certDb 26380 [(26379,113), (1262,372), (395,381), (462,277), (3855,301), (1232,16), (18308,357), (1241,40), (18299,33), (1238,292), (3856,285), (7456,260), (3875,512)] (by decide +kernel)
private theorem r26381 : OptReplay.Span certDb 26381 26382 :=
  OptReplay.advanceRup certDb 26381 [(26380,25), (1235,284), (4295,301), (4297,277), (3856,373), (1241,40), (1232,16), (1262,112), (23926,512)] (by decide +kernel)
private theorem r26382 : OptReplay.Span certDb 26382 26383 :=
  OptReplay.advanceRup certDb 26382 [(26381,57), (1244,316), (25284,293), (20433,373), (25167,277), (1238,32), (1262,112), (1232,16), (18288,512)] (by decide +kernel)
private theorem r26383 : OptReplay.Span certDb 26383 26384 :=
  OptReplay.advanceRup certDb 26383 [(24013,25), (18344,512)] (by decide +kernel)
private theorem r26384 : OptReplay.Span certDb 26384 26385 :=
  OptReplay.advanceRup certDb 26384 [(3914,373), (4840,293), (722,309), (26367,357), (7484,512)] (by decide +kernel)
private theorem r26385 : OptReplay.Span certDb 26385 26386 :=
  OptReplay.advanceRup certDb 26385 [(26378,96), (26382,365), (1259,104), (26383,17), (1232,276), (26384,285), (1235,24), (26377,357), (22886,41), (25223,57), (17687,373), (1241,300), (1244,316), (17347,512)] (by decide +kernel)
private theorem r26386 : OptReplay.Span certDb 26386 26387 :=
  OptReplay.advanceRup certDb 26386 [(20433,317), (1244,56), (26384,285), (17687,356), (26374,25), (1235,512)] (by decide +kernel)
private theorem r26387 : OptReplay.Span certDb 26387 26388 :=
  OptReplay.advanceRup certDb 26387 [(23927,89), (22547,73), (12723,9), (7277,512)] (by decide +kernel)
private theorem r26388 : OptReplay.Span certDb 26388 26389 :=
  OptReplay.advanceRup certDb 26388 [(3856,365), (3912,309), (3880,357), (1259,104), (24332,293), (1238,32), (25971,121), (26387,97), (8891,48), (7266,0), (13182,9), (17639,512)] (by decide +kernel)
private theorem r26389 : OptReplay.Span certDb 26389 26390 :=
  OptReplay.advanceRup certDb 26389 [(19295,105), (12246,65), (23730,73), (7318,512)] (by decide +kernel)
private theorem r26390 : OptReplay.Span certDb 26390 26391 :=
  OptReplay.advanceRup certDb 26390 [(19295,105), (26389,1), (7266,120), (9525,73), (7318,64), (20434,89), (7277,8), (9577,512)] (by decide +kernel)
private theorem r26391 : OptReplay.Span certDb 26391 26392 :=
  OptReplay.advanceRup certDb 26391 [(521,301), (398,381), (16950,512)] (by decide +kernel)
private theorem r26392 : OptReplay.Span certDb 26392 26393 :=
  OptReplay.advanceRup certDb 26392 [(1248,74), (25649,115), (1254,476), (23644,501), (25132,421), (22766,437), (7554,484), (18256,493), (1260,106), (17909,469), (6808,83), (1251,512)] (by decide +kernel)
private theorem r26393 : OptReplay.Span certDb 26393 26394 :=
  OptReplay.advanceRup certDb 26393 [(1248,74), (26392,90), (25633,115), (7038,43), (25623,27), (23543,99), (6797,107), (7028,83), (1260,492), (23650,501), (23136,477), (20111,512)] (by decide +kernel)
private theorem r26394 : OptReplay.Span certDb 26394 26395 :=
  OptReplay.advanceRup certDb 26394 [(26393,460), (23655,58), (1163,91), (6958,99), (1254,476), (1257,484), (20104,500), (1891,512)] (by decide +kernel)
private theorem r26395 : OptReplay.Span certDb 26395 26396 :=
  OptReplay.advanceRup certDb 26395 [(324,437), (1163,91), (1254,476), (23624,428), (24495,501), (25396,493), (20104,461), (1260,106), (1248,74), (6596,115), (23651,512)] (by decide +kernel)
private theorem r26396 : OptReplay.Span certDb 26396 26397 :=
  OptReplay.advanceRup certDb 26396 [(324,437), (23624,428), (24495,501), (25396,493), (20104,461), (1260,106), (1248,74), (23658,115), (1121,11), (18197,512)] (by decide +kernel)
private theorem r26397 : OptReplay.Span certDb 26397 26398 :=
  OptReplay.advanceRup certDb 26397 [(26394,19), (1233,404), (326,413), (26395,59), (26396,477), (1254,90), (24364,493), (1260,106), (19885,99), (6797,75), (1257,484), (1248,460), (1467,509), (2578,389), (23369,512)] (by decide +kernel)
private theorem r26398 : OptReplay.Span certDb 26398 26399 :=
  OptReplay.advanceRup certDb 26398 [(20467,123), (18078,83), (1251,468), (260,429), (17963,43), (1496,509), (8888,512)] (by decide +kernel)
private theorem r26399 : OptReplay.Span certDb 26399 26400 :=
  OptReplay.advanceRup certDb 26399 [(326,413), (24364,493), (1260,106), (20467,123), (26398,461), (1248,74), (7543,396), (1120,43), (1520,509), (3165,429), (8888,512)] (by decide +kernel)
private theorem r26400 : OptReplay.Span certDb 26400 26401 :=
  OptReplay.advanceRup certDb 26400 [(326,413), (324,437), (26399,476), (25132,421), (23624,428), (32,509), (25396,493), (25292,389), (7534,484), (1260,106), (23828,469), (20467,123), (26203,11), (24587,50), (1251,82), (18197,114), (1100,512)] (by decide +kernel)
private theorem r26401 : OptReplay.Span certDb 26401 26402 :=
  OptReplay.advanceRup certDb 26401 [(1233,404), (324,437), (26400,91), (1254,476), (7298,66), (25132,421), (24218,501), (23624,428), (23544,461), (7554,484), (25396,493), (1248,74), (23828,469), (1260,106), (1120,43), (1121,11), (20259,26), (1251,82), (17000,512)] (by decide +kernel)
private theorem r26402 : OptReplay.Span certDb 26402 26403 :=
  OptReplay.advanceRup certDb 26402 [(326,413), (23624,428), (32,509), (25396,493), (1958,501), (25292,389), (7534,484), (1260,106), (20104,461), (23828,469), (1248,74), (1251,82), (6807,512)] (by decide +kernel)
private theorem r26403 : OptReplay.Span certDb 26403 26404 :=
  OptReplay.advanceRup certDb 26403 [(1233,404), (26401,58), (26402,477), (1254,90), (26399,512)] (by decide +kernel)
private theorem r26404 : OptReplay.Span certDb 26404 26405 :=
  OptReplay.advanceRup certDb 26404 [(26399,476), (26400,58), (26402,512)] (by decide +kernel)
private theorem r26405 : OptReplay.Span certDb 26405 26406 :=
  OptReplay.advanceRup certDb 26405 [(224,413), (1209,51), (1211,27), (6637,115), (7020,83), (22403,468), (8885,436), (23127,493), (17098,512)] (by decide +kernel)
private theorem r26406 : OptReplay.Span certDb 26406 26407 :=
  OptReplay.advanceRup certDb 26406 [(224,413), (6798,75), (6794,83), (1248,460), (1251,468), (20104,500), (24331,484), (1891,512)] (by decide +kernel)
private theorem r26407 : OptReplay.Span certDb 26407 26408 :=
  OptReplay.advanceRup certDb 26407 [(26397,35), (26404,405), (26403,18), (224,413), (26405,59), (26406,107), (1260,492), (2253,485), (24358,509), (24597,469), (1257,98), (7534,388), (1251,82), (23834,461), (25113,75), (1248,512)] (by decide +kernel)
private theorem r26408 : OptReplay.Span certDb 26408 26409 :=
  OptReplay.advanceRup certDb 26408 [(23653,426), (25311,443), (102,483), (26407,477), (26397,35), (26404,405), (25396,429), (20111,500), (23650,460), (85,485), (1882,413), (1880,437), (17913,469), (1257,98), (24463,11), (1251,82), (22403,59), (6767,107), (23542,27), (20404,51), (26063,512)] (by decide +kernel)
private theorem r26409 : OptReplay.Span certDb 26409 26410 :=
  OptReplay.advanceRup certDb 26409 [(25311,443), (102,483), (26397,35), (26403,18), (26408,493), (1260,106), (20467,123), (6798,75), (26203,11), (6794,83), (1248,460), (1251,468), (260,429), (17963,43), (17911,421), (7268,2), (8888,508), (6790,99), (21,501), (1257,484), (24957,396), (1461,512)] (by decide +kernel)
private theorem r26410 : OptReplay.Span certDb 26410 26411 :=
  OptReplay.advanceRup certDb 26410 [(102,483), (25311,443), (26397,35), (26403,18), (26409,91), (24608,99), (1254,476), (1257,484), (224,413), (25132,421), (221,453), (1891,501), (2253,493), (20104,461), (1260,106), (25650,389), (1248,74), (6824,27), (22896,396), (19002,437), (6822,51), (26064,512)] (by decide +kernel)
private theorem r26411 : OptReplay.Span certDb 26411 26412 :=
  OptReplay.advanceRup certDb 26411 [(25311,443), (1245,58), (1260,106), (1065,123), (1124,43), (6820,27), (6819,35), (1121,11), (23651,114), (6818,51), (6807,83), (26204,2), (20412,99), (22665,501), (1251,468), (6826,19), (17098,437), (27,509), (24819,421), (26063,412), (26167,512)] (by decide +kernel)
private theorem r26412 : OptReplay.Span certDb 26412 26413 :=
  OptReplay.advanceRup certDb 26412 [(180,437), (181,413), (7548,512)] (by decide +kernel)
private theorem r26413 : OptReplay.Span certDb 26413 26414 :=
  OptReplay.advanceRup certDb 26413 [(1254,476), (25311,443), (1245,58), (1260,106), (1124,43), (1065,123), (26411,75), (23669,115), (1248,460), (7329,82), (6813,51), (18077,405), (24805,509), (22582,501), (24511,429), (7563,512)] (by decide +kernel)
private theorem r26414 : OptReplay.Span certDb 26414 26415 :=
  OptReplay.advanceRup certDb 26414 [(1248,74), (1245,58), (24503,501), (24511,404), (2330,413), (2325,437), (25673,421), (25871,484), (19571,469), (23643,397), (1251,82), (24862,114), (24873,512)] (by decide +kernel)
private theorem r26415 : OptReplay.Span certDb 26415 26416 :=
  OptReplay.advanceRup certDb 26415 [(27,469), (24804,512)] (by decide +kernel)
private theorem r26416 : OptReplay.Span certDb 26416 26417 :=
  OptReplay.advanceRup certDb 26416 [(1248,74), (1254,476), (6399,99), (6429,83), (1257,484), (19501,114), (23506,397), (2255,413), (24830,512)] (by decide +kernel)
private theorem r26417 : OptReplay.Span certDb 26417 26418 :=
  OptReplay.advanceRup certDb 26417 [(1254,476), (1245,58), (1248,74), (26414,429), (26416,123), (8888,42), (17844,115), (1178,83), (7329,512)] (by decide +kernel)
private theorem r26418 : OptReplay.Span certDb 26418 26419 :=
  OptReplay.advanceRup certDb 26418 [(7540,498), (25311,443), (1245,58), (102,483), (1254,476), (26413,492), (26415,509), (26417,460), (17797,421), (17093,436), (25653,388), (180,485), (3036,405), (1257,98), (1233,18), (6958,35), (24608,512)] (by decide +kernel)
private theorem r26419 : OptReplay.Span certDb 26419 26420 :=
  OptReplay.advanceRup certDb 26419 [(17093,436), (17913,469), (23455,388), (22403,404), (3036,512)] (by decide +kernel)
private theorem r26420 : OptReplay.Span certDb 26420 26421 :=
  OptReplay.advanceRup certDb 26420 [(1245,58), (1070,123), (26415,509), (26419,461), (1248,74), (26414,429), (7034,43), (8888,512)] (by decide +kernel)
private theorem r26421 : OptReplay.Span certDb 26421 26422 :=
  OptReplay.advanceRup certDb 26421 [(1161,67), (1070,123), (1163,35), (6915,99), (7035,19), (7034,43), (7033,51), (7297,114), (1233,404), (8888,428), (20120,27), (26011,512)] (by decide +kernel)
private theorem r26422 : OptReplay.Span certDb 26422 26423 :=
  OptReplay.advanceRup certDb 26422 [(1245,58), (26421,75), (1248,460), (23079,501), (17913,469), (7572,512)] (by decide +kernel)
private theorem r26423 : OptReplay.Span certDb 26423 26424 :=
  OptReplay.advanceRup certDb 26423 [(1245,58), (26420,477), (26422,508), (24804,468), (17913,461), (1248,74), (23630,405), (7035,19), (1233,512)] (by decide +kernel)
private theorem r26424 : OptReplay.Span certDb 26424 26425 :=
  OptReplay.advanceRup certDb 26424 [(678,265), (24982,297), (7447,512)] (by decide +kernel)
private theorem r26425 : OptReplay.Span certDb 26425 26426 :=
  OptReplay.advanceRup certDb 26425 [(7540,498), (25311,443), (102,483), (7561,426), (21383,410), (22950,467), (2808,475), (26410,445), (1245,58), (26418,90), (1163,35), (1070,123), (26423,493), (1260,106), (26203,11), (6796,75), (1124,43), (6768,99), (7268,2), (1248,460), (1257,484), (20401,512)] (by decide +kernel)
private theorem r26426 : OptReplay.Span certDb 26426 26427 :=
  OptReplay.advanceRup certDb 26426 [(17908,115), (25740,74), (18200,405), (6798,19), (1233,512)] (by decide +kernel)
private theorem r26427 : OptReplay.Span certDb 26427 26428 :=
  OptReplay.advanceRup certDb 26427 [(26425,419), (7540,498), (21380,426), (26206,467), (24256,475), (25258,410), (2009,483), (21381,450), (23619,468), (26426,107), (1260,492), (18200,405), (1158,67), (17914,59), (1233,18), (20391,452), (7037,51), (6631,115), (139,461), (262,389), (2296,397), (25623,27), (25671,477), (7543,412), (24325,420), (21707,509), (24329,437), (2552,485), (24894,501), (23041,98), (24487,512)] (by decide +kernel)
private theorem r26428 : OptReplay.Span certDb 26428 26429 :=
  OptReplay.advanceRup certDb 26428 [(7540,498), (26425,419), (21380,426), (26206,467), (21381,450), (23619,468), (25258,410), (2009,483), (24256,475), (26426,107), (1260,492), (26427,75), (1248,460), (25740,114), (139,453), (25633,35), (23437,59), (20391,66), (1239,420), (6633,19), (6605,99), (6632,51), (20280,512)] (by decide +kernel)
private theorem r26429 : OptReplay.Span certDb 26429 26430 :=
  OptReplay.advanceRup certDb 26429 [(23507,389), (25424,421), (25653,512)] (by decide +kernel)
private theorem r26430 : OptReplay.Span certDb 26430 26431 :=
  OptReplay.advanceRup certDb 26430 [(7540,498), (21380,426), (26206,467), (21381,450), (23619,468), (24256,475), (25258,410), (2009,483), (1254,476), (24222,501), (26429,461), (1248,74), (18200,405), (1233,18), (18198,83), (25649,115), (7329,122), (26416,59), (25745,99), (23993,485), (1257,512)] (by decide +kernel)
private theorem r26431 : OptReplay.Span certDb 26431 26432 :=
  OptReplay.advanceRup certDb 26431 [(7540,498), (21380,426), (26206,467), (21381,450), (23619,468), (24256,475), (1254,476), (24222,501), (25258,410), (2009,483), (18198,83), (26429,461), (1248,74), (18200,405), (1233,18), (26430,35), (1239,420), (24608,99), (18269,485), (1257,512)] (by decide +kernel)
private theorem r26432 : OptReplay.Span certDb 26432 26433 :=
  OptReplay.advanceRup certDb 26432 [(7540,498), (24256,475), (26425,419), (21380,426), (26206,467), (25258,410), (2009,483), (18198,83), (21381,450), (23619,468), (26428,91), (1254,476), (27,509), (24222,501), (26431,493), (1260,106), (7563,428), (17908,115), (24511,404), (20142,74), (18199,512)] (by decide +kernel)
private theorem r26433 : OptReplay.Span certDb 26433 26434 :=
  OptReplay.advanceRup certDb 26433 [(18307,73), (11104,97), (24022,49), (1256,356), (19314,512)] (by decide +kernel)
private theorem r26434 : OptReplay.Span certDb 26434 26435 :=
  OptReplay.advanceRup certDb 26434 [(1241,300), (705,293), (1238,32), (26433,113), (1262,372), (3909,349), (3893,357), (26358,97), (1256,512)] (by decide +kernel)
private theorem r26435 : OptReplay.Span certDb 26435 26436 :=
  OptReplay.advanceRup certDb 26435 [(12739,97), (25529,89), (11456,113), (1256,356), (1253,348), (1262,372), (3879,512)] (by decide +kernel)
private theorem r26436 : OptReplay.Span certDb 26436 26437 :=
  OptReplay.advanceRup certDb 26436 [(26434,40), (26435,33), (1238,292), (25284,349), (26358,97), (1253,88), (1256,356), (26362,512)] (by decide +kernel)
private theorem r26437 : OptReplay.Span certDb 26437 26438 :=
  OptReplay.advanceRup certDb 26437 [(26436,25), (1235,284), (602,349), (25117,357), (26358,97), (1256,512)] (by decide +kernel)
private theorem r26438 : OptReplay.Span certDb 26438 26439 :=
  OptReplay.advanceRup certDb 26438 [(26437,317), (1244,56), (26354,348), (19295,113), (23299,333), (1262,372), (26378,96), (18558,25), (1235,284), (26388,512)] (by decide +kernel)
private theorem r26439 : OptReplay.Span certDb 26439 26440 :=
  OptReplay.advanceRup certDb 26439 [(26354,348), (23299,333), (26381,97), (26378,512)] (by decide +kernel)
private theorem r26440 : OptReplay.Span certDb 26440 26441 :=
  OptReplay.advanceRup certDb 26440 [(1259,364), (4259,349), (25117,285), (1253,88), (1235,24), (26360,512)] (by decide +kernel)
private theorem r26441 : OptReplay.Span certDb 26441 26442 :=
  OptReplay.advanceRup certDb 26441 [(1259,364), (26439,57), (1244,316), (26440,357), (1256,96), (26358,348), (23299,333), (26382,512)] (by decide +kernel)
private theorem r26442 : OptReplay.Span certDb 26442 26443 :=
  OptReplay.advanceRup certDb 26442 [(26441,104), (26438,17), (26358,97), (26361,512)] (by decide +kernel)
private theorem r26443 : OptReplay.Span certDb 26443 26444 :=
  OptReplay.advanceRup certDb 26443 [(26438,17), (1232,276), (26442,348), (23299,333), (26385,113), (26386,373), (1262,512)] (by decide +kernel)
private theorem r26444 : OptReplay.Span certDb 26444 26445 :=
  OptReplay.advanceRup certDb 26444 [(26441,104), (26443,512)] (by decide +kernel)
private theorem r26445 : OptReplay.Span certDb 26445 26446 :=
  OptReplay.advanceRup certDb 26445 [(11596,41), (11521,73), (11589,49), (7303,512)] (by decide +kernel)
private theorem r26446 : OptReplay.Span certDb 26446 26447 :=
  OptReplay.advanceRup certDb 26446 [(402,381), (595,325), (1232,276), (4805,285), (4803,293), (4285,365), (644,261), (4795,317), (1235,24), (1238,32), (7506,356), (7495,300), (1244,56), (3884,373), (1262,112), (26445,1), (7265,64), (8875,120), (9106,512)] (by decide +kernel)
private theorem r26447 : OptReplay.Span certDb 26447 26448 :=
  OptReplay.advanceRup certDb 26447 [(17641,41), (11520,73), (11587,49), (7303,512)] (by decide +kernel)
private theorem r26448 : OptReplay.Span certDb 26448 26449 :=
  OptReplay.advanceRup certDb 26448 [(26447,33), (1238,292), (4800,301), (4567,357), (1241,40), (1256,96), (11185,512)] (by decide +kernel)
private theorem r26449 : OptReplay.Span certDb 26449 26450 :=
  OptReplay.advanceRup certDb 26449 [(1250,340), (26448,25), (1235,284), (4568,357), (25245,364), (4295,301), (4798,309), (1256,96), (1241,40), (11179,49), (22548,73), (8890,512)] (by decide +kernel)
private theorem r26450 : OptReplay.Span certDb 26450 26451 :=
  OptReplay.advanceRup certDb 26450 [(1250,340), (26449,57), (1244,316), (25284,293), (602,285), (4793,309), (4794,301), (1238,32), (1235,24), (1241,40), (18581,73), (11604,49), (8890,512)] (by decide +kernel)
private theorem r26451 : OptReplay.Span certDb 26451 26452 :=
  OptReplay.advanceRup certDb 26451 [(26444,81), (1250,340), (23299,333), (595,325), (402,381), (26446,16), (26450,113), (1262,372), (20433,317), (469,309), (23513,301), (7495,364), (462,277), (3856,285), (7474,512)] (by decide +kernel)
private theorem r26452 : OptReplay.Span certDb 26452 26453 :=
  OptReplay.advanceRup certDb 26452 [(25857,333), (1244,56), (396,381), (469,309), (1241,40), (7495,364), (462,277), (7474,284), (24650,357), (1256,96), (24775,73), (12571,49), (8890,512)] (by decide +kernel)
private theorem r26453 : OptReplay.Span certDb 26453 26454 :=
  OptReplay.advanceRup certDb 26453 [(1244,56), (26452,300), (3884,357), (3926,293), (1256,96), (1238,32), (17648,512)] (by decide +kernel)
private theorem r26454 : OptReplay.Span certDb 26454 26455 :=
  OptReplay.advanceRup certDb 26454 [(26451,349), (1253,88), (26444,81), (1250,340), (469,309), (396,381), (26453,316), (3924,293), (3923,301), (3925,285), (1238,32), (1241,40), (23251,333), (1235,24), (24134,261), (18581,73), (19439,49), (8890,512)] (by decide +kernel)
private theorem r26455 : OptReplay.Span certDb 26455 26456 :=
  OptReplay.advanceRup certDb 26455 [(1235,24), (7467,268), (22791,73), (20436,49), (22821,309), (8890,512)] (by decide +kernel)
private theorem r26456 : OptReplay.Span certDb 26456 26457 :=
  OptReplay.advanceRup certDb 26456 [(26451,349), (1253,88), (26454,373), (1262,112), (23414,33), (1238,292), (26444,81), (1250,340), (705,301), (683,325), (4972,333), (1241,40), (26455,284), (25117,357), (703,309), (1256,96), (24775,73), (11043,49), (8890,512)] (by decide +kernel)
private theorem r26457 : OptReplay.Span certDb 26457 26458 :=
  OptReplay.advanceRup certDb 26457 [(26451,349), (1253,88), (26444,81), (1250,340), (26454,373), (1262,112), (23414,33), (1238,292), (26456,317), (1244,56), (23944,97), (1256,356), (561,309), (4588,301), (4590,277), (24710,364), (1241,40), (7474,284), (11319,49), (24217,73), (17471,512)] (by decide +kernel)
private theorem r26458 : OptReplay.Span certDb 26458 26459 :=
  OptReplay.advanceRup certDb 26458 [(639,325), (644,261), (1244,56), (7485,292), (4590,357), (5001,301), (1241,40), (24156,113), (1262,372), (396,381), (3959,285), (7456,512)] (by decide +kernel)
private theorem r26459 : OptReplay.Span certDb 26459 26460 :=
  OptReplay.advanceRup certDb 26459 [(26444,81), (1250,340), (26451,349), (1253,88), (26457,17), (1232,276), (26361,96), (642,309), (644,261), (26458,316), (4993,293), (706,285), (4992,301), (24438,373), (1238,32), (7484,356), (7454,268), (1235,24), (1241,40), (1262,112), (11348,1), (25195,121), (25204,512)] (by decide +kernel)
private theorem r26460 : OptReplay.Span certDb 26460 26461 :=
  OptReplay.advanceRup certDb 26460 [(26459,105), (1259,364), (26444,81), (1250,340), (1232,276), (4285,349), (642,309), (644,261), (462,373), (25167,317), (3379,381), (4307,301), (23585,284), (4299,333), (1253,88), (26361,96), (1262,112), (1244,56), (1241,40), (24774,73), (25614,0), (8890,48), (11735,512)] (by decide +kernel)
private theorem r26461 : OptReplay.Span certDb 26461 26462 :=
  OptReplay.advanceRup certDb 26461 [(642,309), (4299,333), (8890,512)] (by decide +kernel)
private theorem r26462 : OptReplay.Span certDb 26462 26463 :=
  OptReplay.advanceRup certDb 26462 [(24756,260), (5134,512)] (by decide +kernel)
private theorem r26463 : OptReplay.Span certDb 26463 26464 :=
  OptReplay.advanceRup certDb 26463 [(21929,121), (24998,292), (24774,73), (23951,25), (23945,1), (23955,49), (25240,373), (26461,277), (26462,333), (8890,308), (3387,381), (4999,261), (8875,512)] (by decide +kernel)
private theorem r26464 : OptReplay.Span certDb 26464 26465 :=
  OptReplay.advanceRup certDb 26464 [(24998,292), (21929,121), (26463,97), (1256,356), (3404,381), (4266,261), (8875,0), (12096,73), (12138,65), (7318,512)] (by decide +kernel)
private theorem r26465 : OptReplay.Span certDb 26465 26466 :=
  OptReplay.advanceRup certDb 26465 [(1244,56), (24998,292), (26464,113), (1262,372), (469,309), (25857,333), (24650,357), (1256,96), (24775,73), (8890,48), (13419,1), (10397,121), (25240,512)] (by decide +kernel)
private theorem r26466 : OptReplay.Span certDb 26466 26467 :=
  OptReplay.advanceRup certDb 26466 [(1244,56), (26465,285), (1235,24), (23585,277), (7474,308), (469,373), (4263,357), (1262,112), (1256,96), (23951,512)] (by decide +kernel)
private theorem r26467 : OptReplay.Span certDb 26467 26468 :=
  OptReplay.advanceRup certDb 26467 [(4258,357), (402,381), (24333,293), (7456,260), (1238,32), (3861,373), (25613,113), (1262,512)] (by decide +kernel)
private theorem r26468 : OptReplay.Span certDb 26468 26469 :=
  OptReplay.advanceRup certDb 26468 [(1244,56), (26460,16), (26459,105), (1259,364), (26444,81), (1250,340), (26466,89), (1253,348), (23299,333), (402,381), (4258,357), (1256,96), (26467,284), (3856,373), (4806,261), (4798,309), (1262,112), (24345,121), (8875,0), (11961,49), (11906,73), (8890,512)] (by decide +kernel)
private theorem r26469 : OptReplay.Span certDb 26469 26470 :=
  OptReplay.advanceRup certDb 26469 [(3860,373), (25542,356), (4264,512)] (by decide +kernel)
private theorem r26470 : OptReplay.Span certDb 26470 26471 :=
  OptReplay.advanceRup certDb 26470 [(25117,285), (4268,293), (1235,24), (1238,32), (20225,512)] (by decide +kernel)
private theorem r26471 : OptReplay.Span certDb 26471 26472 :=
  OptReplay.advanceRup certDb 26471 [(26444,81), (1250,340), (26459,105), (1259,364), (26460,16), (26469,301), (1241,40), (26468,316), (4283,349), (4304,309), (4305,261), (3859,373), (398,381), (1253,88), (1262,112), (26470,357), (1256,96), (7484,292), (7456,284), (24775,73), (18170,48), (19155,121), (11758,1), (8875,512)] (by decide +kernel)
private theorem r26472 : OptReplay.Span certDb 26472 26473 :=
  OptReplay.advanceRup certDb 26472 [(26343,273), (26424,281), (7448,336), (7449,376), (19323,512)] (by decide +kernel)
private theorem r26473 : OptReplay.Span certDb 26473 26474 :=
  OptReplay.advanceRup certDb 26473 [(24080,337), (618,345), (3616,369), (3715,297), (3716,281), (26471,512)] (by decide +kernel)
private theorem r26474 : OptReplay.Span certDb 26474 26475 :=
  OptReplay.advanceRup certDb 26474 [(574,321), (3670,313), (3661,345), (7480,512)] (by decide +kernel)
private theorem r26475 : OptReplay.Span certDb 26475 26476 :=
  OptReplay.advanceRup certDb 26475 [(7319,70), (13973,38), (1193,512)] (by decide +kernel)
private theorem r26476 : OptReplay.Span certDb 26476 26477 :=
  OptReplay.advanceRup certDb 26476 [(1152,39), (1055,31), (1047,119), (19062,23), (23623,7), (24158,512)] (by decide +kernel)
private theorem r26477 : OptReplay.Span certDb 26477 26478 :=
  OptReplay.advanceRup certDb 26477 [(4720,353), (715,281), (7449,512)] (by decide +kernel)
private theorem r26478 : OptReplay.Span certDb 26478 26479 :=
  OptReplay.advanceRup certDb 26478 [(19541,353), (4488,281), (7449,512)] (by decide +kernel)
private theorem r26479 : OptReplay.Span certDb 26479 26480 :=
  OptReplay.advanceRup certDb 26479 [(26206,427), (25311,419), (2035,411), (21926,512)] (by decide +kernel)
private theorem r26480 : OptReplay.Span certDb 26480 26481 :=
  OptReplay.advanceRup certDb 26480 [(3653,361), (3726,289), (7520,488), (7478,416), (2471,512)] (by decide +kernel)
private theorem r26481 : OptReplay.Span certDb 26481 26482 :=
  OptReplay.advanceRup certDb 26481 [(370,409), (278,465), (312,441), (25788,425), (19275,457), (25052,393), (7539,472), (7558,432), (2836,512)] (by decide +kernel)
private theorem r26482 : OptReplay.Span certDb 26482 26483 :=
  OptReplay.advanceRup certDb 26482 [(26481,449), (2833,473), (2446,489), (3090,433), (7516,344), (21379,304), (618,329), (4693,353), (14124,512)] (by decide +kernel)
private theorem r26483 : OptReplay.Span certDb 26483 26484 :=
  OptReplay.advanceRup certDb 26483 [(26481,449), (7502,320), (26482,457), (7508,328), (618,345), (3616,369), (7516,472), (7522,496), (2121,512)] (by decide +kernel)
private theorem r26484 : OptReplay.Span certDb 26484 26485 :=
  OptReplay.advanceRup certDb 26484 [(7508,328), (14096,264), (5180,512)] (by decide +kernel)
private theorem r26485 : OptReplay.Span certDb 26485 26486 :=
  OptReplay.advanceRup certDb 26485 [(26483,401), (7502,320), (3689,345), (3675,353), (3622,369), (7516,472), (7522,496), (2120,409), (26484,456), (2107,433), (2058,489), (21379,304), (14124,328), (14095,264), (5190,512)] (by decide +kernel)
private theorem r26486 : OptReplay.Span certDb 26486 26487 :=
  OptReplay.advanceRup certDb 26486 [(3071,433), (24979,473), (21379,304), (7516,344), (3693,512)] (by decide +kernel)
private theorem r26487 : OptReplay.Span certDb 26487 26488 :=
  OptReplay.advanceRup certDb 26487 [(431,369), (24467,488), (7522,496), (2072,512)] (by decide +kernel)
private theorem r26488 : OptReplay.Span certDb 26488 26489 :=
  OptReplay.advanceRup certDb 26488 [(4915,329), (3697,377), (4130,369), (7508,456), (7524,504), (7522,496), (1620,512)] (by decide +kernel)
private theorem r26489 : OptReplay.Span certDb 26489 26490 :=
  OptReplay.advanceRup certDb 26489 [(7479,304), (7461,360), (4488,512)] (by decide +kernel)
private theorem r26490 : OptReplay.Span certDb 26490 26491 :=
  OptReplay.advanceRup certDb 26490 [(578,353), (693,289), (24653,265), (753,281), (22416,305), (23532,369), (7479,512)] (by decide +kernel)
private theorem r26491 : OptReplay.Span certDb 26491 26492 :=
  OptReplay.advanceRup certDb 26491 [(94,405), (93,437), (24222,477), (7548,412), (1254,474), (25094,485), (21720,512)] (by decide +kernel)
private theorem r26492 : OptReplay.Span certDb 26492 26493 :=
  OptReplay.advanceRup certDb 26492 [(24397,409), (1697,457), (14096,512)] (by decide +kernel)
private theorem r26493 : OptReplay.Span certDb 26493 26494 :=
  OptReplay.advanceRup certDb 26493 [(3088,417), (23745,497), (21390,512)] (by decide +kernel)
private theorem r26494 : OptReplay.Span certDb 26494 26495 :=
  OptReplay.advanceRup certDb 26494 [(25617,467), (24826,402), (2007,512)] (by decide +kernel)
private theorem r26495 : OptReplay.Span certDb 26495 26496 :=
  OptReplay.advanceRup certDb 26495 [(102,419), (7553,442), (24827,402), (22942,512)] (by decide +kernel)
private theorem r26496 : OptReplay.Span certDb 26496 26497 :=
  OptReplay.advanceRup certDb 26496 [(22942,443), (2057,419), (7553,512)] (by decide +kernel)
private theorem r26497 : OptReplay.Span certDb 26497 26498 :=
  OptReplay.advanceRup certDb 26497 [(326,413), (32,509), (3166,389), (1958,501), (23369,461), (24365,476), (7534,484), (1263,114), (1248,74), (23828,469), (18241,123), (26022,83), (8903,512)] (by decide +kernel)
private theorem r26498 : OptReplay.Span certDb 26498 26499 :=
  OptReplay.advanceRup certDb 26498 [(26022,83), (20056,427), (25008,483), (21868,507), (22753,459), (25946,443), (7541,410), (21380,418), (3136,403), (1233,404), (26497,445), (17968,469), (1245,58), (18241,123), (8903,508), (24,493), (1483,421), (1514,453), (21480,461), (21485,397), (1524,437), (17751,67), (7269,2), (8900,106), (6841,11), (23682,91), (6591,27), (16463,512)] (by decide +kernel)
private theorem r26499 : OptReplay.Span certDb 26499 26500 :=
  OptReplay.advanceRup certDb 26499 [(26022,83), (20056,427), (25008,483), (21868,507), (22753,459), (25946,443), (7541,410), (21380,418), (3136,403), (1233,404), (26497,445), (17968,469), (1245,58), (26498,412), (2273,493), (2761,453), (1529,509), (18523,123), (8903,512)] (by decide +kernel)
private theorem r26500 : OptReplay.Span certDb 26500 26501 :=
  OptReplay.advanceRup certDb 26500 [(1233,404), (1257,98), (25871,460), (6606,91), (6621,27), (1095,51), (6617,67), (19492,107), (21565,512)] (by decide +kernel)
private theorem r26501 : OptReplay.Span certDb 26501 26502 :=
  OptReplay.advanceRup certDb 26501 [(25946,443), (22753,459), (25008,483), (20056,427), (1242,428), (7541,410), (21380,418), (3136,403), (1233,404), (26497,445), (1245,58), (21868,507), (26500,484), (26499,75), (1248,460), (23669,107), (23276,123), (18629,389), (23690,421), (23827,509), (16475,492), (25653,512)] (by decide +kernel)
private theorem r26502 : OptReplay.Span certDb 26502 26503 :=
  OptReplay.advanceRup certDb 26502 [(25946,443), (22753,459), (25008,483), (20056,427), (1242,428), (7541,410), (21380,418), (3136,403), (1233,404), (26497,445), (1245,58), (26501,477), (1254,90), (25633,35), (23437,74), (25830,512)] (by decide +kernel)
private theorem r26503 : OptReplay.Span certDb 26503 26504 :=
  OptReplay.advanceRup certDb 26503 [(20056,427), (1242,428), (22753,459), (7541,410), (21380,418), (3136,403), (25008,483), (25946,443), (1233,404), (26497,445), (1245,58), (26502,115), (1263,500), (94,469), (86,493), (1949,461), (1417,509), (1248,74), (18522,91), (23651,107), (1254,476), (25770,34), (25769,66), (25871,484), (7100,83), (25827,512)] (by decide +kernel)
private theorem r26504 : OptReplay.Span certDb 26504 26505 :=
  OptReplay.advanceRup certDb 26504 [(1209,51), (1211,27), (6939,99), (8885,412), (1257,484), (1909,405), (22433,512)] (by decide +kernel)
private theorem r26505 : OptReplay.Span certDb 26505 26506 :=
  OptReplay.advanceRup certDb 26505 [(20,509), (23644,460), (25282,512)] (by decide +kernel)
private theorem r26506 : OptReplay.Span certDb 26506 26507 :=
  OptReplay.advanceRup certDb 26506 [(24504,469), (22764,437), (1924,389), (26505,445), (1245,58), (25150,11), (1209,51), (1211,27), (26504,75), (7306,82), (7280,90), (7020,512)] (by decide +kernel)
private theorem r26507 : OptReplay.Span certDb 26507 26508 :=
  OptReplay.advanceRup certDb 26507 [(1209,51), (7035,75), (7020,83), (7306,512)] (by decide +kernel)
private theorem r26508 : OptReplay.Span certDb 26508 26509 :=
  OptReplay.advanceRup certDb 26508 [(1242,428), (26506,477), (1254,90), (26507,59), (1245,444), (32,509), (25396,493), (1904,485), (1257,98), (23543,75), (1248,460), (17964,469), (18535,512)] (by decide +kernel)
private theorem r26509 : OptReplay.Span certDb 26509 26510 :=
  OptReplay.advanceRup certDb 26509 [(1105,11), (1254,90), (25972,445), (26507,59), (1245,512)] (by decide +kernel)
private theorem r26510 : OptReplay.Span certDb 26510 26511 :=
  OptReplay.advanceRup certDb 26510 [(22753,459), (7541,410), (20056,427), (21380,418), (3136,403), (25008,483), (23090,490), (25946,443), (1242,428), (26503,18), (26508,501), (1263,114), (1101,83), (26509,476), (24511,404), (26497,445), (1245,58), (1209,51), (6677,35), (6622,99), (6350,123), (20169,512)] (by decide +kernel)
private theorem r26511 : OptReplay.Span certDb 26511 26512 :=
  OptReplay.advanceRup certDb 26511 [(1074,123), (7119,83), (7181,75), (6674,115), (1248,460), (1263,500), (17964,469), (20,509), (8903,512)] (by decide +kernel)
private theorem r26512 : OptReplay.Span certDb 26512 26513 :=
  OptReplay.advanceRup certDb 26512 [(1124,107), (1263,500), (7279,10), (22764,437), (22329,493), (7212,67), (25769,512)] (by decide +kernel)
private theorem r26513 : OptReplay.Span certDb 26513 26514 :=
  OptReplay.advanceRup certDb 26513 [(1257,484), (8900,452), (7320,74), (261,469), (23573,509), (20106,512)] (by decide +kernel)
private theorem r26514 : OptReplay.Span certDb 26514 26515 :=
  OptReplay.advanceRup certDb 26514 [(1074,123), (7213,3), (7165,75), (7270,26), (1248,460), (19821,512)] (by decide +kernel)
private theorem r26515 : OptReplay.Span certDb 26515 26516 :=
  OptReplay.advanceRup certDb 26515 [(1257,484), (8900,452), (26513,436), (1464,509), (18944,512)] (by decide +kernel)
private theorem r26516 : OptReplay.Span certDb 26516 26517 :=
  OptReplay.advanceRup certDb 26516 [(26510,42), (22753,459), (7541,410), (20056,427), (21380,418), (3136,403), (25008,483), (23090,490), (25946,443), (1124,107), (1074,123), (1206,51), (26511,19), (1233,404), (26512,114), (6620,99), (6650,83), (1257,484), (26514,67), (7269,2), (7320,74), (1220,35), (26515,492), (26499,429), (20170,460), (18527,469), (18058,512)] (by decide +kernel)
private theorem r26517 : OptReplay.Span certDb 26517 26518 :=
  OptReplay.advanceRup certDb 26517 [(26497,429), (23624,512)] (by decide +kernel)
private theorem r26518 : OptReplay.Span certDb 26518 26519 :=
  OptReplay.advanceRup certDb 26518 [(20092,493), (1263,114), (7542,396), (22757,512)] (by decide +kernel)
private theorem r26519 : OptReplay.Span certDb 26519 26520 :=
  OptReplay.advanceRup certDb 26519 [(22753,459), (7541,410), (20056,427), (21380,418), (3136,403), (25008,483), (25946,443), (26516,59), (1245,444), (20092,493), (26517,405), (26518,500), (20,509), (23644,460), (1891,485), (17964,469), (18501,99), (1257,512)] (by decide +kernel)
private theorem r26520 : OptReplay.Span certDb 26520 26521 :=
  OptReplay.advanceRup certDb 26520 [(24435,35), (7297,50), (1189,75), (6843,107), (7042,67), (7320,512)] (by decide +kernel)
private theorem r26521 : OptReplay.Span certDb 26521 26522 :=
  OptReplay.advanceRup certDb 26521 [(22634,115), (26520,98), (1405,509), (1952,437), (1902,485), (24642,469), (18532,75), (1248,460), (18536,83), (3013,413), (8903,122), (18540,512)] (by decide +kernel)
private theorem r26522 : OptReplay.Span certDb 26522 26523 :=
  OptReplay.advanceRup certDb 26522 [(1157,83), (7044,51), (25708,413), (20040,437), (8885,512)] (by decide +kernel)
private theorem r26523 : OptReplay.Span certDb 26523 26524 :=
  OptReplay.advanceRup certDb 26523 [(1254,90), (22634,115), (26520,98), (26521,453), (17962,27), (18534,123), (26522,67), (8900,106), (6781,51), (6798,75), (6794,83), (24648,484), (1248,460), (17964,469), (19818,512)] (by decide +kernel)
private theorem r26524 : OptReplay.Span certDb 26524 26525 :=
  OptReplay.advanceRup certDb 26524 [(1254,90), (1263,114), (6665,75), (23782,27), (1248,460), (19849,468), (17964,512)] (by decide +kernel)
private theorem r26525 : OptReplay.Span certDb 26525 26526 :=
  OptReplay.advanceRup certDb 26525 [(1245,444), (1254,90), (26524,500), (22634,115), (26523,492), (26520,98), (24358,509), (1880,437), (23650,460), (1882,413), (25091,35), (17964,469), (19881,27), (8885,50), (24046,512)] (by decide +kernel)
private theorem r26526 : OptReplay.Span certDb 26526 26527 :=
  OptReplay.advanceRup certDb 26526 [(94,469), (1411,509), (1906,485), (24048,107), (1257,98), (23247,512)] (by decide +kernel)
private theorem r26527 : OptReplay.Span certDb 26527 26528 :=
  OptReplay.advanceRup certDb 26527 [(1254,90), (1245,444), (26525,19), (1233,404), (326,413), (24364,493), (26526,501), (1263,114), (6582,107), (6630,75), (23247,99), (1248,460), (1257,484), (17964,469), (19818,512)] (by decide +kernel)
private theorem r26528 : OptReplay.Span certDb 26528 26529 :=
  OptReplay.advanceRup certDb 26528 [(22753,459), (20056,427), (25946,443), (25008,483), (7541,410), (21380,418), (3136,403), (26510,42), (26519,477), (1254,90), (26527,58), (1074,123), (1206,51), (7019,83), (6636,115), (7034,75), (24853,27), (1263,500), (1248,460), (17964,469), (8903,508), (1401,437), (24839,429), (8885,412), (26249,512)] (by decide +kernel)
private theorem r26529 : OptReplay.Span certDb 26529 26530 :=
  OptReplay.advanceRup certDb 26529 [(1401,437), (24839,429), (8885,412), (26249,512)] (by decide +kernel)
private theorem r26530 : OptReplay.Span certDb 26530 26531 :=
  OptReplay.advanceRup certDb 26530 [(7019,83), (7053,3), (1161,67), (7269,18), (22634,115), (24853,27), (7034,75), (1206,51), (1074,123), (1248,460), (26529,509), (8903,468), (260,429), (17963,445), (24835,493), (7563,512)] (by decide +kernel)
private theorem r26531 : OptReplay.Span certDb 26531 26532 :=
  OptReplay.advanceRup certDb 26531 [(258,453), (24169,512)] (by decide +kernel)
private theorem r26532 : OptReplay.Span certDb 26532 26533 :=
  OptReplay.advanceRup certDb 26532 [(19323,337), (7448,320), (22091,313), (3716,281), (7471,512)] (by decide +kernel)
private theorem r26533 : OptReplay.Span certDb 26533 26534 :=
  OptReplay.advanceRup certDb 26533 [(24504,469), (1924,389), (218,453), (1949,405), (7533,512)] (by decide +kernel)
private theorem r26534 : OptReplay.Span certDb 26534 26535 :=
  OptReplay.advanceRup certDb 26534 [(1242,428), (22389,507), (21382,410), (22764,437), (20,509), (22329,493), (1924,389), (24504,469), (26505,445), (26533,461), (1248,74), (23651,107), (24241,122), (18523,452), (6399,99), (1257,484), (1903,405), (25859,512)] (by decide +kernel)
private theorem r26535 : OptReplay.Span certDb 26535 26536 :=
  OptReplay.advanceRup certDb 26535 [(26507,19), (1163,35), (23651,107), (23543,99), (23242,512)] (by decide +kernel)
private theorem r26536 : OptReplay.Span certDb 26536 26537 :=
  OptReplay.advanceRup certDb 26536 [(6767,83), (20467,123), (8903,512)] (by decide +kernel)
private theorem r26537 : OptReplay.Span certDb 26537 26538 :=
  OptReplay.advanceRup certDb 26537 [(23543,75), (1248,460), (260,469), (26536,107), (7307,122), (23247,18), (6426,11), (20047,512)] (by decide +kernel)
private theorem r26538 : OptReplay.Span certDb 26538 26539 :=
  OptReplay.advanceRup certDb 26538 [(1242,428), (32,509), (1904,485), (1257,98), (26537,91), (1254,476), (26533,461), (23644,512)] (by decide +kernel)
private theorem r26539 : OptReplay.Span certDb 26539 26540 :=
  OptReplay.advanceRup certDb 26539 [(22634,115), (24435,35), (1257,484), (7297,50), (1891,477), (19,509), (1189,75), (19851,468), (1248,460), (26531,388), (1898,512)] (by decide +kernel)
private theorem r26540 : OptReplay.Span certDb 26540 26541 :=
  OptReplay.advanceRup certDb 26540 [(1120,107), (1158,67), (8900,512)] (by decide +kernel)
private theorem r26541 : OptReplay.Span certDb 26541 26542 :=
  OptReplay.advanceRup certDb 26541 [(7312,54), (7091,7), (7078,71), (6306,127), (7267,262), (24575,23), (7345,382), (13961,286), (392,512)] (by decide +kernel)
private theorem r26542 : OptReplay.Span certDb 26542 26543 :=
  OptReplay.advanceRup certDb 26542 [(7067,79), (6304,127), (7088,7), (7324,334), (7345,382), (7267,262), (3322,512)] (by decide +kernel)
private theorem r26543 : OptReplay.Span certDb 26543 26544 :=
  OptReplay.advanceRup certDb 26543 [(4227,367), (5094,263), (7339,110), (7267,6), (6731,512)] (by decide +kernel)
private theorem r26544 : OptReplay.Span certDb 26544 26545 :=
  OptReplay.advanceRup certDb 26544 [(7296,38), (1201,55), (7312,310), (26542,87), (7328,342), (628,335), (632,303), (7324,78), (6878,103), (13967,374), (450,359), (23567,271), (7457,262), (3751,367), (23018,512)] (by decide +kernel)
private theorem r26545 : OptReplay.Span certDb 26545 26546 :=
  OptReplay.advanceRup certDb 26545 [(26541,310), (7091,7), (1168,79), (6306,127), (7267,262), (7324,334), (7345,382), (3322,512)] (by decide +kernel)
private theorem r26546 : OptReplay.Span certDb 26546 26547 :=
  OptReplay.advanceRup certDb 26546 [(2674,433), (1694,505), (21379,304), (7524,376), (25736,512)] (by decide +kernel)
private theorem r26547 : OptReplay.Span certDb 26547 26548 :=
  OptReplay.advanceRup certDb 26547 [(280,433), (1679,505), (21379,304), (7524,376), (25736,512)] (by decide +kernel)
private theorem r26548 : OptReplay.Span certDb 26548 26549 :=
  OptReplay.advanceRup certDb 26548 [(1236,26), (6591,107), (6666,35), (1260,492), (1239,420), (2315,397), (25671,477), (7543,512)] (by decide +kernel)
private theorem r26549 : OptReplay.Span certDb 26549 26550 :=
  OptReplay.advanceRup certDb 26549 [(7533,452), (7542,492), (25671,477), (21707,509), (7572,512)] (by decide +kernel)
private theorem r26550 : OptReplay.Span certDb 26550 26551 :=
  OptReplay.advanceRup certDb 26550 [(7533,452), (1263,114), (26548,412), (26549,396), (19641,493), (3116,445), (3127,421), (1260,106), (1245,58), (1239,34), (6596,512)] (by decide +kernel)
private theorem r26551 : OptReplay.Span certDb 26551 26552 :=
  OptReplay.advanceRup certDb 26551 [(25932,485), (3127,421), (1965,437), (1239,34), (8893,98), (19885,512)] (by decide +kernel)
private theorem r26552 : OptReplay.Span certDb 26552 26553 :=
  OptReplay.advanceRup certDb 26552 [(662,273), (25612,368), (19323,329), (23662,512)] (by decide +kernel)
private theorem r26553 : OptReplay.Span certDb 26553 26554 :=
  OptReplay.advanceRup certDb 26553 [(4061,371), (650,339), (4883,347), (7512,512)] (by decide +kernel)
private theorem r26554 : OptReplay.Span certDb 26554 26555 :=
  OptReplay.advanceRup certDb 26554 [(13413,1), (10392,121), (8875,512)] (by decide +kernel)
private theorem r26555 : OptReplay.Span certDb 26555 26556 :=
  OptReplay.advanceRup certDb 26555 [(25141,119), (17282,512)] (by decide +kernel)
private theorem r26556 : OptReplay.Span certDb 26556 26557 :=
  OptReplay.advanceRup certDb 26556 [(24513,439), (23628,478), (22499,512)] (by decide +kernel)
private theorem r26557 : OptReplay.Span certDb 26557 26558 :=
  OptReplay.advanceRup certDb 26557 [(306,389), (3025,397), (218,477), (7532,428), (24097,508), (1514,512)] (by decide +kernel)
private theorem r26558 : OptReplay.Span certDb 26558 26559 :=
  OptReplay.advanceRup certDb 26558 [(1175,23), (25334,15), (1053,95), (1048,119), (24374,78), (7281,110), (6240,512)] (by decide +kernel)
private theorem r26559 : OptReplay.Span certDb 26559 26560 :=
  OptReplay.advanceRup certDb 26559 [(22931,59), (1245,442), (23043,10), (23034,98), (6413,512)] (by decide +kernel)
private theorem r26560 : OptReplay.Span certDb 26560 26561 :=
  OptReplay.advanceRup certDb 26560 [(1254,474), (26559,35), (24608,99), (24257,11), (1239,418), (1257,482), (23043,443), (17742,403), (2598,411), (21383,512)] (by decide +kernel)
private theorem r26561 : OptReplay.Span certDb 26561 26562 :=
  OptReplay.advanceRup certDb 26561 [(1171,71), (20463,103), (1217,39), (1169,79), (22803,111), (7321,512)] (by decide +kernel)
private theorem r26562 : OptReplay.Span certDb 26562 26563 :=
  OptReplay.advanceRup certDb 26562 [(19885,107), (6412,11), (7279,512)] (by decide +kernel)
private theorem r26563 : OptReplay.Span certDb 26563 26564 :=
  OptReplay.advanceRup certDb 26563 [(2360,419), (24647,499), (148,483), (21384,512)] (by decide +kernel)
private theorem r26564 : OptReplay.Span certDb 26564 26565 :=
  OptReplay.advanceRup certDb 26564 [(18505,107), (1138,75), (1260,490), (1248,458), (26563,512)] (by decide +kernel)
private theorem r26565 : OptReplay.Span certDb 26565 26566 :=
  OptReplay.advanceRup certDb 26565 [(24608,34), (6935,83), (25649,115), (7329,512)] (by decide +kernel)
private theorem r26566 : OptReplay.Span certDb 26566 26567 :=
  OptReplay.advanceRup certDb 26566 [(26565,99), (7270,26), (1211,59), (1227,11), (1245,442), (23043,512)] (by decide +kernel)
private theorem r26567 : OptReplay.Span certDb 26567 26568 :=
  OptReplay.advanceRup certDb 26567 [(25186,426), (103,467), (24256,443), (2015,459), (1251,82), (1245,58), (1248,74), (6807,107), (7100,35), (1260,490), (1239,418), (1992,512)] (by decide +kernel)
private theorem r26568 : OptReplay.Span certDb 26568 26569 :=
  OptReplay.advanceRup certDb 26568 [(22389,507), (2336,483), (2364,427), (23230,466), (2366,403), (8876,410), (1257,98), (25835,83), (17751,67), (7269,512)] (by decide +kernel)
private theorem r26569 : OptReplay.Span certDb 26569 26570 :=
  OptReplay.advanceRup certDb 26569 [(22665,115), (23651,512)] (by decide +kernel)
private theorem r26570 : OptReplay.Span certDb 26570 26571 :=
  OptReplay.advanceRup certDb 26570 [(26563,459), (1239,418), (26568,512)] (by decide +kernel)
private theorem r26571 : OptReplay.Span certDb 26571 26572 :=
  OptReplay.advanceRup certDb 26571 [(1245,58), (7563,428), (26569,107), (1260,490), (26570,34), (6938,99), (7182,27), (7270,512)] (by decide +kernel)
private theorem r26572 : OptReplay.Span certDb 26572 26573 :=
  OptReplay.advanceRup certDb 26572 [(1254,474), (26567,499), (19478,500), (7563,428), (1245,58), (26571,75), (1248,458), (25438,82), (26563,491), (231,395), (1260,106), (23261,507), (7540,402), (6813,51), (18475,419), (26324,34), (8893,98), (19885,512)] (by decide +kernel)
private theorem r26573 : OptReplay.Span certDb 26573 26574 :=
  OptReplay.advanceRup certDb 26573 [(1254,474), (19478,500), (26566,19), (26572,442), (23043,10), (24895,115), (234,419), (7329,82), (1239,34), (7123,51), (7103,75), (21720,98), (1248,458), (26564,27), (23571,43), (19885,107), (25272,512)] (by decide +kernel)
private theorem r26574 : OptReplay.Span certDb 26574 26575 :=
  OptReplay.advanceRup certDb 26574 [(1254,474), (23043,10), (234,419), (1239,34), (6458,59), (6472,27), (25395,51), (7287,512)] (by decide +kernel)
private theorem r26575 : OptReplay.Span certDb 26575 26576 :=
  OptReplay.advanceRup certDb 26575 [(1254,474), (26573,122), (26560,19), (26574,443), (1245,58), (1065,107), (1074,43), (1260,490), (26563,459), (1248,74), (6449,11), (25699,512)] (by decide +kernel)
private theorem r26576 : OptReplay.Span certDb 26576 26577 :=
  OptReplay.advanceRup certDb 26576 [(1245,58), (1163,35), (1239,418), (1161,67), (26567,499), (23471,403), (22399,507), (21383,410), (18475,459), (2598,483), (2808,427), (25774,114), (22595,512)] (by decide +kernel)
private theorem r26577 : OptReplay.Span certDb 26577 26578 :=
  OptReplay.advanceRup certDb 26577 [(1245,58), (1070,123), (1163,35), (1239,418), (26576,475), (22634,115), (24853,27), (7270,98), (6915,75), (6768,107), (1248,458), (25438,82), (1260,490), (7019,43), (148,483), (8876,410), (3060,427), (24241,512)] (by decide +kernel)
private theorem r26578 : OptReplay.Span certDb 26578 26579 :=
  OptReplay.advanceRup certDb 26578 [(1070,123), (1163,35), (24853,27), (1239,418), (7270,98), (23427,403), (6915,75), (19933,459), (1248,512)] (by decide +kernel)
private theorem r26579 : OptReplay.Span certDb 26579 26580 :=
  OptReplay.advanceRup certDb 26579 [(7270,98), (8903,82), (25113,512)] (by decide +kernel)
private theorem r26580 : OptReplay.Span certDb 26580 26581 :=
  OptReplay.advanceRup certDb 26580 [(25623,27), (1239,418), (234,475), (25311,499), (26579,122), (6389,99), (6414,51), (7297,512)] (by decide +kernel)
private theorem r26581 : OptReplay.Span certDb 26581 26582 :=
  OptReplay.advanceRup certDb 26581 [(26580,34), (6797,107), (6916,99), (23244,18), (23034,512)] (by decide +kernel)
private theorem r26582 : OptReplay.Span certDb 26582 26583 :=
  OptReplay.advanceRup certDb 26582 [(23491,499), (1257,482), (2607,419), (148,491), (1239,34), (8893,50), (1260,106), (1165,11), (24435,43), (6421,123), (7059,27), (26204,512)] (by decide +kernel)
private theorem r26583 : OptReplay.Span certDb 26583 26584 :=
  OptReplay.advanceRup certDb 26583 [(1165,11), (23911,19), (19885,107), (7279,512)] (by decide +kernel)
private theorem r26584 : OptReplay.Span certDb 26584 26585 :=
  OptReplay.advanceRup certDb 26584 [(19478,500), (26575,90), (26577,442), (24895,115), (26578,59), (26581,75), (1248,458), (23491,499), (26582,98), (26583,35), (1239,418), (234,475), (2377,491), (26536,107), (1260,512)] (by decide +kernel)
private theorem r26585 : OptReplay.Span certDb 26585 26586 :=
  OptReplay.advanceRup certDb 26585 [(6917,75), (1068,123), (6914,83), (25438,512)] (by decide +kernel)
private theorem r26586 : OptReplay.Span certDb 26586 26587 :=
  OptReplay.advanceRup certDb 26586 [(23491,499), (2607,419), (148,491), (2608,403), (19944,474), (7540,394), (231,512)] (by decide +kernel)
private theorem r26587 : OptReplay.Span certDb 26587 26588 :=
  OptReplay.advanceRup certDb 26587 [(24895,115), (22115,11), (23043,90), (26585,99), (1257,482), (26586,459), (1248,74), (7039,43), (7041,19), (7040,35), (6416,123), (7279,106), (1239,418), (6809,83), (21535,512)] (by decide +kernel)
private theorem r26588 : OptReplay.Span certDb 26588 26589 :=
  OptReplay.advanceRup certDb 26588 [(1245,58), (26576,475), (1163,35), (7056,11), (7055,19), (22634,115), (25771,107), (7279,512)] (by decide +kernel)
private theorem r26589 : OptReplay.Span certDb 26589 26590 :=
  OptReplay.advanceRup certDb 26589 [(1254,474), (26563,459), (2336,483), (2364,427), (2366,403), (8880,410), (1257,98), (25770,114), (6956,43), (22672,512)] (by decide +kernel)
private theorem r26590 : OptReplay.Span certDb 26590 26591 :=
  OptReplay.advanceRup certDb 26590 [(22665,115), (6814,83), (1065,123), (7329,512)] (by decide +kernel)
private theorem r26591 : OptReplay.Span certDb 26591 26592 :=
  OptReplay.advanceRup certDb 26591 [(26590,107), (22115,11), (7279,18), (25184,35), (25768,512)] (by decide +kernel)
private theorem r26592 : OptReplay.Span certDb 26592 26593 :=
  OptReplay.advanceRup certDb 26592 [(4744,343), (4779,263), (7458,512)] (by decide +kernel)
private theorem r26593 : OptReplay.Span certDb 26593 26594 :=
  OptReplay.advanceRup certDb 26593 [(26563,459), (24194,466), (2356,427), (2334,483), (1242,42), (1257,98), (6620,512)] (by decide +kernel)
private theorem r26594 : OptReplay.Span certDb 26594 26595 :=
  OptReplay.advanceRup certDb 26594 [(1260,490), (26593,115), (22115,11), (7279,18), (25768,512)] (by decide +kernel)
private theorem r26595 : OptReplay.Span certDb 26595 26596 :=
  OptReplay.advanceRup certDb 26595 [(26594,106), (6814,83), (6840,27), (6779,99), (1251,466), (1236,410), (1257,482), (2591,512)] (by decide +kernel)
private theorem r26596 : OptReplay.Span certDb 26596 26597 :=
  OptReplay.advanceRup certDb 26596 [(1124,43), (7268,10), (1121,75), (6836,51), (6839,27), (23669,115), (22983,499), (1263,512)] (by decide +kernel)
private theorem r26597 : OptReplay.Span certDb 26597 26598 :=
  OptReplay.advanceRup certDb 26597 [(1254,474), (26595,3), (26596,107), (1260,490), (26593,115), (1263,498), (25186,426), (25789,450), (2362,512)] (by decide +kernel)
private theorem r26598 : OptReplay.Span certDb 26598 26599 :=
  OptReplay.advanceRup certDb 26598 [(136,407), (2189,415), (2182,439), (7549,512)] (by decide +kernel)
private theorem r26599 : OptReplay.Span certDb 26599 26600 :=
  OptReplay.advanceRup certDb 26599 [(396,341), (24114,293), (20178,269), (401,261), (7454,300), (7455,324), (3410,512)] (by decide +kernel)
private theorem r26600 : OptReplay.Span certDb 26600 26601 :=
  OptReplay.advanceRup certDb 26600 [(22272,375), (592,271), (4176,367), (7468,512)] (by decide +kernel)
private theorem r26601 : OptReplay.Span certDb 26601 26602 :=
  OptReplay.advanceRup certDb 26601 [(3263,383), (24432,311), (4514,287), (7475,512)] (by decide +kernel)
private theorem r26602 : OptReplay.Span certDb 26602 26603 :=
  OptReplay.advanceRup certDb 26602 [(136,407), (7499,438), (16790,414), (2246,512)] (by decide +kernel)
private theorem r26603 : OptReplay.Span certDb 26603 26604 :=
  OptReplay.advanceRup certDb 26603 [(73,503), (136,407), (25339,479), (347,423), (18398,391), (6,511), (7556,438), (21432,512)] (by decide +kernel)
private theorem r26604 : OptReplay.Span certDb 26604 26605 :=
  OptReplay.advanceRup certDb 26604 [(588,327), (26592,512)] (by decide +kernel)
private theorem r26605 : OptReplay.Span certDb 26605 26606 :=
  OptReplay.advanceRup certDb 26605 [(26604,319), (4751,287), (632,311), (7475,512)] (by decide +kernel)
private theorem r26606 : OptReplay.Span certDb 26606 26607 :=
  OptReplay.advanceRup certDb 26606 [(94,501), (23507,389), (1458,509), (180,437), (24097,476), (25175,512)] (by decide +kernel)
private theorem r26607 : OptReplay.Span certDb 26607 26608 :=
  OptReplay.advanceRup certDb 26607 [(24256,499), (234,419), (21384,482), (156,403), (23512,466), (2334,512)] (by decide +kernel)
private theorem r26608 : OptReplay.Span certDb 26608 26609 :=
  OptReplay.advanceRup certDb 26608 [(23244,18), (6631,512)] (by decide +kernel)
private theorem r26609 : OptReplay.Span certDb 26609 26610 :=
  OptReplay.advanceRup certDb 26609 [(1046,103), (6550,79), (13985,512)] (by decide +kernel)
private theorem r26610 : OptReplay.Span certDb 26610 26611 :=
  OptReplay.advanceRup certDb 26610 [(7291,282), (724,307), (7312,54), (4854,347), (3583,379), (5011,331), (24629,323), (24093,371), (4651,355), (7345,126), (7319,70), (26609,119), (13990,94), (24616,23), (24617,512)] (by decide +kernel)
private theorem r26611 : OptReplay.Span certDb 26611 26612 :=
  OptReplay.advanceRup certDb 26611 [(7328,86), (1086,119), (24611,95), (6727,111), (24615,347), (13990,370), (7339,362), (476,512)] (by decide +kernel)
private theorem r26612 : OptReplay.Span certDb 26612 26613 :=
  OptReplay.advanceRup certDb 26612 [(7291,282), (724,307), (7312,54), (26610,339), (7328,86), (26611,71), (7319,322), (5242,291), (3599,379), (7296,38), (7345,126), (6306,512)] (by decide +kernel)
private theorem r26613 : OptReplay.Span certDb 26613 26614 :=
  OptReplay.advanceRup certDb 26613 [(1168,79), (6241,111), (6265,103), (7321,512)] (by decide +kernel)
private theorem r26614 : OptReplay.Span certDb 26614 26615 :=
  OptReplay.advanceRup certDb 26614 [(7319,322), (1168,79), (26613,127), (7345,378), (418,355), (3598,291), (3588,331), (13985,102), (7296,38), (1132,512)] (by decide +kernel)
private theorem r26615 : OptReplay.Span certDb 26615 26616 :=
  OptReplay.advanceRup certDb 26615 [(7319,322), (26612,275), (7291,282), (26614,87), (7328,338), (606,347), (5017,315), (3576,379), (7345,126), (23622,63), (13961,22), (6290,95), (6252,111), (1089,119), (13990,370), (7339,362), (3968,512)] (by decide +kernel)
private theorem r26616 : OptReplay.Span certDb 26616 26617 :=
  OptReplay.advanceRup certDb 26616 [(1053,95), (26558,7), (6243,15), (6242,23), (24260,512)] (by decide +kernel)
private theorem r26617 : OptReplay.Span certDb 26617 26618 :=
  OptReplay.advanceRup certDb 26617 [(7291,282), (7319,322), (26615,55), (7312,306), (5019,339), (5237,291), (571,355), (672,331), (4868,347), (4405,363), (7328,86), (7296,38), (7339,110), (26616,127), (7345,378), (3495,371), (26024,79), (13985,102), (20463,7), (6689,95), (6707,15), (18587,512)] (by decide +kernel)
private theorem r26618 : OptReplay.Span certDb 26618 26619 :=
  OptReplay.advanceRup certDb 26618 [(709,315), (7451,322), (7328,86), (5237,291), (1170,23), (7296,38), (13961,62), (1193,512)] (by decide +kernel)
private theorem r26619 : OptReplay.Span certDb 26619 26620 :=
  OptReplay.advanceRup certDb 26619 [(7291,282), (7312,306), (26618,338), (5019,323), (3581,379), (4847,347), (483,371), (7345,126), (19080,7), (23560,63), (7288,22), (24616,95), (25097,119), (13990,512)] (by decide +kernel)
private theorem r26620 : OptReplay.Span certDb 26620 26621 :=
  OptReplay.advanceRup certDb 26620 [(1086,119), (24611,95), (7075,63), (13961,314), (613,347), (4035,371), (13990,512)] (by decide +kernel)
private theorem r26621 : OptReplay.Span certDb 26621 26622 :=
  OptReplay.advanceRup certDb 26621 [(613,347), (4035,371), (13990,512)] (by decide +kernel)
private theorem r26622 : OptReplay.Span certDb 26622 26623 :=
  OptReplay.advanceRup certDb 26622 [(3995,355), (4028,331), (13985,512)] (by decide +kernel)
private theorem r26623 : OptReplay.Span certDb 26623 26624 :=
  OptReplay.advanceRup certDb 26623 [(6890,103), (7137,79), (13985,512)] (by decide +kernel)
private theorem r26624 : OptReplay.Span certDb 26624 26625 :=
  OptReplay.advanceRup certDb 26624 [(7328,86), (23561,291), (24611,95), (1167,79), (7296,38), (7282,14), (7082,512)] (by decide +kernel)
private theorem r26625 : OptReplay.Span certDb 26625 26626 :=
  OptReplay.advanceRup certDb 26625 [(1148,95), (6314,127), (1167,87), (7330,118), (7345,378), (6550,55), (3513,307), (7312,512)] (by decide +kernel)
private theorem r26626 : OptReplay.Span certDb 26626 26627 :=
  OptReplay.advanceRup certDb 26626 [(3556,347), (3482,371), (13990,512)] (by decide +kernel)
private theorem r26627 : OptReplay.Span certDb 26627 26628 :=
  OptReplay.advanceRup certDb 26627 [(22839,315), (3551,275), (13961,512)] (by decide +kernel)
private theorem r26628 : OptReplay.Span certDb 26628 26629 :=
  OptReplay.advanceRup certDb 26628 [(6710,95), (6480,119), (13990,512)] (by decide +kernel)
private theorem r26629 : OptReplay.Span certDb 26629 26630 :=
  OptReplay.advanceRup certDb 26629 [(645,339), (4042,371), (5140,275), (527,363), (5135,315), (607,347), (23409,291), (7328,86), (7339,110), (7296,38), (26628,63), (13961,22), (6981,95), (6576,119), (13990,512)] (by decide +kernel)
private theorem r26630 : OptReplay.Span certDb 26630 26631 :=
  OptReplay.advanceRup certDb 26630 [(20457,283), (13961,314), (25399,266), (3490,371), (4876,347), (26024,512)] (by decide +kernel)
private theorem r26631 : OptReplay.Span certDb 26631 26632 :=
  OptReplay.advanceRup certDb 26631 [(1148,95), (1169,47), (7068,63), (6298,127), (7072,23), (6536,119), (7309,110), (7345,378), (26630,274), (3564,347), (3488,371), (13990,512)] (by decide +kernel)
private theorem r26632 : OptReplay.Span certDb 26632 26633 :=
  OptReplay.advanceRup certDb 26632 [(26629,331), (13985,78), (1148,95), (26631,87), (7328,338), (606,347), (483,371), (5018,291), (13990,118), (7296,38), (6557,512)] (by decide +kernel)
private theorem r26633 : OptReplay.Span certDb 26633 26634 :=
  OptReplay.advanceRup certDb 26633 [(1148,95), (1168,87), (20410,7), (24962,63), (7272,22), (7300,38), (24439,126), (6331,512)] (by decide +kernel)
private theorem r26634 : OptReplay.Span certDb 26634 26635 :=
  OptReplay.advanceRup certDb 26634 [(7319,322), (26632,307), (7312,54), (26633,79), (7321,110), (13985,330), (6251,127), (6492,119), (645,339), (607,347), (7345,378), (7328,86), (3481,371), (6974,95), (13990,512)] (by decide +kernel)
private theorem r26635 : OptReplay.Span certDb 26635 26636 :=
  OptReplay.advanceRup certDb 26635 [(6251,127), (1201,63), (6759,23), (7345,378), (3544,315), (3546,275), (13961,512)] (by decide +kernel)
private theorem r26636 : OptReplay.Span certDb 26636 26637 :=
  OptReplay.advanceRup certDb 26636 [(526,363), (568,291), (7339,110), (7296,38), (26635,55), (7312,306), (4661,315), (4644,339), (478,371), (4664,299), (4633,347), (7492,378), (7328,86), (26628,63), (26627,22), (6981,95), (6576,119), (13990,512)] (by decide +kernel)
private theorem r26637 : OptReplay.Span certDb 26637 26638 :=
  OptReplay.advanceRup certDb 26637 [(3564,347), (3488,371), (13990,512)] (by decide +kernel)
private theorem r26638 : OptReplay.Span certDb 26638 26639 :=
  OptReplay.advanceRup certDb 26638 [(1133,55), (7312,306), (1052,127), (7345,378), (7319,322), (6699,63), (6692,95), (1106,79), (7300,38), (25996,86), (6908,23), (6505,119), (20457,283), (26637,275), (13961,314), (25399,266), (3490,371), (4876,347), (13990,512)] (by decide +kernel)
private theorem r26639 : OptReplay.Span certDb 26639 26640 :=
  OptReplay.advanceRup certDb 26639 [(25983,119), (7291,282), (6859,95), (6869,87), (6886,63), (6890,23), (7328,338), (26610,275), (26621,315), (13961,512)] (by decide +kernel)
private theorem r26640 : OptReplay.Span certDb 26640 26641 :=
  OptReplay.advanceRup certDb 26640 [(7291,282), (1107,111), (1128,79), (7339,362), (26639,55), (7312,306), (3523,379), (7345,126), (6264,87), (6272,47), (7308,512)] (by decide +kernel)
private theorem r26641 : OptReplay.Span certDb 26641 26642 :=
  OptReplay.advanceRup certDb 26641 [(20442,78), (1167,87), (1147,95), (7328,338), (4847,347), (483,371), (3581,379), (13990,118), (7345,126), (6210,512)] (by decide +kernel)
private theorem r26642 : OptReplay.Span certDb 26642 26643 :=
  OptReplay.advanceRup certDb 26642 [(1052,127), (7345,378), (3975,371), (3513,339), (3507,347), (7328,86), (6854,95), (6505,119), (13990,512)] (by decide +kernel)
private theorem r26643 : OptReplay.Span certDb 26643 26644 :=
  OptReplay.advanceRup certDb 26643 [(7319,322), (1052,127), (1133,55), (7345,378), (7312,306), (26642,363), (7339,110), (6699,63), (6692,95), (1106,79), (17733,47), (7300,38), (7308,86), (6908,23), (6505,119), (26626,331), (26637,275), (26638,354), (13961,314), (4661,512)] (by decide +kernel)
private theorem r26644 : OptReplay.Span certDb 26644 26645 :=
  OptReplay.advanceRup certDb 26644 [(26626,331), (13985,354), (412,371), (3532,347), (13990,512)] (by decide +kernel)
private theorem r26645 : OptReplay.Span certDb 26645 26646 :=
  OptReplay.advanceRup certDb 26645 [(4644,339), (26627,512)] (by decide +kernel)
private theorem r26646 : OptReplay.Span certDb 26646 26647 :=
  OptReplay.advanceRup certDb 26646 [(6543,63), (1087,23), (26645,355), (13985,330), (5140,275), (5135,315), (13961,512)] (by decide +kernel)
private theorem r26647 : OptReplay.Span certDb 26647 26648 :=
  OptReplay.advanceRup certDb 26647 [(7312,306), (26643,103), (7319,322), (26631,79), (23992,38), (26646,119), (26644,94), (24606,339), (6979,23), (1152,63), (26627,355), (13985,330), (5140,275), (5135,315), (13961,512)] (by decide +kernel)
private theorem r26648 : OptReplay.Span certDb 26648 26649 :=
  OptReplay.advanceRup certDb 26648 [(24606,95), (645,331), (606,347), (3537,355), (414,371), (13985,78), (13990,118), (6485,512)] (by decide +kernel)
private theorem r26649 : OptReplay.Span certDb 26649 26650 :=
  OptReplay.advanceRup certDb 26649 [(26643,103), (7319,322), (26648,339), (7328,86), (26647,54), (26633,79), (6761,15), (6757,47), (6492,119), (7093,7), (6974,95), (7271,38), (26635,355), (13985,330), (607,347), (3481,371), (13990,512)] (by decide +kernel)
private theorem r26650 : OptReplay.Span certDb 26650 26651 :=
  OptReplay.advanceRup certDb 26650 [(26643,103), (7319,322), (26649,379), (7345,126), (6245,79), (6251,55), (7312,306), (25619,267), (24878,355), (13985,330), (7452,258), (5141,512)] (by decide +kernel)
private theorem r26651 : OptReplay.Span certDb 26651 26652 :=
  OptReplay.advanceRup certDb 26651 [(6314,127), (1167,87), (1108,111), (7345,378), (7328,338), (7339,362), (3512,512)] (by decide +kernel)
private theorem r26652 : OptReplay.Span certDb 26652 26653 :=
  OptReplay.advanceRup certDb 26652 [(527,331), (526,355), (13985,512)] (by decide +kernel)
private theorem r26653 : OptReplay.Span certDb 26653 26654 :=
  OptReplay.advanceRup certDb 26653 [(26651,79), (26652,363), (7339,110), (6248,127), (6744,55), (6718,95), (7345,378), (7312,306), (26648,339), (26644,118), (7328,86), (6481,47), (25642,512)] (by decide +kernel)
private theorem r26654 : OptReplay.Span certDb 26654 26655 :=
  OptReplay.advanceRup certDb 26654 [(26653,102), (1107,111), (1133,55), (7339,362), (7312,306), (26642,512)] (by decide +kernel)
private theorem r26655 : OptReplay.Span certDb 26655 26656 :=
  OptReplay.advanceRup certDb 26655 [(1052,127), (1133,55), (6871,87), (7345,378), (7312,306), (7328,338), (24023,512)] (by decide +kernel)
private theorem r26656 : OptReplay.Span certDb 26656 26657 :=
  OptReplay.advanceRup certDb 26656 [(26625,79), (646,331), (4348,355), (13985,512)] (by decide +kernel)
private theorem r26657 : OptReplay.Span certDb 26657 26658 :=
  OptReplay.advanceRup certDb 26657 [(26654,323), (26655,103), (26656,339), (7328,86), (6302,127), (1167,79), (1170,23), (7077,63), (7345,378), (26627,355), (3516,331), (13985,512)] (by decide +kernel)
private theorem r26658 : OptReplay.Span certDb 26658 26659 :=
  OptReplay.advanceRup certDb 26658 [(20457,283), (26637,275), (25399,266), (13961,314), (3490,371), (4876,347), (13990,512)] (by decide +kernel)
private theorem r26659 : OptReplay.Span certDb 26659 26660 :=
  OptReplay.advanceRup certDb 26659 [(3524,275), (416,315), (13961,512)] (by decide +kernel)
private theorem r26660 : OptReplay.Span certDb 26660 26661 :=
  OptReplay.advanceRup certDb 26660 [(10455,73), (10509,9), (10333,89), (10507,25), (7277,512)] (by decide +kernel)
private theorem r26661 : OptReplay.Span certDb 26661 26662 :=
  OptReplay.advanceRup certDb 26661 [(23943,89), (17697,33), (9286,65), (7295,512)] (by decide +kernel)
private theorem r26662 : OptReplay.Span certDb 26662 26663 :=
  OptReplay.advanceRup certDb 26662 [(7524,378), (25639,259), (24023,339), (20431,355), (7451,274), (21388,282), (25076,512)] (by decide +kernel)
private theorem r26663 : OptReplay.Span certDb 26663 26664 :=
  OptReplay.advanceRup certDb 26663 [(24023,339), (20431,355), (7451,274), (7504,362), (3524,512)] (by decide +kernel)
private theorem r26664 : OptReplay.Span certDb 26664 26665 :=
  OptReplay.advanceRup certDb 26664 [(431,369), (438,337), (446,257), (626,265), (25627,361), (19162,289), (7461,272), (7447,296), (3738,512)] (by decide +kernel)
private theorem r26665 : OptReplay.Span certDb 26665 26666 :=
  OptReplay.advanceRup certDb 26665 [(431,369), (433,353), (3642,289), (3644,265), (25759,305), (7479,512)] (by decide +kernel)
private theorem r26666 : OptReplay.Span certDb 26666 26667 :=
  OptReplay.advanceRup certDb 26666 [(7489,328), (7479,352), (26474,512)] (by decide +kernel)
private theorem r26667 : OptReplay.Span certDb 26667 26668 :=
  OptReplay.advanceRup certDb 26667 [(9066,65), (23986,33), (22129,89), (7295,512)] (by decide +kernel)
private theorem r26668 : OptReplay.Span certDb 26668 26669 :=
  OptReplay.advanceRup certDb 26668 [(24881,343), (511,319), (22132,287), (447,359), (23498,335), (19512,263), (7459,382), (24855,512)] (by decide +kernel)
private theorem r26669 : OptReplay.Span certDb 26669 26670 :=
  OptReplay.advanceRup certDb 26669 [(377,351), (447,359), (26668,279), (24506,263), (24796,343), (7458,326), (3251,287), (24507,512)] (by decide +kernel)
private theorem r26670 : OptReplay.Span certDb 26670 26671 :=
  OptReplay.advanceRup certDb 26670 [(76,471), (81,439), (7564,512)] (by decide +kernel)
private theorem r26671 : OptReplay.Span certDb 26671 26672 :=
  OptReplay.advanceRup certDb 26671 [(3752,335), (3762,287), (7469,512)] (by decide +kernel)
private theorem r26672 : OptReplay.Span certDb 26672 26673 :=
  OptReplay.advanceRup certDb 26672 [(1123,67), (1209,59), (6844,35), (7298,512)] (by decide +kernel)
private theorem r26673 : OptReplay.Span certDb 26673 26674 :=
  OptReplay.advanceRup certDb 26673 [(24608,34), (19885,512)] (by decide +kernel)
private theorem r26674 : OptReplay.Span certDb 26674 26675 :=
  OptReplay.advanceRup certDb 26674 [(708,315), (723,299), (25296,379), (7492,512)] (by decide +kernel)
private theorem r26675 : OptReplay.Span certDb 26675 26676 :=
  OptReplay.advanceRup certDb 26675 [(1211,27), (25150,11), (1065,123), (1124,43), (26204,2), (26507,91), (6826,75), (7280,512)] (by decide +kernel)
private theorem r26676 : OptReplay.Span certDb 26676 26677 :=
  OptReplay.advanceRup certDb 26676 [(6398,99), (20403,512)] (by decide +kernel)
private theorem r26677 : OptReplay.Span certDb 26677 26678 :=
  OptReplay.advanceRup certDb 26677 [(671,299), (17734,512)] (by decide +kernel)
private theorem r26678 : OptReplay.Span certDb 26678 26679 :=
  OptReplay.advanceRup certDb 26678 [(25130,54), (6994,512)] (by decide +kernel)
private theorem r26679 : OptReplay.Span certDb 26679 26680 :=
  OptReplay.advanceRup certDb 26679 [(1148,79), (1224,23), (26678,71), (7272,86), (24263,111), (6854,103), (7321,512)] (by decide +kernel)
private theorem r26680 : OptReplay.Span certDb 26680 26681 :=
  OptReplay.advanceRup certDb 26680 [(4345,363), (26674,512)] (by decide +kernel)
private theorem r26681 : OptReplay.Span certDb 26681 26682 :=
  OptReplay.advanceRup certDb 26681 [(1152,63), (1151,71), (17282,7), (1216,47), (23670,55), (26679,31), (23556,23), (7288,512)] (by decide +kernel)
private theorem r26682 : OptReplay.Span certDb 26682 26683 :=
  OptReplay.advanceRup certDb 26682 [(1209,51), (1211,27), (23356,115), (7280,90), (7297,34), (1163,512)] (by decide +kernel)
private theorem r26683 : OptReplay.Span certDb 26683 26684 :=
  OptReplay.advanceRup certDb 26683 [(100,403), (23512,466), (2035,512)] (by decide +kernel)
private theorem r26684 : OptReplay.Span certDb 26684 26685 :=
  OptReplay.advanceRup certDb 26684 [(3161,391), (2520,487), (320,415), (7537,512)] (by decide +kernel)
private theorem r26685 : OptReplay.Span certDb 26685 26686 :=
  OptReplay.advanceRup certDb 26685 [(7537,390), (24359,512)] (by decide +kernel)
private theorem r26686 : OptReplay.Span certDb 26686 26687 :=
  OptReplay.advanceRup certDb 26686 [(521,317), (19927,512)] (by decide +kernel)
private theorem r26687 : OptReplay.Span certDb 26687 26688 :=
  OptReplay.advanceRup certDb 26687 [(9598,73), (9692,41), (9685,49), (9558,81), (7303,512)] (by decide +kernel)
private theorem r26688 : OptReplay.Span certDb 26688 26689 :=
  OptReplay.advanceRup certDb 26688 [(243,449), (2845,385), (2811,465), (7527,512)] (by decide +kernel)
private theorem r26689 : OptReplay.Span certDb 26689 26690 :=
  OptReplay.advanceRup certDb 26689 [(716,305), (7488,296), (25293,281), (5283,257), (5184,329), (443,377), (7462,344), (25212,289), (21378,384), (21391,464), (7508,456), (2950,417), (2954,393), (21397,512)] (by decide +kernel)
private theorem r26690 : OptReplay.Span certDb 26690 26691 :=
  OptReplay.advanceRup certDb 26690 [(753,281), (4927,345), (23674,329), (7462,512)] (by decide +kernel)
private theorem r26691 : OptReplay.Span certDb 26691 26692 :=
  OptReplay.advanceRup certDb 26691 [(2423,473), (162,425), (2446,385), (7516,344), (7488,296), (21378,256), (4925,512)] (by decide +kernel)
private theorem r26692 : OptReplay.Span certDb 26692 26693 :=
  OptReplay.advanceRup certDb 26692 [(312,449), (7508,328), (7566,480), (24052,257), (2671,385), (21378,512)] (by decide +kernel)
private theorem r26693 : OptReplay.Span certDb 26693 26694 :=
  OptReplay.advanceRup certDb 26693 [(12673,97), (10111,121), (13110,25), (13113,1), (7266,512)] (by decide +kernel)
private theorem r26694 : OptReplay.Span certDb 26694 26695 :=
  OptReplay.advanceRup certDb 26694 [(26678,31), (6861,103), (13940,512)] (by decide +kernel)
private theorem r26695 : OptReplay.Span certDb 26695 26696 :=
  OptReplay.advanceRup certDb 26695 [(1147,79), (24611,87), (6859,55), (6887,47), (7308,512)] (by decide +kernel)
private theorem r26696 : OptReplay.Span certDb 26696 26697 :=
  OptReplay.advanceRup certDb 26696 [(1147,79), (23559,119), (26695,103), (25253,111), (25142,512)] (by decide +kernel)
private theorem r26697 : OptReplay.Span certDb 26697 26698 :=
  OptReplay.advanceRup certDb 26697 [(9026,121), (11079,97), (11402,1), (11400,25), (7266,512)] (by decide +kernel)
private theorem r26698 : OptReplay.Span certDb 26698 26699 :=
  OptReplay.advanceRup certDb 26698 [(362,417), (3091,433), (7550,512)] (by decide +kernel)
private theorem r26699 : OptReplay.Span certDb 26699 26700 :=
  OptReplay.advanceRup certDb 26699 [(23531,321), (616,345), (4701,289), (7480,512)] (by decide +kernel)
private theorem r26700 : OptReplay.Span certDb 26700 26701 :=
  OptReplay.advanceRup certDb 26700 [(2590,419), (2334,491), (7478,288), (7520,360), (4501,512)] (by decide +kernel)
private theorem r26701 : OptReplay.Span certDb 26701 26702 :=
  OptReplay.advanceRup certDb 26701 [(3675,377), (542,361), (692,313), (7490,512)] (by decide +kernel)
private theorem r26702 : OptReplay.Span certDb 26702 26703 :=
  OptReplay.advanceRup certDb 26702 [(26481,449), (3095,457), (2470,489), (7566,512)] (by decide +kernel)
private theorem r26703 : OptReplay.Span certDb 26703 26704 :=
  OptReplay.advanceRup certDb 26703 [(612,347), (5027,339), (23671,371), (7512,512)] (by decide +kernel)
private theorem r26704 : OptReplay.Span certDb 26704 26705 :=
  OptReplay.advanceRup certDb 26704 [(25736,305), (26552,337), (7489,512)] (by decide +kernel)
private theorem r26705 : OptReplay.Span certDb 26705 26706 :=
  OptReplay.advanceRup certDb 26705 [(521,301), (4268,293), (4259,349), (4269,285), (1241,40), (1238,32), (1253,88), (1235,24), (25529,512)] (by decide +kernel)
private theorem r26706 : OptReplay.Span certDb 26706 26707 :=
  OptReplay.advanceRup certDb 26706 [(434,361), (3729,257), (3728,265), (17288,369), (7461,512)] (by decide +kernel)
private theorem r26707 : OptReplay.Span certDb 26707 26708 :=
  OptReplay.advanceRup certDb 26707 [(18288,113), (13583,9), (8879,512)] (by decide +kernel)
private theorem r26708 : OptReplay.Span certDb 26708 26709 :=
  OptReplay.advanceRup certDb 26708 [(25343,121), (1256,356), (3397,381), (560,261), (515,365), (8875,0), (1259,104), (13184,512)] (by decide +kernel)
private theorem r26709 : OptReplay.Span certDb 26709 26710 :=
  OptReplay.advanceRup certDb 26709 [(476,363), (488,267), (25750,355), (24037,512)] (by decide +kernel)
private theorem r26710 : OptReplay.Span certDb 26710 26711 :=
  OptReplay.advanceRup certDb 26710 [(18307,73), (7318,64), (8890,48), (12256,512)] (by decide +kernel)
private theorem r26711 : OptReplay.Span certDb 26711 26712 :=
  OptReplay.advanceRup certDb 26711 [(1256,356), (1259,364), (4261,285), (4262,269), (397,381), (515,325), (4276,261), (4271,309), (24985,333), (26710,113), (8879,8), (25647,1), (23321,57), (8875,120), (8896,64), (10866,512)] (by decide +kernel)
private theorem r26712 : OptReplay.Span certDb 26712 26713 :=
  OptReplay.advanceRup certDb 26712 [(13141,9), (13142,1), (12851,89), (10125,121), (8879,268), (1253,348), (4575,325), (23633,381), (4580,261), (8875,512)] (by decide +kernel)
private theorem r26713 : OptReplay.Span certDb 26713 26714 :=
  OptReplay.advanceRup certDb 26713 [(19438,49), (8875,0), (13170,57), (13103,73), (8896,316), (19314,512)] (by decide +kernel)
private theorem r26714 : OptReplay.Span certDb 26714 26715 :=
  OptReplay.advanceRup certDb 26714 [(4612,317), (732,269), (8896,56), (8879,8), (13169,512)] (by decide +kernel)
private theorem r26715 : OptReplay.Span certDb 26715 26716 :=
  OptReplay.advanceRup certDb 26715 [(19438,49), (26713,120), (10106,73), (10144,57), (19314,317), (8896,512)] (by decide +kernel)
private theorem r26716 : OptReplay.Span certDb 26716 26717 :=
  OptReplay.advanceRup certDb 26716 [(1241,300), (26712,65), (26714,261), (26715,380), (25283,317), (23633,269), (8896,56), (8879,8), (13169,512)] (by decide +kernel)
private theorem r26717 : OptReplay.Span certDb 26717 26718 :=
  OptReplay.advanceRup certDb 26717 [(26716,324), (596,333), (3397,381), (4575,269), (560,261), (4573,309), (8879,8), (19438,49), (13102,73), (8890,512)] (by decide +kernel)
private theorem r26718 : OptReplay.Span certDb 26718 26719 :=
  OptReplay.advanceRup certDb 26718 [(4260,349), (4274,301), (1253,88), (1241,40), (18933,72), (23343,512)] (by decide +kernel)
private theorem r26719 : OptReplay.Span certDb 26719 26720 :=
  OptReplay.advanceRup certDb 26719 [(23343,73), (13309,97), (13688,65), (7318,512)] (by decide +kernel)
private theorem r26720 : OptReplay.Span certDb 26720 26721 :=
  OptReplay.advanceRup certDb 26720 [(24371,113), (18549,97), (19442,49), (7294,512)] (by decide +kernel)
private theorem r26721 : OptReplay.Span certDb 26721 26722 :=
  OptReplay.advanceRup certDb 26721 [(18558,57), (17663,512)] (by decide +kernel)
private theorem r26722 : OptReplay.Span certDb 26722 26723 :=
  OptReplay.advanceRup certDb 26722 [(24371,113), (26720,89), (26721,97), (7294,48), (17646,57), (13124,65), (7295,512)] (by decide +kernel)
private theorem r26723 : OptReplay.Span certDb 26723 26724 :=
  OptReplay.advanceRup certDb 26723 [(24184,507), (293,427), (14116,512)] (by decide +kernel)
private theorem r26724 : OptReplay.Span certDb 26724 26725 :=
  OptReplay.advanceRup certDb 26724 [(3333,271), (698,311), (7278,10), (7312,50), (21536,512)] (by decide +kernel)
private theorem r26725 : OptReplay.Span certDb 26725 26726 :=
  OptReplay.advanceRup certDb 26725 [(510,303), (20197,310), (3250,295), (4242,271), (18280,512)] (by decide +kernel)
private theorem r26726 : OptReplay.Span certDb 26726 26727 :=
  OptReplay.advanceRup certDb 26726 [(3251,287), (3250,295), (7477,412), (7483,420), (2778,512)] (by decide +kernel)
private theorem r26727 : OptReplay.Span certDb 26727 26728 :=
  OptReplay.advanceRup certDb 26727 [(6555,47), (23546,6), (24405,512)] (by decide +kernel)
private theorem r26728 : OptReplay.Span certDb 26728 26729 :=
  OptReplay.advanceRup certDb 26728 [(26336,391), (80,407), (1766,415), (23904,512)] (by decide +kernel)
private theorem r26729 : OptReplay.Span certDb 26729 26730 :=
  OptReplay.advanceRup certDb 26729 [(21733,423), (209,399), (24185,407), (7544,512)] (by decide +kernel)
private theorem r26730 : OptReplay.Span certDb 26730 26731 :=
  OptReplay.advanceRup certDb 26730 [(2368,467), (156,403), (23512,512)] (by decide +kernel)
private theorem r26731 : OptReplay.Span certDb 26731 26732 :=
  OptReplay.advanceRup certDb 26731 [(25050,392), (358,425), (2973,465), (2676,481), (24043,506), (7488,426), (21391,458), (7518,482), (22399,402), (25962,442), (2608,512)] (by decide +kernel)
private theorem r26732 : OptReplay.Span certDb 26732 26733 :=
  OptReplay.advanceRup certDb 26732 [(23491,499), (3059,395), (2608,483), (7460,392), (21384,418), (7518,480), (2663,425), (23823,427), (7488,512)] (by decide +kernel)
private theorem r26733 : OptReplay.Span certDb 26733 26734 :=
  OptReplay.advanceRup certDb 26733 [(23491,499), (24183,451), (26730,491), (7502,448), (26732,403), (22399,507), (7540,394), (7524,504), (293,427), (22414,392), (7488,424), (1751,409), (1692,481), (21388,512)] (by decide +kernel)
private theorem r26734 : OptReplay.Span certDb 26734 26735 :=
  OptReplay.advanceRup certDb 26734 [(1720,465), (1744,425), (21391,512)] (by decide +kernel)
private theorem r26735 : OptReplay.Span certDb 26735 26736 :=
  OptReplay.advanceRup certDb 26735 [(22389,507), (7524,504), (26734,409), (21388,480), (1677,465), (1689,425), (21391,512)] (by decide +kernel)
private theorem r26736 : OptReplay.Span certDb 26736 26737 :=
  OptReplay.advanceRup certDb 26736 [(25213,473), (201,417), (16954,392), (7551,448), (14110,450), (2663,425), (22749,395), (22753,498), (7488,426), (21400,418), (2044,512)] (by decide +kernel)
private theorem r26737 : OptReplay.Span certDb 26737 26738 :=
  OptReplay.advanceRup certDb 26737 [(25628,499), (148,491), (23705,402), (2610,395), (7460,392), (7488,426), (25962,507), (2609,419), (22360,417), (21400,512)] (by decide +kernel)
private theorem r26738 : OptReplay.Span certDb 26738 26739 :=
  OptReplay.advanceRup certDb 26738 [(25628,499), (188,451), (148,491), (23705,402), (2610,395), (7460,392), (26737,424), (345,417), (2850,473), (14110,512)] (by decide +kernel)
private theorem r26739 : OptReplay.Span certDb 26739 26740 :=
  OptReplay.advanceRup certDb 26739 [(24093,339), (486,307), (21379,432), (488,267), (4070,291), (3504,379), (26731,385), (26735,458), (26733,443), (26738,483), (7518,480), (25213,473), (201,417), (26736,440), (14110,450), (1686,505), (23485,507), (7524,512)] (by decide +kernel)
private theorem r26740 : OptReplay.Span certDb 26740 26741 :=
  OptReplay.advanceRup certDb 26740 [(3177,393), (3137,449), (7460,394), (7502,450), (22749,512)] (by decide +kernel)
private theorem r26741 : OptReplay.Span certDb 26741 26742 :=
  OptReplay.advanceRup certDb 26741 [(23485,507), (22749,395), (24043,393), (7460,512)] (by decide +kernel)
private theorem r26742 : OptReplay.Span certDb 26742 26743 :=
  OptReplay.advanceRup certDb 26742 [(115,481), (2160,409), (21388,512)] (by decide +kernel)
private theorem r26743 : OptReplay.Span certDb 26743 26744 :=
  OptReplay.advanceRup certDb 26743 [(22749,395), (1996,475), (26494,512)] (by decide +kernel)
private theorem r26744 : OptReplay.Span certDb 26744 26745 :=
  OptReplay.advanceRup certDb 26744 [(1199,3), (1123,107), (7267,262), (7339,366), (3260,512)] (by decide +kernel)
private theorem r26745 : OptReplay.Span certDb 26745 26746 :=
  OptReplay.advanceRup certDb 26745 [(25132,421), (24493,295), (7483,512)] (by decide +kernel)
private theorem r26746 : OptReplay.Span certDb 26746 26747 :=
  OptReplay.advanceRup certDb 26746 [(24990,391), (2169,423), (2171,399), (7535,430), (24991,512)] (by decide +kernel)
private theorem r26747 : OptReplay.Span certDb 26747 26748 :=
  OptReplay.advanceRup certDb 26747 [(1257,484), (1467,445), (1458,469), (1245,58), (1251,82), (20402,512)] (by decide +kernel)
private theorem r26748 : OptReplay.Span certDb 26748 26749 :=
  OptReplay.advanceRup certDb 26748 [(5203,311), (5209,271), (7499,436), (7465,396), (2327,512)] (by decide +kernel)
private theorem r26749 : OptReplay.Span certDb 26749 26750 :=
  OptReplay.advanceRup certDb 26749 [(357,417), (26702,401), (26688,473), (14110,512)] (by decide +kernel)
private theorem r26750 : OptReplay.Span certDb 26750 26751 :=
  OptReplay.advanceRup certDb 26750 [(25141,119), (17282,7), (6693,103), (6239,127), (26679,31), (7273,512)] (by decide +kernel)
private theorem r26751 : OptReplay.Span certDb 26751 26752 :=
  OptReplay.advanceRup certDb 26751 [(6958,35), (24608,90), (26507,512)] (by decide +kernel)
private theorem r26752 : OptReplay.Span certDb 26752 26753 :=
  OptReplay.advanceRup certDb 26752 [(24920,310), (663,512)] (by decide +kernel)
private theorem r26753 : OptReplay.Span certDb 26753 26754 :=
  OptReplay.advanceRup certDb 26753 [(1087,87), (1089,55), (7308,512)] (by decide +kernel)
private theorem r26754 : OptReplay.Span certDb 26754 26755 :=
  OptReplay.advanceRup certDb 26754 [(26670,479), (83,399), (7545,512)] (by decide +kernel)
private theorem r26755 : OptReplay.Span certDb 26755 26756 :=
  OptReplay.advanceRup certDb 26755 [(6759,111), (1132,103), (7204,71), (7321,512)] (by decide +kernel)
private theorem r26756 : OptReplay.Span certDb 26756 26757 :=
  OptReplay.advanceRup certDb 26756 [(204,409), (201,433), (7546,512)] (by decide +kernel)
private theorem r26757 : OptReplay.Span certDb 26757 26758 :=
  OptReplay.advanceRup certDb 26757 [(1114,111), (25142,95), (19361,126), (19062,512)] (by decide +kernel)
private theorem r26758 : OptReplay.Span certDb 26758 26759 :=
  OptReplay.advanceRup certDb 26758 [(22529,120), (10517,65), (22837,1), (7265,512)] (by decide +kernel)
private theorem r26759 : OptReplay.Span certDb 26759 26760 :=
  OptReplay.advanceRup certDb 26759 [(1124,43), (1163,35), (6802,11), (7268,512)] (by decide +kernel)
private theorem r26760 : OptReplay.Span certDb 26760 26761 :=
  OptReplay.advanceRup certDb 26760 [(19885,99), (25628,483), (1257,484), (23491,443), (25255,395), (19984,467), (24647,491), (21380,418), (23653,506), (1242,428), (2046,411), (16942,509), (8876,388), (19883,501), (2575,445), (24244,512)] (by decide +kernel)
private theorem r26761 : OptReplay.Span certDb 26761 26762 :=
  OptReplay.advanceRup certDb 26761 [(18629,389), (7534,508), (1483,421), (21480,512)] (by decide +kernel)
private theorem r26762 : OptReplay.Span certDb 26762 26763 :=
  OptReplay.advanceRup certDb 26762 [(3861,341), (3875,293), (7513,470), (7483,422), (21737,512)] (by decide +kernel)
private theorem r26763 : OptReplay.Span certDb 26763 26764 :=
  OptReplay.advanceRup certDb 26763 [(174,487), (2235,399), (1769,503), (24321,423), (26217,439), (7556,512)] (by decide +kernel)
private theorem r26764 : OptReplay.Span certDb 26764 26765 :=
  OptReplay.advanceRup certDb 26764 [(463,269), (3860,301), (469,309), (396,381), (7454,292), (20199,284), (14113,356), (24650,512)] (by decide +kernel)
private theorem r26765 : OptReplay.Span certDb 26765 26766 :=
  OptReplay.advanceRup certDb 26765 [(462,277), (3859,317), (3858,325), (7501,446), (14093,406), (134,512)] (by decide +kernel)
private theorem r26766 : OptReplay.Span certDb 26766 26767 :=
  OptReplay.advanceRup certDb 26766 [(396,381), (7453,390), (23513,301), (7495,316), (24438,277), (3924,293), (14093,406), (7483,422), (2251,512)] (by decide +kernel)
private theorem r26767 : OptReplay.Span certDb 26767 26768 :=
  OptReplay.advanceRup certDb 26767 [(7453,390), (26765,365), (26766,324), (3920,317), (3921,293), (7501,446), (7483,422), (23582,512)] (by decide +kernel)
private theorem r26768 : OptReplay.Span certDb 26768 26769 :=
  OptReplay.advanceRup certDb 26768 [(2240,415), (26086,512)] (by decide +kernel)
private theorem r26769 : OptReplay.Span certDb 26769 26770 :=
  OptReplay.advanceRup certDb 26769 [(1778,415), (72,407), (79,439), (26768,447), (7549,512)] (by decide +kernel)
private theorem r26770 : OptReplay.Span certDb 26770 26771 :=
  OptReplay.advanceRup certDb 26770 [(21284,509), (24256,443), (25186,426), (99,491), (1998,411), (19397,396), (8888,428), (18281,413), (22136,512)] (by decide +kernel)
private theorem r26771 : OptReplay.Span certDb 26771 26772 :=
  OptReplay.advanceRup certDb 26771 [(26533,477), (1908,389), (24099,512)] (by decide +kernel)
private theorem r26772 : OptReplay.Span certDb 26772 26773 :=
  OptReplay.advanceRup certDb 26772 [(85,493), (1901,397), (26771,429), (7563,444), (23392,476), (1891,512)] (by decide +kernel)
private theorem r26773 : OptReplay.Span certDb 26773 26774 :=
  OptReplay.advanceRup certDb 26773 [(22582,466), (22567,418), (2602,512)] (by decide +kernel)
private theorem r26774 : OptReplay.Span certDb 26774 26775 :=
  OptReplay.advanceRup certDb 26774 [(1242,426), (26773,477), (23392,396), (98,405), (21492,453), (1233,402), (23613,421), (7555,444), (24905,388), (1957,437), (1942,469), (18158,512)] (by decide +kernel)
private theorem r26775 : OptReplay.Span certDb 26775 26776 :=
  OptReplay.advanceRup certDb 26775 [(22136,412), (290,512)] (by decide +kernel)
private theorem r26776 : OptReplay.Span certDb 26776 26777 :=
  OptReplay.advanceRup certDb 26776 [(6596,115), (1263,500), (6838,3), (1065,123), (19885,99), (7270,26), (1208,51), (6837,11), (6819,75), (1163,91), (26675,19), (26772,485), (1257,482), (26774,428), (26533,477), (26194,493), (1949,405), (1233,402), (26775,397), (23475,436), (1964,389), (23455,512)] (by decide +kernel)
private theorem r26777 : OptReplay.Span certDb 26777 26778 :=
  OptReplay.advanceRup certDb 26777 [(6596,115), (1263,500), (6838,3), (1065,123), (19885,99), (7270,26), (1208,51), (1163,91), (26776,508), (20,477), (19,485), (21,469), (24839,429), (1401,437), (1254,474), (22407,466), (1242,426), (21820,402), (8893,418), (2942,512)] (by decide +kernel)
private theorem r26778 : OptReplay.Span certDb 26778 26779 :=
  OptReplay.advanceRup certDb 26778 [(20,477), (19,485), (1401,437), (1254,474), (1257,482), (18454,512)] (by decide +kernel)
private theorem r26779 : OptReplay.Span certDb 26779 26780 :=
  OptReplay.advanceRup certDb 26779 [(1242,426), (26778,509), (26772,485), (24164,421), (7534,412), (7532,396), (290,512)] (by decide +kernel)
private theorem r26780 : OptReplay.Span certDb 26780 26781 :=
  OptReplay.advanceRup certDb 26780 [(6596,115), (1263,500), (6838,3), (1065,123), (19885,99), (7270,26), (1208,51), (6837,11), (1163,91), (26675,19), (26777,458), (24852,389), (26779,428), (26533,477), (26194,493), (1254,474), (17155,512)] (by decide +kernel)
private theorem r26781 : OptReplay.Span certDb 26781 26782 :=
  OptReplay.advanceRup certDb 26781 [(1263,500), (1257,482), (7568,452), (7534,412), (2593,419), (26551,397), (8893,436), (17154,404), (342,512)] (by decide +kernel)
private theorem r26782 : OptReplay.Span certDb 26782 26783 :=
  OptReplay.advanceRup certDb 26782 [(1907,397), (7543,412), (17154,404), (1909,512)] (by decide +kernel)
private theorem r26783 : OptReplay.Span certDb 26783 26784 :=
  OptReplay.advanceRup certDb 26783 [(1263,500), (26782,485), (1257,482), (26781,508), (2593,419), (1413,437), (8893,512)] (by decide +kernel)
private theorem r26784 : OptReplay.Span certDb 26784 26785 :=
  OptReplay.advanceRup certDb 26784 [(6838,3), (1065,123), (19885,99), (7270,26), (6596,115), (6819,75), (1248,458), (24852,389), (1263,500), (1208,51), (1163,91), (7329,82), (6837,11), (26675,19), (1254,474), (26563,491), (231,395), (7540,402), (19967,467), (26783,492), (85,485), (1883,437), (1257,482), (18454,427), (16993,512)] (by decide +kernel)
private theorem r26785 : OptReplay.Span certDb 26785 26786 :=
  OptReplay.advanceRup certDb 26785 [(277,449), (7502,320), (4156,265), (7460,392), (169,489), (1724,505), (2977,425), (7559,512)] (by decide +kernel)
private theorem r26786 : OptReplay.Span certDb 26786 26787 :=
  OptReplay.advanceRup certDb 26786 [(497,305), (494,345), (25137,289), (7471,272), (7480,320), (657,512)] (by decide +kernel)
private theorem r26787 : OptReplay.Span certDb 26787 26788 :=
  OptReplay.advanceRup certDb 26787 [(210,479), (7537,486), (7573,502), (1792,512)] (by decide +kernel)
private theorem r26788 : OptReplay.Span certDb 26788 26789 :=
  OptReplay.advanceRup certDb 26788 [(4156,313), (4149,329), (4108,353), (1244,56), (1247,72), (1256,96), (19054,512)] (by decide +kernel)
private theorem r26789 : OptReplay.Span certDb 26789 26790 :=
  OptReplay.advanceRup certDb 26789 [(277,401), (2961,393), (7538,512)] (by decide +kernel)
private theorem r26790 : OptReplay.Span certDb 26790 26791 :=
  OptReplay.advanceRup certDb 26790 [(491,361), (502,273), (736,297), (742,257), (499,305), (18171,337), (24840,329), (7489,512)] (by decide +kernel)
private theorem r26791 : OptReplay.Span certDb 26791 26792 :=
  OptReplay.advanceRup certDb 26791 [(22457,486), (170,512)] (by decide +kernel)
private theorem r26792 : OptReplay.Span certDb 26792 26793 :=
  OptReplay.advanceRup certDb 26792 [(302,407), (299,447), (23587,439), (19450,503), (7549,414), (7544,398), (365,512)] (by decide +kernel)
private theorem r26793 : OptReplay.Span certDb 26793 26794 :=
  OptReplay.advanceRup certDb 26793 [(9999,41), (10006,1), (24993,9), (10001,33), (7264,512)] (by decide +kernel)
private theorem r26794 : OptReplay.Span certDb 26794 26795 :=
  OptReplay.advanceRup certDb 26794 [(657,273), (4077,361), (8879,512)] (by decide +kernel)
private theorem r26795 : OptReplay.Span certDb 26795 26796 :=
  OptReplay.advanceRup certDb 26795 [(12118,1), (11702,97), (20225,25), (23998,121), (7266,512)] (by decide +kernel)
private theorem r26796 : OptReplay.Span certDb 26796 26797 :=
  OptReplay.advanceRup certDb 26796 [(742,257), (7502,320), (5054,337), (7510,464), (21387,400), (121,512)] (by decide +kernel)
private theorem r26797 : OptReplay.Span certDb 26797 26798 :=
  OptReplay.advanceRup certDb 26797 [(642,309), (7484,292), (4993,317), (4803,349), (5001,301), (1244,56), (1253,88), (1241,40), (22534,512)] (by decide +kernel)
private theorem r26798 : OptReplay.Span certDb 26798 26799 :=
  OptReplay.advanceRup certDb 26798 [(21959,49), (18288,17), (11641,57), (23279,25), (7285,512)] (by decide +kernel)
private theorem r26799 : OptReplay.Span certDb 26799 26800 :=
  OptReplay.advanceRup certDb 26799 [(18288,17), (1232,276), (26797,341), (21959,49), (7514,380), (1253,88), (26798,41), (1241,300), (17347,317), (22911,285), (3472,309), (1244,56), (8884,24), (20224,512)] (by decide +kernel)
private theorem r26800 : OptReplay.Span certDb 26800 26801 :=
  OptReplay.advanceRup certDb 26800 [(20247,293), (7484,308), (5299,261), (722,285), (3429,381), (7456,512)] (by decide +kernel)
private theorem r26801 : OptReplay.Span certDb 26801 26802 :=
  OptReplay.advanceRup certDb 26801 [(1256,96), (18288,17), (1232,276), (26799,348), (26800,301), (1241,40), (18300,317), (25613,57), (1244,512)] (by decide +kernel)
private theorem r26802 : OptReplay.Span certDb 26802 26803 :=
  OptReplay.advanceRup certDb 26802 [(21383,402), (7553,450), (22749,395), (23492,459), (7541,512)] (by decide +kernel)
private theorem r26803 : OptReplay.Span certDb 26803 26804 :=
  OptReplay.advanceRup certDb 26803 [(17188,291), (649,323), (5024,315), (7482,512)] (by decide +kernel)
private theorem r26804 : OptReplay.Span certDb 26804 26805 :=
  OptReplay.advanceRup certDb 26804 [(4161,369), (444,377), (7511,512)] (by decide +kernel)
private theorem r26805 : OptReplay.Span certDb 26805 26806 :=
  OptReplay.advanceRup certDb 26805 [(23523,381), (20276,269), (18300,317), (7495,364), (4260,293), (4281,261), (7454,512)] (by decide +kernel)
private theorem r26806 : OptReplay.Span certDb 26806 26807 :=
  OptReplay.advanceRup certDb 26806 [(1217,47), (7163,79), (7249,55), (7308,512)] (by decide +kernel)
private theorem r26807 : OptReplay.Span certDb 26807 26808 :=
  OptReplay.advanceRup certDb 26807 [(188,451), (2608,443), (14110,512)] (by decide +kernel)
private theorem r26808 : OptReplay.Span certDb 26808 26809 :=
  OptReplay.advanceRup certDb 26808 [(23492,451), (2016,499), (26807,483), (14110,442), (21384,418), (234,512)] (by decide +kernel)
private theorem r26809 : OptReplay.Span certDb 26809 26810 :=
  OptReplay.advanceRup certDb 26809 [(26730,491), (23491,499), (231,395), (234,419), (7540,402), (21384,482), (2608,512)] (by decide +kernel)
private theorem r26810 : OptReplay.Span certDb 26810 26811 :=
  OptReplay.advanceRup certDb 26810 [(18280,302), (17729,286), (3336,512)] (by decide +kernel)
private theorem r26811 : OptReplay.Span certDb 26811 26812 :=
  OptReplay.advanceRup certDb 26811 [(26607,491), (24256,499), (2803,395), (7540,512)] (by decide +kernel)
private theorem r26812 : OptReplay.Span certDb 26812 26813 :=
  OptReplay.advanceRup certDb 26812 [(115,433), (2095,441), (2096,401), (7546,512)] (by decide +kernel)
private theorem r26813 : OptReplay.Span certDb 26813 26814 :=
  OptReplay.advanceRup certDb 26813 [(1059,31), (26558,512)] (by decide +kernel)
private theorem r26814 : OptReplay.Span certDb 26814 26815 :=
  OptReplay.advanceRup certDb 26814 [(2989,423), (20201,471), (20317,512)] (by decide +kernel)
private theorem r26815 : OptReplay.Span certDb 26815 26816 :=
  OptReplay.advanceRup certDb 26815 [(17188,291), (26803,339), (24877,275), (23914,512)] (by decide +kernel)
private theorem r26816 : OptReplay.Span certDb 26816 26817 :=
  OptReplay.advanceRup certDb 26816 [(22399,507), (7470,274), (7524,378), (3564,512)] (by decide +kernel)
private theorem r26817 : OptReplay.Span certDb 26817 26818 :=
  OptReplay.advanceRup certDb 26817 [(3564,379), (4869,323), (7524,506), (7502,450), (23485,512)] (by decide +kernel)
private theorem r26818 : OptReplay.Span certDb 26818 26819 :=
  OptReplay.advanceRup certDb 26818 [(3496,379), (4053,323), (7524,506), (7502,450), (23485,512)] (by decide +kernel)
private theorem r26819 : OptReplay.Span certDb 26819 26820 :=
  OptReplay.advanceRup certDb 26819 [(523,269), (23515,373), (8879,512)] (by decide +kernel)
private theorem r26820 : OptReplay.Span certDb 26820 26821 :=
  OptReplay.advanceRup certDb 26820 [(575,305), (574,321), (540,265), (539,297), (489,369), (24288,257), (7447,288), (7448,336), (4701,512)] (by decide +kernel)
private theorem r26821 : OptReplay.Span certDb 26821 26822 :=
  OptReplay.advanceRup certDb 26821 [(1259,364), (20271,512)] (by decide +kernel)
private theorem r26822 : OptReplay.Span certDb 26822 26823 :=
  OptReplay.advanceRup certDb 26822 [(463,269), (1247,328), (7467,348), (24277,297), (3855,301), (1241,512)] (by decide +kernel)
private theorem r26823 : OptReplay.Span certDb 26823 26824 :=
  OptReplay.advanceRup certDb 26823 [(25311,499), (332,403), (25320,490), (7470,274), (23512,466), (690,323), (25946,451), (7502,512)] (by decide +kernel)
private theorem r26824 : OptReplay.Span certDb 26824 26825 :=
  OptReplay.advanceRup certDb 26824 [(438,337), (431,369), (25612,257), (7448,512)] (by decide +kernel)
private theorem r26825 : OptReplay.Span certDb 26825 26826 :=
  OptReplay.advanceRup certDb 26825 [(22389,458), (23580,490), (2382,512)] (by decide +kernel)
private theorem r26826 : OptReplay.Span certDb 26826 26827 :=
  OptReplay.advanceRup certDb 26826 [(25347,257), (4725,321), (7448,512)] (by decide +kernel)
private theorem r26827 : OptReplay.Span certDb 26827 26828 :=
  OptReplay.advanceRup certDb 26827 [(3885,285), (469,309), (396,381), (20199,365), (3924,317), (24710,512)] (by decide +kernel)
private theorem r26828 : OptReplay.Span certDb 26828 26829 :=
  OptReplay.advanceRup certDb 26828 [(424,339), (23561,512)] (by decide +kernel)
private theorem r26829 : OptReplay.Span certDb 26829 26830 :=
  OptReplay.advanceRup certDb 26829 [(1250,340), (3884,301), (3882,333), (3886,261), (26827,293), (1247,72), (7454,268), (463,365), (26294,316), (3895,277), (1232,16), (24737,512)] (by decide +kernel)
private theorem r26830 : OptReplay.Span certDb 26830 26831 :=
  OptReplay.advanceRup certDb 26830 [(1250,340), (396,381), (1235,24), (26829,357), (1256,96), (7456,260), (644,277), (640,325), (3861,365), (1232,16), (23513,301), (1241,40), (24728,65), (8899,104), (17755,121), (12607,89), (7327,512)] (by decide +kernel)
private theorem r26831 : OptReplay.Span certDb 26831 26832 :=
  OptReplay.advanceRup certDb 26831 [(3918,333), (1247,72), (3885,357), (25245,349), (24736,25), (25577,512)] (by decide +kernel)
private theorem r26832 : OptReplay.Span certDb 26832 26833 :=
  OptReplay.advanceRup certDb 26832 [(3918,333), (26831,364), (3856,349), (462,277), (25577,24), (1232,16), (24656,512)] (by decide +kernel)
private theorem r26833 : OptReplay.Span certDb 26833 26834 :=
  OptReplay.advanceRup certDb 26833 [(1250,340), (1262,372), (396,381), (26832,285), (1235,24), (26830,33), (26829,357), (1238,292), (7456,260), (3928,512)] (by decide +kernel)
private theorem r26834 : OptReplay.Span certDb 26834 26835 :=
  OptReplay.advanceRup certDb 26834 [(24333,349), (3917,333), (473,269), (7467,512)] (by decide +kernel)
private theorem r26835 : OptReplay.Span certDb 26835 26836 :=
  OptReplay.advanceRup certDb 26835 [(463,269), (3860,301), (3861,261), (7454,512)] (by decide +kernel)
private theorem r26836 : OptReplay.Span certDb 26836 26837 :=
  OptReplay.advanceRup certDb 26836 [(1235,24), (26834,293), (1238,32), (26835,365), (24713,332), (25857,316), (3882,357), (24714,97), (1256,512)] (by decide +kernel)
private theorem r26837 : OptReplay.Span certDb 26837 26838 :=
  OptReplay.advanceRup certDb 26837 [(1235,24), (26836,373), (24671,365), (24680,97), (636,325), (24678,356), (4582,277), (557,309), (4583,261), (3401,381), (1232,16), (7474,316), (24694,73), (4592,301), (1241,40), (23987,121), (8875,0), (11615,105), (12395,65), (7318,512)] (by decide +kernel)
private theorem r26838 : OptReplay.Span certDb 26838 26839 :=
  OptReplay.advanceRup certDb 26838 [(1235,24), (26836,373), (24671,365), (1247,72), (24703,357), (7506,324), (25602,317), (25607,57), (1244,512)] (by decide +kernel)
private theorem r26839 : OptReplay.Span certDb 26839 26840 :=
  OptReplay.advanceRup certDb 26839 [(1235,24), (26836,373), (24671,365), (26838,332), (24678,356), (26837,33), (4581,293), (1238,512)] (by decide +kernel)
private theorem r26840 : OptReplay.Span certDb 26840 26841 :=
  OptReplay.advanceRup certDb 26840 [(23518,364), (24998,292), (24671,25), (4581,357), (5130,301), (25559,512)] (by decide +kernel)
private theorem r26841 : OptReplay.Span certDb 26841 26842 :=
  OptReplay.advanceRup certDb 26841 [(7484,292), (24776,300), (7506,324), (4986,512)] (by decide +kernel)
private theorem r26842 : OptReplay.Span certDb 26842 26843 :=
  OptReplay.advanceRup certDb 26842 [(20450,65), (22548,105), (8899,512)] (by decide +kernel)
private theorem r26843 : OptReplay.Span certDb 26843 26844 :=
  OptReplay.advanceRup certDb 26843 [(12317,1), (24000,121), (7266,512)] (by decide +kernel)
private theorem r26844 : OptReplay.Span certDb 26844 26845 :=
  OptReplay.advanceRup certDb 26844 [(26840,333), (1247,72), (25596,25), (25587,349), (25590,365), (17431,309), (26841,356), (4589,301), (17142,316), (4591,277), (564,261), (4586,325), (1241,40), (25157,268), (4613,293), (1232,16), (3449,381), (1238,32), (26842,97), (26843,65), (8899,104), (23994,121), (21779,1), (8875,512)] (by decide +kernel)
private theorem r26845 : OptReplay.Span certDb 26845 26846 :=
  OptReplay.advanceRup certDb 26845 [(1250,340), (26833,112), (26839,284), (26832,373), (26844,512)] (by decide +kernel)
private theorem r26846 : OptReplay.Span certDb 26846 26847 :=
  OptReplay.advanceRup certDb 26846 [(26844,341), (25596,25), (25587,349), (7514,380), (22911,301), (25559,356), (7494,308), (562,512)] (by decide +kernel)
private theorem r26847 : OptReplay.Span certDb 26847 26848 :=
  OptReplay.advanceRup certDb 26847 [(26844,341), (26846,332), (670,269), (25000,365), (24189,349), (7466,276), (24673,25), (23627,357), (24759,512)] (by decide +kernel)
private theorem r26848 : OptReplay.Span certDb 26848 26849 :=
  OptReplay.advanceRup certDb 26848 [(3940,277), (3939,293), (1232,16), (1238,32), (18288,97), (1256,356), (23519,260), (564,512)] (by decide +kernel)
private theorem r26849 : OptReplay.Span certDb 26849 26850 :=
  OptReplay.advanceRup certDb 26849 [(18951,261), (3880,349), (25573,512)] (by decide +kernel)
private theorem r26850 : OptReplay.Span certDb 26850 26851 :=
  OptReplay.advanceRup certDb 26850 [(26847,372), (26848,333), (1247,72), (26849,357), (1256,96), (25575,301), (1241,40), (24776,24), (23241,512)] (by decide +kernel)
private theorem r26851 : OptReplay.Span certDb 26851 26852 :=
  OptReplay.advanceRup certDb 26851 [(26850,113), (1262,372), (1247,72), (26849,357), (1256,96), (25575,301), (1241,40), (24776,24), (24765,88), (25346,512)] (by decide +kernel)
private theorem r26852 : OptReplay.Span certDb 26852 26853 :=
  OptReplay.advanceRup certDb 26852 [(3939,293), (3349,381), (670,269), (3864,365), (24762,57), (1244,316), (5120,301), (5105,325), (1241,40), (7454,260), (24763,89), (24793,8), (12742,105), (13542,65), (8899,512)] (by decide +kernel)
private theorem r26853 : OptReplay.Span certDb 26853 26854 :=
  OptReplay.advanceRup certDb 26853 [(26852,97), (1256,356), (23519,260), (564,512)] (by decide +kernel)
private theorem r26854 : OptReplay.Span certDb 26854 26855 :=
  OptReplay.advanceRup certDb 26854 [(26845,80), (26850,113), (1262,372), (26832,341), (26851,332), (3940,277), (3939,293), (1232,16), (1238,32), (26853,512)] (by decide +kernel)
private theorem r26855 : OptReplay.Span certDb 26855 26856 :=
  OptReplay.advanceRup certDb 26855 [(3877,349), (3887,301), (3889,269), (1241,40), (25529,89), (8878,8), (13183,105), (24722,97), (13860,73), (13893,65), (7318,512)] (by decide +kernel)
private theorem r26856 : OptReplay.Span certDb 26856 26857 :=
  OptReplay.advanceRup certDb 26856 [(7454,260), (8878,348), (3907,325), (23849,365), (8899,512)] (by decide +kernel)
private theorem r26857 : OptReplay.Span certDb 26857 26858 :=
  OptReplay.advanceRup certDb 26857 [(26855,357), (1256,96), (1241,40), (25529,89), (18299,57), (12739,105), (13583,9), (13540,65), (1244,316), (26856,268), (3942,325), (463,365), (8899,512)] (by decide +kernel)
private theorem r26858 : OptReplay.Span certDb 26858 26859 :=
  OptReplay.advanceRup certDb 26858 [(25529,89), (13583,9), (8878,512)] (by decide +kernel)
private theorem r26859 : OptReplay.Span certDb 26859 26860 :=
  OptReplay.advanceRup certDb 26859 [(26858,41), (24725,89), (8878,8), (10511,121), (12745,105), (13571,57), (7304,512)] (by decide +kernel)
private theorem r26860 : OptReplay.Span certDb 26860 26861 :=
  OptReplay.advanceRup certDb 26860 [(3903,349), (669,269), (26859,512)] (by decide +kernel)
private theorem r26861 : OptReplay.Span certDb 26861 26862 :=
  OptReplay.advanceRup certDb 26861 [(26855,357), (1256,96), (26860,301), (1241,40), (26857,292), (25529,89), (13583,9), (22755,512)] (by decide +kernel)
private theorem r26862 : OptReplay.Span certDb 26862 26863 :=
  OptReplay.advanceRup certDb 26862 [(26861,17), (1232,276), (462,365), (3904,349), (3888,357), (3934,325), (3938,301), (24730,341), (1256,96), (1241,40), (23283,89), (24731,316), (23586,269), (8878,8), (12740,105), (13541,65), (8899,512)] (by decide +kernel)
private theorem r26863 : OptReplay.Span certDb 26863 26864 :=
  OptReplay.advanceRup certDb 26863 [(3933,325), (3863,365), (3904,349), (3888,357), (3950,317), (1256,96), (24731,512)] (by decide +kernel)
private theorem r26864 : OptReplay.Span certDb 26864 26865 :=
  OptReplay.advanceRup certDb 26864 [(1235,24), (26862,33), (1238,292), (3937,301), (3863,365), (3933,325), (471,309), (1241,40), (26863,277), (1232,16), (7474,316), (26722,105), (4593,357), (8899,64), (1256,96), (13274,89), (13543,9), (22755,512)] (by decide +kernel)
private theorem r26865 : OptReplay.Span certDb 26865 26866 :=
  OptReplay.advanceRup certDb 26865 [(1235,24), (473,269), (471,309), (26834,341), (7467,348), (7494,300), (25583,364), (3855,512)] (by decide +kernel)
private theorem r26866 : OptReplay.Span certDb 26866 26867 :=
  OptReplay.advanceRup certDb 26866 [(23615,325), (23515,512)] (by decide +kernel)
private theorem r26867 : OptReplay.Span certDb 26867 26868 :=
  OptReplay.advanceRup certDb 26867 [(1247,72), (1235,24), (26866,365), (25583,349), (24736,356), (7467,268), (3884,341), (20178,512)] (by decide +kernel)
private theorem r26868 : OptReplay.Span certDb 26868 26869 :=
  OptReplay.advanceRup certDb 26868 [(26867,301), (1241,40), (26865,293), (1238,32), (1247,72), (1235,24), (25583,349), (24736,356), (7467,268), (18951,261), (20178,340), (26294,316), (3358,381), (3895,277), (1232,16), (25343,121), (13861,1), (8875,512)] (by decide +kernel)
private theorem r26869 : OptReplay.Span certDb 26869 26870 :=
  OptReplay.advanceRup certDb 26869 [(26854,285), (1235,24), (26845,80), (26864,333), (26868,364), (462,277), (24657,17), (1232,512)] (by decide +kernel)
private theorem r26870 : OptReplay.Span certDb 26870 26871 :=
  OptReplay.advanceRup certDb 26870 [(1235,24), (24671,365), (25602,317), (25606,57), (1244,512)] (by decide +kernel)
private theorem r26871 : OptReplay.Span certDb 26871 26872 :=
  OptReplay.advanceRup certDb 26871 [(4599,261), (1244,56), (26805,300), (4571,293), (3396,381), (24691,73), (1238,32), (24681,120), (9039,105), (9555,65), (17363,512)] (by decide +kernel)
private theorem r26872 : OptReplay.Span certDb 26872 26873 :=
  OptReplay.advanceRup certDb 26872 [(26839,341), (26870,332), (1235,24), (24671,365), (24678,356), (557,309), (1244,56), (7474,276), (4598,269), (26871,349), (7514,380), (3407,301), (1241,40), (23308,89), (23209,9), (8878,512)] (by decide +kernel)
private theorem r26873 : OptReplay.Span certDb 26873 26874 :=
  OptReplay.advanceRup certDb 26873 [(26845,80), (26854,285), (1235,24), (26869,373), (1262,112), (24671,365), (26839,341), (26870,332), (24678,356), (26872,316), (3406,381), (17675,349), (7514,512)] (by decide +kernel)
private theorem r26874 : OptReplay.Span certDb 26874 26875 :=
  OptReplay.advanceRup certDb 26874 [(22418,505), (19358,496), (7528,384), (2150,512)] (by decide +kernel)
private theorem r26875 : OptReplay.Span certDb 26875 26876 :=
  OptReplay.advanceRup certDb 26875 [(632,311), (4969,287), (4970,279), (7475,512)] (by decide +kernel)
private theorem r26876 : OptReplay.Span certDb 26876 26877 :=
  OptReplay.advanceRup certDb 26876 [(23567,358), (3812,327), (454,351), (451,295), (7487,512)] (by decide +kernel)
private theorem r26877 : OptReplay.Span certDb 26877 26878 :=
  OptReplay.advanceRup certDb 26877 [(22665,107), (1260,492), (87,397), (25714,461), (20274,421), (1248,74), (1239,34), (6666,27), (23374,476), (1236,412), (1868,512)] (by decide +kernel)
private theorem r26878 : OptReplay.Span certDb 26878 26879 :=
  OptReplay.advanceRup certDb 26878 [(186,421), (368,413), (24115,27), (1236,512)] (by decide +kernel)
private theorem r26879 : OptReplay.Span certDb 26879 26880 :=
  OptReplay.advanceRup certDb 26879 [(1238,292), (17136,317), (1244,312), (8896,344), (621,512)] (by decide +kernel)
private theorem r26880 : OptReplay.Span certDb 26880 26881 :=
  OptReplay.advanceRup certDb 26880 [(574,353), (676,305), (5176,289), (7479,512)] (by decide +kernel)
private theorem r26881 : OptReplay.Span certDb 26881 26882 :=
  OptReplay.advanceRup certDb 26881 [(7488,298), (21386,290), (723,512)] (by decide +kernel)
private theorem r26882 : OptReplay.Span certDb 26882 26883 :=
  OptReplay.advanceRup certDb 26882 [(7460,394), (26881,426), (23489,411), (7476,282), (724,275), (7463,362), (21387,466), (3523,379), (2789,475), (14128,338), (7516,346), (4847,512)] (by decide +kernel)
private theorem r26883 : OptReplay.Span certDb 26883 26884 :=
  OptReplay.advanceRup certDb 26883 [(24184,507), (23489,411), (21382,482), (7476,282), (2339,491), (4422,363), (7520,512)] (by decide +kernel)
private theorem r26884 : OptReplay.Span certDb 26884 26885 :=
  OptReplay.advanceRup certDb 26884 [(26883,427), (7488,298), (4883,347), (26553,378), (7516,474), (417,363), (2358,491), (7520,512)] (by decide +kernel)
private theorem r26885 : OptReplay.Span certDb 26885 26886 :=
  OptReplay.advanceRup certDb 26885 [(22749,451), (26884,467), (21381,402), (7510,338), (158,491), (4391,363), (7520,512)] (by decide +kernel)
private theorem r26886 : OptReplay.Span certDb 26886 26887 :=
  OptReplay.advanceRup certDb 26886 [(650,299), (4848,347), (5032,283), (7488,426), (7516,474), (7476,410), (2365,512)] (by decide +kernel)
private theorem r26887 : OptReplay.Span certDb 26887 26888 :=
  OptReplay.advanceRup certDb 26887 [(574,353), (538,361), (658,257), (24080,312), (3699,377), (7449,512)] (by decide +kernel)
private theorem r26888 : OptReplay.Span certDb 26888 26889 :=
  OptReplay.advanceRup certDb 26888 [(4391,363), (26886,491), (7520,512)] (by decide +kernel)
private theorem r26889 : OptReplay.Span certDb 26889 26890 :=
  OptReplay.advanceRup certDb 26889 [(2356,475), (2375,403), (7516,346), (26816,512)] (by decide +kernel)
private theorem r26890 : OptReplay.Span certDb 26890 26891 :=
  OptReplay.advanceRup certDb 26890 [(21868,507), (23444,297), (574,353), (618,345), (7449,256), (7524,378), (26490,273), (26889,427), (21380,418), (7488,298), (18457,512)] (by decide +kernel)
private theorem r26891 : OptReplay.Span certDb 26891 26892 :=
  OptReplay.advanceRup certDb 26891 [(115,433), (2102,425), (19137,440), (2086,473), (5306,275), (4883,347), (25221,498), (7516,474), (103,512)] (by decide +kernel)
private theorem r26892 : OptReplay.Span certDb 26892 26893 :=
  OptReplay.advanceRup certDb 26892 [(538,361), (618,345), (23444,297), (2102,425), (115,433), (21379,306), (204,409), (2086,473), (2091,465), (24151,489), (26887,337), (26885,395), (26888,339), (7510,466), (19137,440), (2105,401), (54,505), (7520,490), (26890,376), (3616,369), (26666,288), (5177,265), (26891,299), (7488,426), (26206,499), (2356,475), (25221,274), (7516,346), (4886,512)] (by decide +kernel)
private theorem r26893 : OptReplay.Span certDb 26893 26894 :=
  OptReplay.advanceRup certDb 26893 [(7476,410), (2943,403), (2937,443), (21408,512)] (by decide +kernel)
private theorem r26894 : OptReplay.Span certDb 26894 26895 :=
  OptReplay.advanceRup certDb 26894 [(26553,378), (417,512)] (by decide +kernel)
private theorem r26895 : OptReplay.Span certDb 26895 26896 :=
  OptReplay.advanceRup certDb 26895 [(24151,489), (2091,465), (2105,401), (2102,425), (2086,473), (204,409), (115,433), (21379,306), (26887,337), (23444,297), (618,345), (538,361), (26888,339), (7510,466), (26892,362), (4422,283), (4412,315), (535,275), (7476,410), (26894,299), (7488,426), (2943,403), (26893,312), (7470,272), (692,512)] (by decide +kernel)
private theorem r26896 : OptReplay.Span certDb 26896 26897 :=
  OptReplay.advanceRup certDb 26896 [(26206,499), (618,345), (5180,265), (4148,369), (7460,394), (23489,411), (2789,475), (7476,282), (14128,378), (3523,512)] (by decide +kernel)
private theorem r26897 : OptReplay.Span certDb 26897 26898 :=
  OptReplay.advanceRup certDb 26897 [(7471,312), (7470,402), (5170,265), (2945,395), (7460,512)] (by decide +kernel)
private theorem r26898 : OptReplay.Span certDb 26898 26899 :=
  OptReplay.advanceRup certDb 26898 [(26206,499), (26887,337), (23444,297), (618,345), (5180,265), (4148,369), (26490,257), (26896,338), (483,371), (4386,323), (26882,512)] (by decide +kernel)
private theorem r26899 : OptReplay.Span certDb 26899 26900 :=
  OptReplay.advanceRup certDb 26899 [(21868,507), (26898,273), (7471,312), (26897,274), (3714,377), (3524,379), (7524,512)] (by decide +kernel)
private theorem r26900 : OptReplay.Span certDb 26900 26901 :=
  OptReplay.advanceRup certDb 26900 [(7510,338), (651,275), (3513,379), (4386,323), (21387,256), (3717,377), (5181,265), (7524,506), (7460,394), (24184,512)] (by decide +kernel)
private theorem r26901 : OptReplay.Span certDb 26901 26902 :=
  OptReplay.advanceRup certDb 26901 [(26887,337), (23444,297), (26900,466), (21868,507), (26899,427), (7488,298), (26881,256), (417,379), (3717,377), (7524,512)] (by decide +kernel)
private theorem r26902 : OptReplay.Span certDb 26902 26903 :=
  OptReplay.advanceRup certDb 26902 [(26887,337), (23444,297), (618,345), (7488,298), (26881,256), (723,291), (650,339), (693,289), (26490,273), (3717,377), (7478,418), (7510,466), (18457,379), (21868,507), (7524,512)] (by decide +kernel)
private theorem r26903 : OptReplay.Span certDb 26903 26904 :=
  OptReplay.advanceRup certDb 26903 [(26887,337), (23444,297), (21868,507), (2339,483), (21382,410), (23489,395), (7460,264), (26890,376), (4149,369), (5177,289), (26666,512)] (by decide +kernel)
private theorem r26904 : OptReplay.Span certDb 26904 26905 :=
  OptReplay.advanceRup certDb 26904 [(115,433), (21379,306), (54,505), (116,417), (26887,337), (538,361), (2106,393), (204,409), (200,449), (2086,473), (2102,425), (2105,401), (2091,465), (24151,489), (26895,267), (26901,363), (7520,490), (26902,426), (26903,467), (7510,338), (483,371), (651,275), (7463,512)] (by decide +kernel)
private theorem r26905 : OptReplay.Span certDb 26905 26906 :=
  OptReplay.advanceRup certDb 26905 [(483,371), (651,275), (7463,512)] (by decide +kernel)
private theorem r26906 : OptReplay.Span certDb 26906 26907 :=
  OptReplay.advanceRup certDb 26906 [(25167,317), (520,325), (8896,512)] (by decide +kernel)
private theorem r26907 : OptReplay.Span certDb 26907 26908 :=
  OptReplay.advanceRup certDb 26907 [(23312,41), (18288,33), (25234,512)] (by decide +kernel)
private theorem r26908 : OptReplay.Span certDb 26908 26909 :=
  OptReplay.advanceRup certDb 26908 [(26907,81), (1250,340), (1238,292), (7295,88), (22556,333), (23935,121), (7304,40), (23314,73), (11755,49), (18170,317), (8890,308), (8896,324), (4301,512)] (by decide +kernel)
private theorem r26909 : OptReplay.Span certDb 26909 26910 :=
  OptReplay.advanceRup certDb 26909 [(26906,277), (1232,16), (26907,81), (1250,340), (26908,32), (23304,73), (19926,49), (7303,40), (20225,89), (1253,348), (595,325), (4283,317), (8896,512)] (by decide +kernel)
private theorem r26910 : OptReplay.Span certDb 26910 26911 :=
  OptReplay.advanceRup certDb 26910 [(24419,81), (24345,121), (23951,89), (1250,340), (1253,348), (4284,301), (1241,40), (25613,33), (11977,1), (1238,292), (24769,285), (24333,512)] (by decide +kernel)
private theorem r26911 : OptReplay.Span certDb 26911 26912 :=
  OptReplay.advanceRup certDb 26911 [(1238,292), (22699,88), (4338,301), (23412,41), (1241,512)] (by decide +kernel)
private theorem r26912 : OptReplay.Span certDb 26912 26913 :=
  OptReplay.advanceRup certDb 26912 [(26887,337), (23444,297), (574,353), (618,345), (538,361), (1259,364), (26909,56), (26910,17), (1232,276), (462,373), (26911,32), (25613,41), (1241,300), (399,381), (4307,341), (7514,348), (1250,80), (26379,512)] (by decide +kernel)
private theorem r26913 : OptReplay.Span certDb 26913 26914 :=
  OptReplay.advanceRup certDb 26913 [(25223,81), (11182,49), (11143,73), (11187,41), (7303,512)] (by decide +kernel)
private theorem r26914 : OptReplay.Span certDb 26914 26915 :=
  OptReplay.advanceRup certDb 26914 [(25135,40), (11185,512)] (by decide +kernel)
private theorem r26915 : OptReplay.Span certDb 26915 26916 :=
  OptReplay.advanceRup certDb 26915 [(25223,81), (26913,1), (7265,16), (26914,512)] (by decide +kernel)
private theorem r26916 : OptReplay.Span certDb 26916 26917 :=
  OptReplay.advanceRup certDb 26916 [(22789,32), (11200,512)] (by decide +kernel)
private theorem r26917 : OptReplay.Span certDb 26917 26918 :=
  OptReplay.advanceRup certDb 26917 [(7466,268), (18476,349), (730,293), (1253,88), (1238,32), (23414,512)] (by decide +kernel)
private theorem r26918 : OptReplay.Span certDb 26918 26919 :=
  OptReplay.advanceRup certDb 26918 [(23513,324), (3926,293), (595,349), (1238,32), (1253,88), (23414,512)] (by decide +kernel)
private theorem r26919 : OptReplay.Span certDb 26919 26920 :=
  OptReplay.advanceRup certDb 26919 [(639,325), (4992,317), (8896,512)] (by decide +kernel)
private theorem r26920 : OptReplay.Span certDb 26920 26921 :=
  OptReplay.advanceRup certDb 26920 [(26915,57), (26383,81), (1250,340), (26916,41), (1241,300), (641,309), (26918,373), (26919,277), (26917,364), (521,317), (4302,325), (8896,512)] (by decide +kernel)
private theorem r26921 : OptReplay.Span certDb 26921 26922 :=
  OptReplay.advanceRup certDb 26921 [(26915,57), (1241,300), (26919,341), (25206,293), (1250,80), (1238,32), (23208,73), (21959,49), (11106,1), (8910,121), (25207,325), (8896,316), (3947,373), (22802,512)] (by decide +kernel)
private theorem r26922 : OptReplay.Span certDb 26922 26923 :=
  OptReplay.advanceRup certDb 26922 [(26887,337), (23444,297), (574,353), (618,345), (26912,104), (26915,57), (26920,17), (1232,276), (26921,40), (22886,81), (7265,0), (11201,33), (11056,89), (7295,512)] (by decide +kernel)
private theorem r26923 : OptReplay.Span certDb 26923 26924 :=
  OptReplay.advanceRup certDb 26923 [(22886,81), (26916,17), (11164,49), (11121,73), (11033,89), (11171,33), (1250,340), (1232,276), (22801,349), (1253,512)] (by decide +kernel)
private theorem r26924 : OptReplay.Span certDb 26924 26925 :=
  OptReplay.advanceRup certDb 26924 [(644,261), (642,309), (405,381), (5002,285), (5001,293), (7456,356), (1238,32), (4582,333), (11123,73), (11166,49), (8890,512)] (by decide +kernel)
private theorem r26925 : OptReplay.Span certDb 26925 26926 :=
  OptReplay.advanceRup certDb 26925 [(23132,9), (11085,1), (25209,512)] (by decide +kernel)
private theorem r26926 : OptReplay.Span certDb 26926 26927 :=
  OptReplay.advanceRup certDb 26926 [(26923,41), (1241,300), (26925,81), (1250,340), (26924,277), (1232,16), (11177,33), (24373,89), (1238,292), (1253,348), (4800,512)] (by decide +kernel)
private theorem r26927 : OptReplay.Span certDb 26927 26928 :=
  OptReplay.advanceRup certDb 26927 [(399,381), (521,317), (4284,349), (641,309), (4307,277), (7474,284), (1253,88), (1232,16), (4340,261), (23935,121), (11733,1), (8875,512)] (by decide +kernel)
private theorem r26928 : OptReplay.Span certDb 26928 26929 :=
  OptReplay.advanceRup certDb 26928 [(11728,89), (11955,1), (17678,121), (11952,33), (1253,348), (1238,292), (24333,284), (24769,512)] (by decide +kernel)
private theorem r26929 : OptReplay.Span certDb 26929 26930 :=
  OptReplay.advanceRup certDb 26929 [(26927,301), (1241,40), (26928,17), (1232,276), (4285,349), (1253,88), (11679,73), (11720,49), (26461,512)] (by decide +kernel)
private theorem r26930 : OptReplay.Span certDb 26930 26931 :=
  OptReplay.advanceRup certDb 26930 [(11821,33), (11822,17), (11635,89), (11810,57), (22728,512)] (by decide +kernel)
private theorem r26931 : OptReplay.Span certDb 26931 26932 :=
  OptReplay.advanceRup certDb 26931 [(399,381), (1250,80), (462,373), (4338,293), (4334,309), (7514,348), (1238,32), (4289,333), (21959,49), (8890,512)] (by decide +kernel)
private theorem r26932 : OptReplay.Span certDb 26932 26933 :=
  OptReplay.advanceRup certDb 26932 [(9252,121), (24014,512)] (by decide +kernel)
private theorem r26933 : OptReplay.Span certDb 26933 26934 :=
  OptReplay.advanceRup certDb 26933 [(26887,337), (23444,297), (574,353), (618,345), (538,361), (26922,64), (26926,105), (1259,364), (26929,341), (1250,80), (22702,73), (26930,41), (1241,300), (26931,277), (1232,16), (26932,512)] (by decide +kernel)
private theorem r26934 : OptReplay.Span certDb 26934 26935 :=
  OptReplay.advanceRup certDb 26934 [(1259,364), (515,325), (24961,285), (4274,293), (4271,309), (23515,373), (24985,333), (1238,32), (26710,512)] (by decide +kernel)
private theorem r26935 : OptReplay.Span certDb 26935 26936 :=
  OptReplay.advanceRup certDb 26935 [(11417,33), (24371,512)] (by decide +kernel)
private theorem r26936 : OptReplay.Span certDb 26936 26937 :=
  OptReplay.advanceRup certDb 26936 [(23344,89), (12257,33), (1253,348), (1238,292), (4260,512)] (by decide +kernel)
private theorem r26937 : OptReplay.Span certDb 26937 26938 :=
  OptReplay.advanceRup certDb 26937 [(26935,105), (1259,364), (26936,41), (1241,300), (4264,341), (26934,512)] (by decide +kernel)
private theorem r26938 : OptReplay.Span certDb 26938 26939 :=
  OptReplay.advanceRup certDb 26938 [(12230,57), (17130,121), (7304,512)] (by decide +kernel)
private theorem r26939 : OptReplay.Span certDb 26939 26940 :=
  OptReplay.advanceRup certDb 26939 [(26938,49), (8890,72), (9509,121), (12175,57), (7304,512)] (by decide +kernel)
private theorem r26940 : OptReplay.Span certDb 26940 26941 :=
  OptReplay.advanceRup certDb 26940 [(26939,40), (12185,73), (12250,49), (8890,512)] (by decide +kernel)
private theorem r26941 : OptReplay.Span certDb 26941 26942 :=
  OptReplay.advanceRup certDb 26941 [(1259,364), (4272,309), (25959,333), (4277,293), (1238,32), (26940,512)] (by decide +kernel)
private theorem r26942 : OptReplay.Span certDb 26942 26943 :=
  OptReplay.advanceRup certDb 26942 [(19927,261), (3396,381), (8875,512)] (by decide +kernel)
private theorem r26943 : OptReplay.Span certDb 26943 26944 :=
  OptReplay.advanceRup certDb 26943 [(25222,73), (11419,1), (11406,49), (11217,89), (9031,121), (11412,41), (19314,317), (1253,348), (1241,300), (26942,333), (8890,308), (4619,261), (3415,381), (8875,512)] (by decide +kernel)
private theorem r26944 : OptReplay.Span certDb 26944 26945 :=
  OptReplay.advanceRup certDb 26944 [(11404,41), (11409,9), (11410,1), (7264,512)] (by decide +kernel)
private theorem r26945 : OptReplay.Span certDb 26945 26946 :=
  OptReplay.advanceRup certDb 26945 [(1256,356), (26937,17), (1232,276), (26941,104), (25222,73), (26943,33), (1238,292), (561,309), (26944,49), (8890,332), (4595,301), (4571,349), (1241,40), (1253,88), (11215,512)] (by decide +kernel)
private theorem r26946 : OptReplay.Span certDb 26946 26947 :=
  OptReplay.advanceRup certDb 26946 [(4590,277), (4567,349), (4588,301), (1232,16), (1253,88), (1241,40), (11315,512)] (by decide +kernel)
private theorem r26947 : OptReplay.Span certDb 26947 26948 :=
  OptReplay.advanceRup certDb 26947 [(11574,17), (11576,1), (17753,121), (1232,276), (644,261), (3405,381), (8875,512)] (by decide +kernel)
private theorem r26948 : OptReplay.Span certDb 26948 26949 :=
  OptReplay.advanceRup certDb 26948 [(9068,73), (9113,49), (7303,512)] (by decide +kernel)
private theorem r26949 : OptReplay.Span certDb 26949 26950 :=
  OptReplay.advanceRup certDb 26949 [(11498,73), (11568,49), (7303,512)] (by decide +kernel)
private theorem r26950 : OptReplay.Span certDb 26950 26951 :=
  OptReplay.advanceRup certDb 26950 [(26946,293), (1238,32), (26947,41), (1241,300), (4589,285), (641,309), (405,381), (26948,121), (26949,1), (8875,260), (644,277), (4612,317), (7474,512)] (by decide +kernel)
private theorem r26951 : OptReplay.Span certDb 26951 26952 :=
  OptReplay.advanceRup certDb 26951 [(1256,356), (26945,81), (1250,340), (26950,105), (1259,364), (397,381), (4265,277), (4258,349), (4264,301), (4266,261), (1232,16), (1253,88), (1241,40), (12153,1), (9482,121), (8875,512)] (by decide +kernel)
private theorem r26952 : OptReplay.Span certDb 26952 26953 :=
  OptReplay.advanceRup certDb 26952 [(1256,356), (1259,364), (7318,72), (397,381), (4265,277), (4258,349), (4264,301), (4266,261), (1232,16), (1253,88), (1241,40), (9444,121), (12120,1), (8875,512)] (by decide +kernel)
private theorem r26953 : OptReplay.Span certDb 26953 26954 :=
  OptReplay.advanceRup certDb 26953 [(4587,309), (4569,349), (4583,333), (1253,88), (8890,48), (20436,512)] (by decide +kernel)
private theorem r26954 : OptReplay.Span certDb 26954 26955 :=
  OptReplay.advanceRup certDb 26954 [(402,349), (3404,293), (1253,88), (1238,32), (23414,512)] (by decide +kernel)
private theorem r26955 : OptReplay.Span certDb 26955 26956 :=
  OptReplay.advanceRup certDb 26955 [(1250,340), (7265,16), (22791,73), (26953,261), (26954,381), (8875,120), (9000,89), (23994,33), (9137,57), (7295,512)] (by decide +kernel)
private theorem r26956 : OptReplay.Span certDb 26956 26957 :=
  OptReplay.advanceRup certDb 26956 [(4568,285), (24333,293), (4566,309), (1238,32), (11615,17), (21779,73), (11606,49), (1232,276), (8890,332), (4582,512)] (by decide +kernel)
private theorem r26957 : OptReplay.Span certDb 26957 26958 :=
  OptReplay.advanceRup certDb 26957 [(1250,340), (26955,0), (26956,349), (1253,88), (11348,33), (11351,17), (1238,292), (1232,276), (4590,512)] (by decide +kernel)
private theorem r26958 : OptReplay.Span certDb 26958 26959 :=
  OptReplay.advanceRup certDb 26958 [(641,309), (26445,57), (22769,89), (26919,277), (1253,348), (18476,512)] (by decide +kernel)
private theorem r26959 : OptReplay.Span certDb 26959 26960 :=
  OptReplay.advanceRup certDb 26959 [(26951,65), (1256,356), (1250,340), (26952,104), (26957,41), (1241,300), (4588,293), (4264,365), (641,309), (3884,373), (1238,32), (26958,1), (7265,16), (26447,57), (26917,276), (26919,512)] (by decide +kernel)
private theorem r26960 : OptReplay.Span certDb 26960 26961 :=
  OptReplay.advanceRup certDb 26960 [(4264,365), (4582,333), (4992,317), (26919,56), (26368,512)] (by decide +kernel)
private theorem r26961 : OptReplay.Span certDb 26961 26962 :=
  OptReplay.advanceRup certDb 26961 [(4264,365), (641,309), (3884,373), (26960,277), (1232,16), (26917,512)] (by decide +kernel)
private theorem r26962 : OptReplay.Span certDb 26962 26963 :=
  OptReplay.advanceRup certDb 26962 [(1256,356), (26961,301), (1241,40), (17703,89), (11456,17), (1253,348), (1232,276), (26805,512)] (by decide +kernel)
private theorem r26963 : OptReplay.Span certDb 26963 26964 :=
  OptReplay.advanceRup certDb 26963 [(1256,356), (26962,33), (1238,292), (24371,17), (4590,277), (1232,512)] (by decide +kernel)
private theorem r26964 : OptReplay.Span certDb 26964 26965 :=
  OptReplay.advanceRup certDb 26964 [(7494,332), (18445,325), (3888,373), (4599,261), (8896,56), (18571,512)] (by decide +kernel)
private theorem r26965 : OptReplay.Span certDb 26965 26966 :=
  OptReplay.advanceRup certDb 26965 [(4614,317), (4277,365), (22493,348), (25206,56), (4595,333), (26372,512)] (by decide +kernel)
private theorem r26966 : OptReplay.Span certDb 26966 26967 :=
  OptReplay.advanceRup certDb 26966 [(1238,292), (24371,17), (561,309), (1232,276), (4625,269), (4614,317), (26965,301), (1241,40), (26964,8), (22881,512)] (by decide +kernel)
private theorem r26967 : OptReplay.Span certDb 26967 26968 :=
  OptReplay.advanceRup certDb 26967 [(561,309), (4625,269), (4614,317), (26965,301), (1241,40), (26964,8), (22881,512)] (by decide +kernel)
private theorem r26968 : OptReplay.Span certDb 26968 26969 :=
  OptReplay.advanceRup certDb 26968 [(1241,40), (26805,349), (17703,89), (1253,512)] (by decide +kernel)
private theorem r26969 : OptReplay.Span certDb 26969 26970 :=
  OptReplay.advanceRup certDb 26969 [(22893,1), (17703,89), (9049,121), (23309,57), (25207,325), (1253,348), (8896,316), (4829,261), (24327,381), (8875,512)] (by decide +kernel)
private theorem r26970 : OptReplay.Span certDb 26970 26971 :=
  OptReplay.advanceRup certDb 26970 [(4829,261), (4810,333), (4602,325), (24327,381), (701,309), (26376,121), (8875,0), (11453,49), (24468,73), (19314,512)] (by decide +kernel)
private theorem r26971 : OptReplay.Span certDb 26971 26972 :=
  OptReplay.advanceRup certDb 26971 [(26034,1), (9039,121), (8875,380), (26942,333), (397,365), (26368,512)] (by decide +kernel)
private theorem r26972 : OptReplay.Span certDb 26972 26973 :=
  OptReplay.advanceRup certDb 26972 [(26971,57), (8896,324), (4604,309), (20191,381), (5111,333), (26376,121), (8875,0), (11453,49), (24468,73), (8890,512)] (by decide +kernel)
private theorem r26973 : OptReplay.Span certDb 26973 26974 :=
  OptReplay.advanceRup certDb 26973 [(26972,260), (5133,333), (5299,309), (686,325), (25224,57), (8896,512)] (by decide +kernel)
private theorem r26974 : OptReplay.Span certDb 26974 26975 :=
  OptReplay.advanceRup certDb 26974 [(26970,317), (26973,512)] (by decide +kernel)
private theorem r26975 : OptReplay.Span certDb 26975 26976 :=
  OptReplay.advanceRup certDb 26975 [(1256,356), (26951,65), (26959,80), (26963,341), (26966,32), (26967,293), (26968,300), (26969,41), (26974,349), (1253,88), (22501,381), (20061,121), (11249,1), (25988,73), (21960,49), (7514,372), (24429,512)] (by decide +kernel)
private theorem r26976 : OptReplay.Span certDb 26976 26977 :=
  OptReplay.advanceRup certDb 26976 [(26959,80), (26951,65), (1256,356), (26963,341), (26966,32), (26975,277), (1232,16), (19295,57), (20437,89), (11456,41), (26433,317), (17501,365), (1253,348), (1241,300), (8896,324), (18308,373), (18476,308), (4604,512)] (by decide +kernel)
private theorem r26977 : OptReplay.Span certDb 26977 26978 :=
  OptReplay.advanceRup certDb 26977 [(26887,337), (23444,297), (574,353), (618,345), (538,361), (26933,97), (1256,356), (26951,65), (26959,80), (26976,105), (1259,364), (7318,72), (397,381), (18307,17), (1232,276), (4277,293), (4281,261), (26906,56), (1238,32), (26034,1), (9524,121), (8875,512)] (by decide +kernel)
private theorem r26978 : OptReplay.Span certDb 26978 26979 :=
  OptReplay.advanceRup certDb 26978 [(397,381), (20271,8), (4277,293), (4281,261), (26906,56), (1238,32), (10822,121), (13851,1), (8875,512)] (by decide +kernel)
private theorem r26979 : OptReplay.Span certDb 26979 26980 :=
  OptReplay.advanceRup certDb 26979 [(1259,364), (515,325), (7318,72), (26978,277), (1232,16), (26705,317), (8896,56), (19077,89), (1253,348), (4260,293), (18308,373), (4262,269), (1238,32), (8879,8), (23321,512)] (by decide +kernel)
private theorem r26980 : OptReplay.Span certDb 26980 26981 :=
  OptReplay.advanceRup certDb 26980 [(515,325), (1232,16), (26705,317), (8896,56), (23932,89), (1253,348), (4260,293), (18308,373), (4262,269), (1238,32), (8879,8), (23321,512)] (by decide +kernel)
private theorem r26981 : OptReplay.Span certDb 26981 26982 :=
  OptReplay.advanceRup certDb 26981 [(1259,364), (26979,96), (26980,276), (20271,8), (4272,309), (25959,333), (4277,293), (26906,56), (26978,73), (8890,48), (1238,32), (13555,512)] (by decide +kernel)
private theorem r26982 : OptReplay.Span certDb 26982 26983 :=
  OptReplay.advanceRup certDb 26982 [(24015,89), (13564,41), (1253,348), (1241,300), (26800,512)] (by decide +kernel)
private theorem r26983 : OptReplay.Span certDb 26983 26984 :=
  OptReplay.advanceRup certDb 26983 [(1259,364), (20271,8), (26906,56), (462,373), (26982,33), (1238,292), (4296,349), (4338,301), (1253,88), (1241,40), (23966,512)] (by decide +kernel)
private theorem r26984 : OptReplay.Span certDb 26984 26985 :=
  OptReplay.advanceRup certDb 26984 [(23932,89), (24420,121), (1253,348), (3373,381), (4294,301), (1241,40), (13568,1), (13567,9), (8875,260), (3875,373), (740,269), (8879,512)] (by decide +kernel)
private theorem r26985 : OptReplay.Span certDb 26985 26986 :=
  OptReplay.advanceRup certDb 26985 [(25284,317), (600,325), (8896,512)] (by decide +kernel)
private theorem r26986 : OptReplay.Span certDb 26986 26987 :=
  OptReplay.advanceRup certDb 26986 [(516,333), (4319,309), (8890,512)] (by decide +kernel)
private theorem r26987 : OptReplay.Span certDb 26987 26988 :=
  OptReplay.advanceRup certDb 26987 [(26490,273), (693,289), (26887,337), (23444,297), (574,353), (618,345), (538,361), (1238,292), (26984,57), (7295,88), (25234,40), (25346,73), (10334,121), (13319,1), (13309,49), (26985,349), (26986,325), (8896,316), (26879,284), (398,381), (18170,341), (22746,512)] (by decide +kernel)
private theorem r26988 : OptReplay.Span certDb 26988 26989 :=
  OptReplay.advanceRup certDb 26988 [(521,301), (4293,269), (3854,373), (1241,40), (26707,512)] (by decide +kernel)
private theorem r26989 : OptReplay.Span certDb 26989 26990 :=
  OptReplay.advanceRup certDb 26989 [(4292,269), (4290,301), (3853,373), (26707,41), (1241,512)] (by decide +kernel)
private theorem r26990 : OptReplay.Span certDb 26990 26991 :=
  OptReplay.advanceRup certDb 26990 [(538,361), (1259,364), (26490,273), (693,289), (26887,337), (23444,297), (574,353), (618,345), (26981,357), (1256,96), (26983,277), (1232,16), (26987,32), (24015,89), (1253,348), (26988,317), (26989,325), (8896,56), (23321,9), (18299,41), (26819,301), (1241,512)] (by decide +kernel)
private theorem r26991 : OptReplay.Span certDb 26991 26992 :=
  OptReplay.advanceRup certDb 26991 [(13528,57), (10475,121), (13540,41), (7304,512)] (by decide +kernel)
private theorem r26992 : OptReplay.Span certDb 26992 26993 :=
  OptReplay.advanceRup certDb 26992 [(26991,17), (7276,8), (13529,57), (10476,121), (13541,41), (7304,512)] (by decide +kernel)
private theorem r26993 : OptReplay.Span certDb 26993 26994 :=
  OptReplay.advanceRup certDb 26993 [(26992,33), (7276,8), (22699,88), (23306,512)] (by decide +kernel)
private theorem r26994 : OptReplay.Span certDb 26994 26995 :=
  OptReplay.advanceRup certDb 26994 [(10478,121), (13543,41), (7304,512)] (by decide +kernel)
private theorem r26995 : OptReplay.Span certDb 26995 26996 :=
  OptReplay.advanceRup certDb 26995 [(538,361), (1259,364), (23444,297), (574,353), (618,345), (26992,33), (1238,292), (26993,16), (22333,1), (26984,57), (26994,9), (7264,40), (13274,89), (1253,348), (4260,357), (3373,381), (22745,285), (7456,260), (3875,373), (740,269), (8879,512)] (by decide +kernel)
private theorem r26996 : OptReplay.Span certDb 26996 26997 :=
  OptReplay.advanceRup certDb 26996 [(26718,33), (4260,349), (7294,48), (1253,88), (26719,512)] (by decide +kernel)
private theorem r26997 : OptReplay.Span certDb 26997 26998 :=
  OptReplay.advanceRup certDb 26997 [(1259,364), (515,325), (26821,277), (26819,301), (1241,40), (26996,293), (7485,348), (18308,373), (4262,269), (8879,512)] (by decide +kernel)
private theorem r26998 : OptReplay.Span certDb 26998 26999 :=
  OptReplay.advanceRup certDb 26998 [(13889,49), (13893,33), (7294,512)] (by decide +kernel)
private theorem r26999 : OptReplay.Span certDb 26999 27000 :=
  OptReplay.advanceRup certDb 26999 [(1259,364), (1256,356), (515,325), (26705,317), (26997,8), (26998,41), (1241,300), (4274,293), (23515,373), (1238,32), (7485,348), (26711,512)] (by decide +kernel)
private theorem r27000 : OptReplay.Span certDb 27000 27001 :=
  OptReplay.advanceRup certDb 27000 [(10802,121), (21864,57), (7304,512)] (by decide +kernel)
private theorem r27001 : OptReplay.Span certDb 27001 27002 :=
  OptReplay.advanceRup certDb 27001 [(27000,73), (8890,48), (10857,121), (13869,57), (7304,512)] (by decide +kernel)
private theorem r27002 : OptReplay.Span certDb 27002 27003 :=
  OptReplay.advanceRup certDb 27002 [(26490,273), (693,289), (26887,337), (23444,297), (574,353), (618,345), (538,361), (1259,364), (26990,64), (26995,97), (1256,356), (397,381), (26999,17), (1232,276), (7276,8), (4277,293), (4272,309), (25959,333), (4281,261), (1238,32), (27001,40), (23095,121), (13895,1), (8875,512)] (by decide +kernel)
private theorem r27003 : OptReplay.Span certDb 27003 27004 :=
  OptReplay.advanceRup certDb 27003 [(13138,33), (12694,97), (13125,49), (7294,512)] (by decide +kernel)
private theorem r27004 : OptReplay.Span certDb 27004 27005 :=
  OptReplay.advanceRup certDb 27004 [(20271,365), (4625,269), (8879,372), (3888,333), (24741,512)] (by decide +kernel)
private theorem r27005 : OptReplay.Span certDb 27005 27006 :=
  OptReplay.advanceRup certDb 27005 [(27003,9), (20271,365), (27004,357), (1256,96), (12431,89), (1253,348), (24335,261), (4840,285), (18575,381), (7456,512)] (by decide +kernel)
private theorem r27006 : OptReplay.Span certDb 27006 27007 :=
  OptReplay.advanceRup certDb 27006 [(27003,9), (27005,293), (1238,32), (12692,97), (13139,1), (13059,73), (10124,121), (12849,89), (13123,49), (1256,356), (25204,269), (1253,348), (8879,372), (26805,300), (24429,512)] (by decide +kernel)
private theorem r27007 : OptReplay.Span certDb 27007 27008 :=
  OptReplay.advanceRup certDb 27007 [(13063,1), (10080,121), (8875,512)] (by decide +kernel)
private theorem r27008 : OptReplay.Span certDb 27008 27009 :=
  OptReplay.advanceRup certDb 27008 [(472,309), (3888,333), (3897,261), (27007,73), (8890,48), (10116,121), (13131,1), (8875,512)] (by decide +kernel)
private theorem r27009 : OptReplay.Span certDb 27009 27010 :=
  OptReplay.advanceRup certDb 27009 [(27008,373), (8879,268), (5298,309), (4598,333), (732,261), (27007,73), (8890,48), (10116,121), (13131,1), (8875,512)] (by decide +kernel)
private theorem r27010 : OptReplay.Span certDb 27010 27011 :=
  OptReplay.advanceRup certDb 27010 [(27004,293), (27009,380), (18575,349), (22501,512)] (by decide +kernel)
private theorem r27011 : OptReplay.Span certDb 27011 27012 :=
  OptReplay.advanceRup certDb 27011 [(27010,357), (1256,96), (12433,89), (1253,348), (17687,373), (26800,512)] (by decide +kernel)
private theorem r27012 : OptReplay.Span certDb 27012 27013 :=
  OptReplay.advanceRup certDb 27012 [(27006,41), (1241,300), (27011,33), (1238,292), (730,269), (3957,373), (8879,512)] (by decide +kernel)
private theorem r27013 : OptReplay.Span certDb 27013 27014 :=
  OptReplay.advanceRup certDb 27013 [(1256,96), (20247,349), (23306,89), (1253,512)] (by decide +kernel)
private theorem r27014 : OptReplay.Span certDb 27014 27015 :=
  OptReplay.advanceRup certDb 27014 [(22740,73), (12687,49), (8890,512)] (by decide +kernel)
private theorem r27015 : OptReplay.Span certDb 27015 27016 :=
  OptReplay.advanceRup certDb 27015 [(26887,337), (23444,297), (574,353), (618,345), (1238,292), (27013,356), (4595,333), (3417,381), (561,309), (24856,261), (27014,97), (7294,48), (13135,1), (10120,121), (8875,512)] (by decide +kernel)
private theorem r27016 : OptReplay.Span certDb 27016 27017 :=
  OptReplay.advanceRup certDb 27016 [(26490,273), (693,289), (26887,337), (23444,297), (574,353), (618,345), (538,361), (27006,41), (1241,300), (27012,8), (27015,32), (12698,97), (13062,73), (12852,89), (13143,1), (13130,49), (10126,121), (1256,356), (1253,348), (19314,317), (26942,333), (8890,308), (4619,261), (3415,381), (8875,512)] (by decide +kernel)
private theorem r27017 : OptReplay.Span certDb 27017 27018 :=
  OptReplay.advanceRup certDb 27017 [(4619,261), (5219,325), (3415,381), (22500,348), (4576,317), (8896,56), (19313,121), (22877,1), (8875,512)] (by decide +kernel)
private theorem r27018 : OptReplay.Span certDb 27018 27019 :=
  OptReplay.advanceRup certDb 27018 [(10107,121), (19014,89), (18574,57), (13104,1), (1253,348), (26919,341), (25207,325), (8896,316), (4829,261), (24327,381), (8875,512)] (by decide +kernel)
private theorem r27019 : OptReplay.Span certDb 27019 27020 :=
  OptReplay.advanceRup certDb 27019 [(5121,317), (4595,293), (4599,261), (5111,325), (7485,348), (8896,56), (18572,512)] (by decide +kernel)
private theorem r27020 : OptReplay.Span certDb 27020 27021 :=
  OptReplay.advanceRup certDb 27020 [(27019,333), (7294,32), (27017,309), (27018,73), (8890,512)] (by decide +kernel)
private theorem r27021 : OptReplay.Span certDb 27021 27022 :=
  OptReplay.advanceRup certDb 27021 [(13155,57), (24995,1), (10153,121), (12884,89), (26919,341), (25207,325), (1253,348), (8896,316), (4829,261), (24327,381), (8875,512)] (by decide +kernel)
private theorem r27022 : OptReplay.Span certDb 27022 27023 :=
  OptReplay.advanceRup certDb 27022 [(27021,33), (1238,292), (3417,381), (25206,56), (24856,261), (22877,1), (10136,121), (8875,512)] (by decide +kernel)
private theorem r27023 : OptReplay.Span certDb 27023 27024 :=
  OptReplay.advanceRup certDb 27023 [(27019,333), (27022,49), (27017,309), (27020,96), (8890,72), (23252,33), (25346,89), (18574,57), (7295,512)] (by decide +kernel)
private theorem r27024 : OptReplay.Span certDb 27024 27025 :=
  OptReplay.advanceRup certDb 27024 [(4338,365), (705,317), (5224,325), (25206,56), (7506,332), (18568,512)] (by decide +kernel)
private theorem r27025 : OptReplay.Span certDb 27025 27026 :=
  OptReplay.advanceRup certDb 27025 [(27023,357), (1256,96), (27024,293), (1238,32), (12478,89), (1253,348), (17687,373), (26800,512)] (by decide +kernel)
private theorem r27026 : OptReplay.Span certDb 27026 27027 :=
  OptReplay.advanceRup certDb 27026 [(12716,57), (25205,89), (12740,33), (7295,512)] (by decide +kernel)
private theorem r27027 : OptReplay.Span certDb 27027 27028 :=
  OptReplay.advanceRup certDb 27027 [(27025,301), (1241,40), (27026,97), (1256,356), (26805,349), (1253,88), (12893,33), (12879,49), (7294,512)] (by decide +kernel)
private theorem r27028 : OptReplay.Span certDb 27028 27029 :=
  OptReplay.advanceRup certDb 27028 [(1241,40), (20271,365), (27004,293), (26805,349), (1238,32), (22501,381), (1253,88), (23627,285), (22500,309), (12824,73), (7495,316), (23307,57), (12875,49), (8890,332), (18553,512)] (by decide +kernel)
private theorem r27029 : OptReplay.Span certDb 27029 27030 :=
  OptReplay.advanceRup certDb 27029 [(17687,373), (20276,269), (8879,512)] (by decide +kernel)
private theorem r27030 : OptReplay.Span certDb 27030 27031 :=
  OptReplay.advanceRup certDb 27030 [(25340,380), (3468,317), (5228,325), (8896,512)] (by decide +kernel)
private theorem r27031 : OptReplay.Span certDb 27031 27032 :=
  OptReplay.advanceRup certDb 27031 [(1241,40), (27028,357), (1256,96), (27029,349), (1253,88), (23966,57), (12470,33), (1238,292), (27030,269), (8879,372), (3950,317), (3944,325), (8896,512)] (by decide +kernel)
private theorem r27032 : OptReplay.Span certDb 27032 27033 :=
  OptReplay.advanceRup certDb 27032 [(12885,49), (19171,73), (8890,512)] (by decide +kernel)
private theorem r27033 : OptReplay.Span certDb 27033 27034 :=
  OptReplay.advanceRup certDb 27033 [(3957,293), (3363,381), (472,309), (3958,261), (3938,333), (1238,32), (27032,1), (8875,120), (9963,49), (19129,73), (8890,512)] (by decide +kernel)
private theorem r27034 : OptReplay.Span certDb 27034 27035 :=
  OptReplay.advanceRup certDb 27034 [(27027,9), (27031,300), (27033,373), (8879,268), (5265,317), (5298,309), (669,333), (730,293), (5225,325), (1238,32), (7484,356), (8896,56), (27032,1), (25204,120), (9953,512)] (by decide +kernel)
private theorem r27035 : OptReplay.Span certDb 27035 27036 :=
  OptReplay.advanceRup certDb 27035 [(27027,9), (27034,89), (1253,348), (18575,381), (27031,300), (8879,268), (26800,356), (5265,317), (5298,309), (669,333), (730,293), (732,261), (5225,325), (1238,32), (8896,56), (24744,73), (8890,48), (25968,121), (13156,1), (25204,512)] (by decide +kernel)
private theorem r27036 : OptReplay.Span certDb 27036 27037 :=
  OptReplay.advanceRup certDb 27036 [(27027,9), (27031,300), (27034,89), (1253,348), (18575,381), (27035,372), (3957,293), (472,309), (3947,317), (3958,261), (3938,333), (3906,325), (1238,32), (8896,56), (24744,73), (8890,48), (25968,121), (13156,1), (8875,512)] (by decide +kernel)
private theorem r27037 : OptReplay.Span certDb 27037 27038 :=
  OptReplay.advanceRup certDb 27037 [(26490,273), (693,289), (26887,337), (23444,297), (574,353), (618,345), (538,361), (27016,65), (27036,512)] (by decide +kernel)
private theorem r27038 : OptReplay.Span certDb 27038 27039 :=
  OptReplay.advanceRup certDb 27038 [(12666,97), (20180,89), (1256,356), (1253,348), (18308,512)] (by decide +kernel)
private theorem r27039 : OptReplay.Span certDb 27039 27040 :=
  OptReplay.advanceRup certDb 27039 [(20182,89), (12734,97), (1253,348), (1256,356), (18308,512)] (by decide +kernel)
private theorem r27040 : OptReplay.Span certDb 27040 27041 :=
  OptReplay.advanceRup certDb 27040 [(24429,96), (18549,89), (1253,348), (395,381), (3913,261), (8875,512)] (by decide +kernel)
private theorem r27041 : OptReplay.Span certDb 27041 27042 :=
  OptReplay.advanceRup certDb 27041 [(12898,89), (12746,97), (1253,348), (1256,356), (18308,512)] (by decide +kernel)
private theorem r27042 : OptReplay.Span certDb 27042 27043 :=
  OptReplay.advanceRup certDb 27042 [(9842,97), (9975,89), (1256,356), (1253,348), (18308,512)] (by decide +kernel)
private theorem r27043 : OptReplay.Span certDb 27043 27044 :=
  OptReplay.advanceRup certDb 27043 [(27038,73), (27039,49), (27041,1), (27042,121), (27040,301), (1241,40), (12739,97), (25529,89), (1256,356), (1253,348), (18308,512)] (by decide +kernel)
private theorem r27044 : OptReplay.Span certDb 27044 27045 :=
  OptReplay.advanceRup certDb 27044 [(27043,33), (1238,292), (26720,89), (26722,41), (471,309), (1253,348), (1241,300), (24442,284), (3855,365), (24332,512)] (by decide +kernel)
private theorem r27045 : OptReplay.Span certDb 27045 27046 :=
  OptReplay.advanceRup certDb 27045 [(1238,292), (26720,89), (26722,41), (1253,348), (1241,300), (25990,317), (4294,365), (24332,285), (23514,309), (7474,512)] (by decide +kernel)
private theorem r27046 : OptReplay.Span certDb 27046 27047 :=
  OptReplay.advanceRup certDb 27046 [(1256,96), (20247,293), (12745,9), (7484,308), (8879,268), (4834,512)] (by decide +kernel)
private theorem r27047 : OptReplay.Span certDb 27047 27048 :=
  OptReplay.advanceRup certDb 27047 [(1232,16), (27045,32), (27044,373), (25990,317), (27046,356), (26717,40), (12739,97), (18299,57), (26708,325), (8896,512)] (by decide +kernel)
private theorem r27048 : OptReplay.Span certDb 27048 27049 :=
  OptReplay.advanceRup certDb 27048 [(1232,16), (27045,32), (27044,373), (27047,301), (1241,40), (12739,97), (13183,9), (21780,1), (10157,121), (1256,356), (8879,268), (23523,381), (4580,261), (8875,512)] (by decide +kernel)
private theorem r27049 : OptReplay.Span certDb 27049 27050 :=
  OptReplay.advanceRup certDb 27049 [(1232,16), (27045,32), (27044,373), (27048,349), (1253,88), (12477,97), (25529,41), (12897,9), (12870,57), (20182,49), (12828,73), (1256,356), (1241,300), (8879,268), (22802,317), (4606,325), (8896,512)] (by decide +kernel)
private theorem r27050 : OptReplay.Span certDb 27050 27051 :=
  OptReplay.advanceRup certDb 27050 [(26490,273), (693,289), (26887,337), (23444,297), (574,353), (618,345), (538,361), (27002,104), (27037,277), (1232,16), (27044,373), (27045,32), (27049,64), (12697,97), (26712,357), (1256,512)] (by decide +kernel)
private theorem r27051 : OptReplay.Span certDb 27051 27052 :=
  OptReplay.advanceRup certDb 27051 [(12988,49), (12994,41), (12924,73), (7303,512)] (by decide +kernel)
private theorem r27052 : OptReplay.Span certDb 27052 27053 :=
  OptReplay.advanceRup certDb 27052 [(27051,89), (7327,120), (10190,73), (24354,512)] (by decide +kernel)
private theorem r27053 : OptReplay.Span certDb 27053 27054 :=
  OptReplay.advanceRup certDb 27053 [(1232,16), (1250,340), (7327,120), (1253,348), (4258,365), (4568,285), (4566,309), (18476,301), (7474,316), (1241,40), (24133,333), (18581,73), (19276,49), (8890,512)] (by decide +kernel)
private theorem r27054 : OptReplay.Span certDb 27054 27055 :=
  OptReplay.advanceRup certDb 27054 [(10069,41), (10060,49), (7303,512)] (by decide +kernel)
private theorem r27055 : OptReplay.Span certDb 27055 27056 :=
  OptReplay.advanceRup certDb 27055 [(1250,340), (4264,365), (641,309), (405,381), (18476,349), (16484,512)] (by decide +kernel)
private theorem r27056 : OptReplay.Span certDb 27056 27057 :=
  OptReplay.advanceRup certDb 27056 [(3401,333), (3403,309), (8890,512)] (by decide +kernel)
private theorem r27057 : OptReplay.Span certDb 27057 27058 :=
  OptReplay.advanceRup certDb 27057 [(1250,340), (27054,121), (27055,301), (1241,40), (13038,1), (13024,49), (27056,381), (16484,348), (8875,260), (4569,512)] (by decide +kernel)
private theorem r27058 : OptReplay.Span certDb 27058 27059 :=
  OptReplay.advanceRup certDb 27058 [(27057,72), (22796,41), (10010,121), (1241,300), (27055,512)] (by decide +kernel)
private theorem r27059 : OptReplay.Span certDb 27059 27060 :=
  OptReplay.advanceRup certDb 27059 [(1232,16), (27053,88), (27058,512)] (by decide +kernel)
private theorem r27060 : OptReplay.Span certDb 27060 27061 :=
  OptReplay.advanceRup certDb 27060 [(21853,73), (12607,41), (22101,49), (7303,512)] (by decide +kernel)
private theorem r27061 : OptReplay.Span certDb 27061 27062 :=
  OptReplay.advanceRup certDb 27061 [(1256,96), (27060,89), (7327,120), (1253,348), (17755,41), (23504,301), (1241,512)] (by decide +kernel)
private theorem r27062 : OptReplay.Span certDb 27062 27063 :=
  OptReplay.advanceRup certDb 27062 [(1232,16), (1250,340), (27061,356), (27059,372), (3884,301), (396,381), (469,309), (3882,333), (18308,349), (3886,261), (1241,40), (1253,88), (19439,49), (18581,73), (8890,512)] (by decide +kernel)
private theorem r27063 : OptReplay.Span certDb 27063 27064 :=
  OptReplay.advanceRup certDb 27063 [(1250,340), (4588,301), (26827,373), (561,309), (4567,349), (4581,333), (3404,381), (1241,40), (16484,120), (22796,73), (10054,49), (8890,512)] (by decide +kernel)
private theorem r27064 : OptReplay.Span certDb 27064 27065 :=
  OptReplay.advanceRup certDb 27064 [(1250,340), (22796,73), (12581,57), (12592,49), (12564,65), (18170,317), (22556,333), (8896,324), (8890,308), (4988,269), (16958,512)] (by decide +kernel)
private theorem r27065 : OptReplay.Span certDb 27065 27066 :=
  OptReplay.advanceRup certDb 27065 [(1250,340), (27063,357), (1256,96), (27064,41), (1241,300), (3926,373), (641,309), (405,381), (4800,349), (18576,284), (16484,120), (5130,333), (19435,49), (17670,73), (8890,512)] (by decide +kernel)
private theorem r27066 : OptReplay.Span certDb 27066 27067 :=
  OptReplay.advanceRup certDb 27066 [(1250,340), (1232,16), (27062,33), (1238,292), (27065,89), (7327,120), (1253,348), (4567,357), (20247,301), (1256,96), (1241,40), (17755,512)] (by decide +kernel)
private theorem r27067 : OptReplay.Span certDb 27067 27068 :=
  OptReplay.advanceRup certDb 27067 [(1250,340), (27065,89), (4803,349), (1253,512)] (by decide +kernel)
private theorem r27068 : OptReplay.Span certDb 27068 27069 :=
  OptReplay.advanceRup certDb 27068 [(27052,65), (7327,120), (1253,348), (26805,300), (26919,56), (17641,41), (17634,512)] (by decide +kernel)
private theorem r27069 : OptReplay.Span certDb 27069 27070 :=
  OptReplay.advanceRup certDb 27069 [(1250,340), (642,309), (644,261), (27067,293), (1238,32), (27061,356), (4582,333), (3405,381), (27068,88), (19439,49), (8890,72), (12968,1), (10010,121), (8875,512)] (by decide +kernel)
private theorem r27070 : OptReplay.Span certDb 27070 27071 :=
  OptReplay.advanceRup certDb 27070 [(21769,41), (12926,65), (12944,57), (1241,300), (26919,512)] (by decide +kernel)
private theorem r27071 : OptReplay.Span certDb 27071 27072 :=
  OptReplay.advanceRup certDb 27071 [(642,309), (27070,73), (8890,48), (12990,65), (13009,57), (13025,41), (26919,301), (1241,512)] (by decide +kernel)
private theorem r27072 : OptReplay.Span certDb 27072 27073 :=
  OptReplay.advanceRup certDb 27072 [(1250,340), (644,261), (4582,333), (3405,381), (27071,1), (7265,64), (8875,120), (10036,41), (10029,49), (20055,73), (7303,512)] (by decide +kernel)
private theorem r27073 : OptReplay.Span certDb 27073 27074 :=
  OptReplay.advanceRup certDb 27073 [(639,325), (462,365), (24730,333), (7506,512)] (by decide +kernel)
private theorem r27074 : OptReplay.Span certDb 27074 27075 :=
  OptReplay.advanceRup certDb 27074 [(1250,340), (642,309), (27072,357), (1256,96), (27073,373), (7484,292), (5001,301), (5005,269), (1241,40), (8879,8), (12608,512)] (by decide +kernel)
private theorem r27075 : OptReplay.Span certDb 27075 27076 :=
  OptReplay.advanceRup certDb 27075 [(10259,49), (10191,73), (8890,512)] (by decide +kernel)
private theorem r27076 : OptReplay.Span certDb 27076 27077 :=
  OptReplay.advanceRup certDb 27076 [(1250,340), (642,309), (644,261), (639,325), (27074,89), (7327,120), (1253,348), (4285,365), (402,381), (4805,285), (4807,269), (4795,317), (7495,300), (7456,356), (3884,373), (4582,333), (8879,8), (27075,65), (7265,0), (8896,56), (10283,49), (10239,73), (8890,512)] (by decide +kernel)
private theorem r27077 : OptReplay.Span certDb 27077 27078 :=
  OptReplay.advanceRup certDb 27077 [(1250,340), (27066,276), (27069,17), (27076,33), (1238,292), (5001,301), (4590,357), (5005,269), (4803,349), (1241,40), (1256,96), (27073,373), (1253,88), (8879,8), (22872,1), (12565,65), (7265,512)] (by decide +kernel)
private theorem r27078 : OptReplay.Span certDb 27078 27079 :=
  OptReplay.advanceRup certDb 27078 [(1259,364), (1250,340), (26821,8), (462,373), (4307,301), (4277,357), (4285,349), (3379,381), (1241,40), (1256,96), (16484,120), (10428,17), (25855,49), (23720,73), (26461,512)] (by decide +kernel)
private theorem r27079 : OptReplay.Span certDb 27079 27080 :=
  OptReplay.advanceRup certDb 27079 [(1250,340), (13412,65), (13436,57), (13377,73), (13445,49), (22556,333), (26985,349), (17434,285), (25852,512)] (by decide +kernel)
private theorem r27080 : OptReplay.Span certDb 27080 27081 :=
  OptReplay.advanceRup certDb 27080 [(1250,340), (27079,41), (1241,300), (405,381), (4800,349), (16484,120), (17670,73), (10421,49), (7303,512)] (by decide +kernel)
private theorem r27081 : OptReplay.Span certDb 27081 27082 :=
  OptReplay.advanceRup certDb 27081 [(1238,292), (1250,340), (27080,97), (1256,356), (7294,48), (4588,301), (4567,349), (3404,381), (1241,40), (16484,120), (10725,73), (25854,512)] (by decide +kernel)
private theorem r27082 : OptReplay.Span certDb 27082 27083 :=
  OptReplay.advanceRup certDb 27082 [(27077,105), (1238,292), (27078,277), (1232,16), (1259,364), (1250,340), (27081,9), (8879,268), (523,301), (4286,349), (4278,357), (740,261), (4323,325), (4328,317), (3447,381), (1241,40), (16484,120), (1256,96), (26554,65), (23950,57), (8896,512)] (by decide +kernel)
private theorem r27083 : OptReplay.Span certDb 27083 27084 :=
  OptReplay.advanceRup certDb 27083 [(1238,292), (27077,105), (1250,340), (27078,277), (1232,16), (27082,372), (396,381), (469,309), (3921,325), (26827,357), (3926,301), (3924,317), (3917,333), (3928,261), (1256,96), (1241,40), (26554,65), (8896,56), (18547,73), (13417,49), (8890,512)] (by decide +kernel)
private theorem r27084 : OptReplay.Span certDb 27084 27085 :=
  OptReplay.advanceRup certDb 27084 [(538,361), (618,345), (574,353), (23444,297), (26887,337), (26977,113), (27077,105), (1250,340), (1238,292), (27083,89), (7327,120), (1253,348), (22699,16), (595,325), (4567,357), (20247,301), (25284,317), (24333,284), (1256,96), (1241,40), (22745,8), (10599,65), (23097,57), (8896,512)] (by decide +kernel)
private theorem r27085 : OptReplay.Span certDb 27085 27086 :=
  OptReplay.advanceRup certDb 27085 [(7327,120), (1253,348), (4285,277), (595,325), (4284,301), (4258,357), (4283,317), (1232,16), (1241,40), (1256,96), (17699,57), (24728,65), (8896,512)] (by decide +kernel)
private theorem r27086 : OptReplay.Span certDb 27086 27087 :=
  OptReplay.advanceRup certDb 27086 [(1250,340), (4283,349), (398,381), (3859,373), (16484,512)] (by decide +kernel)
private theorem r27087 : OptReplay.Span certDb 27087 27088 :=
  OptReplay.advanceRup certDb 27087 [(1250,340), (23948,121), (24032,57), (7304,40), (18583,73), (24728,65), (18278,49), (27086,317), (8896,324), (516,333), (595,349), (4303,269), (7467,284), (17434,512)] (by decide +kernel)
private theorem r27088 : OptReplay.Span certDb 27088 27089 :=
  OptReplay.advanceRup certDb 27088 [(13764,1), (10737,121), (8875,512)] (by decide +kernel)
private theorem r27089 : OptReplay.Span certDb 27089 27090 :=
  OptReplay.advanceRup certDb 27089 [(1250,340), (27087,97), (1256,356), (4264,301), (397,381), (4266,261), (1241,40), (27088,73), (7318,64), (13793,1), (10774,121), (8875,512)] (by decide +kernel)
private theorem r27090 : OptReplay.Span certDb 27090 27091 :=
  OptReplay.advanceRup certDb 27090 [(3717,377), (26490,273), (693,289), (26887,337), (23444,297), (574,353), (618,345), (538,361), (26977,113), (27050,81), (1250,340), (27077,105), (1259,364), (27084,32), (27085,88), (27089,17), (1232,276), (22695,269), (462,373), (4285,349), (4299,333), (27078,293), (24512,512)] (by decide +kernel)
private theorem r27091 : OptReplay.Span certDb 27091 27092 :=
  OptReplay.advanceRup certDb 27091 [(1250,340), (1232,276), (7276,8), (462,373), (4307,301), (4265,357), (4285,349), (3379,381), (16484,120), (1241,40), (1256,96), (23949,73), (25855,49), (26461,512)] (by decide +kernel)
private theorem r27092 : OptReplay.Span certDb 27092 27093 :=
  OptReplay.advanceRup certDb 27092 [(1259,364), (27091,16), (1250,340), (26821,8), (4307,301), (4265,357), (3379,381), (1241,40), (1256,96), (16484,120), (10426,512)] (by decide +kernel)
private theorem r27093 : OptReplay.Span certDb 27093 27094 :=
  OptReplay.advanceRup certDb 27093 [(17700,57), (10426,9), (10391,65), (8879,268), (4323,325), (4328,317), (8896,512)] (by decide +kernel)
private theorem r27094 : OptReplay.Span certDb 27094 27095 :=
  OptReplay.advanceRup certDb 27094 [(641,309), (17700,57), (25726,269), (17347,317), (8879,8), (16466,48), (10418,512)] (by decide +kernel)
private theorem r27095 : OptReplay.Span certDb 27095 27096 :=
  OptReplay.advanceRup certDb 27095 [(1235,284), (24998,292), (27093,41), (1241,300), (27094,356), (4264,512)] (by decide +kernel)
private theorem r27096 : OptReplay.Span certDb 27096 27097 :=
  OptReplay.advanceRup certDb 27096 [(1235,284), (1250,340), (1259,364), (24998,292), (27095,121), (16484,380), (405,301), (3380,269), (1241,40), (8879,8), (13442,49), (13375,73), (13433,57), (13410,65), (17438,512)] (by decide +kernel)
private theorem r27097 : OptReplay.Span certDb 27097 27098 :=
  OptReplay.advanceRup certDb 27097 [(1259,364), (27091,16), (1235,284), (1250,340), (24998,292), (7479,368), (27092,277), (27096,97), (1256,356), (4264,301), (397,381), (4624,269), (1241,40), (16484,120), (8879,8), (10776,65), (10739,73), (7318,512)] (by decide +kernel)
private theorem r27098 : OptReplay.Span certDb 27098 27099 :=
  OptReplay.advanceRup certDb 27098 [(17700,57), (10391,65), (8896,512)] (by decide +kernel)
private theorem r27099 : OptReplay.Span certDb 27099 27100 :=
  OptReplay.advanceRup certDb 27099 [(1235,284), (3921,325), (26827,357), (3926,301), (3924,317), (1256,96), (1241,40), (27098,121), (25240,0), (13376,73), (13411,65), (13434,57), (13443,49), (17438,512)] (by decide +kernel)
private theorem r27100 : OptReplay.Span certDb 27100 27101 :=
  OptReplay.advanceRup certDb 27100 [(1235,284), (1250,340), (1259,364), (24998,292), (7479,368), (27091,16), (27099,373), (27097,348), (402,381), (4284,301), (4258,357), (22745,8), (4806,261), (1241,40), (1256,96), (24304,1), (10426,121), (8875,512)] (by decide +kernel)
private theorem r27101 : OptReplay.Span certDb 27101 27102 :=
  OptReplay.advanceRup certDb 27101 [(1259,364), (1250,340), (1235,284), (27100,89), (7327,120), (1253,348), (4285,277), (595,325), (4284,301), (4258,357), (4283,317), (22745,8), (1232,16), (1241,40), (1256,96), (23941,57), (10598,65), (8896,512)] (by decide +kernel)
private theorem r27102 : OptReplay.Span certDb 27102 27103 :=
  OptReplay.advanceRup certDb 27102 [(25643,49), (10556,73), (8890,512)] (by decide +kernel)
private theorem r27103 : OptReplay.Span certDb 27103 27104 :=
  OptReplay.advanceRup certDb 27103 [(538,361), (618,345), (574,353), (23444,297), (26887,337), (693,289), (26490,273), (3717,377), (7479,368), (7471,312), (27090,25), (27101,33), (1259,364), (1250,340), (1235,284), (7327,120), (1253,348), (22699,16), (4285,277), (4284,301), (4258,357), (4283,317), (22745,8), (24189,333), (4798,309), (1241,40), (1256,96), (27102,57), (7295,64), (16466,48), (10591,512)] (by decide +kernel)
private theorem r27104 : OptReplay.Span certDb 27104 27105 :=
  OptReplay.advanceRup certDb 27104 [(22902,65), (10406,57), (24007,73), (25855,49), (22556,333), (17437,512)] (by decide +kernel)
private theorem r27105 : OptReplay.Span certDb 27105 27106 :=
  OptReplay.advanceRup certDb 27105 [(24998,292), (4328,269), (3925,373), (8879,512)] (by decide +kernel)
private theorem r27106 : OptReplay.Span certDb 27106 27107 :=
  OptReplay.advanceRup certDb 27106 [(4303,269), (3858,373), (8879,512)] (by decide +kernel)
private theorem r27107 : OptReplay.Span certDb 27107 27108 :=
  OptReplay.advanceRup certDb 27107 [(4996,309), (4975,333), (8890,512)] (by decide +kernel)
private theorem r27108 : OptReplay.Span certDb 27108 27109 :=
  OptReplay.advanceRup certDb 27108 [(23724,73), (10397,49), (27107,269), (8879,372), (469,309), (3917,333), (8890,512)] (by decide +kernel)
private theorem r27109 : OptReplay.Span certDb 27109 27110 :=
  OptReplay.advanceRup certDb 27109 [(1235,284), (1250,340), (1259,364), (24998,292), (27104,9), (26821,277), (27105,317), (27106,325), (27108,57), (8896,64), (10348,73), (10384,49), (16466,308), (27107,269), (471,373), (8879,512)] (by decide +kernel)
private theorem r27110 : OptReplay.Span certDb 27110 27111 :=
  OptReplay.advanceRup certDb 27110 [(8896,64), (16466,48), (10390,512)] (by decide +kernel)
private theorem r27111 : OptReplay.Span certDb 27111 27112 :=
  OptReplay.advanceRup certDb 27111 [(1235,284), (1250,340), (1259,364), (24998,292), (27109,41), (1241,300), (4264,357), (4307,277), (3926,373), (641,309), (25726,269), (17347,317), (4986,325), (8879,8), (27110,56), (10401,49), (23954,73), (7303,512)] (by decide +kernel)
private theorem r27112 : OptReplay.Span certDb 27112 27113 :=
  OptReplay.advanceRup certDb 27112 [(13355,73), (13418,49), (8890,512)] (by decide +kernel)
private theorem r27113 : OptReplay.Span certDb 27113 27114 :=
  OptReplay.advanceRup certDb 27113 [(27086,317), (1235,284), (1250,340), (24998,292), (24304,1), (25240,373), (24769,349), (16484,380), (3377,325), (405,301), (3379,277), (3376,333), (3378,309), (1241,40), (27112,57), (8896,64), (16466,48), (13404,512)] (by decide +kernel)
private theorem r27114 : OptReplay.Span certDb 27114 27115 :=
  OptReplay.advanceRup certDb 27114 [(1250,340), (8879,268), (16484,380), (3447,512)] (by decide +kernel)
private theorem r27115 : OptReplay.Span certDb 27115 27116 :=
  OptReplay.advanceRup certDb 27115 [(8896,64), (16466,48), (13405,512)] (by decide +kernel)
private theorem r27116 : OptReplay.Span certDb 27116 27117 :=
  OptReplay.advanceRup certDb 27116 [(1235,284), (1250,340), (1259,364), (24998,292), (7479,368), (27111,121), (27086,317), (27113,9), (26821,277), (22745,349), (27106,325), (26819,301), (1241,40), (27114,372), (469,309), (3917,333), (25240,0), (27115,56), (24773,73), (13419,49), (8890,512)] (by decide +kernel)
private theorem r27117 : OptReplay.Span certDb 27117 27118 :=
  OptReplay.advanceRup certDb 27117 [(10725,73), (25856,512)] (by decide +kernel)
private theorem r27118 : OptReplay.Span certDb 27118 27119 :=
  OptReplay.advanceRup certDb 27118 [(27101,33), (1235,284), (1250,340), (1259,364), (24998,292), (27116,97), (1256,356), (7294,48), (4258,349), (4264,301), (397,381), (4624,269), (3885,373), (1241,40), (8879,8), (16484,120), (27117,512)] (by decide +kernel)
private theorem r27119 : OptReplay.Span certDb 27119 27120 :=
  OptReplay.advanceRup certDb 27119 [(538,361), (1259,364), (26887,337), (1250,340), (574,353), (693,289), (7479,368), (26490,273), (7471,312), (27090,25), (3717,377), (23444,297), (618,345), (27103,88), (27118,17), (1232,276), (7276,8), (462,373), (4307,301), (4265,357), (4285,349), (3379,381), (16484,120), (1241,40), (1256,96), (23720,73), (25855,49), (26461,512)] (by decide +kernel)
private theorem r27120 : OptReplay.Span certDb 27120 27121 :=
  OptReplay.advanceRup certDb 27120 [(4265,357), (1256,96), (4307,301), (1241,40), (3379,381), (644,261), (25614,0), (11735,49), (11684,73), (26461,512)] (by decide +kernel)
private theorem r27121 : OptReplay.Span certDb 27121 27122 :=
  OptReplay.advanceRup certDb 27121 [(1232,276), (644,261), (4307,301), (4265,357), (3379,381), (1241,40), (1256,96), (27120,57), (26906,64), (7285,48), (21784,1), (9195,121), (8875,512)] (by decide +kernel)
private theorem r27122 : OptReplay.Span certDb 27122 27123 :=
  OptReplay.advanceRup certDb 27122 [(9200,121), (11732,1), (8875,512)] (by decide +kernel)
private theorem r27123 : OptReplay.Span certDb 27123 27124 :=
  OptReplay.advanceRup certDb 27123 [(639,325), (644,261), (25167,317), (3379,381), (27122,65), (8896,56), (24345,121), (23945,1), (8875,512)] (by decide +kernel)
private theorem r27124 : OptReplay.Span certDb 27124 27125 :=
  OptReplay.advanceRup certDb 27124 [(1235,284), (24345,121), (19054,73), (23955,49), (23945,1), (25240,373), (26462,333), (8890,308), (4997,261), (3473,381), (8875,512)] (by decide +kernel)
private theorem r27125 : OptReplay.Span certDb 27125 27126 :=
  OptReplay.advanceRup certDb 27125 [(8875,120), (27122,65), (23998,33), (23943,73), (19155,49), (17440,512)] (by decide +kernel)
private theorem r27126 : OptReplay.Span certDb 27126 27127 :=
  OptReplay.advanceRup certDb 27126 [(1235,284), (22552,48), (640,325), (5268,317), (11721,65), (8896,512)] (by decide +kernel)
private theorem r27127 : OptReplay.Span certDb 27127 27128 :=
  OptReplay.advanceRup certDb 27127 [(27122,65), (27125,0), (11765,33), (11707,73), (11758,49), (17440,512)] (by decide +kernel)
private theorem r27128 : OptReplay.Span certDb 27128 27129 :=
  OptReplay.advanceRup certDb 27128 [(1250,340), (27121,16), (1235,284), (24998,292), (7479,368), (27123,277), (27124,57), (27126,261), (27127,380), (3377,325), (3378,309), (398,317), (16466,48), (8896,64), (11721,512)] (by decide +kernel)
private theorem r27129 : OptReplay.Span certDb 27129 27130 :=
  OptReplay.advanceRup certDb 27129 [(16466,48), (8896,64), (12145,1), (9469,121), (7266,512)] (by decide +kernel)
private theorem r27130 : OptReplay.Span certDb 27130 27131 :=
  OptReplay.advanceRup certDb 27130 [(1250,340), (27121,16), (1235,284), (27128,97), (1256,356), (4265,277), (515,325), (4263,309), (4269,317), (27129,56), (21929,121), (7266,0), (12096,73), (12138,65), (7318,512)] (by decide +kernel)
private theorem r27131 : OptReplay.Span certDb 27131 27132 :=
  OptReplay.advanceRup certDb 27131 [(1235,284), (1250,340), (24998,292), (27121,16), (27130,41), (1241,300), (4264,357), (4307,277), (3926,373), (641,309), (17347,317), (1256,96), (17702,57), (7304,120), (16466,48), (19155,512)] (by decide +kernel)
private theorem r27132 : OptReplay.Span certDb 27132 27133 :=
  OptReplay.advanceRup certDb 27132 [(1232,16), (16466,48), (8896,64), (21784,1), (9325,121), (8875,512)] (by decide +kernel)
private theorem r27133 : OptReplay.Span certDb 27133 27134 :=
  OptReplay.advanceRup certDb 27133 [(26887,337), (1250,340), (574,353), (693,289), (7479,368), (26490,273), (7471,312), (27090,25), (1235,284), (23444,297), (618,345), (538,361), (1259,364), (27119,112), (27131,89), (1253,348), (4285,277), (595,325), (402,381), (4284,301), (4258,357), (4283,317), (4798,309), (4806,261), (1232,16), (1241,40), (1256,96), (27132,56), (24345,121), (24769,0), (23947,9), (11906,73), (7277,512)] (by decide +kernel)
private theorem r27134 : OptReplay.Span certDb 27134 27135 :=
  OptReplay.advanceRup certDb 27134 [(22548,73), (23944,89), (11188,9), (7277,512)] (by decide +kernel)
private theorem r27135 : OptReplay.Span certDb 27135 27136 :=
  OptReplay.advanceRup certDb 27135 [(27134,57), (22548,73), (1253,348), (7277,8), (26985,64), (11175,512)] (by decide +kernel)
private theorem r27136 : OptReplay.Span certDb 27136 27137 :=
  OptReplay.advanceRup certDb 27136 [(27134,57), (27135,88), (8905,121), (11043,49), (11058,1), (22553,512)] (by decide +kernel)
private theorem r27137 : OptReplay.Span certDb 27137 27138 :=
  OptReplay.advanceRup certDb 27137 [(1235,284), (24998,292), (27136,17), (1232,276), (27121,89), (4285,349), (1253,512)] (by decide +kernel)
private theorem r27138 : OptReplay.Span certDb 27138 27139 :=
  OptReplay.advanceRup certDb 27138 [(23518,333), (639,325), (4591,357), (7506,512)] (by decide +kernel)
private theorem r27139 : OptReplay.Span certDb 27139 27140 :=
  OptReplay.advanceRup certDb 27139 [(1235,284), (27137,365), (17431,309), (25245,349), (23518,333), (1253,88), (27138,277), (1232,16), (22548,73), (11043,49), (8890,512)] (by decide +kernel)
private theorem r27140 : OptReplay.Span certDb 27140 27141 :=
  OptReplay.advanceRup certDb 27140 [(1235,284), (27139,97), (1256,356), (4591,277), (4568,349), (562,309), (4586,325), (1232,16), (1253,88), (23414,33), (1238,292), (4613,317), (4581,333), (27129,56), (24217,73), (11319,49), (8890,512)] (by decide +kernel)
private theorem r27141 : OptReplay.Span certDb 27141 27142 :=
  OptReplay.advanceRup certDb 27141 [(1235,284), (27140,41), (1241,300), (4589,357), (641,309), (405,381), (5002,277), (23504,349), (4991,317), (1256,96), (1232,16), (1253,88), (17702,57), (26918,373), (16466,48), (26917,364), (19155,121), (11052,1), (4340,261), (8875,512)] (by decide +kernel)
private theorem r27142 : OptReplay.Span certDb 27142 27143 :=
  OptReplay.advanceRup certDb 27142 [(1250,340), (4589,357), (23504,349), (1253,88), (1256,96), (405,381), (19435,121), (16484,372), (3926,293), (3930,261), (1238,32), (8875,0), (12601,512)] (by decide +kernel)
private theorem r27143 : OptReplay.Span certDb 27143 27144 :=
  OptReplay.advanceRup certDb 27143 [(1250,340), (27141,113), (1235,284), (1241,300), (4589,357), (641,309), (5002,277), (23504,349), (4991,317), (1256,96), (1232,16), (1253,88), (27142,49), (7303,72), (16466,56), (17648,33), (12515,9), (17649,1), (7264,512)] (by decide +kernel)
private theorem r27144 : OptReplay.Span certDb 27144 27145 :=
  OptReplay.advanceRup certDb 27144 [(12584,9), (17653,121), (27114,372), (25240,512)] (by decide +kernel)
private theorem r27145 : OptReplay.Span certDb 27145 27146 :=
  OptReplay.advanceRup certDb 27145 [(18170,72), (3443,381), (22541,512)] (by decide +kernel)
private theorem r27146 : OptReplay.Span certDb 27146 27147 :=
  OptReplay.advanceRup certDb 27146 [(1232,16), (27143,40), (1250,340), (27141,113), (1235,284), (27144,57), (22552,261), (22553,120), (27145,317), (9769,65), (16466,308), (8896,324), (4984,512)] (by decide +kernel)
private theorem r27147 : OptReplay.Span certDb 27147 27148 :=
  OptReplay.advanceRup certDb 27147 [(1232,16), (27143,40), (1250,340), (27146,293), (1238,32), (17648,57), (25195,121), (22553,512)] (by decide +kernel)
private theorem r27148 : OptReplay.Span certDb 27148 27149 :=
  OptReplay.advanceRup certDb 27148 [(1232,16), (27143,40), (1250,340), (27141,113), (1235,284), (27147,0), (12611,33), (21650,9), (9797,121), (12568,65), (17649,57), (1238,292), (27114,372), (25986,317), (17435,308), (469,512)] (by decide +kernel)
private theorem r27149 : OptReplay.Span certDb 27149 27150 :=
  OptReplay.advanceRup certDb 27149 [(1232,16), (27143,40), (1250,340), (27141,113), (1235,284), (27148,48), (12596,1), (19435,121), (12595,9), (12590,33), (1238,292), (25240,373), (27114,512)] (by decide +kernel)
private theorem r27150 : OptReplay.Span certDb 27150 27151 :=
  OptReplay.advanceRup certDb 27150 [(1232,16), (27143,40), (1250,340), (27141,113), (1235,284), (27149,348), (402,381), (602,317), (24189,333), (4798,309), (4806,261), (25245,364), (3856,373), (22541,73), (18598,269), (8890,48), (8879,8), (12595,512)] (by decide +kernel)
private theorem r27151 : OptReplay.Span certDb 27151 27152 :=
  OptReplay.advanceRup certDb 27151 [(27143,40), (1250,340), (27141,113), (1235,284), (1232,16), (27150,89), (7327,120), (1253,348), (602,317), (24189,333), (4798,309), (25245,364), (3856,373), (18598,269), (8879,8), (9928,33), (27102,57), (9907,65), (7295,512)] (by decide +kernel)
private theorem r27152 : OptReplay.Span certDb 27152 27153 :=
  OptReplay.advanceRup certDb 27152 [(27143,40), (1250,340), (27141,113), (1235,284), (27151,276), (4591,357), (4805,349), (746,269), (3448,381), (27138,364), (27073,373), (1253,88), (8879,8), (16484,120), (24006,73), (25855,49), (26461,512)] (by decide +kernel)
private theorem r27153 : OptReplay.Span certDb 27153 27154 :=
  OptReplay.advanceRup certDb 27153 [(23985,1), (7266,120), (27117,49), (10071,33), (7294,512)] (by decide +kernel)
private theorem r27154 : OptReplay.Span certDb 27154 27155 :=
  OptReplay.advanceRup certDb 27154 [(574,353), (693,289), (7479,368), (26490,273), (7471,312), (27090,25), (1235,284), (3717,377), (26887,337), (23444,297), (618,345), (538,361), (1250,340), (27133,104), (27141,113), (27143,40), (27152,97), (1256,356), (4591,277), (4568,349), (3885,373), (562,309), (1232,16), (1253,88), (27153,9), (8879,268), (4624,293), (670,333), (3449,381), (1238,32), (16484,120), (10052,49), (21292,73), (8890,512)] (by decide +kernel)
private theorem r27155 : OptReplay.Span certDb 27155 27156 :=
  OptReplay.advanceRup certDb 27155 [(18344,113), (23341,33), (24988,49), (7294,512)] (by decide +kernel)
private theorem r27156 : OptReplay.Span certDb 27156 27157 :=
  OptReplay.advanceRup certDb 27156 [(564,261), (1232,16), (27155,89), (1253,348), (4568,341), (4574,325), (7455,512)] (by decide +kernel)
private theorem r27157 : OptReplay.Span certDb 27157 27158 :=
  OptReplay.advanceRup certDb 27157 [(22889,9), (13079,73), (7277,512)] (by decide +kernel)
private theorem r27158 : OptReplay.Span certDb 27158 27159 :=
  OptReplay.advanceRup certDb 27158 [(22377,65), (8896,56), (27157,1), (7266,120), (9036,113), (10142,9), (8879,512)] (by decide +kernel)
private theorem r27159 : OptReplay.Span certDb 27159 27160 :=
  OptReplay.advanceRup certDb 27159 [(1256,356), (562,309), (27156,276), (706,317), (23627,348), (4623,293), (746,269), (4607,325), (3898,373), (24189,333), (1238,32), (27158,88), (19010,73), (21770,1), (8890,48), (7266,120), (9959,512)] (by decide +kernel)
private theorem r27160 : OptReplay.Span certDb 27160 27161 :=
  OptReplay.advanceRup certDb 27160 [(25201,16), (23341,89), (12742,9), (7277,512)] (by decide +kernel)
private theorem r27161 : OptReplay.Span certDb 27161 27162 :=
  OptReplay.advanceRup certDb 27161 [(25992,16), (12664,512)] (by decide +kernel)
private theorem r27162 : OptReplay.Span certDb 27162 27163 :=
  OptReplay.advanceRup certDb 27162 [(12641,57), (27161,512)] (by decide +kernel)
private theorem r27163 : OptReplay.Span certDb 27163 27164 :=
  OptReplay.advanceRup certDb 27163 [(27160,72), (27162,512)] (by decide +kernel)
private theorem r27164 : OptReplay.Span certDb 27164 27165 :=
  OptReplay.advanceRup certDb 27164 [(7295,88), (8896,316), (12415,17), (706,277), (1232,512)] (by decide +kernel)
private theorem r27165 : OptReplay.Span certDb 27165 27166 :=
  OptReplay.advanceRup certDb 27165 [(574,353), (618,345), (22740,65), (27164,56), (23925,17), (22533,89), (22535,121), (22828,1), (1232,276), (1253,348), (25208,512)] (by decide +kernel)
private theorem r27166 : OptReplay.Span certDb 27166 27167 :=
  OptReplay.advanceRup certDb 27166 [(23925,17), (1232,276), (746,269), (3959,373), (4840,349), (1253,88), (24983,113), (12445,9), (8879,512)] (by decide +kernel)
private theorem r27167 : OptReplay.Span certDb 27167 27168 :=
  OptReplay.advanceRup certDb 27167 [(27163,33), (1238,292), (1232,276), (7285,48), (706,317), (4840,349), (8896,64), (1253,88), (12427,512)] (by decide +kernel)
private theorem r27168 : OptReplay.Span certDb 27168 27169 :=
  OptReplay.advanceRup certDb 27168 [(1235,284), (27167,16), (27163,33), (1238,292), (12432,65), (21767,1), (19447,49), (19434,121), (8896,316), (22553,341), (706,277), (5268,261), (7455,512)] (by decide +kernel)
private theorem r27169 : OptReplay.Span certDb 27169 27170 :=
  OptReplay.advanceRup certDb 27169 [(538,361), (618,345), (26490,273), (574,353), (693,289), (7479,368), (7471,312), (27090,25), (1235,284), (27154,80), (23444,297), (26887,337), (27159,96), (27163,33), (1238,292), (27166,57), (27165,73), (27167,16), (27168,89), (7277,8), (7295,64), (12696,512)] (by decide +kernel)
private theorem r27170 : OptReplay.Span certDb 27170 27171 :=
  OptReplay.advanceRup certDb 27170 [(27154,80), (574,353), (693,289), (7479,368), (26490,273), (7471,312), (27090,25), (1235,284), (26887,337), (23444,297), (618,345), (538,361), (27159,96), (27163,33), (1238,292), (27166,57), (27169,324), (600,349), (5226,277), (683,317), (5221,309), (1253,88), (1232,16), (16466,48), (19447,512)] (by decide +kernel)
private theorem r27171 : OptReplay.Span certDb 27171 27172 :=
  OptReplay.advanceRup certDb 27171 [(5223,261), (3471,381), (21855,512)] (by decide +kernel)
private theorem r27172 : OptReplay.Span certDb 27172 27173 :=
  OptReplay.advanceRup certDb 27172 [(1235,284), (25207,277), (27171,309), (16466,316), (8890,332), (5120,512)] (by decide +kernel)
private theorem r27173 : OptReplay.Span certDb 27173 27174 :=
  OptReplay.advanceRup certDb 27173 [(26383,113), (1235,284), (25381,293), (19447,49), (19434,121), (1238,32), (19010,73), (25265,1), (12434,65), (22553,341), (27172,325), (8896,316), (706,277), (5264,261), (7455,512)] (by decide +kernel)
private theorem r27174 : OptReplay.Span certDb 27174 27175 :=
  OptReplay.advanceRup certDb 27174 [(21855,72), (18585,121), (12670,1), (8875,512)] (by decide +kernel)
private theorem r27175 : OptReplay.Span certDb 27175 27176 :=
  OptReplay.advanceRup certDb 27175 [(1235,284), (27173,89), (1253,348), (404,381), (4838,293), (4839,261), (1238,32), (27174,512)] (by decide +kernel)
private theorem r27176 : OptReplay.Span certDb 27176 27177 :=
  OptReplay.advanceRup certDb 27176 [(746,269), (706,317), (1253,348), (3914,373), (4823,325), (8879,8), (8896,64), (22382,512)] (by decide +kernel)
private theorem r27177 : OptReplay.Span certDb 27177 27178 :=
  OptReplay.advanceRup certDb 27177 [(1235,284), (27175,17), (1232,276), (7285,48), (747,261), (5320,293), (3477,381), (1238,32), (21959,113), (27176,88), (9731,121), (25265,1), (8875,512)] (by decide +kernel)
private theorem r27178 : OptReplay.Span certDb 27178 27179 :=
  OptReplay.advanceRup certDb 27178 [(9727,121), (12450,1), (8875,512)] (by decide +kernel)
private theorem r27179 : OptReplay.Span certDb 27179 27180 :=
  OptReplay.advanceRup certDb 27179 [(12724,9), (12649,73), (7277,512)] (by decide +kernel)
private theorem r27180 : OptReplay.Span certDb 27180 27181 :=
  OptReplay.advanceRup certDb 27180 [(1235,284), (747,261), (5320,293), (3477,381), (1238,32), (27178,89), (1253,348), (27179,1), (25208,120), (18585,73), (9833,9), (7277,512)] (by decide +kernel)
private theorem r27181 : OptReplay.Span certDb 27181 27182 :=
  OptReplay.advanceRup certDb 27181 [(1235,284), (27177,56), (27180,277), (1232,16), (26387,33), (23927,89), (1238,292), (1253,348), (4838,512)] (by decide +kernel)
private theorem r27182 : OptReplay.Span certDb 27182 27183 :=
  OptReplay.advanceRup certDb 27182 [(26035,113), (8879,8), (22423,73), (13158,49), (8890,512)] (by decide +kernel)
private theorem r27183 : OptReplay.Span certDb 27183 27184 :=
  OptReplay.advanceRup certDb 27183 [(22423,73), (10134,49), (8890,512)] (by decide +kernel)
private theorem r27184 : OptReplay.Span certDb 27184 27185 :=
  OptReplay.advanceRup certDb 27184 [(562,309), (1253,348), (24189,333), (3880,373), (27182,1), (7266,120), (27183,9), (7277,72), (8879,112), (25554,512)] (by decide +kernel)
private theorem r27185 : OptReplay.Span certDb 27185 27186 :=
  OptReplay.advanceRup certDb 27185 [(19010,73), (562,309), (24189,333), (3880,373), (8890,48), (27182,1), (9948,121), (7266,512)] (by decide +kernel)
private theorem r27186 : OptReplay.Span certDb 27186 27187 :=
  OptReplay.advanceRup certDb 27186 [(1241,300), (4611,317), (564,261), (24138,381), (4622,269), (4589,341), (562,309), (27184,88), (19010,73), (27185,349), (23627,277), (7514,372), (1232,16), (3887,333), (19437,49), (8890,512)] (by decide +kernel)
private theorem r27187 : OptReplay.Span certDb 27187 27188 :=
  OptReplay.advanceRup certDb 27187 [(1235,284), (562,309), (1253,88), (23627,277), (1232,16), (16466,48), (19437,512)] (by decide +kernel)
private theorem r27188 : OptReplay.Span certDb 27188 27189 :=
  OptReplay.advanceRup certDb 27188 [(19010,73), (8890,48), (9942,121), (12844,1), (7266,512)] (by decide +kernel)
private theorem r27189 : OptReplay.Span certDb 27189 27190 :=
  OptReplay.advanceRup certDb 27189 [(13132,1), (10118,121), (7266,512)] (by decide +kernel)
private theorem r27190 : OptReplay.Span certDb 27190 27191 :=
  OptReplay.advanceRup certDb 27190 [(27189,9), (7277,72), (8879,112), (11356,512)] (by decide +kernel)
private theorem r27191 : OptReplay.Span certDb 27191 27192 :=
  OptReplay.advanceRup certDb 27191 [(27154,80), (574,353), (693,289), (7479,368), (26490,273), (7471,312), (27090,25), (1235,284), (26887,337), (23444,297), (618,345), (538,361), (27170,41), (1241,300), (27181,97), (1256,356), (562,309), (4621,293), (4622,269), (4611,317), (1238,32), (27186,57), (27187,348), (24189,333), (3880,373), (4574,325), (8896,64), (27188,89), (27190,49), (7285,16), (8890,72), (13064,1), (10081,121), (7266,512)] (by decide +kernel)
private theorem r27192 : OptReplay.Span certDb 27192 27193 :=
  OptReplay.advanceRup certDb 27192 [(23340,113), (8879,8), (13697,65), (13671,73), (7318,512)] (by decide +kernel)
private theorem r27193 : OptReplay.Span certDb 27193 27194 :=
  OptReplay.advanceRup certDb 27193 [(4275,301), (1241,40), (7318,64), (17471,48), (13691,1), (10663,121), (7266,512)] (by decide +kernel)
private theorem r27194 : OptReplay.Span certDb 27194 27195 :=
  OptReplay.advanceRup certDb 27194 [(1259,364), (1256,356), (4275,301), (24961,340), (4279,277), (4258,349), (4280,269), (24650,373), (1241,40), (1232,16), (1253,88), (27192,33), (27193,72), (23922,113), (8879,8), (7294,48), (13663,512)] (by decide +kernel)
private theorem r27195 : OptReplay.Span certDb 27195 27196 :=
  OptReplay.advanceRup certDb 27195 [(21761,1), (1235,284), (23975,121), (22533,57), (26906,277), (1232,16), (13250,49), (23922,113), (13254,33), (22553,341), (1238,292), (25000,333), (25746,309), (25380,301), (7494,512)] (by decide +kernel)
private theorem r27196 : OptReplay.Span certDb 27196 27197 :=
  OptReplay.advanceRup certDb 27196 [(21761,1), (1241,300), (4340,261), (4339,277), (399,381), (1232,16), (8875,120), (25238,32), (10304,512)] (by decide +kernel)
private theorem r27197 : OptReplay.Span certDb 27197 27198 :=
  OptReplay.advanceRup certDb 27197 [(538,361), (618,345), (574,353), (23444,297), (26887,337), (26490,273), (693,289), (7479,368), (7471,312), (27090,25), (1235,284), (27154,80), (27191,105), (27194,96), (1259,364), (22740,65), (27196,40), (22533,57), (27195,348), (602,317), (4291,325), (8896,512)] (by decide +kernel)
private theorem r27198 : OptReplay.Span certDb 27198 27199 :=
  OptReplay.advanceRup certDb 27198 [(1259,364), (4297,277), (1232,16), (13295,9), (23926,113), (22745,512)] (by decide +kernel)
private theorem r27199 : OptReplay.Span certDb 27199 27200 :=
  OptReplay.advanceRup certDb 27199 [(1259,364), (602,317), (4291,325), (4297,277), (1232,16), (27198,57), (8896,64), (11636,113), (13276,9), (22745,512)] (by decide +kernel)
private theorem r27200 : OptReplay.Span certDb 27200 27201 :=
  OptReplay.advanceRup certDb 27200 [(11634,113), (19252,512)] (by decide +kernel)
private theorem r27201 : OptReplay.Span certDb 27201 27202 :=
  OptReplay.advanceRup certDb 27201 [(1235,284), (27194,96), (27200,49), (27199,349), (1259,364), (7285,16), (13273,33), (22334,1), (11636,113), (10313,121), (1238,292), (25381,301), (22553,341), (25000,333), (7494,308), (25746,512)] (by decide +kernel)
private theorem r27202 : OptReplay.Span certDb 27202 27203 :=
  OptReplay.advanceRup certDb 27202 [(1235,284), (27194,96), (27201,56), (11630,113), (13263,17), (13264,9), (7276,512)] (by decide +kernel)
private theorem r27203 : OptReplay.Span certDb 27203 27204 :=
  OptReplay.advanceRup certDb 27203 [(747,261), (24999,340), (3379,381), (8875,512)] (by decide +kernel)
private theorem r27204 : OptReplay.Span certDb 27204 27205 :=
  OptReplay.advanceRup certDb 27204 [(22534,33), (26344,121), (19249,1), (1238,292), (25240,373), (27203,277), (1232,16), (13295,9), (8879,268), (740,261), (3390,381), (8875,512)] (by decide +kernel)
private theorem r27205 : OptReplay.Span certDb 27205 27206 :=
  OptReplay.advanceRup certDb 27205 [(4325,325), (4331,317), (8896,512)] (by decide +kernel)
private theorem r27206 : OptReplay.Span certDb 27206 27207 :=
  OptReplay.advanceRup certDb 27206 [(398,317), (3385,325), (8896,512)] (by decide +kernel)
private theorem r27207 : OptReplay.Span certDb 27207 27208 :=
  OptReplay.advanceRup certDb 27207 [(26906,277), (8875,0), (21856,33), (13311,49), (1238,292), (26986,325), (8896,316), (7455,340), (18170,512)] (by decide +kernel)
private theorem r27208 : OptReplay.Span certDb 27208 27209 :=
  OptReplay.advanceRup certDb 27208 [(26906,277), (1232,16), (27205,261), (27206,381), (27207,120), (26660,33), (10326,49), (1238,292), (26986,325), (8896,316), (7455,340), (18170,512)] (by decide +kernel)
private theorem r27209 : OptReplay.Span certDb 27209 27210 :=
  OptReplay.advanceRup certDb 27209 [(1235,284), (27194,96), (1259,364), (27202,65), (27208,56), (26344,121), (19249,1), (27204,112), (27203,277), (19091,17), (1232,512)] (by decide +kernel)
private theorem r27210 : OptReplay.Span certDb 27210 27211 :=
  OptReplay.advanceRup certDb 27210 [(1259,364), (399,381), (8875,0), (21856,33), (25647,9), (13289,49), (1238,292), (26819,324), (26986,512)] (by decide +kernel)
private theorem r27211 : OptReplay.Span certDb 27211 27212 :=
  OptReplay.advanceRup certDb 27211 [(17657,0), (10325,512)] (by decide +kernel)
private theorem r27212 : OptReplay.Span certDb 27212 27213 :=
  OptReplay.advanceRup certDb 27212 [(1241,300), (17702,113), (27210,120), (27211,512)] (by decide +kernel)
private theorem r27213 : OptReplay.Span certDb 27213 27214 :=
  OptReplay.advanceRup certDb 27213 [(538,361), (618,345), (574,353), (23444,297), (26887,337), (26490,273), (693,289), (7479,368), (7471,312), (27090,25), (1235,284), (27154,80), (27191,105), (27194,96), (1259,364), (27197,73), (27209,41), (1241,300), (521,317), (4340,261), (4339,277), (4333,309), (1232,16), (27212,57), (19441,49), (16466,512)] (by decide +kernel)
private theorem r27214 : OptReplay.Span certDb 27214 27215 :=
  OptReplay.advanceRup certDb 27214 [(1232,16), (1235,284), (1253,348), (602,317), (8896,64), (22740,73), (7277,8), (13542,33), (13538,49), (1238,292), (16466,308), (4835,512)] (by decide +kernel)
private theorem r27215 : OptReplay.Span certDb 27215 27216 :=
  OptReplay.advanceRup certDb 27215 [(26887,337), (23444,297), (574,353), (618,345), (538,361), (693,289), (26490,273), (7479,368), (7471,312), (27090,25), (1235,284), (27154,80), (27191,105), (1259,364), (27194,96), (27213,89), (1253,348), (24189,333), (4295,301), (4291,325), (4297,277), (4261,357), (1241,40), (1232,16), (27214,56), (23926,113), (22745,8), (13495,73), (25643,49), (13565,33), (13526,65), (17383,308), (1238,292), (4835,512)] (by decide +kernel)
private theorem r27216 : OptReplay.Span certDb 27216 27217 :=
  OptReplay.advanceRup certDb 27216 [(3817,303), (3812,327), (7305,42), (7319,66), (7222,512)] (by decide +kernel)
private theorem r27217 : OptReplay.Span certDb 27217 27218 :=
  OptReplay.advanceRup certDb 27217 [(2223,391), (173,487), (1303,511), (26814,415), (7537,512)] (by decide +kernel)
private theorem r27218 : OptReplay.Span certDb 27218 27219 :=
  OptReplay.advanceRup certDb 27218 [(2205,407), (25338,511), (7284,22), (7344,126), (24109,512)] (by decide +kernel)
private theorem r27219 : OptReplay.Span certDb 27219 27220 :=
  OptReplay.advanceRup certDb 27219 [(1099,91), (1121,75), (1254,476), (1248,460), (18183,512)] (by decide +kernel)
private theorem r27220 : OptReplay.Span certDb 27220 27221 :=
  OptReplay.advanceRup certDb 27220 [(7032,91), (24257,512)] (by decide +kernel)
private theorem r27221 : OptReplay.Span certDb 27221 27222 :=
  OptReplay.advanceRup certDb 27221 [(25741,15), (6254,111), (6230,119), (7281,512)] (by decide +kernel)
private theorem r27222 : OptReplay.Span certDb 27222 27223 :=
  OptReplay.advanceRup certDb 27222 [(6579,107), (26608,512)] (by decide +kernel)
private theorem r27223 : OptReplay.Span certDb 27223 27224 :=
  OptReplay.advanceRup certDb 27223 [(19941,91), (1254,476), (19936,509), (17797,461), (25673,493), (1248,74), (1260,106), (6591,512)] (by decide +kernel)
private theorem r27224 : OptReplay.Span certDb 27224 27225 :=
  OptReplay.advanceRup certDb 27224 [(24222,444), (224,413), (1891,485), (24331,512)] (by decide +kernel)
private theorem r27225 : OptReplay.Span certDb 27225 27226 :=
  OptReplay.advanceRup certDb 27225 [(1217,47), (24405,512)] (by decide +kernel)
private theorem r27226 : OptReplay.Span certDb 27226 27227 :=
  OptReplay.advanceRup certDb 27226 [(27223,27), (2778,413), (1236,512)] (by decide +kernel)
private theorem r27227 : OptReplay.Span certDb 27227 27228 :=
  OptReplay.advanceRup certDb 27227 [(1254,476), (1248,460), (20104,445), (218,453), (18183,11), (17797,421), (7280,26), (1239,34), (6676,59), (6358,123), (8897,66), (6593,107), (6648,83), (1260,492), (8903,468), (26429,512)] (by decide +kernel)
private theorem r27228 : OptReplay.Span certDb 27228 27229 :=
  OptReplay.advanceRup certDb 27228 [(1102,51), (25649,19), (6666,27), (1233,404), (7287,58), (1236,412), (25249,10), (7183,512)] (by decide +kernel)
private theorem r27229 : OptReplay.Span certDb 27229 27230 :=
  OptReplay.advanceRup certDb 27229 [(13251,41), (23958,121), (12412,105), (13239,57), (7304,512)] (by decide +kernel)
private theorem r27230 : OptReplay.Span certDb 27230 27231 :=
  OptReplay.advanceRup certDb 27230 [(22634,501), (1254,476), (19936,509), (27227,74), (27228,35), (1239,420), (222,453), (27226,405), (1233,18), (24511,429), (24636,436), (6667,27), (2773,413), (1236,512)] (by decide +kernel)
private theorem r27231 : OptReplay.Span certDb 27231 27232 :=
  OptReplay.advanceRup certDb 27231 [(25633,35), (1239,420), (6579,107), (6629,51), (6604,99), (6631,19), (1260,492), (1233,404), (2271,485), (2326,437), (8893,512)] (by decide +kernel)
private theorem r27232 : OptReplay.Span certDb 27232 27233 :=
  OptReplay.advanceRup certDb 27232 [(326,445), (3126,453), (8897,512)] (by decide +kernel)
private theorem r27233 : OptReplay.Span certDb 27233 27234 :=
  OptReplay.advanceRup certDb 27233 [(22634,501), (27230,90), (25633,35), (1239,420), (27231,75), (1248,460), (23437,59), (24091,123), (20077,67), (20120,27), (1236,412), (290,397), (27232,405), (1233,18), (19939,509), (7542,492), (1101,83), (8903,468), (20080,453), (23693,445), (8897,512)] (by decide +kernel)
private theorem r27234 : OptReplay.Span certDb 27234 27235 :=
  OptReplay.advanceRup certDb 27234 [(1263,500), (24897,444), (1961,512)] (by decide +kernel)
private theorem r27235 : OptReplay.Span certDb 27235 27236 :=
  OptReplay.advanceRup certDb 27235 [(27233,115), (1263,500), (25714,493), (1260,106), (22832,19), (1233,404), (98,397), (1949,429), (25429,453), (27234,421), (1239,34), (7532,388), (16982,444), (19885,99), (1911,485), (3036,437), (22815,51), (8893,512)] (by decide +kernel)
private theorem r27236 : OptReplay.Span certDb 27236 27237 :=
  OptReplay.advanceRup certDb 27236 [(19944,508), (1421,512)] (by decide +kernel)
private theorem r27237 : OptReplay.Span certDb 27237 27238 :=
  OptReplay.advanceRup certDb 27237 [(27233,115), (1263,500), (27235,461), (1248,74), (25623,27), (1236,412), (27236,405), (1233,18), (22832,107), (7037,51), (7035,59), (1260,492), (1882,445), (1884,437), (21392,512)] (by decide +kernel)
private theorem r27238 : OptReplay.Span certDb 27238 27239 :=
  OptReplay.advanceRup certDb 27238 [(1233,18), (1236,412), (1868,493), (224,445), (1260,106), (23576,437), (26672,51), (26675,59), (21392,512)] (by decide +kernel)
private theorem r27239 : OptReplay.Span certDb 27239 27240 :=
  OptReplay.advanceRup certDb 27239 [(1233,18), (27238,26), (6967,99), (1211,59), (23655,461), (1248,74), (6824,107), (23038,512)] (by decide +kernel)
private theorem r27240 : OptReplay.Span certDb 27240 27241 :=
  OptReplay.advanceRup certDb 27240 [(1263,500), (94,469), (86,493), (7540,490), (22764,437), (20,509), (26517,445), (1245,58), (7563,428), (1949,461), (25871,484), (1248,74), (1903,453), (23651,107), (18523,123), (8900,66), (17751,512)] (by decide +kernel)
private theorem r27241 : OptReplay.Span certDb 27241 27242 :=
  OptReplay.advanceRup certDb 27241 [(94,469), (1248,74), (26247,437), (7562,428), (26497,445), (1417,509), (1245,58), (18522,512)] (by decide +kernel)
private theorem r27242 : OptReplay.Span certDb 27242 27243 :=
  OptReplay.advanceRup certDb 27242 [(1263,500), (94,469), (86,493), (1245,444), (1906,485), (1961,421), (324,437), (1411,509), (1257,98), (26536,107), (26583,35), (23247,18), (8900,66), (24046,51), (6951,27), (20044,512)] (by decide +kernel)
private theorem r27243 : OptReplay.Span certDb 27243 27244 :=
  OptReplay.advanceRup certDb 27243 [(1263,500), (86,493), (98,397), (27240,477), (1254,90), (27241,460), (25429,453), (27242,58), (1163,35), (1161,67), (26530,43), (8900,106), (26507,19), (25771,512)] (by decide +kernel)
private theorem r27244 : OptReplay.Span certDb 27244 27245 :=
  OptReplay.advanceRup certDb 27244 [(26530,43), (26507,512)] (by decide +kernel)
private theorem r27245 : OptReplay.Span certDb 27245 27246 :=
  OptReplay.advanceRup certDb 27245 [(6426,11), (6427,3), (7268,512)] (by decide +kernel)
private theorem r27246 : OptReplay.Span certDb 27246 27247 :=
  OptReplay.advanceRup certDb 27246 [(23655,35), (27245,123), (7307,106), (6798,75), (19588,50), (6781,99), (1257,484), (19,509), (85,493), (1904,429), (18538,468), (1902,453), (24169,388), (1898,512)] (by decide +kernel)
private theorem r27247 : OptReplay.Span certDb 27247 27248 :=
  OptReplay.advanceRup certDb 27247 [(24048,508), (6806,27), (6843,51), (26529,512)] (by decide +kernel)
private theorem r27248 : OptReplay.Span certDb 27248 27249 :=
  OptReplay.advanceRup certDb 27248 [(27244,59), (1245,444), (17963,469), (27247,107), (19,485), (1401,437), (1410,421), (24358,493), (1405,453), (8900,66), (17962,27), (7217,51), (20044,512)] (by decide +kernel)
private theorem r27249 : OptReplay.Span certDb 27249 27250 :=
  OptReplay.advanceRup certDb 27249 [(23830,437), (1888,413), (21518,512)] (by decide +kernel)
private theorem r27250 : OptReplay.Span certDb 27250 27251 :=
  OptReplay.advanceRup certDb 27250 [(27244,59), (1245,444), (26521,453), (8900,512)] (by decide +kernel)
private theorem r27251 : OptReplay.Span certDb 27251 27252 :=
  OptReplay.advanceRup certDb 27251 [(1263,500), (27244,59), (1245,444), (21384,418), (23655,35), (27246,42), (26520,98), (17963,469), (27247,107), (27248,509), (25282,388), (24046,51), (24047,67), (27250,492), (23830,437), (1888,413), (27249,26), (18540,123), (21945,83), (21580,512)] (by decide +kernel)
private theorem r27252 : OptReplay.Span certDb 27252 27253 :=
  OptReplay.advanceRup certDb 27252 [(2937,443), (26206,499), (2943,403), (2603,483), (2788,475), (21868,507), (21384,418), (25963,459), (1263,500), (23489,395), (27243,405), (1233,18), (27244,59), (1245,444), (23650,493), (1248,74), (1158,67), (6798,107), (21517,98), (27250,43), (23543,512)] (by decide +kernel)
private theorem r27253 : OptReplay.Span certDb 27253 27254 :=
  OptReplay.advanceRup certDb 27253 [(2943,403), (26206,499), (23489,395), (2937,443), (2603,483), (2788,475), (21868,507), (21384,418), (25963,459), (27243,405), (1233,18), (1263,500), (7540,490), (27244,59), (1245,444), (27252,460), (27251,476), (22764,437), (27224,469), (224,413), (1891,485), (26533,429), (25149,512)] (by decide +kernel)
private theorem r27254 : OptReplay.Span certDb 27254 27255 :=
  OptReplay.advanceRup certDb 27254 [(21868,507), (26206,499), (2603,483), (21384,418), (25963,459), (23489,395), (2943,403), (7540,490), (2788,475), (2937,443), (1263,500), (27243,405), (1233,18), (27253,91), (1254,476), (22764,437), (25090,58), (26504,75), (25150,11), (1211,27), (7280,512)] (by decide +kernel)
private theorem r27255 : OptReplay.Span certDb 27255 27256 :=
  OptReplay.advanceRup certDb 27255 [(25649,35), (1105,11), (24607,99), (1101,83), (1254,476), (22634,501), (23489,395), (23356,74), (26675,107), (6350,123), (1211,27), (1209,51), (6674,43), (23249,67), (26015,405), (24511,429), (22433,413), (20469,509), (8885,436), (21602,468), (180,461), (18944,453), (2535,389), (16463,396), (19002,512)] (by decide +kernel)
private theorem r27256 : OptReplay.Span certDb 27256 27257 :=
  OptReplay.advanceRup certDb 27256 [(1254,476), (22634,501), (1105,11), (25649,35), (24607,99), (1257,484), (27255,59), (1245,444), (7298,66), (20104,461), (23249,75), (1248,512)] (by decide +kernel)
private theorem r27257 : OptReplay.Span certDb 27257 27258 :=
  OptReplay.advanceRup certDb 27257 [(19821,98), (6621,512)] (by decide +kernel)
private theorem r27258 : OptReplay.Span certDb 27258 27259 :=
  OptReplay.advanceRup certDb 27258 [(21384,418), (1248,460), (23669,107), (27257,27), (7280,10), (6669,67), (21552,492), (25424,421), (25653,388), (17093,436), (3036,512)] (by decide +kernel)
private theorem r27259 : OptReplay.Span certDb 27259 27260 :=
  OptReplay.advanceRup certDb 27259 [(27254,114), (26206,499), (2937,443), (2603,483), (21868,507), (21384,418), (25963,459), (2788,475), (1254,476), (2943,403), (23489,395), (7540,490), (27256,19), (1233,404), (26517,445), (1245,58), (27258,74), (26022,83), (22634,501), (22336,43), (1121,107), (1192,27), (7183,35), (6343,123), (6663,51), (6616,99), (6662,67), (21679,512)] (by decide +kernel)
private theorem r27260 : OptReplay.Span certDb 27260 27261 :=
  OptReplay.advanceRup certDb 27260 [(180,461), (2581,397), (342,413), (16463,512)] (by decide +kernel)
private theorem r27261 : OptReplay.Span certDb 27261 27262 :=
  OptReplay.advanceRup certDb 27261 [(1257,484), (19511,421), (18415,512)] (by decide +kernel)
private theorem r27262 : OptReplay.Span certDb 27262 27263 :=
  OptReplay.advanceRup certDb 27262 [(1254,476), (22459,428), (2761,453), (2269,493), (2923,469), (25521,512)] (by decide +kernel)
private theorem r27263 : OptReplay.Span certDb 27263 27264 :=
  OptReplay.advanceRup certDb 27263 [(1233,404), (1257,484), (27260,437), (26022,83), (7269,2), (1254,476), (26517,445), (1245,58), (22634,501), (27261,50), (6354,123), (1206,43), (25460,461), (22459,428), (27262,413), (18240,493), (16463,396), (8900,452), (2572,512)] (by decide +kernel)
private theorem r27264 : OptReplay.Span certDb 27264 27265 :=
  OptReplay.advanceRup certDb 27264 [(1254,476), (1233,404), (26517,445), (1245,58), (27258,74), (26022,83), (7540,490), (1257,484), (27260,437), (27263,34), (1102,51), (6349,123), (21518,412), (181,461), (27262,512)] (by decide +kernel)
private theorem r27265 : OptReplay.Span certDb 27265 27266 :=
  OptReplay.advanceRup certDb 27265 [(1061,123), (26022,83), (27260,437), (25833,412), (181,461), (27262,512)] (by decide +kernel)
private theorem r27266 : OptReplay.Span certDb 27266 27267 :=
  OptReplay.advanceRup certDb 27266 [(2778,421), (342,437), (7554,512)] (by decide +kernel)
private theorem r27267 : OptReplay.Span certDb 27267 27268 :=
  OptReplay.advanceRup certDb 27267 [(2285,453), (373,389), (19002,512)] (by decide +kernel)
private theorem r27268 : OptReplay.Span certDb 27268 27269 :=
  OptReplay.advanceRup certDb 27268 [(1254,476), (1233,404), (26517,445), (1245,58), (27258,74), (26022,83), (22634,501), (21384,418), (27264,98), (1061,123), (27265,485), (27266,413), (25833,436), (1482,509), (22266,492), (21602,468), (19571,512)] (by decide +kernel)
private theorem r27269 : OptReplay.Span certDb 27269 27270 :=
  OptReplay.advanceRup certDb 27269 [(1254,476), (21384,418), (26333,123), (6596,35), (1124,43), (6595,51), (20412,99), (21629,428), (20169,512)] (by decide +kernel)
private theorem r27270 : OptReplay.Span certDb 27270 27271 :=
  OptReplay.advanceRup certDb 27270 [(26022,83), (21384,418), (6660,35), (6617,99), (6659,51), (6339,123), (7165,43), (21629,428), (20169,512)] (by decide +kernel)
private theorem r27271 : OptReplay.Span certDb 27271 27272 :=
  OptReplay.advanceRup certDb 27271 [(27254,114), (21868,507), (26206,499), (2603,483), (21384,418), (25963,459), (23489,395), (2943,403), (7540,490), (2788,475), (2937,443), (1254,476), (27256,19), (1233,404), (26517,445), (1245,58), (27258,74), (26022,83), (27259,11), (27269,107), (27270,67), (7269,2), (27268,26), (6682,51), (6676,35), (1138,99), (1075,123), (7238,43), (21629,428), (20169,512)] (by decide +kernel)
private theorem r27272 : OptReplay.Span certDb 27272 27273 :=
  OptReplay.advanceRup certDb 27272 [(6607,99), (6641,19), (20120,66), (1257,484), (1233,404), (1161,59), (1158,75), (1245,444), (1248,460), (25436,420), (24974,512)] (by decide +kernel)
private theorem r27273 : OptReplay.Span certDb 27273 27274 :=
  OptReplay.advanceRup certDb 27273 [(1248,460), (23437,59), (1245,444), (25436,420), (24974,512)] (by decide +kernel)
private theorem r27274 : OptReplay.Span certDb 27274 27275 :=
  OptReplay.advanceRup certDb 27274 [(1233,404), (27272,27), (25633,35), (1257,484), (27273,74), (26022,83), (27222,58), (6579,107), (6629,51), (6630,43), (1158,67), (1070,123), (27261,436), (19511,421), (342,413), (1469,509), (26185,468), (26174,512)] (by decide +kernel)
private theorem r27275 : OptReplay.Span certDb 27275 27276 :=
  OptReplay.advanceRup certDb 27275 [(27274,98), (1095,51), (6606,59), (23247,106), (21514,512)] (by decide +kernel)
private theorem r27276 : OptReplay.Span certDb 27276 27277 :=
  OptReplay.advanceRup certDb 27276 [(27275,18), (6631,75), (6633,67), (24944,107), (6637,59), (1248,460), (1245,444), (23575,493), (17708,453), (8900,512)] (by decide +kernel)
private theorem r27277 : OptReplay.Span certDb 27277 27278 :=
  OptReplay.advanceRup certDb 27277 [(26206,499), (21868,507), (2943,403), (2937,443), (2603,483), (2788,475), (21384,418), (25963,459), (27254,114), (22634,501), (27271,90), (27276,512)] (by decide +kernel)
private theorem r27278 : OptReplay.Span certDb 27278 27279 :=
  OptReplay.advanceRup certDb 27278 [(21868,507), (27277,411), (21382,482), (2339,491), (2602,419), (26206,499), (7540,394), (27237,474), (2789,512)] (by decide +kernel)
private theorem r27279 : OptReplay.Span certDb 27279 27280 :=
  OptReplay.advanceRup certDb 27279 [(22749,451), (2793,475), (2946,419), (332,443), (7553,512)] (by decide +kernel)
private theorem r27280 : OptReplay.Span certDb 27280 27281 :=
  OptReplay.advanceRup certDb 27280 [(27224,469), (24221,421), (25714,461), (1868,413), (24503,429), (22944,512)] (by decide +kernel)
private theorem r27281 : OptReplay.Span certDb 27281 27282 :=
  OptReplay.advanceRup certDb 27281 [(20,509), (27280,493), (1260,106), (7563,428), (26569,75), (26533,461), (1248,512)] (by decide +kernel)
private theorem r27282 : OptReplay.Span certDb 27282 27283 :=
  OptReplay.advanceRup certDb 27282 [(26022,83), (26333,123), (27219,11), (6596,35), (6595,51), (26675,19), (6597,27), (1124,43), (1239,420), (25249,413), (2329,493), (1470,509), (184,437), (26065,512)] (by decide +kernel)
private theorem r27283 : OptReplay.Span certDb 27283 27284 :=
  OptReplay.advanceRup certDb 27283 [(1248,74), (1254,476), (25871,484), (27282,107), (1260,492), (23630,509), (25954,512)] (by decide +kernel)
private theorem r27284 : OptReplay.Span certDb 27284 27285 :=
  OptReplay.advanceRup certDb 27284 [(1254,476), (25957,404), (1248,74), (26022,83), (27283,429), (1242,42), (6664,35), (1124,107), (6620,99), (26023,512)] (by decide +kernel)
private theorem r27285 : OptReplay.Span certDb 27285 27286 :=
  OptReplay.advanceRup certDb 27285 [(1263,114), (1124,107), (6650,83), (1260,492), (18058,468), (26429,512)] (by decide +kernel)
private theorem r27286 : OptReplay.Span certDb 27286 27287 :=
  OptReplay.advanceRup certDb 27286 [(17093,436), (2325,512)] (by decide +kernel)
private theorem r27287 : OptReplay.Span certDb 27287 27288 :=
  OptReplay.advanceRup certDb 27287 [(20078,58), (1254,476), (27281,501), (1263,114), (25957,404), (27284,460), (18183,11), (27285,43), (1242,428), (27286,493), (1260,106), (23669,74), (6597,27), (27282,485), (25249,413), (26761,512)] (by decide +kernel)
private theorem r27288 : OptReplay.Span certDb 27288 27289 :=
  OptReplay.advanceRup certDb 27288 [(27231,75), (23437,512)] (by decide +kernel)
private theorem r27289 : OptReplay.Span certDb 27289 27290 :=
  OptReplay.advanceRup certDb 27289 [(25946,451), (2591,483), (26809,459), (26607,491), (7567,512)] (by decide +kernel)
private theorem r27290 : OptReplay.Span certDb 27290 27291 :=
  OptReplay.advanceRup certDb 27290 [(21868,507), (23119,499), (7561,442), (332,403), (25320,419), (7540,394), (21384,482), (294,459), (20094,445), (23647,453), (20078,58), (27287,90), (16982,35), (1070,123), (27288,115), (1239,420), (1263,500), (21917,27), (22126,75), (1248,460), (25714,493), (1260,106), (6768,99), (21515,50), (26675,19), (6802,11), (6792,83), (25448,512)] (by decide +kernel)
private theorem r27291 : OptReplay.Span certDb 27291 27292 :=
  OptReplay.advanceRup certDb 27291 [(1263,500), (1163,35), (1161,67), (27244,19), (1233,404), (86,493), (25772,512)] (by decide +kernel)
private theorem r27292 : OptReplay.Span certDb 27292 27293 :=
  OptReplay.advanceRup certDb 27292 [(1263,500), (27291,59), (1245,444), (26538,42), (26539,98), (26527,476), (22616,493), (20,509), (27224,469), (23644,460), (18501,512)] (by decide +kernel)
private theorem r27293 : OptReplay.Span certDb 27293 27294 :=
  OptReplay.advanceRup certDb 27293 [(27292,114), (22634,501), (27276,512)] (by decide +kernel)
private theorem r27294 : OptReplay.Span certDb 27294 27295 :=
  OptReplay.advanceRup certDb 27294 [(22634,501), (26518,404), (221,453), (25132,421), (20092,493), (22757,397), (20104,461), (23624,428), (24957,509), (1248,74), (17969,469), (26022,83), (8903,122), (26333,107), (6339,67), (8900,512)] (by decide +kernel)
private theorem r27295 : OptReplay.Span certDb 27295 27296 :=
  OptReplay.advanceRup certDb 27295 [(26022,83), (1245,58), (17779,99), (19839,35), (8903,122), (20106,43), (1257,484), (26333,107), (6339,67), (25831,512)] (by decide +kernel)
private theorem r27296 : OptReplay.Span certDb 27296 27297 :=
  OptReplay.advanceRup certDb 27296 [(22634,501), (1254,476), (27294,445), (1245,58), (25957,404), (21868,507), (1248,74), (26022,83), (17968,469), (27295,508), (1482,437), (7562,428), (1514,453), (18523,123), (17751,67), (8900,106), (26675,19), (1121,11), (27269,512)] (by decide +kernel)
private theorem r27297 : OptReplay.Span certDb 27297 27298 :=
  OptReplay.advanceRup certDb 27297 [(22634,501), (27279,403), (27290,490), (294,459), (2038,499), (2387,443), (2353,483), (22749,451), (7553,418), (27293,91), (1254,476), (27294,445), (1245,58), (25957,404), (27296,460), (19492,107), (27257,27), (218,453), (8900,66), (6617,99), (6344,123), (6668,51), (26514,43), (1257,484), (26013,512)] (by decide +kernel)
private theorem r27298 : OptReplay.Span certDb 27298 27299 :=
  OptReplay.advanceRup certDb 27298 [(25673,421), (17093,436), (25653,388), (3036,512)] (by decide +kernel)
private theorem r27299 : OptReplay.Span certDb 27299 27300 :=
  OptReplay.advanceRup certDb 27299 [(27290,490), (294,459), (2038,499), (27279,403), (2387,443), (2353,483), (22749,451), (7553,418), (27293,91), (1254,476), (22634,501), (27294,445), (1245,58), (25957,404), (27297,492), (27298,461), (1248,74), (23630,509), (26022,83), (18528,469), (17779,99), (8903,122), (20106,43), (1257,484), (6343,11), (23552,51), (6342,27), (1242,428), (25832,512)] (by decide +kernel)
private theorem r27300 : OptReplay.Span certDb 27300 27301 :=
  OptReplay.advanceRup certDb 27300 [(1263,500), (27224,469), (20,509), (22616,493), (1248,74), (23644,445), (18532,43), (1245,58), (26534,512)] (by decide +kernel)
private theorem r27301 : OptReplay.Span certDb 27301 27302 :=
  OptReplay.advanceRup certDb 27301 [(27290,490), (22749,451), (294,459), (2038,499), (27279,403), (2387,443), (2353,483), (7553,418), (27293,91), (1254,476), (27299,115), (1263,500), (22616,493), (20,509), (27224,469), (27300,460), (26533,429), (18501,99), (19786,485), (1257,512)] (by decide +kernel)
private theorem r27302 : OptReplay.Span certDb 27302 27303 :=
  OptReplay.advanceRup certDb 27302 [(22881,113), (12879,49), (12893,33), (7294,512)] (by decide +kernel)
private theorem r27303 : OptReplay.Span certDb 27303 27304 :=
  OptReplay.advanceRup certDb 27303 [(3925,285), (396,381), (3879,357), (4796,261), (7456,512)] (by decide +kernel)
private theorem r27304 : OptReplay.Span certDb 27304 27305 :=
  OptReplay.advanceRup certDb 27304 [(5094,295), (3322,383), (7296,38), (7345,126), (6301,512)] (by decide +kernel)
private theorem r27305 : OptReplay.Span certDb 27305 27306 :=
  OptReplay.advanceRup certDb 27305 [(372,399), (364,415), (80,503), (255,439), (23578,463), (22499,479), (7545,512)] (by decide +kernel)
private theorem r27306 : OptReplay.Span certDb 27306 27307 :=
  OptReplay.advanceRup certDb 27306 [(1251,466), (21868,507), (21382,482), (99,499), (2334,475), (8903,512)] (by decide +kernel)
private theorem r27307 : OptReplay.Span certDb 27307 27308 :=
  OptReplay.advanceRup certDb 27307 [(1161,67), (24853,114), (20120,512)] (by decide +kernel)
private theorem r27308 : OptReplay.Span certDb 27308 27309 :=
  OptReplay.advanceRup certDb 27308 [(651,339), (486,371), (22752,379), (4886,347), (7512,512)] (by decide +kernel)
private theorem r27309 : OptReplay.Span certDb 27309 27310 :=
  OptReplay.advanceRup certDb 27309 [(119,473), (2156,441), (7551,512)] (by decide +kernel)
private theorem r27310 : OptReplay.Span certDb 27310 27311 :=
  OptReplay.advanceRup certDb 27310 [(123,401), (24465,465), (2160,385), (7527,512)] (by decide +kernel)
private theorem r27311 : OptReplay.Span certDb 27311 27312 :=
  OptReplay.advanceRup certDb 27311 [(23533,489), (7527,464), (25644,481), (276,457), (7566,512)] (by decide +kernel)
private theorem r27312 : OptReplay.Span certDb 27312 27313 :=
  OptReplay.advanceRup certDb 27312 [(22751,331), (20431,355), (26663,258), (7504,362), (3530,512)] (by decide +kernel)
private theorem r27313 : OptReplay.Span certDb 27313 27314 :=
  OptReplay.advanceRup certDb 27313 [(477,371), (535,275), (3515,339), (23461,512)] (by decide +kernel)
private theorem r27314 : OptReplay.Span certDb 27314 27315 :=
  OptReplay.advanceRup certDb 27314 [(27312,307), (7472,314), (7451,258), (3605,512)] (by decide +kernel)
private theorem r27315 : OptReplay.Span certDb 27315 27316 :=
  OptReplay.advanceRup certDb 27315 [(25736,377), (22416,273), (5172,329), (693,289), (4157,369), (578,353), (25762,313), (5248,297), (658,337), (26489,281), (26873,512)] (by decide +kernel)
private theorem r27316 : OptReplay.Span certDb 27316 27317 :=
  OptReplay.advanceRup certDb 27316 [(23485,507), (20429,483), (21382,410), (22749,395), (21380,418), (2046,499), (22753,512)] (by decide +kernel)
private theorem r27317 : OptReplay.Span certDb 27317 27318 :=
  OptReplay.advanceRup certDb 27317 [(22749,395), (20429,483), (27316,459), (21385,466), (20149,490), (25617,499), (25787,475), (26528,512)] (by decide +kernel)
private theorem r27318 : OptReplay.Span certDb 27318 27319 :=
  OptReplay.advanceRup certDb 27318 [(25231,489), (54,481), (1624,457), (7566,512)] (by decide +kernel)
private theorem r27319 : OptReplay.Span certDb 27319 27320 :=
  OptReplay.advanceRup certDb 27319 [(23437,74), (6581,107), (17895,493), (1260,512)] (by decide +kernel)
private theorem r27320 : OptReplay.Span certDb 27320 27321 :=
  OptReplay.advanceRup certDb 27320 [(27224,477), (22665,107), (1260,492), (22120,122), (87,397), (6343,11), (8880,512)] (by decide +kernel)
private theorem r27321 : OptReplay.Span certDb 27321 27322 :=
  OptReplay.advanceRup certDb 27321 [(27320,501), (17903,493), (1260,106), (22497,445), (17124,429), (26093,509), (7563,512)] (by decide +kernel)
private theorem r27322 : OptReplay.Span certDb 27322 27323 :=
  OptReplay.advanceRup certDb 27322 [(27319,91), (27321,421), (1239,34), (26104,509), (6349,123), (6596,107), (8888,428), (1260,492), (23508,512)] (by decide +kernel)
private theorem r27323 : OptReplay.Span certDb 27323 27324 :=
  OptReplay.advanceRup certDb 27323 [(26022,83), (27319,91), (1124,107), (1206,51), (6620,99), (6674,19), (6675,11), (6664,35), (7180,27), (1260,492), (22643,501), (17901,512)] (by decide +kernel)
private theorem r27324 : OptReplay.Span certDb 27324 27325 :=
  OptReplay.advanceRup certDb 27324 [(27317,426), (23485,507), (20056,467), (7571,474), (22117,411), (232,443), (21383,402), (3135,419), (2362,491), (22753,459), (27323,43), (27322,413), (1236,26), (6676,35), (6597,107), (6342,123), (22123,501), (1260,492), (17903,512)] (by decide +kernel)
private theorem r27325 : OptReplay.Span certDb 27325 27326 :=
  OptReplay.advanceRup certDb 27325 [(27317,426), (23485,507), (20056,467), (7571,474), (22117,411), (232,443), (21383,402), (3135,419), (21382,482), (2362,491), (22753,459), (27324,75), (1248,460), (24161,492), (17903,500), (25714,512)] (by decide +kernel)
private theorem r27326 : OptReplay.Span certDb 27326 27327 :=
  OptReplay.advanceRup certDb 27326 [(21,509), (27224,477), (26531,388), (25714,493), (1939,421), (1260,106), (1239,34), (1124,43), (26780,512)] (by decide +kernel)
private theorem r27327 : OptReplay.Span certDb 27327 27328 :=
  OptReplay.advanceRup certDb 27327 [(27317,426), (23485,507), (20056,467), (7571,474), (22117,411), (232,443), (21383,402), (3135,419), (2362,491), (22753,459), (27325,115), (1263,500), (27224,477), (21,509), (27326,461), (1248,74), (23651,107), (1260,492), (87,397), (1873,389), (7543,412), (24325,420), (22126,91), (23694,429), (8880,10), (17892,512)] (by decide +kernel)
private theorem r27328 : OptReplay.Span certDb 27328 27329 :=
  OptReplay.advanceRup certDb 27328 [(25714,461), (23650,512)] (by decide +kernel)
private theorem r27329 : OptReplay.Span certDb 27329 27330 :=
  OptReplay.advanceRup certDb 27329 [(1236,26), (21,509), (27224,477), (17890,91), (1120,43), (1121,11), (8880,396), (6375,123), (22136,429), (8888,512)] (by decide +kernel)
private theorem r27330 : OptReplay.Span certDb 27330 27331 :=
  OptReplay.advanceRup certDb 27330 [(1263,500), (93,437), (27224,477), (21,509), (27328,493), (1260,106), (25337,413), (1236,26), (27329,75), (18505,99), (1248,460), (26531,388), (24350,421), (1898,485), (1942,397), (1239,34), (8893,50), (22815,512)] (by decide +kernel)
private theorem r27331 : OptReplay.Span certDb 27331 27332 :=
  OptReplay.advanceRup certDb 27331 [(22753,459), (23485,507), (27317,426), (20056,467), (7571,474), (22117,411), (232,443), (2362,491), (21383,402), (3135,419), (27327,59), (1245,444), (27330,114), (21382,482), (1260,106), (24161,461), (23658,75), (1248,512)] (by decide +kernel)
private theorem r27332 : OptReplay.Span certDb 27332 27333 :=
  OptReplay.advanceRup certDb 27332 [(27317,426), (23485,507), (20056,467), (7571,474), (22117,411), (232,443), (21383,402), (3135,419), (2362,491), (22753,459), (27327,59), (1245,444), (27331,492), (17903,500), (25714,461), (23650,512)] (by decide +kernel)
private theorem r27333 : OptReplay.Span certDb 27333 27334 :=
  OptReplay.advanceRup certDb 27333 [(24358,509), (27328,501), (7572,512)] (by decide +kernel)
private theorem r27334 : OptReplay.Span certDb 27334 27335 :=
  OptReplay.advanceRup certDb 27334 [(1263,114), (7572,508), (6652,27), (26090,413), (1236,512)] (by decide +kernel)
private theorem r27335 : OptReplay.Span certDb 27335 27336 :=
  OptReplay.advanceRup certDb 27335 [(27333,445), (1245,58), (27334,500), (20274,421), (25714,461), (1239,34), (1248,74), (7100,512)] (by decide +kernel)
private theorem r27336 : OptReplay.Span certDb 27336 27337 :=
  OptReplay.advanceRup certDb 27336 [(1251,82), (27335,493), (1260,106), (6586,115), (23651,75), (6813,51), (1248,460), (19620,413), (19608,27), (1236,512)] (by decide +kernel)
private theorem r27337 : OptReplay.Span certDb 27337 27338 :=
  OptReplay.advanceRup certDb 27337 [(1260,106), (324,405), (321,429), (16462,10), (1126,43), (6383,123), (8888,512)] (by decide +kernel)
private theorem r27338 : OptReplay.Span certDb 27338 27339 :=
  OptReplay.advanceRup certDb 27338 [(7297,34), (1263,500), (23485,507), (27317,426), (20056,467), (7571,474), (232,443), (22753,459), (22117,411), (2362,491), (21383,402), (3135,419), (27332,469), (22749,395), (19606,477), (27336,59), (1245,444), (1251,82), (27335,493), (1260,106), (27337,437), (8893,484), (1911,405), (1908,429), (16462,10), (21394,42), (1126,512)] (by decide +kernel)
private theorem r27339 : OptReplay.Span certDb 27339 27340 :=
  OptReplay.advanceRup certDb 27339 [(27332,469), (23485,507), (27317,426), (20056,467), (7571,474), (232,443), (22753,459), (22117,411), (2362,491), (21383,402), (3135,419), (22749,395), (19606,477), (27336,59), (1245,444), (1263,500), (1251,82), (27335,493), (1260,106), (16860,509), (25282,388), (7297,34), (23655,19), (27338,396), (1967,437), (1901,485), (8893,512)] (by decide +kernel)
private theorem r27340 : OptReplay.Span certDb 27340 27341 :=
  OptReplay.advanceRup certDb 27340 [(1263,500), (23485,507), (27317,426), (20056,467), (7571,474), (232,443), (22753,459), (22117,411), (2362,491), (21383,402), (3135,419), (27332,469), (22749,395), (19606,477), (27336,59), (1245,444), (1251,82), (27335,493), (1260,106), (18505,99), (16860,509), (27339,50), (6815,11), (6381,123), (1181,43), (7023,91), (18022,429), (8888,512)] (by decide +kernel)
private theorem r27341 : OptReplay.Span certDb 27341 27342 :=
  OptReplay.advanceRup certDb 27341 [(23485,507), (27317,426), (20056,467), (7571,474), (232,443), (22753,459), (22117,411), (2362,491), (21383,402), (3135,419), (27332,469), (22749,395), (19606,477), (27336,59), (1245,444), (1263,500), (27340,27), (1236,412), (290,397), (1950,421), (19620,50), (22815,35), (1239,512)] (by decide +kernel)
private theorem r27342 : OptReplay.Span certDb 27342 27343 :=
  OptReplay.advanceRup certDb 27342 [(26877,501), (19426,396), (7572,508), (24204,484), (1461,512)] (by decide +kernel)
private theorem r27343 : OptReplay.Span certDb 27343 27344 :=
  OptReplay.advanceRup certDb 27343 [(23485,507), (27317,426), (20056,467), (7571,474), (232,443), (22753,459), (22117,411), (2362,491), (21383,402), (3135,419), (27332,469), (22749,395), (19606,477), (27336,59), (1245,444), (1251,82), (27335,493), (1260,106), (21382,482), (27342,115), (1263,500), (27341,74), (1120,43), (1121,11), (25113,99), (6809,3), (6369,123), (7268,34), (16860,509), (8888,428), (6797,91), (18022,512)] (by decide +kernel)
private theorem r27344 : OptReplay.Span certDb 27344 27345 :=
  OptReplay.advanceRup certDb 27344 [(27317,426), (20056,467), (22749,395), (23485,507), (22753,459), (7571,474), (22117,411), (232,443), (2362,491), (21383,402), (3135,419), (27332,469), (1251,82), (19606,477), (27336,59), (1245,444), (27343,461), (1248,74), (26022,115), (25113,99), (1177,51), (1263,500), (19873,413), (23642,437), (7543,396), (7562,428), (22136,512)] (by decide +kernel)
private theorem r27345 : OptReplay.Span certDb 27345 27346 :=
  OptReplay.advanceRup certDb 27345 [(26535,42), (7034,512)] (by decide +kernel)
private theorem r27346 : OptReplay.Span certDb 27346 27347 :=
  OptReplay.advanceRup certDb 27346 [(7464,330), (7482,322), (24877,307), (565,355), (4044,371), (7481,512)] (by decide +kernel)
private theorem r27347 : OptReplay.Span certDb 27347 27348 :=
  OptReplay.advanceRup certDb 27347 [(25736,257), (17614,289), (7447,296), (3691,345), (3732,281), (7462,512)] (by decide +kernel)
private theorem r27348 : OptReplay.Span certDb 27348 27349 :=
  OptReplay.advanceRup certDb 27348 [(4803,349), (4590,357), (4993,317), (1256,96), (26458,512)] (by decide +kernel)
private theorem r27349 : OptReplay.Span certDb 27349 27350 :=
  OptReplay.advanceRup certDb 27349 [(12581,97), (17641,33), (17645,512)] (by decide +kernel)
private theorem r27350 : OptReplay.Span certDb 27350 27351 :=
  OptReplay.advanceRup certDb 27350 [(27349,41), (13014,1), (13013,9), (7264,512)] (by decide +kernel)
private theorem r27351 : OptReplay.Span certDb 27351 27352 :=
  OptReplay.advanceRup certDb 27351 [(27349,41), (24373,113), (27350,49), (7303,72), (7294,96), (23930,512)] (by decide +kernel)
private theorem r27352 : OptReplay.Span certDb 27352 27353 :=
  OptReplay.advanceRup certDb 27352 [(27349,41), (27351,32), (21291,73), (13008,49), (7303,512)] (by decide +kernel)
private theorem r27353 : OptReplay.Span certDb 27353 27354 :=
  OptReplay.advanceRup certDb 27353 [(469,341), (3359,381), (8902,512)] (by decide +kernel)
private theorem r27354 : OptReplay.Span certDb 27354 27355 :=
  OptReplay.advanceRup certDb 27354 [(3363,277), (26599,512)] (by decide +kernel)
private theorem r27355 : OptReplay.Span certDb 27355 27356 :=
  OptReplay.advanceRup certDb 27355 [(200,481), (3147,409), (21388,512)] (by decide +kernel)
private theorem r27356 : OptReplay.Span certDb 27356 27357 :=
  OptReplay.advanceRup certDb 27356 [(383,359), (25098,318), (20124,512)] (by decide +kernel)
private theorem r27357 : OptReplay.Span certDb 27357 27358 :=
  OptReplay.advanceRup certDb 27357 [(23455,388), (3036,512)] (by decide +kernel)
private theorem r27358 : OptReplay.Span certDb 27358 27359 :=
  OptReplay.advanceRup certDb 27358 [(10659,121), (19169,512)] (by decide +kernel)
private theorem r27359 : OptReplay.Span certDb 27359 27360 :=
  OptReplay.advanceRup certDb 27359 [(23957,97), (24017,512)] (by decide +kernel)
private theorem r27360 : OptReplay.Span certDb 27360 27361 :=
  OptReplay.advanceRup certDb 27360 [(2972,409), (2645,481), (21388,512)] (by decide +kernel)
private theorem r27361 : OptReplay.Span certDb 27361 27362 :=
  OptReplay.advanceRup certDb 27361 [(27358,1), (25529,25), (13254,97), (10655,121), (7266,512)] (by decide +kernel)
private theorem r27362 : OptReplay.Span certDb 27362 27363 :=
  OptReplay.advanceRup certDb 27362 [(18943,495), (20261,511), (21834,431), (7565,512)] (by decide +kernel)
private theorem r27363 : OptReplay.Span certDb 27363 27364 :=
  OptReplay.advanceRup certDb 27363 [(26814,495), (1372,511), (7565,512)] (by decide +kernel)
private theorem r27364 : OptReplay.Span certDb 27364 27365 :=
  OptReplay.advanceRup certDb 27364 [(24333,349), (25852,512)] (by decide +kernel)
private theorem r27365 : OptReplay.Span certDb 27365 27366 :=
  OptReplay.advanceRup certDb 27365 [(729,303), (593,351), (555,359), (392,383), (23198,319), (7515,374), (7497,366), (7487,326), (19279,512)] (by decide +kernel)
private theorem r27366 : OptReplay.Span certDb 27366 27367 :=
  OptReplay.advanceRup certDb 27366 [(24366,269), (27138,277), (24367,324), (7466,372), (3921,512)] (by decide +kernel)
private theorem r27367 : OptReplay.Span certDb 27367 27368 :=
  OptReplay.advanceRup certDb 27367 [(1256,352), (25226,377), (4096,369), (624,281), (25212,289), (8891,512)] (by decide +kernel)
private theorem r27368 : OptReplay.Span certDb 27368 27369 :=
  OptReplay.advanceRup certDb 27368 [(1256,352), (489,369), (4430,289), (8891,512)] (by decide +kernel)
private theorem r27369 : OptReplay.Span certDb 27369 27370 :=
  OptReplay.advanceRup certDb 27369 [(13079,1), (10090,121), (7266,512)] (by decide +kernel)
private theorem r27370 : OptReplay.Span certDb 27370 27371 :=
  OptReplay.advanceRup certDb 27370 [(25284,317), (395,381), (3957,301), (7495,512)] (by decide +kernel)
private theorem r27371 : OptReplay.Span certDb 27371 27372 :=
  OptReplay.advanceRup certDb 27371 [(4941,271), (3807,375), (7468,512)] (by decide +kernel)
private theorem r27372 : OptReplay.Span certDb 27372 27373 :=
  OptReplay.advanceRup certDb 27372 [(211,455), (2725,407), (7536,512)] (by decide +kernel)
private theorem r27373 : OptReplay.Span certDb 27373 27374 :=
  OptReplay.advanceRup certDb 27373 [(22634,474), (22665,107), (26563,491), (1260,512)] (by decide +kernel)
private theorem r27374 : OptReplay.Span certDb 27374 27375 :=
  OptReplay.advanceRup certDb 27374 [(19,509), (89,421), (85,493), (7563,444), (19786,477), (7532,396), (25282,461), (1957,437), (22204,512)] (by decide +kernel)
private theorem r27375 : OptReplay.Span certDb 27375 27376 :=
  OptReplay.advanceRup certDb 27375 [(7475,286), (19516,375), (7458,326), (586,351), (7515,382), (3318,512)] (by decide +kernel)
private theorem r27376 : OptReplay.Span certDb 27376 27377 :=
  OptReplay.advanceRup certDb 27376 [(23595,281), (4105,329), (502,265), (7462,512)] (by decide +kernel)
private theorem r27377 : OptReplay.Span certDb 27377 27378 :=
  OptReplay.advanceRup certDb 27377 [(23594,264), (742,512)] (by decide +kernel)
private theorem r27378 : OptReplay.Span certDb 27378 27379 :=
  OptReplay.advanceRup certDb 27378 [(27317,426), (22749,395), (22399,507), (2384,491), (25963,459), (26425,512)] (by decide +kernel)
private theorem r27379 : OptReplay.Span certDb 27379 27380 :=
  OptReplay.advanceRup certDb 27379 [(1748,433), (1643,497), (7550,512)] (by decide +kernel)
private theorem r27380 : OptReplay.Span certDb 27380 27381 :=
  OptReplay.advanceRup certDb 27380 [(125,497), (25052,440), (19094,512)] (by decide +kernel)
private theorem r27381 : OptReplay.Span certDb 27381 27382 :=
  OptReplay.advanceRup certDb 27381 [(370,409), (121,497), (22894,489), (281,425), (19094,441), (7559,512)] (by decide +kernel)
private theorem r27382 : OptReplay.Span certDb 27382 27383 :=
  OptReplay.advanceRup certDb 27382 [(27277,411), (20056,451), (7476,280), (7502,320), (5052,512)] (by decide +kernel)
private theorem r27383 : OptReplay.Span certDb 27383 27384 :=
  OptReplay.advanceRup certDb 27383 [(659,297), (27382,427), (27317,451), (21386,256), (7502,320), (658,512)] (by decide +kernel)
private theorem r27384 : OptReplay.Span certDb 27384 27385 :=
  OptReplay.advanceRup certDb 27384 [(21868,507), (27277,411), (21382,482), (2602,419), (2339,491), (26206,499), (293,459), (2945,403), (2789,475), (27233,115), (27278,91), (21383,442), (1263,500), (1254,476), (24221,421), (27224,469), (1239,34), (27239,404), (98,397), (1927,389), (7532,428), (26505,445), (26533,461), (1248,74), (25871,484), (21906,453), (1909,413), (22463,512)] (by decide +kernel)
private theorem r27385 : OptReplay.Span certDb 27385 27386 :=
  OptReplay.advanceRup certDb 27385 [(85,493), (19,509), (1260,106), (23651,59), (1245,444), (1891,477), (23642,437), (24644,512)] (by decide +kernel)
private theorem r27386 : OptReplay.Span certDb 27386 27387 :=
  OptReplay.advanceRup certDb 27386 [(23642,437), (23650,493), (7562,428), (1260,106), (7568,452), (3114,397), (1121,11), (8880,512)] (by decide +kernel)
private theorem r27387 : OptReplay.Span certDb 27387 27388 :=
  OptReplay.advanceRup certDb 27387 [(27385,485), (18093,83), (27386,445), (1245,58), (23470,492), (7183,11), (87,397), (8880,512)] (by decide +kernel)
private theorem r27388 : OptReplay.Span certDb 27388 27389 :=
  OptReplay.advanceRup certDb 27388 [(27387,476), (17786,413), (23644,445), (1236,26), (1245,58), (7182,512)] (by decide +kernel)
private theorem r27389 : OptReplay.Span certDb 27389 27390 :=
  OptReplay.advanceRup certDb 27389 [(1263,500), (27388,460), (25714,493), (1260,106), (19885,99), (23651,59), (1121,11), (6821,51), (6823,3), (23655,19), (23055,26), (22567,477), (7174,67), (18093,83), (7269,512)] (by decide +kernel)
private theorem r27390 : OptReplay.Span certDb 27390 27391 :=
  OptReplay.advanceRup certDb 27390 [(1245,444), (19885,99), (98,405), (1901,485), (1957,437), (1953,453), (23613,421), (8893,50), (16479,66), (6828,512)] (by decide +kernel)
private theorem r27391 : OptReplay.Span certDb 27391 27392 :=
  OptReplay.advanceRup certDb 27391 [(1263,500), (1248,460), (25714,493), (1260,106), (19885,99), (18104,59), (23655,19), (1245,444), (27390,397), (8880,10), (22815,51), (1126,43), (21669,421), (19873,413), (7306,82), (18105,485), (19611,27), (7287,512)] (by decide +kernel)
private theorem r27392 : OptReplay.Span certDb 27392 27393 :=
  OptReplay.advanceRup certDb 27392 [(7540,402), (1263,500), (27389,75), (1248,460), (25714,493), (1260,106), (19885,99), (27391,476), (20,509), (26533,429), (22567,50), (21525,43), (6380,123), (8888,512)] (by decide +kernel)
private theorem r27393 : OptReplay.Span certDb 27393 27394 :=
  OptReplay.advanceRup certDb 27393 [(23289,59), (1248,460), (1245,444), (20104,477), (7572,508), (23374,396), (24204,484), (1461,512)] (by decide +kernel)
private theorem r27394 : OptReplay.Span certDb 27394 27395 :=
  OptReplay.advanceRup certDb 27394 [(27392,114), (1102,51), (25649,19), (26877,501), (27393,74), (26022,83), (6590,107), (6664,43), (6666,27), (23235,58), (1260,492), (1236,412), (7183,11), (6349,123), (19641,397), (26091,509), (18281,461), (8888,428), (8880,476), (2269,485), (25871,405), (24511,512)] (by decide +kernel)
private theorem r27395 : OptReplay.Span certDb 27395 27396 :=
  OptReplay.advanceRup certDb 27395 [(25132,445), (1245,58), (222,453), (7533,388), (24511,429), (2779,413), (1236,26), (7180,43), (6342,123), (8888,512)] (by decide +kernel)
private theorem r27396 : OptReplay.Span certDb 27396 27397 :=
  OptReplay.advanceRup certDb 27396 [(25673,493), (18030,413), (1260,106), (1236,26), (6591,512)] (by decide +kernel)
private theorem r27397 : OptReplay.Span certDb 27397 27398 :=
  OptReplay.advanceRup certDb 27397 [(222,453), (27396,405), (7533,388), (24535,492), (27395,508), (1445,512)] (by decide +kernel)
private theorem r27398 : OptReplay.Span certDb 27398 27399 :=
  OptReplay.advanceRup certDb 27398 [(26090,413), (1444,397), (7543,512)] (by decide +kernel)
private theorem r27399 : OptReplay.Span certDb 27399 27400 :=
  OptReplay.advanceRup certDb 27399 [(26877,501), (27397,477), (7572,508), (27398,493), (1260,106), (26333,123), (23658,58), (6595,51), (6591,27), (1120,43), (1121,11), (22835,99), (26099,389), (1236,412), (8880,396), (26550,404), (366,512)] (by decide +kernel)
private theorem r27400 : OptReplay.Span certDb 27400 27401 :=
  OptReplay.advanceRup certDb 27400 [(6591,27), (1121,11), (23055,512)] (by decide +kernel)
private theorem r27401 : OptReplay.Span certDb 27401 27402 :=
  OptReplay.advanceRup certDb 27401 [(7572,508), (21635,397), (26090,413), (8880,10), (1236,26), (1192,512)] (by decide +kernel)
private theorem r27402 : OptReplay.Span certDb 27402 27403 :=
  OptReplay.advanceRup certDb 27402 [(26877,501), (26022,83), (27399,460), (27400,107), (1260,492), (27401,476), (25424,512)] (by decide +kernel)
private theorem r27403 : OptReplay.Span certDb 27403 27404 :=
  OptReplay.advanceRup certDb 27403 [(1248,460), (139,453), (23575,445), (25424,477), (26043,397), (1245,58), (27334,83), (8880,10), (23358,51), (7306,42), (6675,512)] (by decide +kernel)
private theorem r27404 : OptReplay.Span certDb 27404 27405 :=
  OptReplay.advanceRup certDb 27404 [(1239,420), (26877,501), (27402,75), (1248,460), (27403,493), (1260,106), (26333,123), (23669,59), (22835,99), (7298,66), (1245,444), (6585,83), (1123,19), (6592,51), (6594,3), (24974,485), (26049,512)] (by decide +kernel)
private theorem r27405 : OptReplay.Span certDb 27405 27406 :=
  OptReplay.advanceRup certDb 27405 [(1208,59), (6829,67), (7298,512)] (by decide +kernel)
private theorem r27406 : OptReplay.Span certDb 27406 27407 :=
  OptReplay.advanceRup certDb 27406 [(27394,35), (1239,420), (27404,115), (1263,500), (20274,493), (1260,106), (22835,99), (7297,50), (27405,27), (1236,412), (1960,445), (1950,461), (1245,58), (1248,74), (23651,512)] (by decide +kernel)
private theorem r27407 : OptReplay.Span certDb 27407 27408 :=
  OptReplay.advanceRup certDb 27407 [(7297,50), (20467,123), (26203,11), (6792,83), (24853,27), (23651,75), (25448,512)] (by decide +kernel)
private theorem r27408 : OptReplay.Span certDb 27408 27409 :=
  OptReplay.advanceRup certDb 27408 [(1260,106), (20467,123), (26203,11), (1263,500), (22832,19), (1239,420), (89,485), (22835,99), (27407,59), (1245,444), (1961,405), (19952,397), (16462,512)] (by decide +kernel)
private theorem r27409 : OptReplay.Span certDb 27409 27410 :=
  OptReplay.advanceRup certDb 27409 [(1260,106), (19885,99), (1263,500), (89,485), (21669,50), (1961,405), (19952,397), (22805,512)] (by decide +kernel)
private theorem r27410 : OptReplay.Span certDb 27410 27411 :=
  OptReplay.advanceRup certDb 27410 [(26206,499), (21868,507), (27277,411), (21382,482), (2339,491), (27384,395), (7540,402), (19967,459), (20056,451), (2602,419), (23968,469), (18160,474), (2938,443), (27406,90), (1260,106), (27408,34), (6797,75), (1248,460), (1163,59), (1245,444), (19885,99), (20467,123), (26203,11), (1263,500), (22832,19), (22815,51), (16462,404), (8893,436), (26207,509), (27357,512)] (by decide +kernel)
private theorem r27411 : OptReplay.Span certDb 27411 27412 :=
  OptReplay.advanceRup certDb 27411 [(1412,509), (1962,413), (26775,429), (1957,437), (24454,512)] (by decide +kernel)
private theorem r27412 : OptReplay.Span certDb 27412 27413 :=
  OptReplay.advanceRup certDb 27412 [(26206,499), (1263,500), (27277,411), (20056,451), (21868,507), (21382,482), (2339,491), (2602,419), (27384,395), (7540,402), (19967,459), (23968,469), (18160,474), (2938,443), (27406,90), (1260,106), (22832,19), (20467,123), (26203,11), (27408,34), (1163,59), (6797,75), (6803,43), (1245,444), (1248,460), (27411,397), (16462,404), (27410,484), (1906,512)] (by decide +kernel)
private theorem r27413 : OptReplay.Span certDb 27413 27414 :=
  OptReplay.advanceRup certDb 27413 [(27277,411), (26206,499), (20056,451), (21868,507), (21382,482), (2339,491), (2602,419), (27384,395), (7540,402), (19967,459), (23968,469), (18160,474), (2938,443), (27406,90), (1263,500), (27412,492), (27328,445), (20274,421), (1245,58), (1239,34), (1163,512)] (by decide +kernel)
private theorem r27414 : OptReplay.Span certDb 27414 27415 :=
  OptReplay.advanceRup certDb 27414 [(24091,74), (6416,512)] (by decide +kernel)
private theorem r27415 : OptReplay.Span certDb 27415 27416 :=
  OptReplay.advanceRup certDb 27415 [(21868,507), (27277,411), (26206,499), (20056,451), (21382,482), (2339,491), (2602,419), (27384,395), (7540,402), (19967,459), (23968,469), (18160,474), (2938,443), (27406,90), (27413,114), (25633,35), (26877,501), (1239,420), (24490,2), (6642,27), (6608,99), (6640,43), (1236,412), (26329,429), (27414,123), (8888,508), (26090,493), (33,445), (25,485), (1525,437), (1260,106), (1245,58), (8893,50), (23679,512)] (by decide +kernel)
private theorem r27416 : OptReplay.Span certDb 27416 27417 :=
  OptReplay.advanceRup certDb 27416 [(27415,427), (21380,394), (27317,451), (21868,507), (7553,474), (7561,490), (2338,512)] (by decide +kernel)
private theorem r27417 : OptReplay.Span certDb 27417 27418 :=
  OptReplay.advanceRup certDb 27417 [(486,275), (483,339), (4064,259), (7451,512)] (by decide +kernel)
private theorem r27418 : OptReplay.Span certDb 27418 27419 :=
  OptReplay.advanceRup certDb 27418 [(657,273), (26887,329), (7471,312), (7462,344), (621,512)] (by decide +kernel)
private theorem r27419 : OptReplay.Span certDb 27419 27420 :=
  OptReplay.advanceRup certDb 27419 [(7524,378), (25639,259), (414,339), (3502,275), (7451,512)] (by decide +kernel)
private theorem r27420 : OptReplay.Span certDb 27420 27421 :=
  OptReplay.advanceRup certDb 27420 [(657,273), (658,257), (3703,289), (3666,353), (25210,369), (7479,512)] (by decide +kernel)
private theorem r27421 : OptReplay.Span certDb 27421 27422 :=
  OptReplay.advanceRup certDb 27421 [(27415,427), (21380,394), (27301,474), (2038,499), (2591,483), (21384,512)] (by decide +kernel)
private theorem r27422 : OptReplay.Span certDb 27422 27423 :=
  OptReplay.advanceRup certDb 27422 [(486,275), (483,339), (708,315), (7451,258), (23562,512)] (by decide +kernel)
private theorem r27423 : OptReplay.Span certDb 27423 27424 :=
  OptReplay.advanceRup certDb 27423 [(480,339), (4025,259), (4024,275), (7451,512)] (by decide +kernel)
private theorem r27424 : OptReplay.Span certDb 27424 27425 :=
  OptReplay.advanceRup certDb 27424 [(6614,75), (6623,11), (7280,512)] (by decide +kernel)
private theorem r27425 : OptReplay.Span certDb 27425 27426 :=
  OptReplay.advanceRup certDb 27425 [(21868,507), (18475,459), (2790,403), (2590,483), (1257,484), (25695,436), (25842,75), (180,461), (1248,512)] (by decide +kernel)
private theorem r27426 : OptReplay.Span certDb 27426 27427 :=
  OptReplay.advanceRup certDb 27426 [(26022,75), (22492,512)] (by decide +kernel)
private theorem r27427 : OptReplay.Span certDb 27427 27428 :=
  OptReplay.advanceRup certDb 27427 [(280,433), (277,449), (23011,489), (26547,481), (21379,304), (7566,456), (25752,265), (2953,393), (7460,512)] (by decide +kernel)
private theorem r27428 : OptReplay.Span certDb 27428 27429 :=
  OptReplay.advanceRup certDb 27428 [(27215,280), (5179,512)] (by decide +kernel)
private theorem r27429 : OptReplay.Span certDb 27429 27430 :=
  OptReplay.advanceRup certDb 27429 [(21379,432), (26532,329), (275,457), (7508,512)] (by decide +kernel)
private theorem r27430 : OptReplay.Span certDb 27430 27431 :=
  OptReplay.advanceRup certDb 27430 [(2963,441), (2973,393), (275,457), (7500,312), (7460,264), (7508,328), (3719,512)] (by decide +kernel)
private theorem r27431 : OptReplay.Span certDb 27431 27432 :=
  OptReplay.advanceRup certDb 27431 [(23665,313), (676,281), (24055,297), (575,353), (538,361), (618,345), (5171,289), (26471,512)] (by decide +kernel)
private theorem r27432 : OptReplay.Span certDb 27432 27433 :=
  OptReplay.advanceRup certDb 27432 [(19254,48), (12456,512)] (by decide +kernel)
private theorem r27433 : OptReplay.Span certDb 27433 27434 :=
  OptReplay.advanceRup certDb 27433 [(302,391), (252,471), (299,423), (320,415), (26787,510), (17193,512)] (by decide +kernel)
private theorem r27434 : OptReplay.Span certDb 27434 27435 :=
  OptReplay.advanceRup certDb 27434 [(3853,349), (3867,261), (516,333), (3858,341), (520,277), (515,357), (1253,88), (26076,317), (1247,72), (1250,80), (1232,16), (1256,96), (1244,56), (23981,512)] (by decide +kernel)
private theorem r27435 : OptReplay.Span certDb 27435 27436 :=
  OptReplay.advanceRup certDb 27435 [(639,341), (3934,333), (3906,349), (3944,293), (3891,357), (1250,80), (1247,72), (1253,88), (1238,32), (1256,96), (25989,512)] (by decide +kernel)
private theorem r27436 : OptReplay.Span certDb 27436 27437 :=
  OptReplay.advanceRup certDb 27436 [(596,349), (5114,293), (1253,88), (1238,32), (23414,512)] (by decide +kernel)
private theorem r27437 : OptReplay.Span certDb 27437 27438 :=
  OptReplay.advanceRup certDb 27437 [(18344,24), (18307,512)] (by decide +kernel)
private theorem r27438 : OptReplay.Span certDb 27438 27439 :=
  OptReplay.advanceRup certDb 27438 [(24016,56), (25355,512)] (by decide +kernel)
private theorem r27439 : OptReplay.Span certDb 27439 27440 :=
  OptReplay.advanceRup certDb 27439 [(1259,364), (7338,494), (1768,423), (73,399), (1769,391), (21777,431), (7535,512)] (by decide +kernel)
private theorem r27440 : OptReplay.Span certDb 27440 27441 :=
  OptReplay.advanceRup certDb 27440 [(7524,376), (3675,353), (22416,264), (716,313), (3727,281), (5180,329), (7500,440), (7508,456), (2968,409), (2641,481), (21399,512)] (by decide +kernel)
private theorem r27441 : OptReplay.Span certDb 27441 27442 :=
  OptReplay.advanceRup certDb 27441 [(26887,329), (7508,456), (1732,393), (1697,473), (14098,512)] (by decide +kernel)
private theorem r27442 : OptReplay.Span certDb 27442 27443 :=
  OptReplay.advanceRup certDb 27442 [(3712,377), (5064,305), (678,329), (21379,432), (25081,512)] (by decide +kernel)
private theorem r27443 : OptReplay.Span certDb 27443 27444 :=
  OptReplay.advanceRup certDb 27443 [(3616,369), (27431,512)] (by decide +kernel)
private theorem r27444 : OptReplay.Span certDb 27444 27445 :=
  OptReplay.advanceRup certDb 27444 [(7510,464), (66,505), (7524,376), (27430,433), (21379,304), (27440,273), (27443,329), (7508,456), (2954,393), (24286,496), (14098,472), (117,512)] (by decide +kernel)
private theorem r27445 : OptReplay.Span certDb 27445 27446 :=
  OptReplay.advanceRup certDb 27445 [(27444,336), (26887,329), (27441,505), (7508,456), (7524,376), (23298,409), (3666,353), (21399,480), (2658,393), (2630,473), (14098,512)] (by decide +kernel)
private theorem r27446 : OptReplay.Span certDb 27446 27447 :=
  OptReplay.advanceRup certDb 27446 [(5052,305), (5055,265), (5050,313), (21379,432), (7460,392), (7500,440), (3177,512)] (by decide +kernel)
private theorem r27447 : OptReplay.Span certDb 27447 27448 :=
  OptReplay.advanceRup certDb 27447 [(12609,1), (12470,81), (12562,65), (12607,17), (7265,512)] (by decide +kernel)
private theorem r27448 : OptReplay.Span certDb 27448 27449 :=
  OptReplay.advanceRup certDb 27448 [(362,393), (2950,457), (7539,472), (2820,512)] (by decide +kernel)
private theorem r27449 : OptReplay.Span certDb 27449 27450 :=
  OptReplay.advanceRup certDb 27449 [(26339,265), (27315,512)] (by decide +kernel)
private theorem r27450 : OptReplay.Span certDb 27450 27451 :=
  OptReplay.advanceRup certDb 27450 [(22389,458), (23511,482), (2608,443), (25962,512)] (by decide +kernel)
private theorem r27451 : OptReplay.Span certDb 27451 27452 :=
  OptReplay.advanceRup certDb 27451 [(26665,361), (431,369), (26824,272), (7503,328), (7479,304), (23305,257), (26343,512)] (by decide +kernel)
private theorem r27452 : OptReplay.Span certDb 27452 27453 :=
  OptReplay.advanceRup certDb 27452 [(25378,265), (7524,504), (7460,392), (1721,512)] (by decide +kernel)
private theorem r27453 : OptReplay.Span certDb 27453 27454 :=
  OptReplay.advanceRup certDb 27453 [(66,505), (27381,401), (21379,432), (21389,440), (2963,512)] (by decide +kernel)
private theorem r27454 : OptReplay.Span certDb 27454 27455 :=
  OptReplay.advanceRup certDb 27454 [(21777,431), (136,399), (7493,300), (7465,268), (523,512)] (by decide +kernel)
private theorem r27455 : OptReplay.Span certDb 27455 27456 :=
  OptReplay.advanceRup certDb 27455 [(515,357), (520,277), (516,333), (463,373), (4324,285), (4292,349), (4303,341), (4323,293), (523,301), (17194,261), (1262,112), (20223,316), (26076,512)] (by decide +kernel)
private theorem r27456 : OptReplay.Span certDb 27456 27457 :=
  OptReplay.advanceRup certDb 27456 [(11406,33), (26944,512)] (by decide +kernel)
private theorem r27457 : OptReplay.Span certDb 27457 27458 :=
  OptReplay.advanceRup certDb 27457 [(1861,423), (24857,512)] (by decide +kernel)
private theorem r27458 : OptReplay.Span certDb 27458 27459 :=
  OptReplay.advanceRup certDb 27458 [(26338,329), (737,297), (25748,344), (7489,304), (4430,361), (19542,512)] (by decide +kernel)
private theorem r27459 : OptReplay.Span certDb 27459 27460 :=
  OptReplay.advanceRup certDb 27459 [(7478,416), (26474,329), (2950,457), (7508,512)] (by decide +kernel)
private theorem r27460 : OptReplay.Span certDb 27460 27461 :=
  OptReplay.advanceRup certDb 27460 [(1747,433), (24397,409), (23597,441), (7546,512)] (by decide +kernel)
private theorem r27461 : OptReplay.Span certDb 27461 27462 :=
  OptReplay.advanceRup certDb 27461 [(552,295), (4550,319), (7487,512)] (by decide +kernel)
private theorem r27462 : OptReplay.Span certDb 27462 27463 :=
  OptReplay.advanceRup certDb 27462 [(1175,7), (1170,71), (24575,512)] (by decide +kernel)
private theorem r27463 : OptReplay.Span certDb 27463 27464 :=
  OptReplay.advanceRup certDb 27463 [(457,375), (4963,343), (3339,383), (7515,512)] (by decide +kernel)
private theorem r27464 : OptReplay.Span certDb 27464 27465 :=
  OptReplay.advanceRup certDb 27464 [(7315,62), (13973,38), (1201,512)] (by decide +kernel)
private theorem r27465 : OptReplay.Span certDb 27465 27466 :=
  OptReplay.advanceRup certDb 27465 [(6903,23), (6274,63), (13961,512)] (by decide +kernel)
private theorem r27466 : OptReplay.Span certDb 27466 27467 :=
  OptReplay.advanceRup certDb 27466 [(25129,7), (477,267), (23496,379), (3977,259), (3968,339), (476,275), (24206,315), (7328,82), (13944,18), (6913,27), (6767,107), (6398,123), (7345,126), (27465,103), (26652,78), (7156,23), (7148,63), (13961,512)] (by decide +kernel)
private theorem r27467 : OptReplay.Span certDb 27467 27468 :=
  OptReplay.advanceRup certDb 27467 [(27462,23), (1168,79), (24206,315), (23600,63), (26652,106), (13961,26), (6806,512)] (by decide +kernel)
private theorem r27468 : OptReplay.Span certDb 27468 27469 :=
  OptReplay.advanceRup certDb 27468 [(25129,7), (477,267), (23496,379), (3977,259), (3968,339), (476,275), (27466,86), (27462,23), (7286,18), (27467,102), (6265,127), (6869,71), (7345,122), (6398,83), (1068,3), (16543,512)] (by decide +kernel)
private theorem r27469 : OptReplay.Span certDb 27469 27470 :=
  OptReplay.advanceRup certDb 27469 [(3977,259), (3968,339), (476,275), (526,355), (25129,7), (27468,99), (7336,102), (6903,23), (7286,18), (25332,34), (7028,83), (7066,3), (7064,27), (7328,86), (16543,70), (24581,512)] (by decide +kernel)
private theorem r27470 : OptReplay.Span certDb 27470 27471 :=
  OptReplay.advanceRup certDb 27470 [(1129,79), (1133,31), (6260,95), (7282,512)] (by decide +kernel)
private theorem r27471 : OptReplay.Span certDb 27471 27472 :=
  OptReplay.advanceRup certDb 27471 [(27344,451), (21384,482), (1263,500), (25302,444), (27328,493), (1960,413), (25392,403), (1236,410), (21381,466), (27421,512)] (by decide +kernel)
private theorem r27472 : OptReplay.Span certDb 27472 27473 :=
  OptReplay.advanceRup certDb 27472 [(21284,509), (89,485), (25302,444), (1939,389), (1960,413), (7534,512)] (by decide +kernel)
private theorem r27473 : OptReplay.Span certDb 27473 27474 :=
  OptReplay.advanceRup certDb 27473 [(25305,492), (23693,461), (24339,412), (2322,397), (1248,458), (17168,512)] (by decide +kernel)
private theorem r27474 : OptReplay.Span certDb 27474 27475 :=
  OptReplay.advanceRup certDb 27474 [(27471,498), (25301,477), (22399,507), (25389,483), (21382,410), (25127,395), (27421,467), (21380,426), (1251,468), (27472,501), (27473,445), (1245,442), (20391,452), (23512,491), (17117,512)] (by decide +kernel)
private theorem r27475 : OptReplay.Span certDb 27475 27476 :=
  OptReplay.advanceRup certDb 27475 [(1239,420), (27471,498), (27474,402), (22942,443), (100,491), (23509,459), (1245,444), (1260,492), (1248,460), (27328,501), (23575,512)] (by decide +kernel)
private theorem r27476 : OptReplay.Span certDb 27476 27477 :=
  OptReplay.advanceRup certDb 27476 [(25305,492), (23575,461), (1248,458), (2044,427), (19984,467), (1251,468), (25259,512)] (by decide +kernel)
private theorem r27477 : OptReplay.Span certDb 27477 27478 :=
  OptReplay.advanceRup certDb 27477 [(1882,413), (1880,437), (26063,512)] (by decide +kernel)
private theorem r27478 : OptReplay.Span certDb 27478 27479 :=
  OptReplay.advanceRup certDb 27478 [(102,483), (25311,443), (1245,444), (27476,500), (27477,493), (1260,490), (24647,459), (8900,452), (1248,460), (1952,437), (3013,413), (26063,512)] (by decide +kernel)
private theorem r27479 : OptReplay.Span certDb 27479 27480 :=
  OptReplay.advanceRup certDb 27479 [(19551,267), (3968,339), (3977,259), (3975,307), (24075,512)] (by decide +kernel)
private theorem r27480 : OptReplay.Span certDb 27480 27481 :=
  OptReplay.advanceRup certDb 27480 [(276,465), (242,473), (7570,512)] (by decide +kernel)
private theorem r27481 : OptReplay.Span certDb 27481 27482 :=
  OptReplay.advanceRup certDb 27481 [(1670,505), (2630,385), (2082,497), (24285,417), (242,393), (7526,512)] (by decide +kernel)
private theorem r27482 : OptReplay.Span certDb 27482 27483 :=
  OptReplay.advanceRup certDb 27482 [(61,385), (1692,393), (1689,433), (21378,256), (7460,264), (21379,304), (25752,512)] (by decide +kernel)
private theorem r27483 : OptReplay.Span certDb 27483 27484 :=
  OptReplay.advanceRup certDb 27483 [(7508,328), (575,305), (4099,337), (4104,297), (21414,512)] (by decide +kernel)
private theorem r27484 : OptReplay.Span certDb 27484 27485 :=
  OptReplay.advanceRup certDb 27484 [(62,465), (27483,456), (19480,416), (242,393), (1695,433), (23596,400), (23863,441), (7460,264), (21379,304), (7500,312), (4159,512)] (by decide +kernel)
private theorem r27485 : OptReplay.Span certDb 27485 27486 :=
  OptReplay.advanceRup certDb 27485 [(27484,473), (7516,344), (4094,329), (4096,313), (4095,321), (496,265), (7508,456), (7500,440), (14110,416), (7460,392), (3085,512)] (by decide +kernel)
private theorem r27486 : OptReplay.Span certDb 27486 27487 :=
  OptReplay.advanceRup certDb 27486 [(62,465), (1670,457), (1672,433), (7558,512)] (by decide +kernel)
private theorem r27487 : OptReplay.Span certDb 27487 27488 :=
  OptReplay.advanceRup certDb 27487 [(26552,337), (445,297), (25736,305), (27458,289), (26666,512)] (by decide +kernel)
private theorem r27488 : OptReplay.Span certDb 27488 27489 :=
  OptReplay.advanceRup certDb 27488 [(1697,473), (1732,393), (7516,344), (7460,264), (4698,512)] (by decide +kernel)
private theorem r27489 : OptReplay.Span certDb 27489 27490 :=
  OptReplay.advanceRup certDb 27489 [(3623,369), (26490,273), (25570,512)] (by decide +kernel)
private theorem r27490 : OptReplay.Span certDb 27490 27491 :=
  OptReplay.advanceRup certDb 27490 [(25736,257), (3616,369), (575,353), (26880,281), (26887,337), (5171,289), (27443,272), (26343,512)] (by decide +kernel)
private theorem r27491 : OptReplay.Span certDb 27491 27492 :=
  OptReplay.advanceRup certDb 27491 [(27462,23), (7075,63), (13961,512)] (by decide +kernel)
private theorem r27492 : OptReplay.Span certDb 27492 27493 :=
  OptReplay.advanceRup certDb 27492 [(3914,349), (3959,293), (7485,512)] (by decide +kernel)
private theorem r27493 : OptReplay.Span certDb 27493 27494 :=
  OptReplay.advanceRup certDb 27493 [(18308,357), (17688,333), (7506,512)] (by decide +kernel)
private theorem r27494 : OptReplay.Span certDb 27494 27495 :=
  OptReplay.advanceRup certDb 27494 [(215,399), (7465,268), (473,293), (3946,309), (7483,422), (7499,438), (2724,512)] (by decide +kernel)
private theorem r27495 : OptReplay.Span certDb 27495 27496 :=
  OptReplay.advanceRup certDb 27495 [(25602,332), (596,349), (636,341), (3451,381), (7514,512)] (by decide +kernel)
private theorem r27496 : OptReplay.Span certDb 27496 27497 :=
  OptReplay.advanceRup certDb 27496 [(7474,308), (7466,268), (25133,357), (18805,512)] (by decide +kernel)
private theorem r27497 : OptReplay.Span certDb 27497 27498 :=
  OptReplay.advanceRup certDb 27497 [(24671,365), (7506,332), (24678,512)] (by decide +kernel)
private theorem r27498 : OptReplay.Span certDb 27498 27499 :=
  OptReplay.advanceRup certDb 27498 [(1244,56), (7485,292), (4595,301), (1241,40), (23209,9), (23308,89), (22700,512)] (by decide +kernel)
private theorem r27499 : OptReplay.Span certDb 27499 27500 :=
  OptReplay.advanceRup certDb 27499 [(1262,112), (26847,285), (1235,24), (24671,365), (25611,320), (1244,56), (27496,276), (4599,261), (4598,269), (4582,341), (1250,80), (27498,348), (26805,300), (3396,381), (4571,293), (1238,32), (26034,1), (25604,73), (26971,105), (8875,120), (17363,64), (9555,512)] (by decide +kernel)
private theorem r27500 : OptReplay.Span certDb 27500 27501 :=
  OptReplay.advanceRup certDb 27500 [(1262,112), (26847,285), (1235,24), (24671,365), (26873,376), (27499,316), (4594,277), (4592,301), (17675,349), (4593,293), (3406,381), (1232,16), (7466,268), (1241,40), (1238,32), (20225,89), (24639,261), (17139,121), (1253,344), (8875,0), (26665,361), (11615,105), (1259,512)] (by decide +kernel)
private theorem r27501 : OptReplay.Span certDb 27501 27502 :=
  OptReplay.advanceRup certDb 27501 [(1262,112), (26847,285), (1235,24), (24671,365), (27500,333), (1247,72), (26870,340), (25602,317), (26294,269), (25536,300), (25169,381), (1244,56), (27496,276), (7467,348), (18576,293), (25605,81), (644,261), (1238,32), (24692,17), (24689,121), (26446,105), (8875,0), (8899,64), (12298,512)] (by decide +kernel)
private theorem r27502 : OptReplay.Span certDb 27502 27503 :=
  OptReplay.advanceRup certDb 27502 [(1235,24), (27495,317), (1244,56), (1247,72), (26870,340), (25607,512)] (by decide +kernel)
private theorem r27503 : OptReplay.Span certDb 27503 27504 :=
  OptReplay.advanceRup certDb 27503 [(1262,112), (26847,285), (27501,324), (27502,332), (596,349), (636,341), (557,309), (7514,380), (20191,512)] (by decide +kernel)
private theorem r27504 : OptReplay.Span certDb 27504 27505 :=
  OptReplay.advanceRup certDb 27504 [(26847,285), (1235,24), (24671,365), (27503,357), (24678,333), (27497,324), (27502,512)] (by decide +kernel)
private theorem r27505 : OptReplay.Span certDb 27505 27506 :=
  OptReplay.advanceRup certDb 27505 [(1262,112), (27504,512)] (by decide +kernel)
private theorem r27506 : OptReplay.Span certDb 27506 27507 :=
  OptReplay.advanceRup certDb 27506 [(1247,72), (1235,24), (26865,293), (24733,277), (1238,32), (1232,16), (23304,512)] (by decide +kernel)
private theorem r27507 : OptReplay.Span certDb 27507 27508 :=
  OptReplay.advanceRup certDb 27507 [(27505,372), (27506,284), (26850,81), (1250,340), (595,349), (3858,365), (25577,24), (25579,512)] (by decide +kernel)
private theorem r27508 : OptReplay.Span certDb 27508 27509 :=
  OptReplay.advanceRup certDb 27508 [(27505,372), (27507,332), (3934,277), (636,341), (3933,293), (1232,16), (1250,80), (1238,32), (18288,512)] (by decide +kernel)
private theorem r27509 : OptReplay.Span certDb 27509 27510 :=
  OptReplay.advanceRup certDb 27509 [(27505,372), (26864,284), (26850,512)] (by decide +kernel)
private theorem r27510 : OptReplay.Span certDb 27510 27511 :=
  OptReplay.advanceRup certDb 27510 [(27505,372), (27509,81), (1250,340), (25857,316), (3917,293), (3857,365), (3918,285), (1238,32), (1235,24), (24714,512)] (by decide +kernel)
private theorem r27511 : OptReplay.Span certDb 27511 27512 :=
  OptReplay.advanceRup certDb 27511 [(27505,372), (1256,96), (27508,325), (27510,333), (7506,364), (462,277), (23515,301), (1232,16), (24776,24), (24656,285), (24657,512)] (by decide +kernel)
private theorem r27512 : OptReplay.Span certDb 27512 27513 :=
  OptReplay.advanceRup certDb 27512 [(26849,285), (21484,325), (26865,293), (1235,24), (25583,349), (24712,317), (7485,512)] (by decide +kernel)
private theorem r27513 : OptReplay.Span certDb 27513 27514 :=
  OptReplay.advanceRup certDb 27513 [(26849,285), (1235,24), (27512,364), (462,277), (24657,17), (1232,512)] (by decide +kernel)
private theorem r27514 : OptReplay.Span certDb 27514 27515 :=
  OptReplay.advanceRup certDb 27514 [(27505,372), (27511,356), (27513,332), (27509,81), (3882,341), (1250,512)] (by decide +kernel)
private theorem r27515 : OptReplay.Span certDb 27515 27516 :=
  OptReplay.advanceRup certDb 27515 [(26864,284), (3940,277), (3939,293), (1232,16), (1238,32), (26853,512)] (by decide +kernel)
private theorem r27516 : OptReplay.Span certDb 27516 27517 :=
  OptReplay.advanceRup certDb 27516 [(27514,113), (27505,372), (27515,81), (1250,340), (3917,293), (3918,285), (1238,32), (26830,512)] (by decide +kernel)
private theorem r27517 : OptReplay.Span certDb 27517 27518 :=
  OptReplay.advanceRup certDb 27517 [(26865,293), (26830,33), (1238,512)] (by decide +kernel)
private theorem r27518 : OptReplay.Span certDb 27518 27519 :=
  OptReplay.advanceRup certDb 27518 [(27505,372), (27514,113), (27516,333), (27517,284), (1250,340), (25245,349), (25577,24), (25579,512)] (by decide +kernel)
private theorem r27519 : OptReplay.Span certDb 27519 27520 :=
  OptReplay.advanceRup certDb 27519 [(27516,333), (27514,113), (27505,372), (1250,340), (27517,284), (26849,357), (27073,277), (1232,16), (27518,364), (3858,325), (23515,301), (24656,25), (24776,512)] (by decide +kernel)
private theorem r27520 : OptReplay.Span certDb 27520 27521 :=
  OptReplay.advanceRup certDb 27520 [(27519,80), (27516,333), (1247,72), (27505,372), (26849,357), (26851,340), (25575,301), (1256,96), (3929,269), (3925,317), (3930,261), (1241,40), (7454,292), (24767,88), (1244,56), (24773,512)] (by decide +kernel)
private theorem r27521 : OptReplay.Span certDb 27521 27522 :=
  OptReplay.advanceRup certDb 27521 [(26865,293), (1238,32), (1235,24), (1247,72), (396,381), (25545,301), (26835,365), (1241,40), (7495,316), (25583,349), (23265,89), (24132,261), (24438,277), (1253,344), (1232,16), (26665,361), (13098,105), (1259,512)] (by decide +kernel)
private theorem r27522 : OptReplay.Span certDb 27522 27523 :=
  OptReplay.advanceRup certDb 27522 [(1247,72), (1241,40), (7494,308), (23265,89), (472,277), (1232,16), (24657,365), (18583,97), (13853,49), (13098,105), (18299,57), (13860,9), (13820,65), (1244,316), (19312,325), (8899,512)] (by decide +kernel)
private theorem r27523 : OptReplay.Span certDb 27523 27524 :=
  OptReplay.advanceRup certDb 27523 [(7479,304), (26873,376), (27347,264), (27505,372), (27516,333), (27519,80), (27520,285), (1235,24), (26865,293), (1238,32), (27521,341), (27522,300), (26866,365), (25583,349), (7467,268), (20178,357), (732,261), (3364,381), (7456,512)] (by decide +kernel)
private theorem r27524 : OptReplay.Span certDb 27524 27525 :=
  OptReplay.advanceRup certDb 27524 [(3958,277), (3953,309), (24132,317), (7474,512)] (by decide +kernel)
private theorem r27525 : OptReplay.Span certDb 27525 27526 :=
  OptReplay.advanceRup certDb 27525 [(211,455), (14114,446), (2700,463), (26684,510), (23001,512)] (by decide +kernel)
private theorem r27526 : OptReplay.Span certDb 27526 27527 :=
  OptReplay.advanceRup certDb 27526 [(323,445), (7555,452), (7563,492), (2313,512)] (by decide +kernel)
private theorem r27527 : OptReplay.Span certDb 27527 27528 :=
  OptReplay.advanceRup certDb 27527 [(21712,397), (2317,389), (7532,512)] (by decide +kernel)
private theorem r27528 : OptReplay.Span certDb 27528 27529 :=
  OptReplay.advanceRup certDb 27528 [(1882,501), (2263,485), (7554,512)] (by decide +kernel)
private theorem r27529 : OptReplay.Span certDb 27529 27530 :=
  OptReplay.advanceRup certDb 27529 [(87,501), (2328,437), (2274,485), (7554,512)] (by decide +kernel)
private theorem r27530 : OptReplay.Span certDb 27530 27531 :=
  OptReplay.advanceRup certDb 27530 [(471,309), (462,277), (20199,380), (24114,512)] (by decide +kernel)
private theorem r27531 : OptReplay.Span certDb 27531 27532 :=
  OptReplay.advanceRup certDb 27531 [(471,309), (26834,341), (473,269), (7494,300), (7467,348), (3957,277), (24442,512)] (by decide +kernel)
private theorem r27532 : OptReplay.Span certDb 27532 27533 :=
  OptReplay.advanceRup certDb 27532 [(18225,351), (3256,295), (3246,343), (507,335), (7487,318), (7458,278), (7496,310), (698,512)] (by decide +kernel)
private theorem r27533 : OptReplay.Span certDb 27533 27534 :=
  OptReplay.advanceRup certDb 27533 [(27530,365), (471,309), (27370,277), (24442,512)] (by decide +kernel)
private theorem r27534 : OptReplay.Span certDb 27534 27535 :=
  OptReplay.advanceRup certDb 27534 [(366,405), (22433,477), (25,509), (1910,501), (7572,512)] (by decide +kernel)
private theorem r27535 : OptReplay.Span certDb 27535 27536 :=
  OptReplay.advanceRup certDb 27535 [(505,327), (26752,512)] (by decide +kernel)
private theorem r27536 : OptReplay.Span certDb 27536 27537 :=
  OptReplay.advanceRup certDb 27536 [(213,415), (2482,487), (14094,512)] (by decide +kernel)
private theorem r27537 : OptReplay.Span certDb 27537 27538 :=
  OptReplay.advanceRup certDb 27537 [(368,389), (3197,421), (323,445), (19002,477), (7555,512)] (by decide +kernel)
private theorem r27538 : OptReplay.Span certDb 27538 27539 :=
  OptReplay.advanceRup certDb 27538 [(326,445), (342,437), (2571,485), (26557,461), (1516,509), (261,469), (2761,477), (19478,500), (26584,2), (26587,443), (1245,58), (26588,91), (26591,114), (1254,474), (26590,107), (27373,459), (1260,490), (22389,507), (1248,74), (26022,83), (25661,403), (1251,466), (21383,410), (27415,427), (27421,418), (2334,483), (19839,35), (26589,10), (1257,98), (23487,512)] (by decide +kernel)
private theorem r27539 : OptReplay.Span certDb 27539 27540 :=
  OptReplay.advanceRup certDb 27539 [(7568,460), (7554,500), (1949,512)] (by decide +kernel)
private theorem r27540 : OptReplay.Span certDb 27540 27541 :=
  OptReplay.advanceRup certDb 27540 [(22389,507), (21382,410), (26607,443), (2363,451), (24402,403), (1245,58), (21381,466), (18523,123), (17751,512)] (by decide +kernel)
private theorem r27541 : OptReplay.Span certDb 27541 27542 :=
  OptReplay.advanceRup certDb 27541 [(17751,122), (6339,115), (6444,59), (1263,498), (26479,443), (1245,512)] (by decide +kernel)
private theorem r27542 : OptReplay.Span certDb 27542 27543 :=
  OptReplay.advanceRup certDb 27542 [(22389,507), (27541,467), (1251,82), (23230,419), (23512,443), (1239,34), (1245,58), (7100,512)] (by decide +kernel)
private theorem r27543 : OptReplay.Span certDb 27543 27544 :=
  OptReplay.advanceRup certDb 27543 [(1260,490), (7555,476), (22389,507), (1248,74), (8900,66), (21382,410), (27540,475), (27542,402), (2393,427), (158,395), (156,443), (100,499), (21380,418), (27295,115), (27300,512)] (by decide +kernel)
private theorem r27544 : OptReplay.Span certDb 27544 27545 :=
  OptReplay.advanceRup certDb 27544 [(24647,499), (21384,418), (26730,443), (26563,475), (2382,411), (19967,467), (2392,427), (19909,512)] (by decide +kernel)
private theorem r27545 : OptReplay.Span certDb 27545 27546 :=
  OptReplay.advanceRup certDb 27545 [(1260,490), (26730,443), (1245,58), (24647,499), (26563,475), (21384,418), (1263,114), (27544,403), (22399,507), (25963,427), (25093,19), (19839,35), (21383,410), (22472,43), (26022,83), (17779,99), (27270,67), (24241,122), (7269,2), (18415,50), (23488,11), (23552,512)] (by decide +kernel)
private theorem r27546 : OptReplay.Span certDb 27546 27547 :=
  OptReplay.advanceRup certDb 27546 [(1260,490), (7555,476), (27543,458), (24647,499), (26730,443), (1263,114), (21384,418), (1245,58), (27544,403), (22399,507), (25963,427), (27545,75), (23276,123), (21322,82), (16475,42), (25944,512)] (by decide +kernel)
private theorem r27547 : OptReplay.Span certDb 27547 27548 :=
  OptReplay.advanceRup certDb 27547 [(561,309), (564,285), (740,269), (24442,349), (7474,316), (7467,332), (4593,512)] (by decide +kernel)
private theorem r27548 : OptReplay.Span certDb 27548 27549 :=
  OptReplay.advanceRup certDb 27548 [(2234,415), (26074,447), (7549,512)] (by decide +kernel)
private theorem r27549 : OptReplay.Span certDb 27549 27550 :=
  OptReplay.advanceRup certDb 27549 [(7525,510), (1273,503), (1345,479), (14130,512)] (by decide +kernel)
private theorem r27550 : OptReplay.Span certDb 27550 27551 :=
  OptReplay.advanceRup certDb 27550 [(27415,427), (24514,491), (7561,512)] (by decide +kernel)
private theorem r27551 : OptReplay.Span certDb 27551 27552 :=
  OptReplay.advanceRup certDb 27551 [(1245,58), (27550,467), (1251,82), (21385,426), (7102,19), (22441,403), (1233,512)] (by decide +kernel)
private theorem r27552 : OptReplay.Span certDb 27552 27553 :=
  OptReplay.advanceRup certDb 27552 [(1248,74), (27551,442), (23647,411), (22460,403), (1236,26), (23355,114), (1233,18), (6667,512)] (by decide +kernel)
private theorem r27553 : OptReplay.Span certDb 27553 27554 :=
  OptReplay.advanceRup certDb 27553 [(1245,58), (1441,421), (26090,413), (24,429), (16942,507), (1448,389), (2267,485), (87,501), (25672,477), (22434,491), (1254,90), (7561,426), (1163,35), (3060,419), (1239,512)] (by decide +kernel)
private theorem r27554 : OptReplay.Span certDb 27554 27555 :=
  OptReplay.advanceRup certDb 27554 [(24,429), (7562,436), (1441,421), (26090,413), (16942,507), (1245,58), (27553,397), (7543,476), (20,501), (20469,485), (22434,491), (7561,426), (27415,467), (3061,403), (1251,82), (22439,512)] (by decide +kernel)
private theorem r27555 : OptReplay.Span certDb 27555 27556 :=
  OptReplay.advanceRup certDb 27555 [(16942,507), (21382,410), (25713,475), (27554,442), (23491,499), (19932,403), (19933,419), (21384,512)] (by decide +kernel)
private theorem r27556 : OptReplay.Span certDb 27556 27557 :=
  OptReplay.advanceRup certDb 27556 [(16942,507), (21382,410), (24,429), (7562,436), (1441,421), (23619,451), (332,403), (7567,490), (1233,18), (21381,466), (26683,499), (27415,427), (27421,418), (1242,42), (22831,397), (21498,500), (7532,388), (1415,512)] (by decide +kernel)
private theorem r27557 : OptReplay.Span certDb 27557 27558 :=
  OptReplay.advanceRup certDb 27557 [(24803,83), (7181,43), (1251,466), (1242,426), (27415,512)] (by decide +kernel)
private theorem r27558 : OptReplay.Span certDb 27558 27559 :=
  OptReplay.advanceRup certDb 27558 [(27415,467), (22441,83), (1251,512)] (by decide +kernel)
private theorem r27559 : OptReplay.Span certDb 27559 27560 :=
  OptReplay.advanceRup certDb 27559 [(24,429), (7562,436), (1441,421), (26090,413), (16942,507), (21382,410), (27555,459), (1248,74), (27556,443), (1245,58), (27557,19), (1233,402), (24402,475), (27558,427), (1242,42), (7034,91), (6937,99), (1254,476), (1257,484), (20469,512)] (by decide +kernel)
private theorem r27560 : OptReplay.Span certDb 27560 27561 :=
  OptReplay.advanceRup certDb 27560 [(87,397), (20,477), (7543,512)] (by decide +kernel)
private theorem r27561 : OptReplay.Span certDb 27561 27562 :=
  OptReplay.advanceRup certDb 27561 [(22445,490), (22447,512)] (by decide +kernel)
private theorem r27562 : OptReplay.Span certDb 27562 27563 :=
  OptReplay.advanceRup certDb 27562 [(26090,413), (27560,501), (27559,482), (24,429), (7562,436), (1441,421), (16942,507), (1248,74), (27551,442), (27552,453), (22460,403), (7555,476), (20064,397), (20469,485), (27561,512)] (by decide +kernel)
private theorem r27563 : OptReplay.Span certDb 27563 27564 :=
  OptReplay.advanceRup certDb 27563 [(16942,507), (24,429), (26090,413), (7562,436), (1441,421), (27559,482), (27560,501), (27562,458), (24205,419), (25628,499), (1239,34), (1263,114), (25633,91), (25649,19), (1233,402), (19932,443), (19967,467), (1245,58), (1251,82), (6651,512)] (by decide +kernel)
private theorem r27564 : OptReplay.Span certDb 27564 27565 :=
  OptReplay.advanceRup certDb 27564 [(24205,419), (25628,499), (148,491), (1239,34), (1263,114), (1260,106), (6596,512)] (by decide +kernel)
private theorem r27565 : OptReplay.Span certDb 27565 27566 :=
  OptReplay.advanceRup certDb 27565 [(27564,459), (1248,74), (22462,490), (27558,427), (2340,467), (21385,512)] (by decide +kernel)
private theorem r27566 : OptReplay.Span certDb 27566 27567 :=
  OptReplay.advanceRup certDb 27566 [(25633,91), (25649,19), (6664,43), (26094,512)] (by decide +kernel)
private theorem r27567 : OptReplay.Span certDb 27567 27568 :=
  OptReplay.advanceRup certDb 27567 [(26094,42), (1254,476), (1124,107), (6937,99), (24531,452), (1257,484), (25859,512)] (by decide +kernel)
private theorem r27568 : OptReplay.Span certDb 27568 27569 :=
  OptReplay.advanceRup certDb 27568 [(1070,123), (6636,43), (6796,107), (26186,512)] (by decide +kernel)
private theorem r27569 : OptReplay.Span certDb 27569 27570 :=
  OptReplay.advanceRup certDb 27569 [(16942,507), (27563,493), (27565,483), (21382,410), (24402,475), (1248,74), (22462,490), (27558,427), (100,499), (21385,466), (1263,114), (27568,91), (1254,476), (27567,18), (24511,429), (27557,512)] (by decide +kernel)
private theorem r27570 : OptReplay.Span certDb 27570 27571 :=
  OptReplay.advanceRup certDb 27570 [(1245,58), (27563,493), (16942,507), (27565,483), (21382,410), (27569,458), (2382,491), (3061,427), (7561,512)] (by decide +kernel)
private theorem r27571 : OptReplay.Span certDb 27571 27572 :=
  OptReplay.advanceRup certDb 27571 [(3099,447), (2988,463), (7501,318), (7509,334), (4534,512)] (by decide +kernel)
private theorem r27572 : OptReplay.Span certDb 27572 27573 :=
  OptReplay.advanceRup certDb 27572 [(431,377), (4130,257), (7449,512)] (by decide +kernel)
private theorem r27573 : OptReplay.Span certDb 27573 27574 :=
  OptReplay.advanceRup certDb 27573 [(22493,293), (4585,325), (7485,512)] (by decide +kernel)
private theorem r27574 : OptReplay.Span certDb 27574 27575 :=
  OptReplay.advanceRup certDb 27574 [(26082,492), (2324,512)] (by decide +kernel)
private theorem r27575 : OptReplay.Span certDb 27575 27576 :=
  OptReplay.advanceRup certDb 27575 [(18308,373), (7466,268), (18476,308), (4578,512)] (by decide +kernel)
private theorem r27576 : OptReplay.Span certDb 27576 27577 :=
  OptReplay.advanceRup certDb 27576 [(27537,452), (18947,512)] (by decide +kernel)
private theorem r27577 : OptReplay.Span certDb 27577 27578 :=
  OptReplay.advanceRup certDb 27577 [(20276,300), (669,512)] (by decide +kernel)
private theorem r27578 : OptReplay.Span certDb 27578 27579 :=
  OptReplay.advanceRup certDb 27578 [(24205,483), (25963,427), (21382,410), (1242,42), (21501,512)] (by decide +kernel)
private theorem r27579 : OptReplay.Span certDb 27579 27580 :=
  OptReplay.advanceRup certDb 27579 [(1239,418), (27578,459), (1248,74), (26022,83), (1251,466), (27415,427), (1242,42), (1189,51), (6614,99), (6630,91), (27425,475), (1254,512)] (by decide +kernel)
private theorem r27580 : OptReplay.Span certDb 27580 27581 :=
  OptReplay.advanceRup certDb 27580 [(6590,107), (26022,83), (1260,490), (1251,466), (2340,512)] (by decide +kernel)
private theorem r27581 : OptReplay.Span certDb 27581 27582 :=
  OptReplay.advanceRup certDb 27581 [(27579,34), (25633,91), (25649,19), (1096,99), (1254,474), (1233,402), (1257,482), (27580,75), (23289,59), (1248,458), (1245,442), (26809,512)] (by decide +kernel)
private theorem r27582 : OptReplay.Span certDb 27582 27583 :=
  OptReplay.advanceRup certDb 27582 [(1163,59), (23190,19), (1245,442), (1233,402), (22942,512)] (by decide +kernel)
private theorem r27583 : OptReplay.Span certDb 27583 27584 :=
  OptReplay.advanceRup certDb 27583 [(288,461), (323,445), (342,405), (16942,507), (25,485), (29,477), (1523,429), (1442,493), (1525,421), (1414,501), (26092,469), (27581,115), (1263,498), (26567,475), (1254,90), (27582,35), (1239,418), (102,483), (25311,443), (22829,459), (1257,98), (1245,58), (1248,74), (23543,42), (6937,512)] (by decide +kernel)
private theorem r27584 : OptReplay.Span certDb 27584 27585 :=
  OptReplay.advanceRup certDb 27584 [(26800,372), (17687,512)] (by decide +kernel)
private theorem r27585 : OptReplay.Span certDb 27585 27586 :=
  OptReplay.advanceRup certDb 27585 [(102,483), (25311,443), (22829,459), (1257,98), (1245,58), (1248,74), (23543,42), (6937,512)] (by decide +kernel)
private theorem r27586 : OptReplay.Span certDb 27586 27587 :=
  OptReplay.advanceRup certDb 27586 [(26567,475), (16854,507), (22634,115), (1254,90), (27585,419), (1239,34), (1163,59), (1245,442), (23491,459), (22942,403), (23619,451), (21381,466), (26479,512)] (by decide +kernel)
private theorem r27587 : OptReplay.Span certDb 27587 27588 :=
  OptReplay.advanceRup certDb 27587 [(23963,57), (23252,9), (23208,113), (23277,41), (1262,368), (1241,296), (18934,64), (12629,105), (26992,512)] (by decide +kernel)
private theorem r27588 : OptReplay.Span certDb 27588 27589 :=
  OptReplay.advanceRup certDb 27588 [(573,355), (7336,102), (5033,339), (4064,371), (5309,291), (5305,299), (7328,86), (24269,47), (7305,512)] (by decide +kernel)
private theorem r27589 : OptReplay.Span certDb 27589 27590 :=
  OptReplay.advanceRup certDb 27589 [(7092,87), (7244,47), (7328,338), (7305,298), (652,512)] (by decide +kernel)
private theorem r27590 : OptReplay.Span certDb 27590 27591 :=
  OptReplay.advanceRup certDb 27590 [(650,339), (5307,275), (5236,323), (707,315), (7328,86), (7319,70), (13961,62), (7077,512)] (by decide +kernel)
private theorem r27591 : OptReplay.Span certDb 27591 27592 :=
  OptReplay.advanceRup certDb 27591 [(1224,23), (27589,55), (7312,306), (27590,299), (7305,46), (6907,103), (7097,87), (7336,354), (7328,338), (4647,512)] (by decide +kernel)
private theorem r27592 : OptReplay.Span certDb 27592 27593 :=
  OptReplay.advanceRup certDb 27592 [(20001,488), (1663,512)] (by decide +kernel)
private theorem r27593 : OptReplay.Span certDb 27593 27594 :=
  OptReplay.advanceRup certDb 27593 [(2825,457), (2810,465), (22557,488), (7508,328), (58,505), (5042,313), (616,345), (26786,369), (14128,512)] (by decide +kernel)
private theorem r27594 : OptReplay.Span certDb 27594 27595 :=
  OptReplay.advanceRup certDb 27594 [(21379,304), (497,369), (22389,507), (438,377), (616,329), (25243,289), (7524,504), (7508,456), (14107,480), (23862,512)] (by decide +kernel)
private theorem r27595 : OptReplay.Span certDb 27595 27596 :=
  OptReplay.advanceRup certDb 27595 [(7478,416), (14107,480), (2819,465), (1673,505), (14128,512)] (by decide +kernel)
private theorem r27596 : OptReplay.Span certDb 27596 27597 :=
  OptReplay.advanceRup certDb 27596 [(21379,304), (497,369), (27594,345), (27595,288), (5063,257), (714,313), (3708,377), (7449,352), (19864,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 24397 27597 :=
  (OptReplay.join certDb 24397 25997 27597 (OptReplay.join certDb 24397 25197 25997 (OptReplay.join certDb 24397 24797 25197 (OptReplay.join certDb 24397 24597 24797 (OptReplay.join certDb 24397 24497 24597 (OptReplay.join certDb 24397 24447 24497 (OptReplay.join certDb 24397 24422 24447 (OptReplay.join certDb 24397 24409 24422 (OptReplay.join certDb 24397 24403 24409 (OptReplay.join certDb 24397 24400 24403 (OptReplay.join certDb 24397 24398 24400 r24397 (OptReplay.join certDb 24398 24399 24400 r24398 r24399)) (OptReplay.join certDb 24400 24401 24403 r24400 (OptReplay.join certDb 24401 24402 24403 r24401 r24402))) (OptReplay.join certDb 24403 24406 24409 (OptReplay.join certDb 24403 24404 24406 r24403 (OptReplay.join certDb 24404 24405 24406 r24404 r24405)) (OptReplay.join certDb 24406 24407 24409 r24406 (OptReplay.join certDb 24407 24408 24409 r24407 r24408)))) (OptReplay.join certDb 24409 24415 24422 (OptReplay.join certDb 24409 24412 24415 (OptReplay.join certDb 24409 24410 24412 r24409 (OptReplay.join certDb 24410 24411 24412 r24410 r24411)) (OptReplay.join certDb 24412 24413 24415 r24412 (OptReplay.join certDb 24413 24414 24415 r24413 r24414))) (OptReplay.join certDb 24415 24418 24422 (OptReplay.join certDb 24415 24416 24418 r24415 (OptReplay.join certDb 24416 24417 24418 r24416 r24417)) (OptReplay.join certDb 24418 24420 24422 (OptReplay.join certDb 24418 24419 24420 r24418 r24419) (OptReplay.join certDb 24420 24421 24422 r24420 r24421))))) (OptReplay.join certDb 24422 24434 24447 (OptReplay.join certDb 24422 24428 24434 (OptReplay.join certDb 24422 24425 24428 (OptReplay.join certDb 24422 24423 24425 r24422 (OptReplay.join certDb 24423 24424 24425 r24423 r24424)) (OptReplay.join certDb 24425 24426 24428 r24425 (OptReplay.join certDb 24426 24427 24428 r24426 r24427))) (OptReplay.join certDb 24428 24431 24434 (OptReplay.join certDb 24428 24429 24431 r24428 (OptReplay.join certDb 24429 24430 24431 r24429 r24430)) (OptReplay.join certDb 24431 24432 24434 r24431 (OptReplay.join certDb 24432 24433 24434 r24432 r24433)))) (OptReplay.join certDb 24434 24440 24447 (OptReplay.join certDb 24434 24437 24440 (OptReplay.join certDb 24434 24435 24437 r24434 (OptReplay.join certDb 24435 24436 24437 r24435 r24436)) (OptReplay.join certDb 24437 24438 24440 r24437 (OptReplay.join certDb 24438 24439 24440 r24438 r24439))) (OptReplay.join certDb 24440 24443 24447 (OptReplay.join certDb 24440 24441 24443 r24440 (OptReplay.join certDb 24441 24442 24443 r24441 r24442)) (OptReplay.join certDb 24443 24445 24447 (OptReplay.join certDb 24443 24444 24445 r24443 r24444) (OptReplay.join certDb 24445 24446 24447 r24445 r24446)))))) (OptReplay.join certDb 24447 24472 24497 (OptReplay.join certDb 24447 24459 24472 (OptReplay.join certDb 24447 24453 24459 (OptReplay.join certDb 24447 24450 24453 (OptReplay.join certDb 24447 24448 24450 r24447 (OptReplay.join certDb 24448 24449 24450 r24448 r24449)) (OptReplay.join certDb 24450 24451 24453 r24450 (OptReplay.join certDb 24451 24452 24453 r24451 r24452))) (OptReplay.join certDb 24453 24456 24459 (OptReplay.join certDb 24453 24454 24456 r24453 (OptReplay.join certDb 24454 24455 24456 r24454 r24455)) (OptReplay.join certDb 24456 24457 24459 r24456 (OptReplay.join certDb 24457 24458 24459 r24457 r24458)))) (OptReplay.join certDb 24459 24465 24472 (OptReplay.join certDb 24459 24462 24465 (OptReplay.join certDb 24459 24460 24462 r24459 (OptReplay.join certDb 24460 24461 24462 r24460 r24461)) (OptReplay.join certDb 24462 24463 24465 r24462 (OptReplay.join certDb 24463 24464 24465 r24463 r24464))) (OptReplay.join certDb 24465 24468 24472 (OptReplay.join certDb 24465 24466 24468 r24465 (OptReplay.join certDb 24466 24467 24468 r24466 r24467)) (OptReplay.join certDb 24468 24470 24472 (OptReplay.join certDb 24468 24469 24470 r24468 r24469) (OptReplay.join certDb 24470 24471 24472 r24470 r24471))))) (OptReplay.join certDb 24472 24484 24497 (OptReplay.join certDb 24472 24478 24484 (OptReplay.join certDb 24472 24475 24478 (OptReplay.join certDb 24472 24473 24475 r24472 (OptReplay.join certDb 24473 24474 24475 r24473 r24474)) (OptReplay.join certDb 24475 24476 24478 r24475 (OptReplay.join certDb 24476 24477 24478 r24476 r24477))) (OptReplay.join certDb 24478 24481 24484 (OptReplay.join certDb 24478 24479 24481 r24478 (OptReplay.join certDb 24479 24480 24481 r24479 r24480)) (OptReplay.join certDb 24481 24482 24484 r24481 (OptReplay.join certDb 24482 24483 24484 r24482 r24483)))) (OptReplay.join certDb 24484 24490 24497 (OptReplay.join certDb 24484 24487 24490 (OptReplay.join certDb 24484 24485 24487 r24484 (OptReplay.join certDb 24485 24486 24487 r24485 r24486)) (OptReplay.join certDb 24487 24488 24490 r24487 (OptReplay.join certDb 24488 24489 24490 r24488 r24489))) (OptReplay.join certDb 24490 24493 24497 (OptReplay.join certDb 24490 24491 24493 r24490 (OptReplay.join certDb 24491 24492 24493 r24491 r24492)) (OptReplay.join certDb 24493 24495 24497 (OptReplay.join certDb 24493 24494 24495 r24493 r24494) (OptReplay.join certDb 24495 24496 24497 r24495 r24496))))))) (OptReplay.join certDb 24497 24547 24597 (OptReplay.join certDb 24497 24522 24547 (OptReplay.join certDb 24497 24509 24522 (OptReplay.join certDb 24497 24503 24509 (OptReplay.join certDb 24497 24500 24503 (OptReplay.join certDb 24497 24498 24500 r24497 (OptReplay.join certDb 24498 24499 24500 r24498 r24499)) (OptReplay.join certDb 24500 24501 24503 r24500 (OptReplay.join certDb 24501 24502 24503 r24501 r24502))) (OptReplay.join certDb 24503 24506 24509 (OptReplay.join certDb 24503 24504 24506 r24503 (OptReplay.join certDb 24504 24505 24506 r24504 r24505)) (OptReplay.join certDb 24506 24507 24509 r24506 (OptReplay.join certDb 24507 24508 24509 r24507 r24508)))) (OptReplay.join certDb 24509 24515 24522 (OptReplay.join certDb 24509 24512 24515 (OptReplay.join certDb 24509 24510 24512 r24509 (OptReplay.join certDb 24510 24511 24512 r24510 r24511)) (OptReplay.join certDb 24512 24513 24515 r24512 (OptReplay.join certDb 24513 24514 24515 r24513 r24514))) (OptReplay.join certDb 24515 24518 24522 (OptReplay.join certDb 24515 24516 24518 r24515 (OptReplay.join certDb 24516 24517 24518 r24516 r24517)) (OptReplay.join certDb 24518 24520 24522 (OptReplay.join certDb 24518 24519 24520 r24518 r24519) (OptReplay.join certDb 24520 24521 24522 r24520 r24521))))) (OptReplay.join certDb 24522 24534 24547 (OptReplay.join certDb 24522 24528 24534 (OptReplay.join certDb 24522 24525 24528 (OptReplay.join certDb 24522 24523 24525 r24522 (OptReplay.join certDb 24523 24524 24525 r24523 r24524)) (OptReplay.join certDb 24525 24526 24528 r24525 (OptReplay.join certDb 24526 24527 24528 r24526 r24527))) (OptReplay.join certDb 24528 24531 24534 (OptReplay.join certDb 24528 24529 24531 r24528 (OptReplay.join certDb 24529 24530 24531 r24529 r24530)) (OptReplay.join certDb 24531 24532 24534 r24531 (OptReplay.join certDb 24532 24533 24534 r24532 r24533)))) (OptReplay.join certDb 24534 24540 24547 (OptReplay.join certDb 24534 24537 24540 (OptReplay.join certDb 24534 24535 24537 r24534 (OptReplay.join certDb 24535 24536 24537 r24535 r24536)) (OptReplay.join certDb 24537 24538 24540 r24537 (OptReplay.join certDb 24538 24539 24540 r24538 r24539))) (OptReplay.join certDb 24540 24543 24547 (OptReplay.join certDb 24540 24541 24543 r24540 (OptReplay.join certDb 24541 24542 24543 r24541 r24542)) (OptReplay.join certDb 24543 24545 24547 (OptReplay.join certDb 24543 24544 24545 r24543 r24544) (OptReplay.join certDb 24545 24546 24547 r24545 r24546)))))) (OptReplay.join certDb 24547 24572 24597 (OptReplay.join certDb 24547 24559 24572 (OptReplay.join certDb 24547 24553 24559 (OptReplay.join certDb 24547 24550 24553 (OptReplay.join certDb 24547 24548 24550 r24547 (OptReplay.join certDb 24548 24549 24550 r24548 r24549)) (OptReplay.join certDb 24550 24551 24553 r24550 (OptReplay.join certDb 24551 24552 24553 r24551 r24552))) (OptReplay.join certDb 24553 24556 24559 (OptReplay.join certDb 24553 24554 24556 r24553 (OptReplay.join certDb 24554 24555 24556 r24554 r24555)) (OptReplay.join certDb 24556 24557 24559 r24556 (OptReplay.join certDb 24557 24558 24559 r24557 r24558)))) (OptReplay.join certDb 24559 24565 24572 (OptReplay.join certDb 24559 24562 24565 (OptReplay.join certDb 24559 24560 24562 r24559 (OptReplay.join certDb 24560 24561 24562 r24560 r24561)) (OptReplay.join certDb 24562 24563 24565 r24562 (OptReplay.join certDb 24563 24564 24565 r24563 r24564))) (OptReplay.join certDb 24565 24568 24572 (OptReplay.join certDb 24565 24566 24568 r24565 (OptReplay.join certDb 24566 24567 24568 r24566 r24567)) (OptReplay.join certDb 24568 24570 24572 (OptReplay.join certDb 24568 24569 24570 r24568 r24569) (OptReplay.join certDb 24570 24571 24572 r24570 r24571))))) (OptReplay.join certDb 24572 24584 24597 (OptReplay.join certDb 24572 24578 24584 (OptReplay.join certDb 24572 24575 24578 (OptReplay.join certDb 24572 24573 24575 r24572 (OptReplay.join certDb 24573 24574 24575 r24573 r24574)) (OptReplay.join certDb 24575 24576 24578 r24575 (OptReplay.join certDb 24576 24577 24578 r24576 r24577))) (OptReplay.join certDb 24578 24581 24584 (OptReplay.join certDb 24578 24579 24581 r24578 (OptReplay.join certDb 24579 24580 24581 r24579 r24580)) (OptReplay.join certDb 24581 24582 24584 r24581 (OptReplay.join certDb 24582 24583 24584 r24582 r24583)))) (OptReplay.join certDb 24584 24590 24597 (OptReplay.join certDb 24584 24587 24590 (OptReplay.join certDb 24584 24585 24587 r24584 (OptReplay.join certDb 24585 24586 24587 r24585 r24586)) (OptReplay.join certDb 24587 24588 24590 r24587 (OptReplay.join certDb 24588 24589 24590 r24588 r24589))) (OptReplay.join certDb 24590 24593 24597 (OptReplay.join certDb 24590 24591 24593 r24590 (OptReplay.join certDb 24591 24592 24593 r24591 r24592)) (OptReplay.join certDb 24593 24595 24597 (OptReplay.join certDb 24593 24594 24595 r24593 r24594) (OptReplay.join certDb 24595 24596 24597 r24595 r24596)))))))) (OptReplay.join certDb 24597 24697 24797 (OptReplay.join certDb 24597 24647 24697 (OptReplay.join certDb 24597 24622 24647 (OptReplay.join certDb 24597 24609 24622 (OptReplay.join certDb 24597 24603 24609 (OptReplay.join certDb 24597 24600 24603 (OptReplay.join certDb 24597 24598 24600 r24597 (OptReplay.join certDb 24598 24599 24600 r24598 r24599)) (OptReplay.join certDb 24600 24601 24603 r24600 (OptReplay.join certDb 24601 24602 24603 r24601 r24602))) (OptReplay.join certDb 24603 24606 24609 (OptReplay.join certDb 24603 24604 24606 r24603 (OptReplay.join certDb 24604 24605 24606 r24604 r24605)) (OptReplay.join certDb 24606 24607 24609 r24606 (OptReplay.join certDb 24607 24608 24609 r24607 r24608)))) (OptReplay.join certDb 24609 24615 24622 (OptReplay.join certDb 24609 24612 24615 (OptReplay.join certDb 24609 24610 24612 r24609 (OptReplay.join certDb 24610 24611 24612 r24610 r24611)) (OptReplay.join certDb 24612 24613 24615 r24612 (OptReplay.join certDb 24613 24614 24615 r24613 r24614))) (OptReplay.join certDb 24615 24618 24622 (OptReplay.join certDb 24615 24616 24618 r24615 (OptReplay.join certDb 24616 24617 24618 r24616 r24617)) (OptReplay.join certDb 24618 24620 24622 (OptReplay.join certDb 24618 24619 24620 r24618 r24619) (OptReplay.join certDb 24620 24621 24622 r24620 r24621))))) (OptReplay.join certDb 24622 24634 24647 (OptReplay.join certDb 24622 24628 24634 (OptReplay.join certDb 24622 24625 24628 (OptReplay.join certDb 24622 24623 24625 r24622 (OptReplay.join certDb 24623 24624 24625 r24623 r24624)) (OptReplay.join certDb 24625 24626 24628 r24625 (OptReplay.join certDb 24626 24627 24628 r24626 r24627))) (OptReplay.join certDb 24628 24631 24634 (OptReplay.join certDb 24628 24629 24631 r24628 (OptReplay.join certDb 24629 24630 24631 r24629 r24630)) (OptReplay.join certDb 24631 24632 24634 r24631 (OptReplay.join certDb 24632 24633 24634 r24632 r24633)))) (OptReplay.join certDb 24634 24640 24647 (OptReplay.join certDb 24634 24637 24640 (OptReplay.join certDb 24634 24635 24637 r24634 (OptReplay.join certDb 24635 24636 24637 r24635 r24636)) (OptReplay.join certDb 24637 24638 24640 r24637 (OptReplay.join certDb 24638 24639 24640 r24638 r24639))) (OptReplay.join certDb 24640 24643 24647 (OptReplay.join certDb 24640 24641 24643 r24640 (OptReplay.join certDb 24641 24642 24643 r24641 r24642)) (OptReplay.join certDb 24643 24645 24647 (OptReplay.join certDb 24643 24644 24645 r24643 r24644) (OptReplay.join certDb 24645 24646 24647 r24645 r24646)))))) (OptReplay.join certDb 24647 24672 24697 (OptReplay.join certDb 24647 24659 24672 (OptReplay.join certDb 24647 24653 24659 (OptReplay.join certDb 24647 24650 24653 (OptReplay.join certDb 24647 24648 24650 r24647 (OptReplay.join certDb 24648 24649 24650 r24648 r24649)) (OptReplay.join certDb 24650 24651 24653 r24650 (OptReplay.join certDb 24651 24652 24653 r24651 r24652))) (OptReplay.join certDb 24653 24656 24659 (OptReplay.join certDb 24653 24654 24656 r24653 (OptReplay.join certDb 24654 24655 24656 r24654 r24655)) (OptReplay.join certDb 24656 24657 24659 r24656 (OptReplay.join certDb 24657 24658 24659 r24657 r24658)))) (OptReplay.join certDb 24659 24665 24672 (OptReplay.join certDb 24659 24662 24665 (OptReplay.join certDb 24659 24660 24662 r24659 (OptReplay.join certDb 24660 24661 24662 r24660 r24661)) (OptReplay.join certDb 24662 24663 24665 r24662 (OptReplay.join certDb 24663 24664 24665 r24663 r24664))) (OptReplay.join certDb 24665 24668 24672 (OptReplay.join certDb 24665 24666 24668 r24665 (OptReplay.join certDb 24666 24667 24668 r24666 r24667)) (OptReplay.join certDb 24668 24670 24672 (OptReplay.join certDb 24668 24669 24670 r24668 r24669) (OptReplay.join certDb 24670 24671 24672 r24670 r24671))))) (OptReplay.join certDb 24672 24684 24697 (OptReplay.join certDb 24672 24678 24684 (OptReplay.join certDb 24672 24675 24678 (OptReplay.join certDb 24672 24673 24675 r24672 (OptReplay.join certDb 24673 24674 24675 r24673 r24674)) (OptReplay.join certDb 24675 24676 24678 r24675 (OptReplay.join certDb 24676 24677 24678 r24676 r24677))) (OptReplay.join certDb 24678 24681 24684 (OptReplay.join certDb 24678 24679 24681 r24678 (OptReplay.join certDb 24679 24680 24681 r24679 r24680)) (OptReplay.join certDb 24681 24682 24684 r24681 (OptReplay.join certDb 24682 24683 24684 r24682 r24683)))) (OptReplay.join certDb 24684 24690 24697 (OptReplay.join certDb 24684 24687 24690 (OptReplay.join certDb 24684 24685 24687 r24684 (OptReplay.join certDb 24685 24686 24687 r24685 r24686)) (OptReplay.join certDb 24687 24688 24690 r24687 (OptReplay.join certDb 24688 24689 24690 r24688 r24689))) (OptReplay.join certDb 24690 24693 24697 (OptReplay.join certDb 24690 24691 24693 r24690 (OptReplay.join certDb 24691 24692 24693 r24691 r24692)) (OptReplay.join certDb 24693 24695 24697 (OptReplay.join certDb 24693 24694 24695 r24693 r24694) (OptReplay.join certDb 24695 24696 24697 r24695 r24696))))))) (OptReplay.join certDb 24697 24747 24797 (OptReplay.join certDb 24697 24722 24747 (OptReplay.join certDb 24697 24709 24722 (OptReplay.join certDb 24697 24703 24709 (OptReplay.join certDb 24697 24700 24703 (OptReplay.join certDb 24697 24698 24700 r24697 (OptReplay.join certDb 24698 24699 24700 r24698 r24699)) (OptReplay.join certDb 24700 24701 24703 r24700 (OptReplay.join certDb 24701 24702 24703 r24701 r24702))) (OptReplay.join certDb 24703 24706 24709 (OptReplay.join certDb 24703 24704 24706 r24703 (OptReplay.join certDb 24704 24705 24706 r24704 r24705)) (OptReplay.join certDb 24706 24707 24709 r24706 (OptReplay.join certDb 24707 24708 24709 r24707 r24708)))) (OptReplay.join certDb 24709 24715 24722 (OptReplay.join certDb 24709 24712 24715 (OptReplay.join certDb 24709 24710 24712 r24709 (OptReplay.join certDb 24710 24711 24712 r24710 r24711)) (OptReplay.join certDb 24712 24713 24715 r24712 (OptReplay.join certDb 24713 24714 24715 r24713 r24714))) (OptReplay.join certDb 24715 24718 24722 (OptReplay.join certDb 24715 24716 24718 r24715 (OptReplay.join certDb 24716 24717 24718 r24716 r24717)) (OptReplay.join certDb 24718 24720 24722 (OptReplay.join certDb 24718 24719 24720 r24718 r24719) (OptReplay.join certDb 24720 24721 24722 r24720 r24721))))) (OptReplay.join certDb 24722 24734 24747 (OptReplay.join certDb 24722 24728 24734 (OptReplay.join certDb 24722 24725 24728 (OptReplay.join certDb 24722 24723 24725 r24722 (OptReplay.join certDb 24723 24724 24725 r24723 r24724)) (OptReplay.join certDb 24725 24726 24728 r24725 (OptReplay.join certDb 24726 24727 24728 r24726 r24727))) (OptReplay.join certDb 24728 24731 24734 (OptReplay.join certDb 24728 24729 24731 r24728 (OptReplay.join certDb 24729 24730 24731 r24729 r24730)) (OptReplay.join certDb 24731 24732 24734 r24731 (OptReplay.join certDb 24732 24733 24734 r24732 r24733)))) (OptReplay.join certDb 24734 24740 24747 (OptReplay.join certDb 24734 24737 24740 (OptReplay.join certDb 24734 24735 24737 r24734 (OptReplay.join certDb 24735 24736 24737 r24735 r24736)) (OptReplay.join certDb 24737 24738 24740 r24737 (OptReplay.join certDb 24738 24739 24740 r24738 r24739))) (OptReplay.join certDb 24740 24743 24747 (OptReplay.join certDb 24740 24741 24743 r24740 (OptReplay.join certDb 24741 24742 24743 r24741 r24742)) (OptReplay.join certDb 24743 24745 24747 (OptReplay.join certDb 24743 24744 24745 r24743 r24744) (OptReplay.join certDb 24745 24746 24747 r24745 r24746)))))) (OptReplay.join certDb 24747 24772 24797 (OptReplay.join certDb 24747 24759 24772 (OptReplay.join certDb 24747 24753 24759 (OptReplay.join certDb 24747 24750 24753 (OptReplay.join certDb 24747 24748 24750 r24747 (OptReplay.join certDb 24748 24749 24750 r24748 r24749)) (OptReplay.join certDb 24750 24751 24753 r24750 (OptReplay.join certDb 24751 24752 24753 r24751 r24752))) (OptReplay.join certDb 24753 24756 24759 (OptReplay.join certDb 24753 24754 24756 r24753 (OptReplay.join certDb 24754 24755 24756 r24754 r24755)) (OptReplay.join certDb 24756 24757 24759 r24756 (OptReplay.join certDb 24757 24758 24759 r24757 r24758)))) (OptReplay.join certDb 24759 24765 24772 (OptReplay.join certDb 24759 24762 24765 (OptReplay.join certDb 24759 24760 24762 r24759 (OptReplay.join certDb 24760 24761 24762 r24760 r24761)) (OptReplay.join certDb 24762 24763 24765 r24762 (OptReplay.join certDb 24763 24764 24765 r24763 r24764))) (OptReplay.join certDb 24765 24768 24772 (OptReplay.join certDb 24765 24766 24768 r24765 (OptReplay.join certDb 24766 24767 24768 r24766 r24767)) (OptReplay.join certDb 24768 24770 24772 (OptReplay.join certDb 24768 24769 24770 r24768 r24769) (OptReplay.join certDb 24770 24771 24772 r24770 r24771))))) (OptReplay.join certDb 24772 24784 24797 (OptReplay.join certDb 24772 24778 24784 (OptReplay.join certDb 24772 24775 24778 (OptReplay.join certDb 24772 24773 24775 r24772 (OptReplay.join certDb 24773 24774 24775 r24773 r24774)) (OptReplay.join certDb 24775 24776 24778 r24775 (OptReplay.join certDb 24776 24777 24778 r24776 r24777))) (OptReplay.join certDb 24778 24781 24784 (OptReplay.join certDb 24778 24779 24781 r24778 (OptReplay.join certDb 24779 24780 24781 r24779 r24780)) (OptReplay.join certDb 24781 24782 24784 r24781 (OptReplay.join certDb 24782 24783 24784 r24782 r24783)))) (OptReplay.join certDb 24784 24790 24797 (OptReplay.join certDb 24784 24787 24790 (OptReplay.join certDb 24784 24785 24787 r24784 (OptReplay.join certDb 24785 24786 24787 r24785 r24786)) (OptReplay.join certDb 24787 24788 24790 r24787 (OptReplay.join certDb 24788 24789 24790 r24788 r24789))) (OptReplay.join certDb 24790 24793 24797 (OptReplay.join certDb 24790 24791 24793 r24790 (OptReplay.join certDb 24791 24792 24793 r24791 r24792)) (OptReplay.join certDb 24793 24795 24797 (OptReplay.join certDb 24793 24794 24795 r24793 r24794) (OptReplay.join certDb 24795 24796 24797 r24795 r24796))))))))) (OptReplay.join certDb 24797 24997 25197 (OptReplay.join certDb 24797 24897 24997 (OptReplay.join certDb 24797 24847 24897 (OptReplay.join certDb 24797 24822 24847 (OptReplay.join certDb 24797 24809 24822 (OptReplay.join certDb 24797 24803 24809 (OptReplay.join certDb 24797 24800 24803 (OptReplay.join certDb 24797 24798 24800 r24797 (OptReplay.join certDb 24798 24799 24800 r24798 r24799)) (OptReplay.join certDb 24800 24801 24803 r24800 (OptReplay.join certDb 24801 24802 24803 r24801 r24802))) (OptReplay.join certDb 24803 24806 24809 (OptReplay.join certDb 24803 24804 24806 r24803 (OptReplay.join certDb 24804 24805 24806 r24804 r24805)) (OptReplay.join certDb 24806 24807 24809 r24806 (OptReplay.join certDb 24807 24808 24809 r24807 r24808)))) (OptReplay.join certDb 24809 24815 24822 (OptReplay.join certDb 24809 24812 24815 (OptReplay.join certDb 24809 24810 24812 r24809 (OptReplay.join certDb 24810 24811 24812 r24810 r24811)) (OptReplay.join certDb 24812 24813 24815 r24812 (OptReplay.join certDb 24813 24814 24815 r24813 r24814))) (OptReplay.join certDb 24815 24818 24822 (OptReplay.join certDb 24815 24816 24818 r24815 (OptReplay.join certDb 24816 24817 24818 r24816 r24817)) (OptReplay.join certDb 24818 24820 24822 (OptReplay.join certDb 24818 24819 24820 r24818 r24819) (OptReplay.join certDb 24820 24821 24822 r24820 r24821))))) (OptReplay.join certDb 24822 24834 24847 (OptReplay.join certDb 24822 24828 24834 (OptReplay.join certDb 24822 24825 24828 (OptReplay.join certDb 24822 24823 24825 r24822 (OptReplay.join certDb 24823 24824 24825 r24823 r24824)) (OptReplay.join certDb 24825 24826 24828 r24825 (OptReplay.join certDb 24826 24827 24828 r24826 r24827))) (OptReplay.join certDb 24828 24831 24834 (OptReplay.join certDb 24828 24829 24831 r24828 (OptReplay.join certDb 24829 24830 24831 r24829 r24830)) (OptReplay.join certDb 24831 24832 24834 r24831 (OptReplay.join certDb 24832 24833 24834 r24832 r24833)))) (OptReplay.join certDb 24834 24840 24847 (OptReplay.join certDb 24834 24837 24840 (OptReplay.join certDb 24834 24835 24837 r24834 (OptReplay.join certDb 24835 24836 24837 r24835 r24836)) (OptReplay.join certDb 24837 24838 24840 r24837 (OptReplay.join certDb 24838 24839 24840 r24838 r24839))) (OptReplay.join certDb 24840 24843 24847 (OptReplay.join certDb 24840 24841 24843 r24840 (OptReplay.join certDb 24841 24842 24843 r24841 r24842)) (OptReplay.join certDb 24843 24845 24847 (OptReplay.join certDb 24843 24844 24845 r24843 r24844) (OptReplay.join certDb 24845 24846 24847 r24845 r24846)))))) (OptReplay.join certDb 24847 24872 24897 (OptReplay.join certDb 24847 24859 24872 (OptReplay.join certDb 24847 24853 24859 (OptReplay.join certDb 24847 24850 24853 (OptReplay.join certDb 24847 24848 24850 r24847 (OptReplay.join certDb 24848 24849 24850 r24848 r24849)) (OptReplay.join certDb 24850 24851 24853 r24850 (OptReplay.join certDb 24851 24852 24853 r24851 r24852))) (OptReplay.join certDb 24853 24856 24859 (OptReplay.join certDb 24853 24854 24856 r24853 (OptReplay.join certDb 24854 24855 24856 r24854 r24855)) (OptReplay.join certDb 24856 24857 24859 r24856 (OptReplay.join certDb 24857 24858 24859 r24857 r24858)))) (OptReplay.join certDb 24859 24865 24872 (OptReplay.join certDb 24859 24862 24865 (OptReplay.join certDb 24859 24860 24862 r24859 (OptReplay.join certDb 24860 24861 24862 r24860 r24861)) (OptReplay.join certDb 24862 24863 24865 r24862 (OptReplay.join certDb 24863 24864 24865 r24863 r24864))) (OptReplay.join certDb 24865 24868 24872 (OptReplay.join certDb 24865 24866 24868 r24865 (OptReplay.join certDb 24866 24867 24868 r24866 r24867)) (OptReplay.join certDb 24868 24870 24872 (OptReplay.join certDb 24868 24869 24870 r24868 r24869) (OptReplay.join certDb 24870 24871 24872 r24870 r24871))))) (OptReplay.join certDb 24872 24884 24897 (OptReplay.join certDb 24872 24878 24884 (OptReplay.join certDb 24872 24875 24878 (OptReplay.join certDb 24872 24873 24875 r24872 (OptReplay.join certDb 24873 24874 24875 r24873 r24874)) (OptReplay.join certDb 24875 24876 24878 r24875 (OptReplay.join certDb 24876 24877 24878 r24876 r24877))) (OptReplay.join certDb 24878 24881 24884 (OptReplay.join certDb 24878 24879 24881 r24878 (OptReplay.join certDb 24879 24880 24881 r24879 r24880)) (OptReplay.join certDb 24881 24882 24884 r24881 (OptReplay.join certDb 24882 24883 24884 r24882 r24883)))) (OptReplay.join certDb 24884 24890 24897 (OptReplay.join certDb 24884 24887 24890 (OptReplay.join certDb 24884 24885 24887 r24884 (OptReplay.join certDb 24885 24886 24887 r24885 r24886)) (OptReplay.join certDb 24887 24888 24890 r24887 (OptReplay.join certDb 24888 24889 24890 r24888 r24889))) (OptReplay.join certDb 24890 24893 24897 (OptReplay.join certDb 24890 24891 24893 r24890 (OptReplay.join certDb 24891 24892 24893 r24891 r24892)) (OptReplay.join certDb 24893 24895 24897 (OptReplay.join certDb 24893 24894 24895 r24893 r24894) (OptReplay.join certDb 24895 24896 24897 r24895 r24896))))))) (OptReplay.join certDb 24897 24947 24997 (OptReplay.join certDb 24897 24922 24947 (OptReplay.join certDb 24897 24909 24922 (OptReplay.join certDb 24897 24903 24909 (OptReplay.join certDb 24897 24900 24903 (OptReplay.join certDb 24897 24898 24900 r24897 (OptReplay.join certDb 24898 24899 24900 r24898 r24899)) (OptReplay.join certDb 24900 24901 24903 r24900 (OptReplay.join certDb 24901 24902 24903 r24901 r24902))) (OptReplay.join certDb 24903 24906 24909 (OptReplay.join certDb 24903 24904 24906 r24903 (OptReplay.join certDb 24904 24905 24906 r24904 r24905)) (OptReplay.join certDb 24906 24907 24909 r24906 (OptReplay.join certDb 24907 24908 24909 r24907 r24908)))) (OptReplay.join certDb 24909 24915 24922 (OptReplay.join certDb 24909 24912 24915 (OptReplay.join certDb 24909 24910 24912 r24909 (OptReplay.join certDb 24910 24911 24912 r24910 r24911)) (OptReplay.join certDb 24912 24913 24915 r24912 (OptReplay.join certDb 24913 24914 24915 r24913 r24914))) (OptReplay.join certDb 24915 24918 24922 (OptReplay.join certDb 24915 24916 24918 r24915 (OptReplay.join certDb 24916 24917 24918 r24916 r24917)) (OptReplay.join certDb 24918 24920 24922 (OptReplay.join certDb 24918 24919 24920 r24918 r24919) (OptReplay.join certDb 24920 24921 24922 r24920 r24921))))) (OptReplay.join certDb 24922 24934 24947 (OptReplay.join certDb 24922 24928 24934 (OptReplay.join certDb 24922 24925 24928 (OptReplay.join certDb 24922 24923 24925 r24922 (OptReplay.join certDb 24923 24924 24925 r24923 r24924)) (OptReplay.join certDb 24925 24926 24928 r24925 (OptReplay.join certDb 24926 24927 24928 r24926 r24927))) (OptReplay.join certDb 24928 24931 24934 (OptReplay.join certDb 24928 24929 24931 r24928 (OptReplay.join certDb 24929 24930 24931 r24929 r24930)) (OptReplay.join certDb 24931 24932 24934 r24931 (OptReplay.join certDb 24932 24933 24934 r24932 r24933)))) (OptReplay.join certDb 24934 24940 24947 (OptReplay.join certDb 24934 24937 24940 (OptReplay.join certDb 24934 24935 24937 r24934 (OptReplay.join certDb 24935 24936 24937 r24935 r24936)) (OptReplay.join certDb 24937 24938 24940 r24937 (OptReplay.join certDb 24938 24939 24940 r24938 r24939))) (OptReplay.join certDb 24940 24943 24947 (OptReplay.join certDb 24940 24941 24943 r24940 (OptReplay.join certDb 24941 24942 24943 r24941 r24942)) (OptReplay.join certDb 24943 24945 24947 (OptReplay.join certDb 24943 24944 24945 r24943 r24944) (OptReplay.join certDb 24945 24946 24947 r24945 r24946)))))) (OptReplay.join certDb 24947 24972 24997 (OptReplay.join certDb 24947 24959 24972 (OptReplay.join certDb 24947 24953 24959 (OptReplay.join certDb 24947 24950 24953 (OptReplay.join certDb 24947 24948 24950 r24947 (OptReplay.join certDb 24948 24949 24950 r24948 r24949)) (OptReplay.join certDb 24950 24951 24953 r24950 (OptReplay.join certDb 24951 24952 24953 r24951 r24952))) (OptReplay.join certDb 24953 24956 24959 (OptReplay.join certDb 24953 24954 24956 r24953 (OptReplay.join certDb 24954 24955 24956 r24954 r24955)) (OptReplay.join certDb 24956 24957 24959 r24956 (OptReplay.join certDb 24957 24958 24959 r24957 r24958)))) (OptReplay.join certDb 24959 24965 24972 (OptReplay.join certDb 24959 24962 24965 (OptReplay.join certDb 24959 24960 24962 r24959 (OptReplay.join certDb 24960 24961 24962 r24960 r24961)) (OptReplay.join certDb 24962 24963 24965 r24962 (OptReplay.join certDb 24963 24964 24965 r24963 r24964))) (OptReplay.join certDb 24965 24968 24972 (OptReplay.join certDb 24965 24966 24968 r24965 (OptReplay.join certDb 24966 24967 24968 r24966 r24967)) (OptReplay.join certDb 24968 24970 24972 (OptReplay.join certDb 24968 24969 24970 r24968 r24969) (OptReplay.join certDb 24970 24971 24972 r24970 r24971))))) (OptReplay.join certDb 24972 24984 24997 (OptReplay.join certDb 24972 24978 24984 (OptReplay.join certDb 24972 24975 24978 (OptReplay.join certDb 24972 24973 24975 r24972 (OptReplay.join certDb 24973 24974 24975 r24973 r24974)) (OptReplay.join certDb 24975 24976 24978 r24975 (OptReplay.join certDb 24976 24977 24978 r24976 r24977))) (OptReplay.join certDb 24978 24981 24984 (OptReplay.join certDb 24978 24979 24981 r24978 (OptReplay.join certDb 24979 24980 24981 r24979 r24980)) (OptReplay.join certDb 24981 24982 24984 r24981 (OptReplay.join certDb 24982 24983 24984 r24982 r24983)))) (OptReplay.join certDb 24984 24990 24997 (OptReplay.join certDb 24984 24987 24990 (OptReplay.join certDb 24984 24985 24987 r24984 (OptReplay.join certDb 24985 24986 24987 r24985 r24986)) (OptReplay.join certDb 24987 24988 24990 r24987 (OptReplay.join certDb 24988 24989 24990 r24988 r24989))) (OptReplay.join certDb 24990 24993 24997 (OptReplay.join certDb 24990 24991 24993 r24990 (OptReplay.join certDb 24991 24992 24993 r24991 r24992)) (OptReplay.join certDb 24993 24995 24997 (OptReplay.join certDb 24993 24994 24995 r24993 r24994) (OptReplay.join certDb 24995 24996 24997 r24995 r24996)))))))) (OptReplay.join certDb 24997 25097 25197 (OptReplay.join certDb 24997 25047 25097 (OptReplay.join certDb 24997 25022 25047 (OptReplay.join certDb 24997 25009 25022 (OptReplay.join certDb 24997 25003 25009 (OptReplay.join certDb 24997 25000 25003 (OptReplay.join certDb 24997 24998 25000 r24997 (OptReplay.join certDb 24998 24999 25000 r24998 r24999)) (OptReplay.join certDb 25000 25001 25003 r25000 (OptReplay.join certDb 25001 25002 25003 r25001 r25002))) (OptReplay.join certDb 25003 25006 25009 (OptReplay.join certDb 25003 25004 25006 r25003 (OptReplay.join certDb 25004 25005 25006 r25004 r25005)) (OptReplay.join certDb 25006 25007 25009 r25006 (OptReplay.join certDb 25007 25008 25009 r25007 r25008)))) (OptReplay.join certDb 25009 25015 25022 (OptReplay.join certDb 25009 25012 25015 (OptReplay.join certDb 25009 25010 25012 r25009 (OptReplay.join certDb 25010 25011 25012 r25010 r25011)) (OptReplay.join certDb 25012 25013 25015 r25012 (OptReplay.join certDb 25013 25014 25015 r25013 r25014))) (OptReplay.join certDb 25015 25018 25022 (OptReplay.join certDb 25015 25016 25018 r25015 (OptReplay.join certDb 25016 25017 25018 r25016 r25017)) (OptReplay.join certDb 25018 25020 25022 (OptReplay.join certDb 25018 25019 25020 r25018 r25019) (OptReplay.join certDb 25020 25021 25022 r25020 r25021))))) (OptReplay.join certDb 25022 25034 25047 (OptReplay.join certDb 25022 25028 25034 (OptReplay.join certDb 25022 25025 25028 (OptReplay.join certDb 25022 25023 25025 r25022 (OptReplay.join certDb 25023 25024 25025 r25023 r25024)) (OptReplay.join certDb 25025 25026 25028 r25025 (OptReplay.join certDb 25026 25027 25028 r25026 r25027))) (OptReplay.join certDb 25028 25031 25034 (OptReplay.join certDb 25028 25029 25031 r25028 (OptReplay.join certDb 25029 25030 25031 r25029 r25030)) (OptReplay.join certDb 25031 25032 25034 r25031 (OptReplay.join certDb 25032 25033 25034 r25032 r25033)))) (OptReplay.join certDb 25034 25040 25047 (OptReplay.join certDb 25034 25037 25040 (OptReplay.join certDb 25034 25035 25037 r25034 (OptReplay.join certDb 25035 25036 25037 r25035 r25036)) (OptReplay.join certDb 25037 25038 25040 r25037 (OptReplay.join certDb 25038 25039 25040 r25038 r25039))) (OptReplay.join certDb 25040 25043 25047 (OptReplay.join certDb 25040 25041 25043 r25040 (OptReplay.join certDb 25041 25042 25043 r25041 r25042)) (OptReplay.join certDb 25043 25045 25047 (OptReplay.join certDb 25043 25044 25045 r25043 r25044) (OptReplay.join certDb 25045 25046 25047 r25045 r25046)))))) (OptReplay.join certDb 25047 25072 25097 (OptReplay.join certDb 25047 25059 25072 (OptReplay.join certDb 25047 25053 25059 (OptReplay.join certDb 25047 25050 25053 (OptReplay.join certDb 25047 25048 25050 r25047 (OptReplay.join certDb 25048 25049 25050 r25048 r25049)) (OptReplay.join certDb 25050 25051 25053 r25050 (OptReplay.join certDb 25051 25052 25053 r25051 r25052))) (OptReplay.join certDb 25053 25056 25059 (OptReplay.join certDb 25053 25054 25056 r25053 (OptReplay.join certDb 25054 25055 25056 r25054 r25055)) (OptReplay.join certDb 25056 25057 25059 r25056 (OptReplay.join certDb 25057 25058 25059 r25057 r25058)))) (OptReplay.join certDb 25059 25065 25072 (OptReplay.join certDb 25059 25062 25065 (OptReplay.join certDb 25059 25060 25062 r25059 (OptReplay.join certDb 25060 25061 25062 r25060 r25061)) (OptReplay.join certDb 25062 25063 25065 r25062 (OptReplay.join certDb 25063 25064 25065 r25063 r25064))) (OptReplay.join certDb 25065 25068 25072 (OptReplay.join certDb 25065 25066 25068 r25065 (OptReplay.join certDb 25066 25067 25068 r25066 r25067)) (OptReplay.join certDb 25068 25070 25072 (OptReplay.join certDb 25068 25069 25070 r25068 r25069) (OptReplay.join certDb 25070 25071 25072 r25070 r25071))))) (OptReplay.join certDb 25072 25084 25097 (OptReplay.join certDb 25072 25078 25084 (OptReplay.join certDb 25072 25075 25078 (OptReplay.join certDb 25072 25073 25075 r25072 (OptReplay.join certDb 25073 25074 25075 r25073 r25074)) (OptReplay.join certDb 25075 25076 25078 r25075 (OptReplay.join certDb 25076 25077 25078 r25076 r25077))) (OptReplay.join certDb 25078 25081 25084 (OptReplay.join certDb 25078 25079 25081 r25078 (OptReplay.join certDb 25079 25080 25081 r25079 r25080)) (OptReplay.join certDb 25081 25082 25084 r25081 (OptReplay.join certDb 25082 25083 25084 r25082 r25083)))) (OptReplay.join certDb 25084 25090 25097 (OptReplay.join certDb 25084 25087 25090 (OptReplay.join certDb 25084 25085 25087 r25084 (OptReplay.join certDb 25085 25086 25087 r25085 r25086)) (OptReplay.join certDb 25087 25088 25090 r25087 (OptReplay.join certDb 25088 25089 25090 r25088 r25089))) (OptReplay.join certDb 25090 25093 25097 (OptReplay.join certDb 25090 25091 25093 r25090 (OptReplay.join certDb 25091 25092 25093 r25091 r25092)) (OptReplay.join certDb 25093 25095 25097 (OptReplay.join certDb 25093 25094 25095 r25093 r25094) (OptReplay.join certDb 25095 25096 25097 r25095 r25096))))))) (OptReplay.join certDb 25097 25147 25197 (OptReplay.join certDb 25097 25122 25147 (OptReplay.join certDb 25097 25109 25122 (OptReplay.join certDb 25097 25103 25109 (OptReplay.join certDb 25097 25100 25103 (OptReplay.join certDb 25097 25098 25100 r25097 (OptReplay.join certDb 25098 25099 25100 r25098 r25099)) (OptReplay.join certDb 25100 25101 25103 r25100 (OptReplay.join certDb 25101 25102 25103 r25101 r25102))) (OptReplay.join certDb 25103 25106 25109 (OptReplay.join certDb 25103 25104 25106 r25103 (OptReplay.join certDb 25104 25105 25106 r25104 r25105)) (OptReplay.join certDb 25106 25107 25109 r25106 (OptReplay.join certDb 25107 25108 25109 r25107 r25108)))) (OptReplay.join certDb 25109 25115 25122 (OptReplay.join certDb 25109 25112 25115 (OptReplay.join certDb 25109 25110 25112 r25109 (OptReplay.join certDb 25110 25111 25112 r25110 r25111)) (OptReplay.join certDb 25112 25113 25115 r25112 (OptReplay.join certDb 25113 25114 25115 r25113 r25114))) (OptReplay.join certDb 25115 25118 25122 (OptReplay.join certDb 25115 25116 25118 r25115 (OptReplay.join certDb 25116 25117 25118 r25116 r25117)) (OptReplay.join certDb 25118 25120 25122 (OptReplay.join certDb 25118 25119 25120 r25118 r25119) (OptReplay.join certDb 25120 25121 25122 r25120 r25121))))) (OptReplay.join certDb 25122 25134 25147 (OptReplay.join certDb 25122 25128 25134 (OptReplay.join certDb 25122 25125 25128 (OptReplay.join certDb 25122 25123 25125 r25122 (OptReplay.join certDb 25123 25124 25125 r25123 r25124)) (OptReplay.join certDb 25125 25126 25128 r25125 (OptReplay.join certDb 25126 25127 25128 r25126 r25127))) (OptReplay.join certDb 25128 25131 25134 (OptReplay.join certDb 25128 25129 25131 r25128 (OptReplay.join certDb 25129 25130 25131 r25129 r25130)) (OptReplay.join certDb 25131 25132 25134 r25131 (OptReplay.join certDb 25132 25133 25134 r25132 r25133)))) (OptReplay.join certDb 25134 25140 25147 (OptReplay.join certDb 25134 25137 25140 (OptReplay.join certDb 25134 25135 25137 r25134 (OptReplay.join certDb 25135 25136 25137 r25135 r25136)) (OptReplay.join certDb 25137 25138 25140 r25137 (OptReplay.join certDb 25138 25139 25140 r25138 r25139))) (OptReplay.join certDb 25140 25143 25147 (OptReplay.join certDb 25140 25141 25143 r25140 (OptReplay.join certDb 25141 25142 25143 r25141 r25142)) (OptReplay.join certDb 25143 25145 25147 (OptReplay.join certDb 25143 25144 25145 r25143 r25144) (OptReplay.join certDb 25145 25146 25147 r25145 r25146)))))) (OptReplay.join certDb 25147 25172 25197 (OptReplay.join certDb 25147 25159 25172 (OptReplay.join certDb 25147 25153 25159 (OptReplay.join certDb 25147 25150 25153 (OptReplay.join certDb 25147 25148 25150 r25147 (OptReplay.join certDb 25148 25149 25150 r25148 r25149)) (OptReplay.join certDb 25150 25151 25153 r25150 (OptReplay.join certDb 25151 25152 25153 r25151 r25152))) (OptReplay.join certDb 25153 25156 25159 (OptReplay.join certDb 25153 25154 25156 r25153 (OptReplay.join certDb 25154 25155 25156 r25154 r25155)) (OptReplay.join certDb 25156 25157 25159 r25156 (OptReplay.join certDb 25157 25158 25159 r25157 r25158)))) (OptReplay.join certDb 25159 25165 25172 (OptReplay.join certDb 25159 25162 25165 (OptReplay.join certDb 25159 25160 25162 r25159 (OptReplay.join certDb 25160 25161 25162 r25160 r25161)) (OptReplay.join certDb 25162 25163 25165 r25162 (OptReplay.join certDb 25163 25164 25165 r25163 r25164))) (OptReplay.join certDb 25165 25168 25172 (OptReplay.join certDb 25165 25166 25168 r25165 (OptReplay.join certDb 25166 25167 25168 r25166 r25167)) (OptReplay.join certDb 25168 25170 25172 (OptReplay.join certDb 25168 25169 25170 r25168 r25169) (OptReplay.join certDb 25170 25171 25172 r25170 r25171))))) (OptReplay.join certDb 25172 25184 25197 (OptReplay.join certDb 25172 25178 25184 (OptReplay.join certDb 25172 25175 25178 (OptReplay.join certDb 25172 25173 25175 r25172 (OptReplay.join certDb 25173 25174 25175 r25173 r25174)) (OptReplay.join certDb 25175 25176 25178 r25175 (OptReplay.join certDb 25176 25177 25178 r25176 r25177))) (OptReplay.join certDb 25178 25181 25184 (OptReplay.join certDb 25178 25179 25181 r25178 (OptReplay.join certDb 25179 25180 25181 r25179 r25180)) (OptReplay.join certDb 25181 25182 25184 r25181 (OptReplay.join certDb 25182 25183 25184 r25182 r25183)))) (OptReplay.join certDb 25184 25190 25197 (OptReplay.join certDb 25184 25187 25190 (OptReplay.join certDb 25184 25185 25187 r25184 (OptReplay.join certDb 25185 25186 25187 r25185 r25186)) (OptReplay.join certDb 25187 25188 25190 r25187 (OptReplay.join certDb 25188 25189 25190 r25188 r25189))) (OptReplay.join certDb 25190 25193 25197 (OptReplay.join certDb 25190 25191 25193 r25190 (OptReplay.join certDb 25191 25192 25193 r25191 r25192)) (OptReplay.join certDb 25193 25195 25197 (OptReplay.join certDb 25193 25194 25195 r25193 r25194) (OptReplay.join certDb 25195 25196 25197 r25195 r25196)))))))))) (OptReplay.join certDb 25197 25597 25997 (OptReplay.join certDb 25197 25397 25597 (OptReplay.join certDb 25197 25297 25397 (OptReplay.join certDb 25197 25247 25297 (OptReplay.join certDb 25197 25222 25247 (OptReplay.join certDb 25197 25209 25222 (OptReplay.join certDb 25197 25203 25209 (OptReplay.join certDb 25197 25200 25203 (OptReplay.join certDb 25197 25198 25200 r25197 (OptReplay.join certDb 25198 25199 25200 r25198 r25199)) (OptReplay.join certDb 25200 25201 25203 r25200 (OptReplay.join certDb 25201 25202 25203 r25201 r25202))) (OptReplay.join certDb 25203 25206 25209 (OptReplay.join certDb 25203 25204 25206 r25203 (OptReplay.join certDb 25204 25205 25206 r25204 r25205)) (OptReplay.join certDb 25206 25207 25209 r25206 (OptReplay.join certDb 25207 25208 25209 r25207 r25208)))) (OptReplay.join certDb 25209 25215 25222 (OptReplay.join certDb 25209 25212 25215 (OptReplay.join certDb 25209 25210 25212 r25209 (OptReplay.join certDb 25210 25211 25212 r25210 r25211)) (OptReplay.join certDb 25212 25213 25215 r25212 (OptReplay.join certDb 25213 25214 25215 r25213 r25214))) (OptReplay.join certDb 25215 25218 25222 (OptReplay.join certDb 25215 25216 25218 r25215 (OptReplay.join certDb 25216 25217 25218 r25216 r25217)) (OptReplay.join certDb 25218 25220 25222 (OptReplay.join certDb 25218 25219 25220 r25218 r25219) (OptReplay.join certDb 25220 25221 25222 r25220 r25221))))) (OptReplay.join certDb 25222 25234 25247 (OptReplay.join certDb 25222 25228 25234 (OptReplay.join certDb 25222 25225 25228 (OptReplay.join certDb 25222 25223 25225 r25222 (OptReplay.join certDb 25223 25224 25225 r25223 r25224)) (OptReplay.join certDb 25225 25226 25228 r25225 (OptReplay.join certDb 25226 25227 25228 r25226 r25227))) (OptReplay.join certDb 25228 25231 25234 (OptReplay.join certDb 25228 25229 25231 r25228 (OptReplay.join certDb 25229 25230 25231 r25229 r25230)) (OptReplay.join certDb 25231 25232 25234 r25231 (OptReplay.join certDb 25232 25233 25234 r25232 r25233)))) (OptReplay.join certDb 25234 25240 25247 (OptReplay.join certDb 25234 25237 25240 (OptReplay.join certDb 25234 25235 25237 r25234 (OptReplay.join certDb 25235 25236 25237 r25235 r25236)) (OptReplay.join certDb 25237 25238 25240 r25237 (OptReplay.join certDb 25238 25239 25240 r25238 r25239))) (OptReplay.join certDb 25240 25243 25247 (OptReplay.join certDb 25240 25241 25243 r25240 (OptReplay.join certDb 25241 25242 25243 r25241 r25242)) (OptReplay.join certDb 25243 25245 25247 (OptReplay.join certDb 25243 25244 25245 r25243 r25244) (OptReplay.join certDb 25245 25246 25247 r25245 r25246)))))) (OptReplay.join certDb 25247 25272 25297 (OptReplay.join certDb 25247 25259 25272 (OptReplay.join certDb 25247 25253 25259 (OptReplay.join certDb 25247 25250 25253 (OptReplay.join certDb 25247 25248 25250 r25247 (OptReplay.join certDb 25248 25249 25250 r25248 r25249)) (OptReplay.join certDb 25250 25251 25253 r25250 (OptReplay.join certDb 25251 25252 25253 r25251 r25252))) (OptReplay.join certDb 25253 25256 25259 (OptReplay.join certDb 25253 25254 25256 r25253 (OptReplay.join certDb 25254 25255 25256 r25254 r25255)) (OptReplay.join certDb 25256 25257 25259 r25256 (OptReplay.join certDb 25257 25258 25259 r25257 r25258)))) (OptReplay.join certDb 25259 25265 25272 (OptReplay.join certDb 25259 25262 25265 (OptReplay.join certDb 25259 25260 25262 r25259 (OptReplay.join certDb 25260 25261 25262 r25260 r25261)) (OptReplay.join certDb 25262 25263 25265 r25262 (OptReplay.join certDb 25263 25264 25265 r25263 r25264))) (OptReplay.join certDb 25265 25268 25272 (OptReplay.join certDb 25265 25266 25268 r25265 (OptReplay.join certDb 25266 25267 25268 r25266 r25267)) (OptReplay.join certDb 25268 25270 25272 (OptReplay.join certDb 25268 25269 25270 r25268 r25269) (OptReplay.join certDb 25270 25271 25272 r25270 r25271))))) (OptReplay.join certDb 25272 25284 25297 (OptReplay.join certDb 25272 25278 25284 (OptReplay.join certDb 25272 25275 25278 (OptReplay.join certDb 25272 25273 25275 r25272 (OptReplay.join certDb 25273 25274 25275 r25273 r25274)) (OptReplay.join certDb 25275 25276 25278 r25275 (OptReplay.join certDb 25276 25277 25278 r25276 r25277))) (OptReplay.join certDb 25278 25281 25284 (OptReplay.join certDb 25278 25279 25281 r25278 (OptReplay.join certDb 25279 25280 25281 r25279 r25280)) (OptReplay.join certDb 25281 25282 25284 r25281 (OptReplay.join certDb 25282 25283 25284 r25282 r25283)))) (OptReplay.join certDb 25284 25290 25297 (OptReplay.join certDb 25284 25287 25290 (OptReplay.join certDb 25284 25285 25287 r25284 (OptReplay.join certDb 25285 25286 25287 r25285 r25286)) (OptReplay.join certDb 25287 25288 25290 r25287 (OptReplay.join certDb 25288 25289 25290 r25288 r25289))) (OptReplay.join certDb 25290 25293 25297 (OptReplay.join certDb 25290 25291 25293 r25290 (OptReplay.join certDb 25291 25292 25293 r25291 r25292)) (OptReplay.join certDb 25293 25295 25297 (OptReplay.join certDb 25293 25294 25295 r25293 r25294) (OptReplay.join certDb 25295 25296 25297 r25295 r25296))))))) (OptReplay.join certDb 25297 25347 25397 (OptReplay.join certDb 25297 25322 25347 (OptReplay.join certDb 25297 25309 25322 (OptReplay.join certDb 25297 25303 25309 (OptReplay.join certDb 25297 25300 25303 (OptReplay.join certDb 25297 25298 25300 r25297 (OptReplay.join certDb 25298 25299 25300 r25298 r25299)) (OptReplay.join certDb 25300 25301 25303 r25300 (OptReplay.join certDb 25301 25302 25303 r25301 r25302))) (OptReplay.join certDb 25303 25306 25309 (OptReplay.join certDb 25303 25304 25306 r25303 (OptReplay.join certDb 25304 25305 25306 r25304 r25305)) (OptReplay.join certDb 25306 25307 25309 r25306 (OptReplay.join certDb 25307 25308 25309 r25307 r25308)))) (OptReplay.join certDb 25309 25315 25322 (OptReplay.join certDb 25309 25312 25315 (OptReplay.join certDb 25309 25310 25312 r25309 (OptReplay.join certDb 25310 25311 25312 r25310 r25311)) (OptReplay.join certDb 25312 25313 25315 r25312 (OptReplay.join certDb 25313 25314 25315 r25313 r25314))) (OptReplay.join certDb 25315 25318 25322 (OptReplay.join certDb 25315 25316 25318 r25315 (OptReplay.join certDb 25316 25317 25318 r25316 r25317)) (OptReplay.join certDb 25318 25320 25322 (OptReplay.join certDb 25318 25319 25320 r25318 r25319) (OptReplay.join certDb 25320 25321 25322 r25320 r25321))))) (OptReplay.join certDb 25322 25334 25347 (OptReplay.join certDb 25322 25328 25334 (OptReplay.join certDb 25322 25325 25328 (OptReplay.join certDb 25322 25323 25325 r25322 (OptReplay.join certDb 25323 25324 25325 r25323 r25324)) (OptReplay.join certDb 25325 25326 25328 r25325 (OptReplay.join certDb 25326 25327 25328 r25326 r25327))) (OptReplay.join certDb 25328 25331 25334 (OptReplay.join certDb 25328 25329 25331 r25328 (OptReplay.join certDb 25329 25330 25331 r25329 r25330)) (OptReplay.join certDb 25331 25332 25334 r25331 (OptReplay.join certDb 25332 25333 25334 r25332 r25333)))) (OptReplay.join certDb 25334 25340 25347 (OptReplay.join certDb 25334 25337 25340 (OptReplay.join certDb 25334 25335 25337 r25334 (OptReplay.join certDb 25335 25336 25337 r25335 r25336)) (OptReplay.join certDb 25337 25338 25340 r25337 (OptReplay.join certDb 25338 25339 25340 r25338 r25339))) (OptReplay.join certDb 25340 25343 25347 (OptReplay.join certDb 25340 25341 25343 r25340 (OptReplay.join certDb 25341 25342 25343 r25341 r25342)) (OptReplay.join certDb 25343 25345 25347 (OptReplay.join certDb 25343 25344 25345 r25343 r25344) (OptReplay.join certDb 25345 25346 25347 r25345 r25346)))))) (OptReplay.join certDb 25347 25372 25397 (OptReplay.join certDb 25347 25359 25372 (OptReplay.join certDb 25347 25353 25359 (OptReplay.join certDb 25347 25350 25353 (OptReplay.join certDb 25347 25348 25350 r25347 (OptReplay.join certDb 25348 25349 25350 r25348 r25349)) (OptReplay.join certDb 25350 25351 25353 r25350 (OptReplay.join certDb 25351 25352 25353 r25351 r25352))) (OptReplay.join certDb 25353 25356 25359 (OptReplay.join certDb 25353 25354 25356 r25353 (OptReplay.join certDb 25354 25355 25356 r25354 r25355)) (OptReplay.join certDb 25356 25357 25359 r25356 (OptReplay.join certDb 25357 25358 25359 r25357 r25358)))) (OptReplay.join certDb 25359 25365 25372 (OptReplay.join certDb 25359 25362 25365 (OptReplay.join certDb 25359 25360 25362 r25359 (OptReplay.join certDb 25360 25361 25362 r25360 r25361)) (OptReplay.join certDb 25362 25363 25365 r25362 (OptReplay.join certDb 25363 25364 25365 r25363 r25364))) (OptReplay.join certDb 25365 25368 25372 (OptReplay.join certDb 25365 25366 25368 r25365 (OptReplay.join certDb 25366 25367 25368 r25366 r25367)) (OptReplay.join certDb 25368 25370 25372 (OptReplay.join certDb 25368 25369 25370 r25368 r25369) (OptReplay.join certDb 25370 25371 25372 r25370 r25371))))) (OptReplay.join certDb 25372 25384 25397 (OptReplay.join certDb 25372 25378 25384 (OptReplay.join certDb 25372 25375 25378 (OptReplay.join certDb 25372 25373 25375 r25372 (OptReplay.join certDb 25373 25374 25375 r25373 r25374)) (OptReplay.join certDb 25375 25376 25378 r25375 (OptReplay.join certDb 25376 25377 25378 r25376 r25377))) (OptReplay.join certDb 25378 25381 25384 (OptReplay.join certDb 25378 25379 25381 r25378 (OptReplay.join certDb 25379 25380 25381 r25379 r25380)) (OptReplay.join certDb 25381 25382 25384 r25381 (OptReplay.join certDb 25382 25383 25384 r25382 r25383)))) (OptReplay.join certDb 25384 25390 25397 (OptReplay.join certDb 25384 25387 25390 (OptReplay.join certDb 25384 25385 25387 r25384 (OptReplay.join certDb 25385 25386 25387 r25385 r25386)) (OptReplay.join certDb 25387 25388 25390 r25387 (OptReplay.join certDb 25388 25389 25390 r25388 r25389))) (OptReplay.join certDb 25390 25393 25397 (OptReplay.join certDb 25390 25391 25393 r25390 (OptReplay.join certDb 25391 25392 25393 r25391 r25392)) (OptReplay.join certDb 25393 25395 25397 (OptReplay.join certDb 25393 25394 25395 r25393 r25394) (OptReplay.join certDb 25395 25396 25397 r25395 r25396)))))))) (OptReplay.join certDb 25397 25497 25597 (OptReplay.join certDb 25397 25447 25497 (OptReplay.join certDb 25397 25422 25447 (OptReplay.join certDb 25397 25409 25422 (OptReplay.join certDb 25397 25403 25409 (OptReplay.join certDb 25397 25400 25403 (OptReplay.join certDb 25397 25398 25400 r25397 (OptReplay.join certDb 25398 25399 25400 r25398 r25399)) (OptReplay.join certDb 25400 25401 25403 r25400 (OptReplay.join certDb 25401 25402 25403 r25401 r25402))) (OptReplay.join certDb 25403 25406 25409 (OptReplay.join certDb 25403 25404 25406 r25403 (OptReplay.join certDb 25404 25405 25406 r25404 r25405)) (OptReplay.join certDb 25406 25407 25409 r25406 (OptReplay.join certDb 25407 25408 25409 r25407 r25408)))) (OptReplay.join certDb 25409 25415 25422 (OptReplay.join certDb 25409 25412 25415 (OptReplay.join certDb 25409 25410 25412 r25409 (OptReplay.join certDb 25410 25411 25412 r25410 r25411)) (OptReplay.join certDb 25412 25413 25415 r25412 (OptReplay.join certDb 25413 25414 25415 r25413 r25414))) (OptReplay.join certDb 25415 25418 25422 (OptReplay.join certDb 25415 25416 25418 r25415 (OptReplay.join certDb 25416 25417 25418 r25416 r25417)) (OptReplay.join certDb 25418 25420 25422 (OptReplay.join certDb 25418 25419 25420 r25418 r25419) (OptReplay.join certDb 25420 25421 25422 r25420 r25421))))) (OptReplay.join certDb 25422 25434 25447 (OptReplay.join certDb 25422 25428 25434 (OptReplay.join certDb 25422 25425 25428 (OptReplay.join certDb 25422 25423 25425 r25422 (OptReplay.join certDb 25423 25424 25425 r25423 r25424)) (OptReplay.join certDb 25425 25426 25428 r25425 (OptReplay.join certDb 25426 25427 25428 r25426 r25427))) (OptReplay.join certDb 25428 25431 25434 (OptReplay.join certDb 25428 25429 25431 r25428 (OptReplay.join certDb 25429 25430 25431 r25429 r25430)) (OptReplay.join certDb 25431 25432 25434 r25431 (OptReplay.join certDb 25432 25433 25434 r25432 r25433)))) (OptReplay.join certDb 25434 25440 25447 (OptReplay.join certDb 25434 25437 25440 (OptReplay.join certDb 25434 25435 25437 r25434 (OptReplay.join certDb 25435 25436 25437 r25435 r25436)) (OptReplay.join certDb 25437 25438 25440 r25437 (OptReplay.join certDb 25438 25439 25440 r25438 r25439))) (OptReplay.join certDb 25440 25443 25447 (OptReplay.join certDb 25440 25441 25443 r25440 (OptReplay.join certDb 25441 25442 25443 r25441 r25442)) (OptReplay.join certDb 25443 25445 25447 (OptReplay.join certDb 25443 25444 25445 r25443 r25444) (OptReplay.join certDb 25445 25446 25447 r25445 r25446)))))) (OptReplay.join certDb 25447 25472 25497 (OptReplay.join certDb 25447 25459 25472 (OptReplay.join certDb 25447 25453 25459 (OptReplay.join certDb 25447 25450 25453 (OptReplay.join certDb 25447 25448 25450 r25447 (OptReplay.join certDb 25448 25449 25450 r25448 r25449)) (OptReplay.join certDb 25450 25451 25453 r25450 (OptReplay.join certDb 25451 25452 25453 r25451 r25452))) (OptReplay.join certDb 25453 25456 25459 (OptReplay.join certDb 25453 25454 25456 r25453 (OptReplay.join certDb 25454 25455 25456 r25454 r25455)) (OptReplay.join certDb 25456 25457 25459 r25456 (OptReplay.join certDb 25457 25458 25459 r25457 r25458)))) (OptReplay.join certDb 25459 25465 25472 (OptReplay.join certDb 25459 25462 25465 (OptReplay.join certDb 25459 25460 25462 r25459 (OptReplay.join certDb 25460 25461 25462 r25460 r25461)) (OptReplay.join certDb 25462 25463 25465 r25462 (OptReplay.join certDb 25463 25464 25465 r25463 r25464))) (OptReplay.join certDb 25465 25468 25472 (OptReplay.join certDb 25465 25466 25468 r25465 (OptReplay.join certDb 25466 25467 25468 r25466 r25467)) (OptReplay.join certDb 25468 25470 25472 (OptReplay.join certDb 25468 25469 25470 r25468 r25469) (OptReplay.join certDb 25470 25471 25472 r25470 r25471))))) (OptReplay.join certDb 25472 25484 25497 (OptReplay.join certDb 25472 25478 25484 (OptReplay.join certDb 25472 25475 25478 (OptReplay.join certDb 25472 25473 25475 r25472 (OptReplay.join certDb 25473 25474 25475 r25473 r25474)) (OptReplay.join certDb 25475 25476 25478 r25475 (OptReplay.join certDb 25476 25477 25478 r25476 r25477))) (OptReplay.join certDb 25478 25481 25484 (OptReplay.join certDb 25478 25479 25481 r25478 (OptReplay.join certDb 25479 25480 25481 r25479 r25480)) (OptReplay.join certDb 25481 25482 25484 r25481 (OptReplay.join certDb 25482 25483 25484 r25482 r25483)))) (OptReplay.join certDb 25484 25490 25497 (OptReplay.join certDb 25484 25487 25490 (OptReplay.join certDb 25484 25485 25487 r25484 (OptReplay.join certDb 25485 25486 25487 r25485 r25486)) (OptReplay.join certDb 25487 25488 25490 r25487 (OptReplay.join certDb 25488 25489 25490 r25488 r25489))) (OptReplay.join certDb 25490 25493 25497 (OptReplay.join certDb 25490 25491 25493 r25490 (OptReplay.join certDb 25491 25492 25493 r25491 r25492)) (OptReplay.join certDb 25493 25495 25497 (OptReplay.join certDb 25493 25494 25495 r25493 r25494) (OptReplay.join certDb 25495 25496 25497 r25495 r25496))))))) (OptReplay.join certDb 25497 25547 25597 (OptReplay.join certDb 25497 25522 25547 (OptReplay.join certDb 25497 25509 25522 (OptReplay.join certDb 25497 25503 25509 (OptReplay.join certDb 25497 25500 25503 (OptReplay.join certDb 25497 25498 25500 r25497 (OptReplay.join certDb 25498 25499 25500 r25498 r25499)) (OptReplay.join certDb 25500 25501 25503 r25500 (OptReplay.join certDb 25501 25502 25503 r25501 r25502))) (OptReplay.join certDb 25503 25506 25509 (OptReplay.join certDb 25503 25504 25506 r25503 (OptReplay.join certDb 25504 25505 25506 r25504 r25505)) (OptReplay.join certDb 25506 25507 25509 r25506 (OptReplay.join certDb 25507 25508 25509 r25507 r25508)))) (OptReplay.join certDb 25509 25515 25522 (OptReplay.join certDb 25509 25512 25515 (OptReplay.join certDb 25509 25510 25512 r25509 (OptReplay.join certDb 25510 25511 25512 r25510 r25511)) (OptReplay.join certDb 25512 25513 25515 r25512 (OptReplay.join certDb 25513 25514 25515 r25513 r25514))) (OptReplay.join certDb 25515 25518 25522 (OptReplay.join certDb 25515 25516 25518 r25515 (OptReplay.join certDb 25516 25517 25518 r25516 r25517)) (OptReplay.join certDb 25518 25520 25522 (OptReplay.join certDb 25518 25519 25520 r25518 r25519) (OptReplay.join certDb 25520 25521 25522 r25520 r25521))))) (OptReplay.join certDb 25522 25534 25547 (OptReplay.join certDb 25522 25528 25534 (OptReplay.join certDb 25522 25525 25528 (OptReplay.join certDb 25522 25523 25525 r25522 (OptReplay.join certDb 25523 25524 25525 r25523 r25524)) (OptReplay.join certDb 25525 25526 25528 r25525 (OptReplay.join certDb 25526 25527 25528 r25526 r25527))) (OptReplay.join certDb 25528 25531 25534 (OptReplay.join certDb 25528 25529 25531 r25528 (OptReplay.join certDb 25529 25530 25531 r25529 r25530)) (OptReplay.join certDb 25531 25532 25534 r25531 (OptReplay.join certDb 25532 25533 25534 r25532 r25533)))) (OptReplay.join certDb 25534 25540 25547 (OptReplay.join certDb 25534 25537 25540 (OptReplay.join certDb 25534 25535 25537 r25534 (OptReplay.join certDb 25535 25536 25537 r25535 r25536)) (OptReplay.join certDb 25537 25538 25540 r25537 (OptReplay.join certDb 25538 25539 25540 r25538 r25539))) (OptReplay.join certDb 25540 25543 25547 (OptReplay.join certDb 25540 25541 25543 r25540 (OptReplay.join certDb 25541 25542 25543 r25541 r25542)) (OptReplay.join certDb 25543 25545 25547 (OptReplay.join certDb 25543 25544 25545 r25543 r25544) (OptReplay.join certDb 25545 25546 25547 r25545 r25546)))))) (OptReplay.join certDb 25547 25572 25597 (OptReplay.join certDb 25547 25559 25572 (OptReplay.join certDb 25547 25553 25559 (OptReplay.join certDb 25547 25550 25553 (OptReplay.join certDb 25547 25548 25550 r25547 (OptReplay.join certDb 25548 25549 25550 r25548 r25549)) (OptReplay.join certDb 25550 25551 25553 r25550 (OptReplay.join certDb 25551 25552 25553 r25551 r25552))) (OptReplay.join certDb 25553 25556 25559 (OptReplay.join certDb 25553 25554 25556 r25553 (OptReplay.join certDb 25554 25555 25556 r25554 r25555)) (OptReplay.join certDb 25556 25557 25559 r25556 (OptReplay.join certDb 25557 25558 25559 r25557 r25558)))) (OptReplay.join certDb 25559 25565 25572 (OptReplay.join certDb 25559 25562 25565 (OptReplay.join certDb 25559 25560 25562 r25559 (OptReplay.join certDb 25560 25561 25562 r25560 r25561)) (OptReplay.join certDb 25562 25563 25565 r25562 (OptReplay.join certDb 25563 25564 25565 r25563 r25564))) (OptReplay.join certDb 25565 25568 25572 (OptReplay.join certDb 25565 25566 25568 r25565 (OptReplay.join certDb 25566 25567 25568 r25566 r25567)) (OptReplay.join certDb 25568 25570 25572 (OptReplay.join certDb 25568 25569 25570 r25568 r25569) (OptReplay.join certDb 25570 25571 25572 r25570 r25571))))) (OptReplay.join certDb 25572 25584 25597 (OptReplay.join certDb 25572 25578 25584 (OptReplay.join certDb 25572 25575 25578 (OptReplay.join certDb 25572 25573 25575 r25572 (OptReplay.join certDb 25573 25574 25575 r25573 r25574)) (OptReplay.join certDb 25575 25576 25578 r25575 (OptReplay.join certDb 25576 25577 25578 r25576 r25577))) (OptReplay.join certDb 25578 25581 25584 (OptReplay.join certDb 25578 25579 25581 r25578 (OptReplay.join certDb 25579 25580 25581 r25579 r25580)) (OptReplay.join certDb 25581 25582 25584 r25581 (OptReplay.join certDb 25582 25583 25584 r25582 r25583)))) (OptReplay.join certDb 25584 25590 25597 (OptReplay.join certDb 25584 25587 25590 (OptReplay.join certDb 25584 25585 25587 r25584 (OptReplay.join certDb 25585 25586 25587 r25585 r25586)) (OptReplay.join certDb 25587 25588 25590 r25587 (OptReplay.join certDb 25588 25589 25590 r25588 r25589))) (OptReplay.join certDb 25590 25593 25597 (OptReplay.join certDb 25590 25591 25593 r25590 (OptReplay.join certDb 25591 25592 25593 r25591 r25592)) (OptReplay.join certDb 25593 25595 25597 (OptReplay.join certDb 25593 25594 25595 r25593 r25594) (OptReplay.join certDb 25595 25596 25597 r25595 r25596))))))))) (OptReplay.join certDb 25597 25797 25997 (OptReplay.join certDb 25597 25697 25797 (OptReplay.join certDb 25597 25647 25697 (OptReplay.join certDb 25597 25622 25647 (OptReplay.join certDb 25597 25609 25622 (OptReplay.join certDb 25597 25603 25609 (OptReplay.join certDb 25597 25600 25603 (OptReplay.join certDb 25597 25598 25600 r25597 (OptReplay.join certDb 25598 25599 25600 r25598 r25599)) (OptReplay.join certDb 25600 25601 25603 r25600 (OptReplay.join certDb 25601 25602 25603 r25601 r25602))) (OptReplay.join certDb 25603 25606 25609 (OptReplay.join certDb 25603 25604 25606 r25603 (OptReplay.join certDb 25604 25605 25606 r25604 r25605)) (OptReplay.join certDb 25606 25607 25609 r25606 (OptReplay.join certDb 25607 25608 25609 r25607 r25608)))) (OptReplay.join certDb 25609 25615 25622 (OptReplay.join certDb 25609 25612 25615 (OptReplay.join certDb 25609 25610 25612 r25609 (OptReplay.join certDb 25610 25611 25612 r25610 r25611)) (OptReplay.join certDb 25612 25613 25615 r25612 (OptReplay.join certDb 25613 25614 25615 r25613 r25614))) (OptReplay.join certDb 25615 25618 25622 (OptReplay.join certDb 25615 25616 25618 r25615 (OptReplay.join certDb 25616 25617 25618 r25616 r25617)) (OptReplay.join certDb 25618 25620 25622 (OptReplay.join certDb 25618 25619 25620 r25618 r25619) (OptReplay.join certDb 25620 25621 25622 r25620 r25621))))) (OptReplay.join certDb 25622 25634 25647 (OptReplay.join certDb 25622 25628 25634 (OptReplay.join certDb 25622 25625 25628 (OptReplay.join certDb 25622 25623 25625 r25622 (OptReplay.join certDb 25623 25624 25625 r25623 r25624)) (OptReplay.join certDb 25625 25626 25628 r25625 (OptReplay.join certDb 25626 25627 25628 r25626 r25627))) (OptReplay.join certDb 25628 25631 25634 (OptReplay.join certDb 25628 25629 25631 r25628 (OptReplay.join certDb 25629 25630 25631 r25629 r25630)) (OptReplay.join certDb 25631 25632 25634 r25631 (OptReplay.join certDb 25632 25633 25634 r25632 r25633)))) (OptReplay.join certDb 25634 25640 25647 (OptReplay.join certDb 25634 25637 25640 (OptReplay.join certDb 25634 25635 25637 r25634 (OptReplay.join certDb 25635 25636 25637 r25635 r25636)) (OptReplay.join certDb 25637 25638 25640 r25637 (OptReplay.join certDb 25638 25639 25640 r25638 r25639))) (OptReplay.join certDb 25640 25643 25647 (OptReplay.join certDb 25640 25641 25643 r25640 (OptReplay.join certDb 25641 25642 25643 r25641 r25642)) (OptReplay.join certDb 25643 25645 25647 (OptReplay.join certDb 25643 25644 25645 r25643 r25644) (OptReplay.join certDb 25645 25646 25647 r25645 r25646)))))) (OptReplay.join certDb 25647 25672 25697 (OptReplay.join certDb 25647 25659 25672 (OptReplay.join certDb 25647 25653 25659 (OptReplay.join certDb 25647 25650 25653 (OptReplay.join certDb 25647 25648 25650 r25647 (OptReplay.join certDb 25648 25649 25650 r25648 r25649)) (OptReplay.join certDb 25650 25651 25653 r25650 (OptReplay.join certDb 25651 25652 25653 r25651 r25652))) (OptReplay.join certDb 25653 25656 25659 (OptReplay.join certDb 25653 25654 25656 r25653 (OptReplay.join certDb 25654 25655 25656 r25654 r25655)) (OptReplay.join certDb 25656 25657 25659 r25656 (OptReplay.join certDb 25657 25658 25659 r25657 r25658)))) (OptReplay.join certDb 25659 25665 25672 (OptReplay.join certDb 25659 25662 25665 (OptReplay.join certDb 25659 25660 25662 r25659 (OptReplay.join certDb 25660 25661 25662 r25660 r25661)) (OptReplay.join certDb 25662 25663 25665 r25662 (OptReplay.join certDb 25663 25664 25665 r25663 r25664))) (OptReplay.join certDb 25665 25668 25672 (OptReplay.join certDb 25665 25666 25668 r25665 (OptReplay.join certDb 25666 25667 25668 r25666 r25667)) (OptReplay.join certDb 25668 25670 25672 (OptReplay.join certDb 25668 25669 25670 r25668 r25669) (OptReplay.join certDb 25670 25671 25672 r25670 r25671))))) (OptReplay.join certDb 25672 25684 25697 (OptReplay.join certDb 25672 25678 25684 (OptReplay.join certDb 25672 25675 25678 (OptReplay.join certDb 25672 25673 25675 r25672 (OptReplay.join certDb 25673 25674 25675 r25673 r25674)) (OptReplay.join certDb 25675 25676 25678 r25675 (OptReplay.join certDb 25676 25677 25678 r25676 r25677))) (OptReplay.join certDb 25678 25681 25684 (OptReplay.join certDb 25678 25679 25681 r25678 (OptReplay.join certDb 25679 25680 25681 r25679 r25680)) (OptReplay.join certDb 25681 25682 25684 r25681 (OptReplay.join certDb 25682 25683 25684 r25682 r25683)))) (OptReplay.join certDb 25684 25690 25697 (OptReplay.join certDb 25684 25687 25690 (OptReplay.join certDb 25684 25685 25687 r25684 (OptReplay.join certDb 25685 25686 25687 r25685 r25686)) (OptReplay.join certDb 25687 25688 25690 r25687 (OptReplay.join certDb 25688 25689 25690 r25688 r25689))) (OptReplay.join certDb 25690 25693 25697 (OptReplay.join certDb 25690 25691 25693 r25690 (OptReplay.join certDb 25691 25692 25693 r25691 r25692)) (OptReplay.join certDb 25693 25695 25697 (OptReplay.join certDb 25693 25694 25695 r25693 r25694) (OptReplay.join certDb 25695 25696 25697 r25695 r25696))))))) (OptReplay.join certDb 25697 25747 25797 (OptReplay.join certDb 25697 25722 25747 (OptReplay.join certDb 25697 25709 25722 (OptReplay.join certDb 25697 25703 25709 (OptReplay.join certDb 25697 25700 25703 (OptReplay.join certDb 25697 25698 25700 r25697 (OptReplay.join certDb 25698 25699 25700 r25698 r25699)) (OptReplay.join certDb 25700 25701 25703 r25700 (OptReplay.join certDb 25701 25702 25703 r25701 r25702))) (OptReplay.join certDb 25703 25706 25709 (OptReplay.join certDb 25703 25704 25706 r25703 (OptReplay.join certDb 25704 25705 25706 r25704 r25705)) (OptReplay.join certDb 25706 25707 25709 r25706 (OptReplay.join certDb 25707 25708 25709 r25707 r25708)))) (OptReplay.join certDb 25709 25715 25722 (OptReplay.join certDb 25709 25712 25715 (OptReplay.join certDb 25709 25710 25712 r25709 (OptReplay.join certDb 25710 25711 25712 r25710 r25711)) (OptReplay.join certDb 25712 25713 25715 r25712 (OptReplay.join certDb 25713 25714 25715 r25713 r25714))) (OptReplay.join certDb 25715 25718 25722 (OptReplay.join certDb 25715 25716 25718 r25715 (OptReplay.join certDb 25716 25717 25718 r25716 r25717)) (OptReplay.join certDb 25718 25720 25722 (OptReplay.join certDb 25718 25719 25720 r25718 r25719) (OptReplay.join certDb 25720 25721 25722 r25720 r25721))))) (OptReplay.join certDb 25722 25734 25747 (OptReplay.join certDb 25722 25728 25734 (OptReplay.join certDb 25722 25725 25728 (OptReplay.join certDb 25722 25723 25725 r25722 (OptReplay.join certDb 25723 25724 25725 r25723 r25724)) (OptReplay.join certDb 25725 25726 25728 r25725 (OptReplay.join certDb 25726 25727 25728 r25726 r25727))) (OptReplay.join certDb 25728 25731 25734 (OptReplay.join certDb 25728 25729 25731 r25728 (OptReplay.join certDb 25729 25730 25731 r25729 r25730)) (OptReplay.join certDb 25731 25732 25734 r25731 (OptReplay.join certDb 25732 25733 25734 r25732 r25733)))) (OptReplay.join certDb 25734 25740 25747 (OptReplay.join certDb 25734 25737 25740 (OptReplay.join certDb 25734 25735 25737 r25734 (OptReplay.join certDb 25735 25736 25737 r25735 r25736)) (OptReplay.join certDb 25737 25738 25740 r25737 (OptReplay.join certDb 25738 25739 25740 r25738 r25739))) (OptReplay.join certDb 25740 25743 25747 (OptReplay.join certDb 25740 25741 25743 r25740 (OptReplay.join certDb 25741 25742 25743 r25741 r25742)) (OptReplay.join certDb 25743 25745 25747 (OptReplay.join certDb 25743 25744 25745 r25743 r25744) (OptReplay.join certDb 25745 25746 25747 r25745 r25746)))))) (OptReplay.join certDb 25747 25772 25797 (OptReplay.join certDb 25747 25759 25772 (OptReplay.join certDb 25747 25753 25759 (OptReplay.join certDb 25747 25750 25753 (OptReplay.join certDb 25747 25748 25750 r25747 (OptReplay.join certDb 25748 25749 25750 r25748 r25749)) (OptReplay.join certDb 25750 25751 25753 r25750 (OptReplay.join certDb 25751 25752 25753 r25751 r25752))) (OptReplay.join certDb 25753 25756 25759 (OptReplay.join certDb 25753 25754 25756 r25753 (OptReplay.join certDb 25754 25755 25756 r25754 r25755)) (OptReplay.join certDb 25756 25757 25759 r25756 (OptReplay.join certDb 25757 25758 25759 r25757 r25758)))) (OptReplay.join certDb 25759 25765 25772 (OptReplay.join certDb 25759 25762 25765 (OptReplay.join certDb 25759 25760 25762 r25759 (OptReplay.join certDb 25760 25761 25762 r25760 r25761)) (OptReplay.join certDb 25762 25763 25765 r25762 (OptReplay.join certDb 25763 25764 25765 r25763 r25764))) (OptReplay.join certDb 25765 25768 25772 (OptReplay.join certDb 25765 25766 25768 r25765 (OptReplay.join certDb 25766 25767 25768 r25766 r25767)) (OptReplay.join certDb 25768 25770 25772 (OptReplay.join certDb 25768 25769 25770 r25768 r25769) (OptReplay.join certDb 25770 25771 25772 r25770 r25771))))) (OptReplay.join certDb 25772 25784 25797 (OptReplay.join certDb 25772 25778 25784 (OptReplay.join certDb 25772 25775 25778 (OptReplay.join certDb 25772 25773 25775 r25772 (OptReplay.join certDb 25773 25774 25775 r25773 r25774)) (OptReplay.join certDb 25775 25776 25778 r25775 (OptReplay.join certDb 25776 25777 25778 r25776 r25777))) (OptReplay.join certDb 25778 25781 25784 (OptReplay.join certDb 25778 25779 25781 r25778 (OptReplay.join certDb 25779 25780 25781 r25779 r25780)) (OptReplay.join certDb 25781 25782 25784 r25781 (OptReplay.join certDb 25782 25783 25784 r25782 r25783)))) (OptReplay.join certDb 25784 25790 25797 (OptReplay.join certDb 25784 25787 25790 (OptReplay.join certDb 25784 25785 25787 r25784 (OptReplay.join certDb 25785 25786 25787 r25785 r25786)) (OptReplay.join certDb 25787 25788 25790 r25787 (OptReplay.join certDb 25788 25789 25790 r25788 r25789))) (OptReplay.join certDb 25790 25793 25797 (OptReplay.join certDb 25790 25791 25793 r25790 (OptReplay.join certDb 25791 25792 25793 r25791 r25792)) (OptReplay.join certDb 25793 25795 25797 (OptReplay.join certDb 25793 25794 25795 r25793 r25794) (OptReplay.join certDb 25795 25796 25797 r25795 r25796)))))))) (OptReplay.join certDb 25797 25897 25997 (OptReplay.join certDb 25797 25847 25897 (OptReplay.join certDb 25797 25822 25847 (OptReplay.join certDb 25797 25809 25822 (OptReplay.join certDb 25797 25803 25809 (OptReplay.join certDb 25797 25800 25803 (OptReplay.join certDb 25797 25798 25800 r25797 (OptReplay.join certDb 25798 25799 25800 r25798 r25799)) (OptReplay.join certDb 25800 25801 25803 r25800 (OptReplay.join certDb 25801 25802 25803 r25801 r25802))) (OptReplay.join certDb 25803 25806 25809 (OptReplay.join certDb 25803 25804 25806 r25803 (OptReplay.join certDb 25804 25805 25806 r25804 r25805)) (OptReplay.join certDb 25806 25807 25809 r25806 (OptReplay.join certDb 25807 25808 25809 r25807 r25808)))) (OptReplay.join certDb 25809 25815 25822 (OptReplay.join certDb 25809 25812 25815 (OptReplay.join certDb 25809 25810 25812 r25809 (OptReplay.join certDb 25810 25811 25812 r25810 r25811)) (OptReplay.join certDb 25812 25813 25815 r25812 (OptReplay.join certDb 25813 25814 25815 r25813 r25814))) (OptReplay.join certDb 25815 25818 25822 (OptReplay.join certDb 25815 25816 25818 r25815 (OptReplay.join certDb 25816 25817 25818 r25816 r25817)) (OptReplay.join certDb 25818 25820 25822 (OptReplay.join certDb 25818 25819 25820 r25818 r25819) (OptReplay.join certDb 25820 25821 25822 r25820 r25821))))) (OptReplay.join certDb 25822 25834 25847 (OptReplay.join certDb 25822 25828 25834 (OptReplay.join certDb 25822 25825 25828 (OptReplay.join certDb 25822 25823 25825 r25822 (OptReplay.join certDb 25823 25824 25825 r25823 r25824)) (OptReplay.join certDb 25825 25826 25828 r25825 (OptReplay.join certDb 25826 25827 25828 r25826 r25827))) (OptReplay.join certDb 25828 25831 25834 (OptReplay.join certDb 25828 25829 25831 r25828 (OptReplay.join certDb 25829 25830 25831 r25829 r25830)) (OptReplay.join certDb 25831 25832 25834 r25831 (OptReplay.join certDb 25832 25833 25834 r25832 r25833)))) (OptReplay.join certDb 25834 25840 25847 (OptReplay.join certDb 25834 25837 25840 (OptReplay.join certDb 25834 25835 25837 r25834 (OptReplay.join certDb 25835 25836 25837 r25835 r25836)) (OptReplay.join certDb 25837 25838 25840 r25837 (OptReplay.join certDb 25838 25839 25840 r25838 r25839))) (OptReplay.join certDb 25840 25843 25847 (OptReplay.join certDb 25840 25841 25843 r25840 (OptReplay.join certDb 25841 25842 25843 r25841 r25842)) (OptReplay.join certDb 25843 25845 25847 (OptReplay.join certDb 25843 25844 25845 r25843 r25844) (OptReplay.join certDb 25845 25846 25847 r25845 r25846)))))) (OptReplay.join certDb 25847 25872 25897 (OptReplay.join certDb 25847 25859 25872 (OptReplay.join certDb 25847 25853 25859 (OptReplay.join certDb 25847 25850 25853 (OptReplay.join certDb 25847 25848 25850 r25847 (OptReplay.join certDb 25848 25849 25850 r25848 r25849)) (OptReplay.join certDb 25850 25851 25853 r25850 (OptReplay.join certDb 25851 25852 25853 r25851 r25852))) (OptReplay.join certDb 25853 25856 25859 (OptReplay.join certDb 25853 25854 25856 r25853 (OptReplay.join certDb 25854 25855 25856 r25854 r25855)) (OptReplay.join certDb 25856 25857 25859 r25856 (OptReplay.join certDb 25857 25858 25859 r25857 r25858)))) (OptReplay.join certDb 25859 25865 25872 (OptReplay.join certDb 25859 25862 25865 (OptReplay.join certDb 25859 25860 25862 r25859 (OptReplay.join certDb 25860 25861 25862 r25860 r25861)) (OptReplay.join certDb 25862 25863 25865 r25862 (OptReplay.join certDb 25863 25864 25865 r25863 r25864))) (OptReplay.join certDb 25865 25868 25872 (OptReplay.join certDb 25865 25866 25868 r25865 (OptReplay.join certDb 25866 25867 25868 r25866 r25867)) (OptReplay.join certDb 25868 25870 25872 (OptReplay.join certDb 25868 25869 25870 r25868 r25869) (OptReplay.join certDb 25870 25871 25872 r25870 r25871))))) (OptReplay.join certDb 25872 25884 25897 (OptReplay.join certDb 25872 25878 25884 (OptReplay.join certDb 25872 25875 25878 (OptReplay.join certDb 25872 25873 25875 r25872 (OptReplay.join certDb 25873 25874 25875 r25873 r25874)) (OptReplay.join certDb 25875 25876 25878 r25875 (OptReplay.join certDb 25876 25877 25878 r25876 r25877))) (OptReplay.join certDb 25878 25881 25884 (OptReplay.join certDb 25878 25879 25881 r25878 (OptReplay.join certDb 25879 25880 25881 r25879 r25880)) (OptReplay.join certDb 25881 25882 25884 r25881 (OptReplay.join certDb 25882 25883 25884 r25882 r25883)))) (OptReplay.join certDb 25884 25890 25897 (OptReplay.join certDb 25884 25887 25890 (OptReplay.join certDb 25884 25885 25887 r25884 (OptReplay.join certDb 25885 25886 25887 r25885 r25886)) (OptReplay.join certDb 25887 25888 25890 r25887 (OptReplay.join certDb 25888 25889 25890 r25888 r25889))) (OptReplay.join certDb 25890 25893 25897 (OptReplay.join certDb 25890 25891 25893 r25890 (OptReplay.join certDb 25891 25892 25893 r25891 r25892)) (OptReplay.join certDb 25893 25895 25897 (OptReplay.join certDb 25893 25894 25895 r25893 r25894) (OptReplay.join certDb 25895 25896 25897 r25895 r25896))))))) (OptReplay.join certDb 25897 25947 25997 (OptReplay.join certDb 25897 25922 25947 (OptReplay.join certDb 25897 25909 25922 (OptReplay.join certDb 25897 25903 25909 (OptReplay.join certDb 25897 25900 25903 (OptReplay.join certDb 25897 25898 25900 r25897 (OptReplay.join certDb 25898 25899 25900 r25898 r25899)) (OptReplay.join certDb 25900 25901 25903 r25900 (OptReplay.join certDb 25901 25902 25903 r25901 r25902))) (OptReplay.join certDb 25903 25906 25909 (OptReplay.join certDb 25903 25904 25906 r25903 (OptReplay.join certDb 25904 25905 25906 r25904 r25905)) (OptReplay.join certDb 25906 25907 25909 r25906 (OptReplay.join certDb 25907 25908 25909 r25907 r25908)))) (OptReplay.join certDb 25909 25915 25922 (OptReplay.join certDb 25909 25912 25915 (OptReplay.join certDb 25909 25910 25912 r25909 (OptReplay.join certDb 25910 25911 25912 r25910 r25911)) (OptReplay.join certDb 25912 25913 25915 r25912 (OptReplay.join certDb 25913 25914 25915 r25913 r25914))) (OptReplay.join certDb 25915 25918 25922 (OptReplay.join certDb 25915 25916 25918 r25915 (OptReplay.join certDb 25916 25917 25918 r25916 r25917)) (OptReplay.join certDb 25918 25920 25922 (OptReplay.join certDb 25918 25919 25920 r25918 r25919) (OptReplay.join certDb 25920 25921 25922 r25920 r25921))))) (OptReplay.join certDb 25922 25934 25947 (OptReplay.join certDb 25922 25928 25934 (OptReplay.join certDb 25922 25925 25928 (OptReplay.join certDb 25922 25923 25925 r25922 (OptReplay.join certDb 25923 25924 25925 r25923 r25924)) (OptReplay.join certDb 25925 25926 25928 r25925 (OptReplay.join certDb 25926 25927 25928 r25926 r25927))) (OptReplay.join certDb 25928 25931 25934 (OptReplay.join certDb 25928 25929 25931 r25928 (OptReplay.join certDb 25929 25930 25931 r25929 r25930)) (OptReplay.join certDb 25931 25932 25934 r25931 (OptReplay.join certDb 25932 25933 25934 r25932 r25933)))) (OptReplay.join certDb 25934 25940 25947 (OptReplay.join certDb 25934 25937 25940 (OptReplay.join certDb 25934 25935 25937 r25934 (OptReplay.join certDb 25935 25936 25937 r25935 r25936)) (OptReplay.join certDb 25937 25938 25940 r25937 (OptReplay.join certDb 25938 25939 25940 r25938 r25939))) (OptReplay.join certDb 25940 25943 25947 (OptReplay.join certDb 25940 25941 25943 r25940 (OptReplay.join certDb 25941 25942 25943 r25941 r25942)) (OptReplay.join certDb 25943 25945 25947 (OptReplay.join certDb 25943 25944 25945 r25943 r25944) (OptReplay.join certDb 25945 25946 25947 r25945 r25946)))))) (OptReplay.join certDb 25947 25972 25997 (OptReplay.join certDb 25947 25959 25972 (OptReplay.join certDb 25947 25953 25959 (OptReplay.join certDb 25947 25950 25953 (OptReplay.join certDb 25947 25948 25950 r25947 (OptReplay.join certDb 25948 25949 25950 r25948 r25949)) (OptReplay.join certDb 25950 25951 25953 r25950 (OptReplay.join certDb 25951 25952 25953 r25951 r25952))) (OptReplay.join certDb 25953 25956 25959 (OptReplay.join certDb 25953 25954 25956 r25953 (OptReplay.join certDb 25954 25955 25956 r25954 r25955)) (OptReplay.join certDb 25956 25957 25959 r25956 (OptReplay.join certDb 25957 25958 25959 r25957 r25958)))) (OptReplay.join certDb 25959 25965 25972 (OptReplay.join certDb 25959 25962 25965 (OptReplay.join certDb 25959 25960 25962 r25959 (OptReplay.join certDb 25960 25961 25962 r25960 r25961)) (OptReplay.join certDb 25962 25963 25965 r25962 (OptReplay.join certDb 25963 25964 25965 r25963 r25964))) (OptReplay.join certDb 25965 25968 25972 (OptReplay.join certDb 25965 25966 25968 r25965 (OptReplay.join certDb 25966 25967 25968 r25966 r25967)) (OptReplay.join certDb 25968 25970 25972 (OptReplay.join certDb 25968 25969 25970 r25968 r25969) (OptReplay.join certDb 25970 25971 25972 r25970 r25971))))) (OptReplay.join certDb 25972 25984 25997 (OptReplay.join certDb 25972 25978 25984 (OptReplay.join certDb 25972 25975 25978 (OptReplay.join certDb 25972 25973 25975 r25972 (OptReplay.join certDb 25973 25974 25975 r25973 r25974)) (OptReplay.join certDb 25975 25976 25978 r25975 (OptReplay.join certDb 25976 25977 25978 r25976 r25977))) (OptReplay.join certDb 25978 25981 25984 (OptReplay.join certDb 25978 25979 25981 r25978 (OptReplay.join certDb 25979 25980 25981 r25979 r25980)) (OptReplay.join certDb 25981 25982 25984 r25981 (OptReplay.join certDb 25982 25983 25984 r25982 r25983)))) (OptReplay.join certDb 25984 25990 25997 (OptReplay.join certDb 25984 25987 25990 (OptReplay.join certDb 25984 25985 25987 r25984 (OptReplay.join certDb 25985 25986 25987 r25985 r25986)) (OptReplay.join certDb 25987 25988 25990 r25987 (OptReplay.join certDb 25988 25989 25990 r25988 r25989))) (OptReplay.join certDb 25990 25993 25997 (OptReplay.join certDb 25990 25991 25993 r25990 (OptReplay.join certDb 25991 25992 25993 r25991 r25992)) (OptReplay.join certDb 25993 25995 25997 (OptReplay.join certDb 25993 25994 25995 r25993 r25994) (OptReplay.join certDb 25995 25996 25997 r25995 r25996))))))))))) (OptReplay.join certDb 25997 26797 27597 (OptReplay.join certDb 25997 26397 26797 (OptReplay.join certDb 25997 26197 26397 (OptReplay.join certDb 25997 26097 26197 (OptReplay.join certDb 25997 26047 26097 (OptReplay.join certDb 25997 26022 26047 (OptReplay.join certDb 25997 26009 26022 (OptReplay.join certDb 25997 26003 26009 (OptReplay.join certDb 25997 26000 26003 (OptReplay.join certDb 25997 25998 26000 r25997 (OptReplay.join certDb 25998 25999 26000 r25998 r25999)) (OptReplay.join certDb 26000 26001 26003 r26000 (OptReplay.join certDb 26001 26002 26003 r26001 r26002))) (OptReplay.join certDb 26003 26006 26009 (OptReplay.join certDb 26003 26004 26006 r26003 (OptReplay.join certDb 26004 26005 26006 r26004 r26005)) (OptReplay.join certDb 26006 26007 26009 r26006 (OptReplay.join certDb 26007 26008 26009 r26007 r26008)))) (OptReplay.join certDb 26009 26015 26022 (OptReplay.join certDb 26009 26012 26015 (OptReplay.join certDb 26009 26010 26012 r26009 (OptReplay.join certDb 26010 26011 26012 r26010 r26011)) (OptReplay.join certDb 26012 26013 26015 r26012 (OptReplay.join certDb 26013 26014 26015 r26013 r26014))) (OptReplay.join certDb 26015 26018 26022 (OptReplay.join certDb 26015 26016 26018 r26015 (OptReplay.join certDb 26016 26017 26018 r26016 r26017)) (OptReplay.join certDb 26018 26020 26022 (OptReplay.join certDb 26018 26019 26020 r26018 r26019) (OptReplay.join certDb 26020 26021 26022 r26020 r26021))))) (OptReplay.join certDb 26022 26034 26047 (OptReplay.join certDb 26022 26028 26034 (OptReplay.join certDb 26022 26025 26028 (OptReplay.join certDb 26022 26023 26025 r26022 (OptReplay.join certDb 26023 26024 26025 r26023 r26024)) (OptReplay.join certDb 26025 26026 26028 r26025 (OptReplay.join certDb 26026 26027 26028 r26026 r26027))) (OptReplay.join certDb 26028 26031 26034 (OptReplay.join certDb 26028 26029 26031 r26028 (OptReplay.join certDb 26029 26030 26031 r26029 r26030)) (OptReplay.join certDb 26031 26032 26034 r26031 (OptReplay.join certDb 26032 26033 26034 r26032 r26033)))) (OptReplay.join certDb 26034 26040 26047 (OptReplay.join certDb 26034 26037 26040 (OptReplay.join certDb 26034 26035 26037 r26034 (OptReplay.join certDb 26035 26036 26037 r26035 r26036)) (OptReplay.join certDb 26037 26038 26040 r26037 (OptReplay.join certDb 26038 26039 26040 r26038 r26039))) (OptReplay.join certDb 26040 26043 26047 (OptReplay.join certDb 26040 26041 26043 r26040 (OptReplay.join certDb 26041 26042 26043 r26041 r26042)) (OptReplay.join certDb 26043 26045 26047 (OptReplay.join certDb 26043 26044 26045 r26043 r26044) (OptReplay.join certDb 26045 26046 26047 r26045 r26046)))))) (OptReplay.join certDb 26047 26072 26097 (OptReplay.join certDb 26047 26059 26072 (OptReplay.join certDb 26047 26053 26059 (OptReplay.join certDb 26047 26050 26053 (OptReplay.join certDb 26047 26048 26050 r26047 (OptReplay.join certDb 26048 26049 26050 r26048 r26049)) (OptReplay.join certDb 26050 26051 26053 r26050 (OptReplay.join certDb 26051 26052 26053 r26051 r26052))) (OptReplay.join certDb 26053 26056 26059 (OptReplay.join certDb 26053 26054 26056 r26053 (OptReplay.join certDb 26054 26055 26056 r26054 r26055)) (OptReplay.join certDb 26056 26057 26059 r26056 (OptReplay.join certDb 26057 26058 26059 r26057 r26058)))) (OptReplay.join certDb 26059 26065 26072 (OptReplay.join certDb 26059 26062 26065 (OptReplay.join certDb 26059 26060 26062 r26059 (OptReplay.join certDb 26060 26061 26062 r26060 r26061)) (OptReplay.join certDb 26062 26063 26065 r26062 (OptReplay.join certDb 26063 26064 26065 r26063 r26064))) (OptReplay.join certDb 26065 26068 26072 (OptReplay.join certDb 26065 26066 26068 r26065 (OptReplay.join certDb 26066 26067 26068 r26066 r26067)) (OptReplay.join certDb 26068 26070 26072 (OptReplay.join certDb 26068 26069 26070 r26068 r26069) (OptReplay.join certDb 26070 26071 26072 r26070 r26071))))) (OptReplay.join certDb 26072 26084 26097 (OptReplay.join certDb 26072 26078 26084 (OptReplay.join certDb 26072 26075 26078 (OptReplay.join certDb 26072 26073 26075 r26072 (OptReplay.join certDb 26073 26074 26075 r26073 r26074)) (OptReplay.join certDb 26075 26076 26078 r26075 (OptReplay.join certDb 26076 26077 26078 r26076 r26077))) (OptReplay.join certDb 26078 26081 26084 (OptReplay.join certDb 26078 26079 26081 r26078 (OptReplay.join certDb 26079 26080 26081 r26079 r26080)) (OptReplay.join certDb 26081 26082 26084 r26081 (OptReplay.join certDb 26082 26083 26084 r26082 r26083)))) (OptReplay.join certDb 26084 26090 26097 (OptReplay.join certDb 26084 26087 26090 (OptReplay.join certDb 26084 26085 26087 r26084 (OptReplay.join certDb 26085 26086 26087 r26085 r26086)) (OptReplay.join certDb 26087 26088 26090 r26087 (OptReplay.join certDb 26088 26089 26090 r26088 r26089))) (OptReplay.join certDb 26090 26093 26097 (OptReplay.join certDb 26090 26091 26093 r26090 (OptReplay.join certDb 26091 26092 26093 r26091 r26092)) (OptReplay.join certDb 26093 26095 26097 (OptReplay.join certDb 26093 26094 26095 r26093 r26094) (OptReplay.join certDb 26095 26096 26097 r26095 r26096))))))) (OptReplay.join certDb 26097 26147 26197 (OptReplay.join certDb 26097 26122 26147 (OptReplay.join certDb 26097 26109 26122 (OptReplay.join certDb 26097 26103 26109 (OptReplay.join certDb 26097 26100 26103 (OptReplay.join certDb 26097 26098 26100 r26097 (OptReplay.join certDb 26098 26099 26100 r26098 r26099)) (OptReplay.join certDb 26100 26101 26103 r26100 (OptReplay.join certDb 26101 26102 26103 r26101 r26102))) (OptReplay.join certDb 26103 26106 26109 (OptReplay.join certDb 26103 26104 26106 r26103 (OptReplay.join certDb 26104 26105 26106 r26104 r26105)) (OptReplay.join certDb 26106 26107 26109 r26106 (OptReplay.join certDb 26107 26108 26109 r26107 r26108)))) (OptReplay.join certDb 26109 26115 26122 (OptReplay.join certDb 26109 26112 26115 (OptReplay.join certDb 26109 26110 26112 r26109 (OptReplay.join certDb 26110 26111 26112 r26110 r26111)) (OptReplay.join certDb 26112 26113 26115 r26112 (OptReplay.join certDb 26113 26114 26115 r26113 r26114))) (OptReplay.join certDb 26115 26118 26122 (OptReplay.join certDb 26115 26116 26118 r26115 (OptReplay.join certDb 26116 26117 26118 r26116 r26117)) (OptReplay.join certDb 26118 26120 26122 (OptReplay.join certDb 26118 26119 26120 r26118 r26119) (OptReplay.join certDb 26120 26121 26122 r26120 r26121))))) (OptReplay.join certDb 26122 26134 26147 (OptReplay.join certDb 26122 26128 26134 (OptReplay.join certDb 26122 26125 26128 (OptReplay.join certDb 26122 26123 26125 r26122 (OptReplay.join certDb 26123 26124 26125 r26123 r26124)) (OptReplay.join certDb 26125 26126 26128 r26125 (OptReplay.join certDb 26126 26127 26128 r26126 r26127))) (OptReplay.join certDb 26128 26131 26134 (OptReplay.join certDb 26128 26129 26131 r26128 (OptReplay.join certDb 26129 26130 26131 r26129 r26130)) (OptReplay.join certDb 26131 26132 26134 r26131 (OptReplay.join certDb 26132 26133 26134 r26132 r26133)))) (OptReplay.join certDb 26134 26140 26147 (OptReplay.join certDb 26134 26137 26140 (OptReplay.join certDb 26134 26135 26137 r26134 (OptReplay.join certDb 26135 26136 26137 r26135 r26136)) (OptReplay.join certDb 26137 26138 26140 r26137 (OptReplay.join certDb 26138 26139 26140 r26138 r26139))) (OptReplay.join certDb 26140 26143 26147 (OptReplay.join certDb 26140 26141 26143 r26140 (OptReplay.join certDb 26141 26142 26143 r26141 r26142)) (OptReplay.join certDb 26143 26145 26147 (OptReplay.join certDb 26143 26144 26145 r26143 r26144) (OptReplay.join certDb 26145 26146 26147 r26145 r26146)))))) (OptReplay.join certDb 26147 26172 26197 (OptReplay.join certDb 26147 26159 26172 (OptReplay.join certDb 26147 26153 26159 (OptReplay.join certDb 26147 26150 26153 (OptReplay.join certDb 26147 26148 26150 r26147 (OptReplay.join certDb 26148 26149 26150 r26148 r26149)) (OptReplay.join certDb 26150 26151 26153 r26150 (OptReplay.join certDb 26151 26152 26153 r26151 r26152))) (OptReplay.join certDb 26153 26156 26159 (OptReplay.join certDb 26153 26154 26156 r26153 (OptReplay.join certDb 26154 26155 26156 r26154 r26155)) (OptReplay.join certDb 26156 26157 26159 r26156 (OptReplay.join certDb 26157 26158 26159 r26157 r26158)))) (OptReplay.join certDb 26159 26165 26172 (OptReplay.join certDb 26159 26162 26165 (OptReplay.join certDb 26159 26160 26162 r26159 (OptReplay.join certDb 26160 26161 26162 r26160 r26161)) (OptReplay.join certDb 26162 26163 26165 r26162 (OptReplay.join certDb 26163 26164 26165 r26163 r26164))) (OptReplay.join certDb 26165 26168 26172 (OptReplay.join certDb 26165 26166 26168 r26165 (OptReplay.join certDb 26166 26167 26168 r26166 r26167)) (OptReplay.join certDb 26168 26170 26172 (OptReplay.join certDb 26168 26169 26170 r26168 r26169) (OptReplay.join certDb 26170 26171 26172 r26170 r26171))))) (OptReplay.join certDb 26172 26184 26197 (OptReplay.join certDb 26172 26178 26184 (OptReplay.join certDb 26172 26175 26178 (OptReplay.join certDb 26172 26173 26175 r26172 (OptReplay.join certDb 26173 26174 26175 r26173 r26174)) (OptReplay.join certDb 26175 26176 26178 r26175 (OptReplay.join certDb 26176 26177 26178 r26176 r26177))) (OptReplay.join certDb 26178 26181 26184 (OptReplay.join certDb 26178 26179 26181 r26178 (OptReplay.join certDb 26179 26180 26181 r26179 r26180)) (OptReplay.join certDb 26181 26182 26184 r26181 (OptReplay.join certDb 26182 26183 26184 r26182 r26183)))) (OptReplay.join certDb 26184 26190 26197 (OptReplay.join certDb 26184 26187 26190 (OptReplay.join certDb 26184 26185 26187 r26184 (OptReplay.join certDb 26185 26186 26187 r26185 r26186)) (OptReplay.join certDb 26187 26188 26190 r26187 (OptReplay.join certDb 26188 26189 26190 r26188 r26189))) (OptReplay.join certDb 26190 26193 26197 (OptReplay.join certDb 26190 26191 26193 r26190 (OptReplay.join certDb 26191 26192 26193 r26191 r26192)) (OptReplay.join certDb 26193 26195 26197 (OptReplay.join certDb 26193 26194 26195 r26193 r26194) (OptReplay.join certDb 26195 26196 26197 r26195 r26196)))))))) (OptReplay.join certDb 26197 26297 26397 (OptReplay.join certDb 26197 26247 26297 (OptReplay.join certDb 26197 26222 26247 (OptReplay.join certDb 26197 26209 26222 (OptReplay.join certDb 26197 26203 26209 (OptReplay.join certDb 26197 26200 26203 (OptReplay.join certDb 26197 26198 26200 r26197 (OptReplay.join certDb 26198 26199 26200 r26198 r26199)) (OptReplay.join certDb 26200 26201 26203 r26200 (OptReplay.join certDb 26201 26202 26203 r26201 r26202))) (OptReplay.join certDb 26203 26206 26209 (OptReplay.join certDb 26203 26204 26206 r26203 (OptReplay.join certDb 26204 26205 26206 r26204 r26205)) (OptReplay.join certDb 26206 26207 26209 r26206 (OptReplay.join certDb 26207 26208 26209 r26207 r26208)))) (OptReplay.join certDb 26209 26215 26222 (OptReplay.join certDb 26209 26212 26215 (OptReplay.join certDb 26209 26210 26212 r26209 (OptReplay.join certDb 26210 26211 26212 r26210 r26211)) (OptReplay.join certDb 26212 26213 26215 r26212 (OptReplay.join certDb 26213 26214 26215 r26213 r26214))) (OptReplay.join certDb 26215 26218 26222 (OptReplay.join certDb 26215 26216 26218 r26215 (OptReplay.join certDb 26216 26217 26218 r26216 r26217)) (OptReplay.join certDb 26218 26220 26222 (OptReplay.join certDb 26218 26219 26220 r26218 r26219) (OptReplay.join certDb 26220 26221 26222 r26220 r26221))))) (OptReplay.join certDb 26222 26234 26247 (OptReplay.join certDb 26222 26228 26234 (OptReplay.join certDb 26222 26225 26228 (OptReplay.join certDb 26222 26223 26225 r26222 (OptReplay.join certDb 26223 26224 26225 r26223 r26224)) (OptReplay.join certDb 26225 26226 26228 r26225 (OptReplay.join certDb 26226 26227 26228 r26226 r26227))) (OptReplay.join certDb 26228 26231 26234 (OptReplay.join certDb 26228 26229 26231 r26228 (OptReplay.join certDb 26229 26230 26231 r26229 r26230)) (OptReplay.join certDb 26231 26232 26234 r26231 (OptReplay.join certDb 26232 26233 26234 r26232 r26233)))) (OptReplay.join certDb 26234 26240 26247 (OptReplay.join certDb 26234 26237 26240 (OptReplay.join certDb 26234 26235 26237 r26234 (OptReplay.join certDb 26235 26236 26237 r26235 r26236)) (OptReplay.join certDb 26237 26238 26240 r26237 (OptReplay.join certDb 26238 26239 26240 r26238 r26239))) (OptReplay.join certDb 26240 26243 26247 (OptReplay.join certDb 26240 26241 26243 r26240 (OptReplay.join certDb 26241 26242 26243 r26241 r26242)) (OptReplay.join certDb 26243 26245 26247 (OptReplay.join certDb 26243 26244 26245 r26243 r26244) (OptReplay.join certDb 26245 26246 26247 r26245 r26246)))))) (OptReplay.join certDb 26247 26272 26297 (OptReplay.join certDb 26247 26259 26272 (OptReplay.join certDb 26247 26253 26259 (OptReplay.join certDb 26247 26250 26253 (OptReplay.join certDb 26247 26248 26250 r26247 (OptReplay.join certDb 26248 26249 26250 r26248 r26249)) (OptReplay.join certDb 26250 26251 26253 r26250 (OptReplay.join certDb 26251 26252 26253 r26251 r26252))) (OptReplay.join certDb 26253 26256 26259 (OptReplay.join certDb 26253 26254 26256 r26253 (OptReplay.join certDb 26254 26255 26256 r26254 r26255)) (OptReplay.join certDb 26256 26257 26259 r26256 (OptReplay.join certDb 26257 26258 26259 r26257 r26258)))) (OptReplay.join certDb 26259 26265 26272 (OptReplay.join certDb 26259 26262 26265 (OptReplay.join certDb 26259 26260 26262 r26259 (OptReplay.join certDb 26260 26261 26262 r26260 r26261)) (OptReplay.join certDb 26262 26263 26265 r26262 (OptReplay.join certDb 26263 26264 26265 r26263 r26264))) (OptReplay.join certDb 26265 26268 26272 (OptReplay.join certDb 26265 26266 26268 r26265 (OptReplay.join certDb 26266 26267 26268 r26266 r26267)) (OptReplay.join certDb 26268 26270 26272 (OptReplay.join certDb 26268 26269 26270 r26268 r26269) (OptReplay.join certDb 26270 26271 26272 r26270 r26271))))) (OptReplay.join certDb 26272 26284 26297 (OptReplay.join certDb 26272 26278 26284 (OptReplay.join certDb 26272 26275 26278 (OptReplay.join certDb 26272 26273 26275 r26272 (OptReplay.join certDb 26273 26274 26275 r26273 r26274)) (OptReplay.join certDb 26275 26276 26278 r26275 (OptReplay.join certDb 26276 26277 26278 r26276 r26277))) (OptReplay.join certDb 26278 26281 26284 (OptReplay.join certDb 26278 26279 26281 r26278 (OptReplay.join certDb 26279 26280 26281 r26279 r26280)) (OptReplay.join certDb 26281 26282 26284 r26281 (OptReplay.join certDb 26282 26283 26284 r26282 r26283)))) (OptReplay.join certDb 26284 26290 26297 (OptReplay.join certDb 26284 26287 26290 (OptReplay.join certDb 26284 26285 26287 r26284 (OptReplay.join certDb 26285 26286 26287 r26285 r26286)) (OptReplay.join certDb 26287 26288 26290 r26287 (OptReplay.join certDb 26288 26289 26290 r26288 r26289))) (OptReplay.join certDb 26290 26293 26297 (OptReplay.join certDb 26290 26291 26293 r26290 (OptReplay.join certDb 26291 26292 26293 r26291 r26292)) (OptReplay.join certDb 26293 26295 26297 (OptReplay.join certDb 26293 26294 26295 r26293 r26294) (OptReplay.join certDb 26295 26296 26297 r26295 r26296))))))) (OptReplay.join certDb 26297 26347 26397 (OptReplay.join certDb 26297 26322 26347 (OptReplay.join certDb 26297 26309 26322 (OptReplay.join certDb 26297 26303 26309 (OptReplay.join certDb 26297 26300 26303 (OptReplay.join certDb 26297 26298 26300 r26297 (OptReplay.join certDb 26298 26299 26300 r26298 r26299)) (OptReplay.join certDb 26300 26301 26303 r26300 (OptReplay.join certDb 26301 26302 26303 r26301 r26302))) (OptReplay.join certDb 26303 26306 26309 (OptReplay.join certDb 26303 26304 26306 r26303 (OptReplay.join certDb 26304 26305 26306 r26304 r26305)) (OptReplay.join certDb 26306 26307 26309 r26306 (OptReplay.join certDb 26307 26308 26309 r26307 r26308)))) (OptReplay.join certDb 26309 26315 26322 (OptReplay.join certDb 26309 26312 26315 (OptReplay.join certDb 26309 26310 26312 r26309 (OptReplay.join certDb 26310 26311 26312 r26310 r26311)) (OptReplay.join certDb 26312 26313 26315 r26312 (OptReplay.join certDb 26313 26314 26315 r26313 r26314))) (OptReplay.join certDb 26315 26318 26322 (OptReplay.join certDb 26315 26316 26318 r26315 (OptReplay.join certDb 26316 26317 26318 r26316 r26317)) (OptReplay.join certDb 26318 26320 26322 (OptReplay.join certDb 26318 26319 26320 r26318 r26319) (OptReplay.join certDb 26320 26321 26322 r26320 r26321))))) (OptReplay.join certDb 26322 26334 26347 (OptReplay.join certDb 26322 26328 26334 (OptReplay.join certDb 26322 26325 26328 (OptReplay.join certDb 26322 26323 26325 r26322 (OptReplay.join certDb 26323 26324 26325 r26323 r26324)) (OptReplay.join certDb 26325 26326 26328 r26325 (OptReplay.join certDb 26326 26327 26328 r26326 r26327))) (OptReplay.join certDb 26328 26331 26334 (OptReplay.join certDb 26328 26329 26331 r26328 (OptReplay.join certDb 26329 26330 26331 r26329 r26330)) (OptReplay.join certDb 26331 26332 26334 r26331 (OptReplay.join certDb 26332 26333 26334 r26332 r26333)))) (OptReplay.join certDb 26334 26340 26347 (OptReplay.join certDb 26334 26337 26340 (OptReplay.join certDb 26334 26335 26337 r26334 (OptReplay.join certDb 26335 26336 26337 r26335 r26336)) (OptReplay.join certDb 26337 26338 26340 r26337 (OptReplay.join certDb 26338 26339 26340 r26338 r26339))) (OptReplay.join certDb 26340 26343 26347 (OptReplay.join certDb 26340 26341 26343 r26340 (OptReplay.join certDb 26341 26342 26343 r26341 r26342)) (OptReplay.join certDb 26343 26345 26347 (OptReplay.join certDb 26343 26344 26345 r26343 r26344) (OptReplay.join certDb 26345 26346 26347 r26345 r26346)))))) (OptReplay.join certDb 26347 26372 26397 (OptReplay.join certDb 26347 26359 26372 (OptReplay.join certDb 26347 26353 26359 (OptReplay.join certDb 26347 26350 26353 (OptReplay.join certDb 26347 26348 26350 r26347 (OptReplay.join certDb 26348 26349 26350 r26348 r26349)) (OptReplay.join certDb 26350 26351 26353 r26350 (OptReplay.join certDb 26351 26352 26353 r26351 r26352))) (OptReplay.join certDb 26353 26356 26359 (OptReplay.join certDb 26353 26354 26356 r26353 (OptReplay.join certDb 26354 26355 26356 r26354 r26355)) (OptReplay.join certDb 26356 26357 26359 r26356 (OptReplay.join certDb 26357 26358 26359 r26357 r26358)))) (OptReplay.join certDb 26359 26365 26372 (OptReplay.join certDb 26359 26362 26365 (OptReplay.join certDb 26359 26360 26362 r26359 (OptReplay.join certDb 26360 26361 26362 r26360 r26361)) (OptReplay.join certDb 26362 26363 26365 r26362 (OptReplay.join certDb 26363 26364 26365 r26363 r26364))) (OptReplay.join certDb 26365 26368 26372 (OptReplay.join certDb 26365 26366 26368 r26365 (OptReplay.join certDb 26366 26367 26368 r26366 r26367)) (OptReplay.join certDb 26368 26370 26372 (OptReplay.join certDb 26368 26369 26370 r26368 r26369) (OptReplay.join certDb 26370 26371 26372 r26370 r26371))))) (OptReplay.join certDb 26372 26384 26397 (OptReplay.join certDb 26372 26378 26384 (OptReplay.join certDb 26372 26375 26378 (OptReplay.join certDb 26372 26373 26375 r26372 (OptReplay.join certDb 26373 26374 26375 r26373 r26374)) (OptReplay.join certDb 26375 26376 26378 r26375 (OptReplay.join certDb 26376 26377 26378 r26376 r26377))) (OptReplay.join certDb 26378 26381 26384 (OptReplay.join certDb 26378 26379 26381 r26378 (OptReplay.join certDb 26379 26380 26381 r26379 r26380)) (OptReplay.join certDb 26381 26382 26384 r26381 (OptReplay.join certDb 26382 26383 26384 r26382 r26383)))) (OptReplay.join certDb 26384 26390 26397 (OptReplay.join certDb 26384 26387 26390 (OptReplay.join certDb 26384 26385 26387 r26384 (OptReplay.join certDb 26385 26386 26387 r26385 r26386)) (OptReplay.join certDb 26387 26388 26390 r26387 (OptReplay.join certDb 26388 26389 26390 r26388 r26389))) (OptReplay.join certDb 26390 26393 26397 (OptReplay.join certDb 26390 26391 26393 r26390 (OptReplay.join certDb 26391 26392 26393 r26391 r26392)) (OptReplay.join certDb 26393 26395 26397 (OptReplay.join certDb 26393 26394 26395 r26393 r26394) (OptReplay.join certDb 26395 26396 26397 r26395 r26396))))))))) (OptReplay.join certDb 26397 26597 26797 (OptReplay.join certDb 26397 26497 26597 (OptReplay.join certDb 26397 26447 26497 (OptReplay.join certDb 26397 26422 26447 (OptReplay.join certDb 26397 26409 26422 (OptReplay.join certDb 26397 26403 26409 (OptReplay.join certDb 26397 26400 26403 (OptReplay.join certDb 26397 26398 26400 r26397 (OptReplay.join certDb 26398 26399 26400 r26398 r26399)) (OptReplay.join certDb 26400 26401 26403 r26400 (OptReplay.join certDb 26401 26402 26403 r26401 r26402))) (OptReplay.join certDb 26403 26406 26409 (OptReplay.join certDb 26403 26404 26406 r26403 (OptReplay.join certDb 26404 26405 26406 r26404 r26405)) (OptReplay.join certDb 26406 26407 26409 r26406 (OptReplay.join certDb 26407 26408 26409 r26407 r26408)))) (OptReplay.join certDb 26409 26415 26422 (OptReplay.join certDb 26409 26412 26415 (OptReplay.join certDb 26409 26410 26412 r26409 (OptReplay.join certDb 26410 26411 26412 r26410 r26411)) (OptReplay.join certDb 26412 26413 26415 r26412 (OptReplay.join certDb 26413 26414 26415 r26413 r26414))) (OptReplay.join certDb 26415 26418 26422 (OptReplay.join certDb 26415 26416 26418 r26415 (OptReplay.join certDb 26416 26417 26418 r26416 r26417)) (OptReplay.join certDb 26418 26420 26422 (OptReplay.join certDb 26418 26419 26420 r26418 r26419) (OptReplay.join certDb 26420 26421 26422 r26420 r26421))))) (OptReplay.join certDb 26422 26434 26447 (OptReplay.join certDb 26422 26428 26434 (OptReplay.join certDb 26422 26425 26428 (OptReplay.join certDb 26422 26423 26425 r26422 (OptReplay.join certDb 26423 26424 26425 r26423 r26424)) (OptReplay.join certDb 26425 26426 26428 r26425 (OptReplay.join certDb 26426 26427 26428 r26426 r26427))) (OptReplay.join certDb 26428 26431 26434 (OptReplay.join certDb 26428 26429 26431 r26428 (OptReplay.join certDb 26429 26430 26431 r26429 r26430)) (OptReplay.join certDb 26431 26432 26434 r26431 (OptReplay.join certDb 26432 26433 26434 r26432 r26433)))) (OptReplay.join certDb 26434 26440 26447 (OptReplay.join certDb 26434 26437 26440 (OptReplay.join certDb 26434 26435 26437 r26434 (OptReplay.join certDb 26435 26436 26437 r26435 r26436)) (OptReplay.join certDb 26437 26438 26440 r26437 (OptReplay.join certDb 26438 26439 26440 r26438 r26439))) (OptReplay.join certDb 26440 26443 26447 (OptReplay.join certDb 26440 26441 26443 r26440 (OptReplay.join certDb 26441 26442 26443 r26441 r26442)) (OptReplay.join certDb 26443 26445 26447 (OptReplay.join certDb 26443 26444 26445 r26443 r26444) (OptReplay.join certDb 26445 26446 26447 r26445 r26446)))))) (OptReplay.join certDb 26447 26472 26497 (OptReplay.join certDb 26447 26459 26472 (OptReplay.join certDb 26447 26453 26459 (OptReplay.join certDb 26447 26450 26453 (OptReplay.join certDb 26447 26448 26450 r26447 (OptReplay.join certDb 26448 26449 26450 r26448 r26449)) (OptReplay.join certDb 26450 26451 26453 r26450 (OptReplay.join certDb 26451 26452 26453 r26451 r26452))) (OptReplay.join certDb 26453 26456 26459 (OptReplay.join certDb 26453 26454 26456 r26453 (OptReplay.join certDb 26454 26455 26456 r26454 r26455)) (OptReplay.join certDb 26456 26457 26459 r26456 (OptReplay.join certDb 26457 26458 26459 r26457 r26458)))) (OptReplay.join certDb 26459 26465 26472 (OptReplay.join certDb 26459 26462 26465 (OptReplay.join certDb 26459 26460 26462 r26459 (OptReplay.join certDb 26460 26461 26462 r26460 r26461)) (OptReplay.join certDb 26462 26463 26465 r26462 (OptReplay.join certDb 26463 26464 26465 r26463 r26464))) (OptReplay.join certDb 26465 26468 26472 (OptReplay.join certDb 26465 26466 26468 r26465 (OptReplay.join certDb 26466 26467 26468 r26466 r26467)) (OptReplay.join certDb 26468 26470 26472 (OptReplay.join certDb 26468 26469 26470 r26468 r26469) (OptReplay.join certDb 26470 26471 26472 r26470 r26471))))) (OptReplay.join certDb 26472 26484 26497 (OptReplay.join certDb 26472 26478 26484 (OptReplay.join certDb 26472 26475 26478 (OptReplay.join certDb 26472 26473 26475 r26472 (OptReplay.join certDb 26473 26474 26475 r26473 r26474)) (OptReplay.join certDb 26475 26476 26478 r26475 (OptReplay.join certDb 26476 26477 26478 r26476 r26477))) (OptReplay.join certDb 26478 26481 26484 (OptReplay.join certDb 26478 26479 26481 r26478 (OptReplay.join certDb 26479 26480 26481 r26479 r26480)) (OptReplay.join certDb 26481 26482 26484 r26481 (OptReplay.join certDb 26482 26483 26484 r26482 r26483)))) (OptReplay.join certDb 26484 26490 26497 (OptReplay.join certDb 26484 26487 26490 (OptReplay.join certDb 26484 26485 26487 r26484 (OptReplay.join certDb 26485 26486 26487 r26485 r26486)) (OptReplay.join certDb 26487 26488 26490 r26487 (OptReplay.join certDb 26488 26489 26490 r26488 r26489))) (OptReplay.join certDb 26490 26493 26497 (OptReplay.join certDb 26490 26491 26493 r26490 (OptReplay.join certDb 26491 26492 26493 r26491 r26492)) (OptReplay.join certDb 26493 26495 26497 (OptReplay.join certDb 26493 26494 26495 r26493 r26494) (OptReplay.join certDb 26495 26496 26497 r26495 r26496))))))) (OptReplay.join certDb 26497 26547 26597 (OptReplay.join certDb 26497 26522 26547 (OptReplay.join certDb 26497 26509 26522 (OptReplay.join certDb 26497 26503 26509 (OptReplay.join certDb 26497 26500 26503 (OptReplay.join certDb 26497 26498 26500 r26497 (OptReplay.join certDb 26498 26499 26500 r26498 r26499)) (OptReplay.join certDb 26500 26501 26503 r26500 (OptReplay.join certDb 26501 26502 26503 r26501 r26502))) (OptReplay.join certDb 26503 26506 26509 (OptReplay.join certDb 26503 26504 26506 r26503 (OptReplay.join certDb 26504 26505 26506 r26504 r26505)) (OptReplay.join certDb 26506 26507 26509 r26506 (OptReplay.join certDb 26507 26508 26509 r26507 r26508)))) (OptReplay.join certDb 26509 26515 26522 (OptReplay.join certDb 26509 26512 26515 (OptReplay.join certDb 26509 26510 26512 r26509 (OptReplay.join certDb 26510 26511 26512 r26510 r26511)) (OptReplay.join certDb 26512 26513 26515 r26512 (OptReplay.join certDb 26513 26514 26515 r26513 r26514))) (OptReplay.join certDb 26515 26518 26522 (OptReplay.join certDb 26515 26516 26518 r26515 (OptReplay.join certDb 26516 26517 26518 r26516 r26517)) (OptReplay.join certDb 26518 26520 26522 (OptReplay.join certDb 26518 26519 26520 r26518 r26519) (OptReplay.join certDb 26520 26521 26522 r26520 r26521))))) (OptReplay.join certDb 26522 26534 26547 (OptReplay.join certDb 26522 26528 26534 (OptReplay.join certDb 26522 26525 26528 (OptReplay.join certDb 26522 26523 26525 r26522 (OptReplay.join certDb 26523 26524 26525 r26523 r26524)) (OptReplay.join certDb 26525 26526 26528 r26525 (OptReplay.join certDb 26526 26527 26528 r26526 r26527))) (OptReplay.join certDb 26528 26531 26534 (OptReplay.join certDb 26528 26529 26531 r26528 (OptReplay.join certDb 26529 26530 26531 r26529 r26530)) (OptReplay.join certDb 26531 26532 26534 r26531 (OptReplay.join certDb 26532 26533 26534 r26532 r26533)))) (OptReplay.join certDb 26534 26540 26547 (OptReplay.join certDb 26534 26537 26540 (OptReplay.join certDb 26534 26535 26537 r26534 (OptReplay.join certDb 26535 26536 26537 r26535 r26536)) (OptReplay.join certDb 26537 26538 26540 r26537 (OptReplay.join certDb 26538 26539 26540 r26538 r26539))) (OptReplay.join certDb 26540 26543 26547 (OptReplay.join certDb 26540 26541 26543 r26540 (OptReplay.join certDb 26541 26542 26543 r26541 r26542)) (OptReplay.join certDb 26543 26545 26547 (OptReplay.join certDb 26543 26544 26545 r26543 r26544) (OptReplay.join certDb 26545 26546 26547 r26545 r26546)))))) (OptReplay.join certDb 26547 26572 26597 (OptReplay.join certDb 26547 26559 26572 (OptReplay.join certDb 26547 26553 26559 (OptReplay.join certDb 26547 26550 26553 (OptReplay.join certDb 26547 26548 26550 r26547 (OptReplay.join certDb 26548 26549 26550 r26548 r26549)) (OptReplay.join certDb 26550 26551 26553 r26550 (OptReplay.join certDb 26551 26552 26553 r26551 r26552))) (OptReplay.join certDb 26553 26556 26559 (OptReplay.join certDb 26553 26554 26556 r26553 (OptReplay.join certDb 26554 26555 26556 r26554 r26555)) (OptReplay.join certDb 26556 26557 26559 r26556 (OptReplay.join certDb 26557 26558 26559 r26557 r26558)))) (OptReplay.join certDb 26559 26565 26572 (OptReplay.join certDb 26559 26562 26565 (OptReplay.join certDb 26559 26560 26562 r26559 (OptReplay.join certDb 26560 26561 26562 r26560 r26561)) (OptReplay.join certDb 26562 26563 26565 r26562 (OptReplay.join certDb 26563 26564 26565 r26563 r26564))) (OptReplay.join certDb 26565 26568 26572 (OptReplay.join certDb 26565 26566 26568 r26565 (OptReplay.join certDb 26566 26567 26568 r26566 r26567)) (OptReplay.join certDb 26568 26570 26572 (OptReplay.join certDb 26568 26569 26570 r26568 r26569) (OptReplay.join certDb 26570 26571 26572 r26570 r26571))))) (OptReplay.join certDb 26572 26584 26597 (OptReplay.join certDb 26572 26578 26584 (OptReplay.join certDb 26572 26575 26578 (OptReplay.join certDb 26572 26573 26575 r26572 (OptReplay.join certDb 26573 26574 26575 r26573 r26574)) (OptReplay.join certDb 26575 26576 26578 r26575 (OptReplay.join certDb 26576 26577 26578 r26576 r26577))) (OptReplay.join certDb 26578 26581 26584 (OptReplay.join certDb 26578 26579 26581 r26578 (OptReplay.join certDb 26579 26580 26581 r26579 r26580)) (OptReplay.join certDb 26581 26582 26584 r26581 (OptReplay.join certDb 26582 26583 26584 r26582 r26583)))) (OptReplay.join certDb 26584 26590 26597 (OptReplay.join certDb 26584 26587 26590 (OptReplay.join certDb 26584 26585 26587 r26584 (OptReplay.join certDb 26585 26586 26587 r26585 r26586)) (OptReplay.join certDb 26587 26588 26590 r26587 (OptReplay.join certDb 26588 26589 26590 r26588 r26589))) (OptReplay.join certDb 26590 26593 26597 (OptReplay.join certDb 26590 26591 26593 r26590 (OptReplay.join certDb 26591 26592 26593 r26591 r26592)) (OptReplay.join certDb 26593 26595 26597 (OptReplay.join certDb 26593 26594 26595 r26593 r26594) (OptReplay.join certDb 26595 26596 26597 r26595 r26596)))))))) (OptReplay.join certDb 26597 26697 26797 (OptReplay.join certDb 26597 26647 26697 (OptReplay.join certDb 26597 26622 26647 (OptReplay.join certDb 26597 26609 26622 (OptReplay.join certDb 26597 26603 26609 (OptReplay.join certDb 26597 26600 26603 (OptReplay.join certDb 26597 26598 26600 r26597 (OptReplay.join certDb 26598 26599 26600 r26598 r26599)) (OptReplay.join certDb 26600 26601 26603 r26600 (OptReplay.join certDb 26601 26602 26603 r26601 r26602))) (OptReplay.join certDb 26603 26606 26609 (OptReplay.join certDb 26603 26604 26606 r26603 (OptReplay.join certDb 26604 26605 26606 r26604 r26605)) (OptReplay.join certDb 26606 26607 26609 r26606 (OptReplay.join certDb 26607 26608 26609 r26607 r26608)))) (OptReplay.join certDb 26609 26615 26622 (OptReplay.join certDb 26609 26612 26615 (OptReplay.join certDb 26609 26610 26612 r26609 (OptReplay.join certDb 26610 26611 26612 r26610 r26611)) (OptReplay.join certDb 26612 26613 26615 r26612 (OptReplay.join certDb 26613 26614 26615 r26613 r26614))) (OptReplay.join certDb 26615 26618 26622 (OptReplay.join certDb 26615 26616 26618 r26615 (OptReplay.join certDb 26616 26617 26618 r26616 r26617)) (OptReplay.join certDb 26618 26620 26622 (OptReplay.join certDb 26618 26619 26620 r26618 r26619) (OptReplay.join certDb 26620 26621 26622 r26620 r26621))))) (OptReplay.join certDb 26622 26634 26647 (OptReplay.join certDb 26622 26628 26634 (OptReplay.join certDb 26622 26625 26628 (OptReplay.join certDb 26622 26623 26625 r26622 (OptReplay.join certDb 26623 26624 26625 r26623 r26624)) (OptReplay.join certDb 26625 26626 26628 r26625 (OptReplay.join certDb 26626 26627 26628 r26626 r26627))) (OptReplay.join certDb 26628 26631 26634 (OptReplay.join certDb 26628 26629 26631 r26628 (OptReplay.join certDb 26629 26630 26631 r26629 r26630)) (OptReplay.join certDb 26631 26632 26634 r26631 (OptReplay.join certDb 26632 26633 26634 r26632 r26633)))) (OptReplay.join certDb 26634 26640 26647 (OptReplay.join certDb 26634 26637 26640 (OptReplay.join certDb 26634 26635 26637 r26634 (OptReplay.join certDb 26635 26636 26637 r26635 r26636)) (OptReplay.join certDb 26637 26638 26640 r26637 (OptReplay.join certDb 26638 26639 26640 r26638 r26639))) (OptReplay.join certDb 26640 26643 26647 (OptReplay.join certDb 26640 26641 26643 r26640 (OptReplay.join certDb 26641 26642 26643 r26641 r26642)) (OptReplay.join certDb 26643 26645 26647 (OptReplay.join certDb 26643 26644 26645 r26643 r26644) (OptReplay.join certDb 26645 26646 26647 r26645 r26646)))))) (OptReplay.join certDb 26647 26672 26697 (OptReplay.join certDb 26647 26659 26672 (OptReplay.join certDb 26647 26653 26659 (OptReplay.join certDb 26647 26650 26653 (OptReplay.join certDb 26647 26648 26650 r26647 (OptReplay.join certDb 26648 26649 26650 r26648 r26649)) (OptReplay.join certDb 26650 26651 26653 r26650 (OptReplay.join certDb 26651 26652 26653 r26651 r26652))) (OptReplay.join certDb 26653 26656 26659 (OptReplay.join certDb 26653 26654 26656 r26653 (OptReplay.join certDb 26654 26655 26656 r26654 r26655)) (OptReplay.join certDb 26656 26657 26659 r26656 (OptReplay.join certDb 26657 26658 26659 r26657 r26658)))) (OptReplay.join certDb 26659 26665 26672 (OptReplay.join certDb 26659 26662 26665 (OptReplay.join certDb 26659 26660 26662 r26659 (OptReplay.join certDb 26660 26661 26662 r26660 r26661)) (OptReplay.join certDb 26662 26663 26665 r26662 (OptReplay.join certDb 26663 26664 26665 r26663 r26664))) (OptReplay.join certDb 26665 26668 26672 (OptReplay.join certDb 26665 26666 26668 r26665 (OptReplay.join certDb 26666 26667 26668 r26666 r26667)) (OptReplay.join certDb 26668 26670 26672 (OptReplay.join certDb 26668 26669 26670 r26668 r26669) (OptReplay.join certDb 26670 26671 26672 r26670 r26671))))) (OptReplay.join certDb 26672 26684 26697 (OptReplay.join certDb 26672 26678 26684 (OptReplay.join certDb 26672 26675 26678 (OptReplay.join certDb 26672 26673 26675 r26672 (OptReplay.join certDb 26673 26674 26675 r26673 r26674)) (OptReplay.join certDb 26675 26676 26678 r26675 (OptReplay.join certDb 26676 26677 26678 r26676 r26677))) (OptReplay.join certDb 26678 26681 26684 (OptReplay.join certDb 26678 26679 26681 r26678 (OptReplay.join certDb 26679 26680 26681 r26679 r26680)) (OptReplay.join certDb 26681 26682 26684 r26681 (OptReplay.join certDb 26682 26683 26684 r26682 r26683)))) (OptReplay.join certDb 26684 26690 26697 (OptReplay.join certDb 26684 26687 26690 (OptReplay.join certDb 26684 26685 26687 r26684 (OptReplay.join certDb 26685 26686 26687 r26685 r26686)) (OptReplay.join certDb 26687 26688 26690 r26687 (OptReplay.join certDb 26688 26689 26690 r26688 r26689))) (OptReplay.join certDb 26690 26693 26697 (OptReplay.join certDb 26690 26691 26693 r26690 (OptReplay.join certDb 26691 26692 26693 r26691 r26692)) (OptReplay.join certDb 26693 26695 26697 (OptReplay.join certDb 26693 26694 26695 r26693 r26694) (OptReplay.join certDb 26695 26696 26697 r26695 r26696))))))) (OptReplay.join certDb 26697 26747 26797 (OptReplay.join certDb 26697 26722 26747 (OptReplay.join certDb 26697 26709 26722 (OptReplay.join certDb 26697 26703 26709 (OptReplay.join certDb 26697 26700 26703 (OptReplay.join certDb 26697 26698 26700 r26697 (OptReplay.join certDb 26698 26699 26700 r26698 r26699)) (OptReplay.join certDb 26700 26701 26703 r26700 (OptReplay.join certDb 26701 26702 26703 r26701 r26702))) (OptReplay.join certDb 26703 26706 26709 (OptReplay.join certDb 26703 26704 26706 r26703 (OptReplay.join certDb 26704 26705 26706 r26704 r26705)) (OptReplay.join certDb 26706 26707 26709 r26706 (OptReplay.join certDb 26707 26708 26709 r26707 r26708)))) (OptReplay.join certDb 26709 26715 26722 (OptReplay.join certDb 26709 26712 26715 (OptReplay.join certDb 26709 26710 26712 r26709 (OptReplay.join certDb 26710 26711 26712 r26710 r26711)) (OptReplay.join certDb 26712 26713 26715 r26712 (OptReplay.join certDb 26713 26714 26715 r26713 r26714))) (OptReplay.join certDb 26715 26718 26722 (OptReplay.join certDb 26715 26716 26718 r26715 (OptReplay.join certDb 26716 26717 26718 r26716 r26717)) (OptReplay.join certDb 26718 26720 26722 (OptReplay.join certDb 26718 26719 26720 r26718 r26719) (OptReplay.join certDb 26720 26721 26722 r26720 r26721))))) (OptReplay.join certDb 26722 26734 26747 (OptReplay.join certDb 26722 26728 26734 (OptReplay.join certDb 26722 26725 26728 (OptReplay.join certDb 26722 26723 26725 r26722 (OptReplay.join certDb 26723 26724 26725 r26723 r26724)) (OptReplay.join certDb 26725 26726 26728 r26725 (OptReplay.join certDb 26726 26727 26728 r26726 r26727))) (OptReplay.join certDb 26728 26731 26734 (OptReplay.join certDb 26728 26729 26731 r26728 (OptReplay.join certDb 26729 26730 26731 r26729 r26730)) (OptReplay.join certDb 26731 26732 26734 r26731 (OptReplay.join certDb 26732 26733 26734 r26732 r26733)))) (OptReplay.join certDb 26734 26740 26747 (OptReplay.join certDb 26734 26737 26740 (OptReplay.join certDb 26734 26735 26737 r26734 (OptReplay.join certDb 26735 26736 26737 r26735 r26736)) (OptReplay.join certDb 26737 26738 26740 r26737 (OptReplay.join certDb 26738 26739 26740 r26738 r26739))) (OptReplay.join certDb 26740 26743 26747 (OptReplay.join certDb 26740 26741 26743 r26740 (OptReplay.join certDb 26741 26742 26743 r26741 r26742)) (OptReplay.join certDb 26743 26745 26747 (OptReplay.join certDb 26743 26744 26745 r26743 r26744) (OptReplay.join certDb 26745 26746 26747 r26745 r26746)))))) (OptReplay.join certDb 26747 26772 26797 (OptReplay.join certDb 26747 26759 26772 (OptReplay.join certDb 26747 26753 26759 (OptReplay.join certDb 26747 26750 26753 (OptReplay.join certDb 26747 26748 26750 r26747 (OptReplay.join certDb 26748 26749 26750 r26748 r26749)) (OptReplay.join certDb 26750 26751 26753 r26750 (OptReplay.join certDb 26751 26752 26753 r26751 r26752))) (OptReplay.join certDb 26753 26756 26759 (OptReplay.join certDb 26753 26754 26756 r26753 (OptReplay.join certDb 26754 26755 26756 r26754 r26755)) (OptReplay.join certDb 26756 26757 26759 r26756 (OptReplay.join certDb 26757 26758 26759 r26757 r26758)))) (OptReplay.join certDb 26759 26765 26772 (OptReplay.join certDb 26759 26762 26765 (OptReplay.join certDb 26759 26760 26762 r26759 (OptReplay.join certDb 26760 26761 26762 r26760 r26761)) (OptReplay.join certDb 26762 26763 26765 r26762 (OptReplay.join certDb 26763 26764 26765 r26763 r26764))) (OptReplay.join certDb 26765 26768 26772 (OptReplay.join certDb 26765 26766 26768 r26765 (OptReplay.join certDb 26766 26767 26768 r26766 r26767)) (OptReplay.join certDb 26768 26770 26772 (OptReplay.join certDb 26768 26769 26770 r26768 r26769) (OptReplay.join certDb 26770 26771 26772 r26770 r26771))))) (OptReplay.join certDb 26772 26784 26797 (OptReplay.join certDb 26772 26778 26784 (OptReplay.join certDb 26772 26775 26778 (OptReplay.join certDb 26772 26773 26775 r26772 (OptReplay.join certDb 26773 26774 26775 r26773 r26774)) (OptReplay.join certDb 26775 26776 26778 r26775 (OptReplay.join certDb 26776 26777 26778 r26776 r26777))) (OptReplay.join certDb 26778 26781 26784 (OptReplay.join certDb 26778 26779 26781 r26778 (OptReplay.join certDb 26779 26780 26781 r26779 r26780)) (OptReplay.join certDb 26781 26782 26784 r26781 (OptReplay.join certDb 26782 26783 26784 r26782 r26783)))) (OptReplay.join certDb 26784 26790 26797 (OptReplay.join certDb 26784 26787 26790 (OptReplay.join certDb 26784 26785 26787 r26784 (OptReplay.join certDb 26785 26786 26787 r26785 r26786)) (OptReplay.join certDb 26787 26788 26790 r26787 (OptReplay.join certDb 26788 26789 26790 r26788 r26789))) (OptReplay.join certDb 26790 26793 26797 (OptReplay.join certDb 26790 26791 26793 r26790 (OptReplay.join certDb 26791 26792 26793 r26791 r26792)) (OptReplay.join certDb 26793 26795 26797 (OptReplay.join certDb 26793 26794 26795 r26793 r26794) (OptReplay.join certDb 26795 26796 26797 r26795 r26796)))))))))) (OptReplay.join certDb 26797 27197 27597 (OptReplay.join certDb 26797 26997 27197 (OptReplay.join certDb 26797 26897 26997 (OptReplay.join certDb 26797 26847 26897 (OptReplay.join certDb 26797 26822 26847 (OptReplay.join certDb 26797 26809 26822 (OptReplay.join certDb 26797 26803 26809 (OptReplay.join certDb 26797 26800 26803 (OptReplay.join certDb 26797 26798 26800 r26797 (OptReplay.join certDb 26798 26799 26800 r26798 r26799)) (OptReplay.join certDb 26800 26801 26803 r26800 (OptReplay.join certDb 26801 26802 26803 r26801 r26802))) (OptReplay.join certDb 26803 26806 26809 (OptReplay.join certDb 26803 26804 26806 r26803 (OptReplay.join certDb 26804 26805 26806 r26804 r26805)) (OptReplay.join certDb 26806 26807 26809 r26806 (OptReplay.join certDb 26807 26808 26809 r26807 r26808)))) (OptReplay.join certDb 26809 26815 26822 (OptReplay.join certDb 26809 26812 26815 (OptReplay.join certDb 26809 26810 26812 r26809 (OptReplay.join certDb 26810 26811 26812 r26810 r26811)) (OptReplay.join certDb 26812 26813 26815 r26812 (OptReplay.join certDb 26813 26814 26815 r26813 r26814))) (OptReplay.join certDb 26815 26818 26822 (OptReplay.join certDb 26815 26816 26818 r26815 (OptReplay.join certDb 26816 26817 26818 r26816 r26817)) (OptReplay.join certDb 26818 26820 26822 (OptReplay.join certDb 26818 26819 26820 r26818 r26819) (OptReplay.join certDb 26820 26821 26822 r26820 r26821))))) (OptReplay.join certDb 26822 26834 26847 (OptReplay.join certDb 26822 26828 26834 (OptReplay.join certDb 26822 26825 26828 (OptReplay.join certDb 26822 26823 26825 r26822 (OptReplay.join certDb 26823 26824 26825 r26823 r26824)) (OptReplay.join certDb 26825 26826 26828 r26825 (OptReplay.join certDb 26826 26827 26828 r26826 r26827))) (OptReplay.join certDb 26828 26831 26834 (OptReplay.join certDb 26828 26829 26831 r26828 (OptReplay.join certDb 26829 26830 26831 r26829 r26830)) (OptReplay.join certDb 26831 26832 26834 r26831 (OptReplay.join certDb 26832 26833 26834 r26832 r26833)))) (OptReplay.join certDb 26834 26840 26847 (OptReplay.join certDb 26834 26837 26840 (OptReplay.join certDb 26834 26835 26837 r26834 (OptReplay.join certDb 26835 26836 26837 r26835 r26836)) (OptReplay.join certDb 26837 26838 26840 r26837 (OptReplay.join certDb 26838 26839 26840 r26838 r26839))) (OptReplay.join certDb 26840 26843 26847 (OptReplay.join certDb 26840 26841 26843 r26840 (OptReplay.join certDb 26841 26842 26843 r26841 r26842)) (OptReplay.join certDb 26843 26845 26847 (OptReplay.join certDb 26843 26844 26845 r26843 r26844) (OptReplay.join certDb 26845 26846 26847 r26845 r26846)))))) (OptReplay.join certDb 26847 26872 26897 (OptReplay.join certDb 26847 26859 26872 (OptReplay.join certDb 26847 26853 26859 (OptReplay.join certDb 26847 26850 26853 (OptReplay.join certDb 26847 26848 26850 r26847 (OptReplay.join certDb 26848 26849 26850 r26848 r26849)) (OptReplay.join certDb 26850 26851 26853 r26850 (OptReplay.join certDb 26851 26852 26853 r26851 r26852))) (OptReplay.join certDb 26853 26856 26859 (OptReplay.join certDb 26853 26854 26856 r26853 (OptReplay.join certDb 26854 26855 26856 r26854 r26855)) (OptReplay.join certDb 26856 26857 26859 r26856 (OptReplay.join certDb 26857 26858 26859 r26857 r26858)))) (OptReplay.join certDb 26859 26865 26872 (OptReplay.join certDb 26859 26862 26865 (OptReplay.join certDb 26859 26860 26862 r26859 (OptReplay.join certDb 26860 26861 26862 r26860 r26861)) (OptReplay.join certDb 26862 26863 26865 r26862 (OptReplay.join certDb 26863 26864 26865 r26863 r26864))) (OptReplay.join certDb 26865 26868 26872 (OptReplay.join certDb 26865 26866 26868 r26865 (OptReplay.join certDb 26866 26867 26868 r26866 r26867)) (OptReplay.join certDb 26868 26870 26872 (OptReplay.join certDb 26868 26869 26870 r26868 r26869) (OptReplay.join certDb 26870 26871 26872 r26870 r26871))))) (OptReplay.join certDb 26872 26884 26897 (OptReplay.join certDb 26872 26878 26884 (OptReplay.join certDb 26872 26875 26878 (OptReplay.join certDb 26872 26873 26875 r26872 (OptReplay.join certDb 26873 26874 26875 r26873 r26874)) (OptReplay.join certDb 26875 26876 26878 r26875 (OptReplay.join certDb 26876 26877 26878 r26876 r26877))) (OptReplay.join certDb 26878 26881 26884 (OptReplay.join certDb 26878 26879 26881 r26878 (OptReplay.join certDb 26879 26880 26881 r26879 r26880)) (OptReplay.join certDb 26881 26882 26884 r26881 (OptReplay.join certDb 26882 26883 26884 r26882 r26883)))) (OptReplay.join certDb 26884 26890 26897 (OptReplay.join certDb 26884 26887 26890 (OptReplay.join certDb 26884 26885 26887 r26884 (OptReplay.join certDb 26885 26886 26887 r26885 r26886)) (OptReplay.join certDb 26887 26888 26890 r26887 (OptReplay.join certDb 26888 26889 26890 r26888 r26889))) (OptReplay.join certDb 26890 26893 26897 (OptReplay.join certDb 26890 26891 26893 r26890 (OptReplay.join certDb 26891 26892 26893 r26891 r26892)) (OptReplay.join certDb 26893 26895 26897 (OptReplay.join certDb 26893 26894 26895 r26893 r26894) (OptReplay.join certDb 26895 26896 26897 r26895 r26896))))))) (OptReplay.join certDb 26897 26947 26997 (OptReplay.join certDb 26897 26922 26947 (OptReplay.join certDb 26897 26909 26922 (OptReplay.join certDb 26897 26903 26909 (OptReplay.join certDb 26897 26900 26903 (OptReplay.join certDb 26897 26898 26900 r26897 (OptReplay.join certDb 26898 26899 26900 r26898 r26899)) (OptReplay.join certDb 26900 26901 26903 r26900 (OptReplay.join certDb 26901 26902 26903 r26901 r26902))) (OptReplay.join certDb 26903 26906 26909 (OptReplay.join certDb 26903 26904 26906 r26903 (OptReplay.join certDb 26904 26905 26906 r26904 r26905)) (OptReplay.join certDb 26906 26907 26909 r26906 (OptReplay.join certDb 26907 26908 26909 r26907 r26908)))) (OptReplay.join certDb 26909 26915 26922 (OptReplay.join certDb 26909 26912 26915 (OptReplay.join certDb 26909 26910 26912 r26909 (OptReplay.join certDb 26910 26911 26912 r26910 r26911)) (OptReplay.join certDb 26912 26913 26915 r26912 (OptReplay.join certDb 26913 26914 26915 r26913 r26914))) (OptReplay.join certDb 26915 26918 26922 (OptReplay.join certDb 26915 26916 26918 r26915 (OptReplay.join certDb 26916 26917 26918 r26916 r26917)) (OptReplay.join certDb 26918 26920 26922 (OptReplay.join certDb 26918 26919 26920 r26918 r26919) (OptReplay.join certDb 26920 26921 26922 r26920 r26921))))) (OptReplay.join certDb 26922 26934 26947 (OptReplay.join certDb 26922 26928 26934 (OptReplay.join certDb 26922 26925 26928 (OptReplay.join certDb 26922 26923 26925 r26922 (OptReplay.join certDb 26923 26924 26925 r26923 r26924)) (OptReplay.join certDb 26925 26926 26928 r26925 (OptReplay.join certDb 26926 26927 26928 r26926 r26927))) (OptReplay.join certDb 26928 26931 26934 (OptReplay.join certDb 26928 26929 26931 r26928 (OptReplay.join certDb 26929 26930 26931 r26929 r26930)) (OptReplay.join certDb 26931 26932 26934 r26931 (OptReplay.join certDb 26932 26933 26934 r26932 r26933)))) (OptReplay.join certDb 26934 26940 26947 (OptReplay.join certDb 26934 26937 26940 (OptReplay.join certDb 26934 26935 26937 r26934 (OptReplay.join certDb 26935 26936 26937 r26935 r26936)) (OptReplay.join certDb 26937 26938 26940 r26937 (OptReplay.join certDb 26938 26939 26940 r26938 r26939))) (OptReplay.join certDb 26940 26943 26947 (OptReplay.join certDb 26940 26941 26943 r26940 (OptReplay.join certDb 26941 26942 26943 r26941 r26942)) (OptReplay.join certDb 26943 26945 26947 (OptReplay.join certDb 26943 26944 26945 r26943 r26944) (OptReplay.join certDb 26945 26946 26947 r26945 r26946)))))) (OptReplay.join certDb 26947 26972 26997 (OptReplay.join certDb 26947 26959 26972 (OptReplay.join certDb 26947 26953 26959 (OptReplay.join certDb 26947 26950 26953 (OptReplay.join certDb 26947 26948 26950 r26947 (OptReplay.join certDb 26948 26949 26950 r26948 r26949)) (OptReplay.join certDb 26950 26951 26953 r26950 (OptReplay.join certDb 26951 26952 26953 r26951 r26952))) (OptReplay.join certDb 26953 26956 26959 (OptReplay.join certDb 26953 26954 26956 r26953 (OptReplay.join certDb 26954 26955 26956 r26954 r26955)) (OptReplay.join certDb 26956 26957 26959 r26956 (OptReplay.join certDb 26957 26958 26959 r26957 r26958)))) (OptReplay.join certDb 26959 26965 26972 (OptReplay.join certDb 26959 26962 26965 (OptReplay.join certDb 26959 26960 26962 r26959 (OptReplay.join certDb 26960 26961 26962 r26960 r26961)) (OptReplay.join certDb 26962 26963 26965 r26962 (OptReplay.join certDb 26963 26964 26965 r26963 r26964))) (OptReplay.join certDb 26965 26968 26972 (OptReplay.join certDb 26965 26966 26968 r26965 (OptReplay.join certDb 26966 26967 26968 r26966 r26967)) (OptReplay.join certDb 26968 26970 26972 (OptReplay.join certDb 26968 26969 26970 r26968 r26969) (OptReplay.join certDb 26970 26971 26972 r26970 r26971))))) (OptReplay.join certDb 26972 26984 26997 (OptReplay.join certDb 26972 26978 26984 (OptReplay.join certDb 26972 26975 26978 (OptReplay.join certDb 26972 26973 26975 r26972 (OptReplay.join certDb 26973 26974 26975 r26973 r26974)) (OptReplay.join certDb 26975 26976 26978 r26975 (OptReplay.join certDb 26976 26977 26978 r26976 r26977))) (OptReplay.join certDb 26978 26981 26984 (OptReplay.join certDb 26978 26979 26981 r26978 (OptReplay.join certDb 26979 26980 26981 r26979 r26980)) (OptReplay.join certDb 26981 26982 26984 r26981 (OptReplay.join certDb 26982 26983 26984 r26982 r26983)))) (OptReplay.join certDb 26984 26990 26997 (OptReplay.join certDb 26984 26987 26990 (OptReplay.join certDb 26984 26985 26987 r26984 (OptReplay.join certDb 26985 26986 26987 r26985 r26986)) (OptReplay.join certDb 26987 26988 26990 r26987 (OptReplay.join certDb 26988 26989 26990 r26988 r26989))) (OptReplay.join certDb 26990 26993 26997 (OptReplay.join certDb 26990 26991 26993 r26990 (OptReplay.join certDb 26991 26992 26993 r26991 r26992)) (OptReplay.join certDb 26993 26995 26997 (OptReplay.join certDb 26993 26994 26995 r26993 r26994) (OptReplay.join certDb 26995 26996 26997 r26995 r26996)))))))) (OptReplay.join certDb 26997 27097 27197 (OptReplay.join certDb 26997 27047 27097 (OptReplay.join certDb 26997 27022 27047 (OptReplay.join certDb 26997 27009 27022 (OptReplay.join certDb 26997 27003 27009 (OptReplay.join certDb 26997 27000 27003 (OptReplay.join certDb 26997 26998 27000 r26997 (OptReplay.join certDb 26998 26999 27000 r26998 r26999)) (OptReplay.join certDb 27000 27001 27003 r27000 (OptReplay.join certDb 27001 27002 27003 r27001 r27002))) (OptReplay.join certDb 27003 27006 27009 (OptReplay.join certDb 27003 27004 27006 r27003 (OptReplay.join certDb 27004 27005 27006 r27004 r27005)) (OptReplay.join certDb 27006 27007 27009 r27006 (OptReplay.join certDb 27007 27008 27009 r27007 r27008)))) (OptReplay.join certDb 27009 27015 27022 (OptReplay.join certDb 27009 27012 27015 (OptReplay.join certDb 27009 27010 27012 r27009 (OptReplay.join certDb 27010 27011 27012 r27010 r27011)) (OptReplay.join certDb 27012 27013 27015 r27012 (OptReplay.join certDb 27013 27014 27015 r27013 r27014))) (OptReplay.join certDb 27015 27018 27022 (OptReplay.join certDb 27015 27016 27018 r27015 (OptReplay.join certDb 27016 27017 27018 r27016 r27017)) (OptReplay.join certDb 27018 27020 27022 (OptReplay.join certDb 27018 27019 27020 r27018 r27019) (OptReplay.join certDb 27020 27021 27022 r27020 r27021))))) (OptReplay.join certDb 27022 27034 27047 (OptReplay.join certDb 27022 27028 27034 (OptReplay.join certDb 27022 27025 27028 (OptReplay.join certDb 27022 27023 27025 r27022 (OptReplay.join certDb 27023 27024 27025 r27023 r27024)) (OptReplay.join certDb 27025 27026 27028 r27025 (OptReplay.join certDb 27026 27027 27028 r27026 r27027))) (OptReplay.join certDb 27028 27031 27034 (OptReplay.join certDb 27028 27029 27031 r27028 (OptReplay.join certDb 27029 27030 27031 r27029 r27030)) (OptReplay.join certDb 27031 27032 27034 r27031 (OptReplay.join certDb 27032 27033 27034 r27032 r27033)))) (OptReplay.join certDb 27034 27040 27047 (OptReplay.join certDb 27034 27037 27040 (OptReplay.join certDb 27034 27035 27037 r27034 (OptReplay.join certDb 27035 27036 27037 r27035 r27036)) (OptReplay.join certDb 27037 27038 27040 r27037 (OptReplay.join certDb 27038 27039 27040 r27038 r27039))) (OptReplay.join certDb 27040 27043 27047 (OptReplay.join certDb 27040 27041 27043 r27040 (OptReplay.join certDb 27041 27042 27043 r27041 r27042)) (OptReplay.join certDb 27043 27045 27047 (OptReplay.join certDb 27043 27044 27045 r27043 r27044) (OptReplay.join certDb 27045 27046 27047 r27045 r27046)))))) (OptReplay.join certDb 27047 27072 27097 (OptReplay.join certDb 27047 27059 27072 (OptReplay.join certDb 27047 27053 27059 (OptReplay.join certDb 27047 27050 27053 (OptReplay.join certDb 27047 27048 27050 r27047 (OptReplay.join certDb 27048 27049 27050 r27048 r27049)) (OptReplay.join certDb 27050 27051 27053 r27050 (OptReplay.join certDb 27051 27052 27053 r27051 r27052))) (OptReplay.join certDb 27053 27056 27059 (OptReplay.join certDb 27053 27054 27056 r27053 (OptReplay.join certDb 27054 27055 27056 r27054 r27055)) (OptReplay.join certDb 27056 27057 27059 r27056 (OptReplay.join certDb 27057 27058 27059 r27057 r27058)))) (OptReplay.join certDb 27059 27065 27072 (OptReplay.join certDb 27059 27062 27065 (OptReplay.join certDb 27059 27060 27062 r27059 (OptReplay.join certDb 27060 27061 27062 r27060 r27061)) (OptReplay.join certDb 27062 27063 27065 r27062 (OptReplay.join certDb 27063 27064 27065 r27063 r27064))) (OptReplay.join certDb 27065 27068 27072 (OptReplay.join certDb 27065 27066 27068 r27065 (OptReplay.join certDb 27066 27067 27068 r27066 r27067)) (OptReplay.join certDb 27068 27070 27072 (OptReplay.join certDb 27068 27069 27070 r27068 r27069) (OptReplay.join certDb 27070 27071 27072 r27070 r27071))))) (OptReplay.join certDb 27072 27084 27097 (OptReplay.join certDb 27072 27078 27084 (OptReplay.join certDb 27072 27075 27078 (OptReplay.join certDb 27072 27073 27075 r27072 (OptReplay.join certDb 27073 27074 27075 r27073 r27074)) (OptReplay.join certDb 27075 27076 27078 r27075 (OptReplay.join certDb 27076 27077 27078 r27076 r27077))) (OptReplay.join certDb 27078 27081 27084 (OptReplay.join certDb 27078 27079 27081 r27078 (OptReplay.join certDb 27079 27080 27081 r27079 r27080)) (OptReplay.join certDb 27081 27082 27084 r27081 (OptReplay.join certDb 27082 27083 27084 r27082 r27083)))) (OptReplay.join certDb 27084 27090 27097 (OptReplay.join certDb 27084 27087 27090 (OptReplay.join certDb 27084 27085 27087 r27084 (OptReplay.join certDb 27085 27086 27087 r27085 r27086)) (OptReplay.join certDb 27087 27088 27090 r27087 (OptReplay.join certDb 27088 27089 27090 r27088 r27089))) (OptReplay.join certDb 27090 27093 27097 (OptReplay.join certDb 27090 27091 27093 r27090 (OptReplay.join certDb 27091 27092 27093 r27091 r27092)) (OptReplay.join certDb 27093 27095 27097 (OptReplay.join certDb 27093 27094 27095 r27093 r27094) (OptReplay.join certDb 27095 27096 27097 r27095 r27096))))))) (OptReplay.join certDb 27097 27147 27197 (OptReplay.join certDb 27097 27122 27147 (OptReplay.join certDb 27097 27109 27122 (OptReplay.join certDb 27097 27103 27109 (OptReplay.join certDb 27097 27100 27103 (OptReplay.join certDb 27097 27098 27100 r27097 (OptReplay.join certDb 27098 27099 27100 r27098 r27099)) (OptReplay.join certDb 27100 27101 27103 r27100 (OptReplay.join certDb 27101 27102 27103 r27101 r27102))) (OptReplay.join certDb 27103 27106 27109 (OptReplay.join certDb 27103 27104 27106 r27103 (OptReplay.join certDb 27104 27105 27106 r27104 r27105)) (OptReplay.join certDb 27106 27107 27109 r27106 (OptReplay.join certDb 27107 27108 27109 r27107 r27108)))) (OptReplay.join certDb 27109 27115 27122 (OptReplay.join certDb 27109 27112 27115 (OptReplay.join certDb 27109 27110 27112 r27109 (OptReplay.join certDb 27110 27111 27112 r27110 r27111)) (OptReplay.join certDb 27112 27113 27115 r27112 (OptReplay.join certDb 27113 27114 27115 r27113 r27114))) (OptReplay.join certDb 27115 27118 27122 (OptReplay.join certDb 27115 27116 27118 r27115 (OptReplay.join certDb 27116 27117 27118 r27116 r27117)) (OptReplay.join certDb 27118 27120 27122 (OptReplay.join certDb 27118 27119 27120 r27118 r27119) (OptReplay.join certDb 27120 27121 27122 r27120 r27121))))) (OptReplay.join certDb 27122 27134 27147 (OptReplay.join certDb 27122 27128 27134 (OptReplay.join certDb 27122 27125 27128 (OptReplay.join certDb 27122 27123 27125 r27122 (OptReplay.join certDb 27123 27124 27125 r27123 r27124)) (OptReplay.join certDb 27125 27126 27128 r27125 (OptReplay.join certDb 27126 27127 27128 r27126 r27127))) (OptReplay.join certDb 27128 27131 27134 (OptReplay.join certDb 27128 27129 27131 r27128 (OptReplay.join certDb 27129 27130 27131 r27129 r27130)) (OptReplay.join certDb 27131 27132 27134 r27131 (OptReplay.join certDb 27132 27133 27134 r27132 r27133)))) (OptReplay.join certDb 27134 27140 27147 (OptReplay.join certDb 27134 27137 27140 (OptReplay.join certDb 27134 27135 27137 r27134 (OptReplay.join certDb 27135 27136 27137 r27135 r27136)) (OptReplay.join certDb 27137 27138 27140 r27137 (OptReplay.join certDb 27138 27139 27140 r27138 r27139))) (OptReplay.join certDb 27140 27143 27147 (OptReplay.join certDb 27140 27141 27143 r27140 (OptReplay.join certDb 27141 27142 27143 r27141 r27142)) (OptReplay.join certDb 27143 27145 27147 (OptReplay.join certDb 27143 27144 27145 r27143 r27144) (OptReplay.join certDb 27145 27146 27147 r27145 r27146)))))) (OptReplay.join certDb 27147 27172 27197 (OptReplay.join certDb 27147 27159 27172 (OptReplay.join certDb 27147 27153 27159 (OptReplay.join certDb 27147 27150 27153 (OptReplay.join certDb 27147 27148 27150 r27147 (OptReplay.join certDb 27148 27149 27150 r27148 r27149)) (OptReplay.join certDb 27150 27151 27153 r27150 (OptReplay.join certDb 27151 27152 27153 r27151 r27152))) (OptReplay.join certDb 27153 27156 27159 (OptReplay.join certDb 27153 27154 27156 r27153 (OptReplay.join certDb 27154 27155 27156 r27154 r27155)) (OptReplay.join certDb 27156 27157 27159 r27156 (OptReplay.join certDb 27157 27158 27159 r27157 r27158)))) (OptReplay.join certDb 27159 27165 27172 (OptReplay.join certDb 27159 27162 27165 (OptReplay.join certDb 27159 27160 27162 r27159 (OptReplay.join certDb 27160 27161 27162 r27160 r27161)) (OptReplay.join certDb 27162 27163 27165 r27162 (OptReplay.join certDb 27163 27164 27165 r27163 r27164))) (OptReplay.join certDb 27165 27168 27172 (OptReplay.join certDb 27165 27166 27168 r27165 (OptReplay.join certDb 27166 27167 27168 r27166 r27167)) (OptReplay.join certDb 27168 27170 27172 (OptReplay.join certDb 27168 27169 27170 r27168 r27169) (OptReplay.join certDb 27170 27171 27172 r27170 r27171))))) (OptReplay.join certDb 27172 27184 27197 (OptReplay.join certDb 27172 27178 27184 (OptReplay.join certDb 27172 27175 27178 (OptReplay.join certDb 27172 27173 27175 r27172 (OptReplay.join certDb 27173 27174 27175 r27173 r27174)) (OptReplay.join certDb 27175 27176 27178 r27175 (OptReplay.join certDb 27176 27177 27178 r27176 r27177))) (OptReplay.join certDb 27178 27181 27184 (OptReplay.join certDb 27178 27179 27181 r27178 (OptReplay.join certDb 27179 27180 27181 r27179 r27180)) (OptReplay.join certDb 27181 27182 27184 r27181 (OptReplay.join certDb 27182 27183 27184 r27182 r27183)))) (OptReplay.join certDb 27184 27190 27197 (OptReplay.join certDb 27184 27187 27190 (OptReplay.join certDb 27184 27185 27187 r27184 (OptReplay.join certDb 27185 27186 27187 r27185 r27186)) (OptReplay.join certDb 27187 27188 27190 r27187 (OptReplay.join certDb 27188 27189 27190 r27188 r27189))) (OptReplay.join certDb 27190 27193 27197 (OptReplay.join certDb 27190 27191 27193 r27190 (OptReplay.join certDb 27191 27192 27193 r27191 r27192)) (OptReplay.join certDb 27193 27195 27197 (OptReplay.join certDb 27193 27194 27195 r27193 r27194) (OptReplay.join certDb 27195 27196 27197 r27195 r27196))))))))) (OptReplay.join certDb 27197 27397 27597 (OptReplay.join certDb 27197 27297 27397 (OptReplay.join certDb 27197 27247 27297 (OptReplay.join certDb 27197 27222 27247 (OptReplay.join certDb 27197 27209 27222 (OptReplay.join certDb 27197 27203 27209 (OptReplay.join certDb 27197 27200 27203 (OptReplay.join certDb 27197 27198 27200 r27197 (OptReplay.join certDb 27198 27199 27200 r27198 r27199)) (OptReplay.join certDb 27200 27201 27203 r27200 (OptReplay.join certDb 27201 27202 27203 r27201 r27202))) (OptReplay.join certDb 27203 27206 27209 (OptReplay.join certDb 27203 27204 27206 r27203 (OptReplay.join certDb 27204 27205 27206 r27204 r27205)) (OptReplay.join certDb 27206 27207 27209 r27206 (OptReplay.join certDb 27207 27208 27209 r27207 r27208)))) (OptReplay.join certDb 27209 27215 27222 (OptReplay.join certDb 27209 27212 27215 (OptReplay.join certDb 27209 27210 27212 r27209 (OptReplay.join certDb 27210 27211 27212 r27210 r27211)) (OptReplay.join certDb 27212 27213 27215 r27212 (OptReplay.join certDb 27213 27214 27215 r27213 r27214))) (OptReplay.join certDb 27215 27218 27222 (OptReplay.join certDb 27215 27216 27218 r27215 (OptReplay.join certDb 27216 27217 27218 r27216 r27217)) (OptReplay.join certDb 27218 27220 27222 (OptReplay.join certDb 27218 27219 27220 r27218 r27219) (OptReplay.join certDb 27220 27221 27222 r27220 r27221))))) (OptReplay.join certDb 27222 27234 27247 (OptReplay.join certDb 27222 27228 27234 (OptReplay.join certDb 27222 27225 27228 (OptReplay.join certDb 27222 27223 27225 r27222 (OptReplay.join certDb 27223 27224 27225 r27223 r27224)) (OptReplay.join certDb 27225 27226 27228 r27225 (OptReplay.join certDb 27226 27227 27228 r27226 r27227))) (OptReplay.join certDb 27228 27231 27234 (OptReplay.join certDb 27228 27229 27231 r27228 (OptReplay.join certDb 27229 27230 27231 r27229 r27230)) (OptReplay.join certDb 27231 27232 27234 r27231 (OptReplay.join certDb 27232 27233 27234 r27232 r27233)))) (OptReplay.join certDb 27234 27240 27247 (OptReplay.join certDb 27234 27237 27240 (OptReplay.join certDb 27234 27235 27237 r27234 (OptReplay.join certDb 27235 27236 27237 r27235 r27236)) (OptReplay.join certDb 27237 27238 27240 r27237 (OptReplay.join certDb 27238 27239 27240 r27238 r27239))) (OptReplay.join certDb 27240 27243 27247 (OptReplay.join certDb 27240 27241 27243 r27240 (OptReplay.join certDb 27241 27242 27243 r27241 r27242)) (OptReplay.join certDb 27243 27245 27247 (OptReplay.join certDb 27243 27244 27245 r27243 r27244) (OptReplay.join certDb 27245 27246 27247 r27245 r27246)))))) (OptReplay.join certDb 27247 27272 27297 (OptReplay.join certDb 27247 27259 27272 (OptReplay.join certDb 27247 27253 27259 (OptReplay.join certDb 27247 27250 27253 (OptReplay.join certDb 27247 27248 27250 r27247 (OptReplay.join certDb 27248 27249 27250 r27248 r27249)) (OptReplay.join certDb 27250 27251 27253 r27250 (OptReplay.join certDb 27251 27252 27253 r27251 r27252))) (OptReplay.join certDb 27253 27256 27259 (OptReplay.join certDb 27253 27254 27256 r27253 (OptReplay.join certDb 27254 27255 27256 r27254 r27255)) (OptReplay.join certDb 27256 27257 27259 r27256 (OptReplay.join certDb 27257 27258 27259 r27257 r27258)))) (OptReplay.join certDb 27259 27265 27272 (OptReplay.join certDb 27259 27262 27265 (OptReplay.join certDb 27259 27260 27262 r27259 (OptReplay.join certDb 27260 27261 27262 r27260 r27261)) (OptReplay.join certDb 27262 27263 27265 r27262 (OptReplay.join certDb 27263 27264 27265 r27263 r27264))) (OptReplay.join certDb 27265 27268 27272 (OptReplay.join certDb 27265 27266 27268 r27265 (OptReplay.join certDb 27266 27267 27268 r27266 r27267)) (OptReplay.join certDb 27268 27270 27272 (OptReplay.join certDb 27268 27269 27270 r27268 r27269) (OptReplay.join certDb 27270 27271 27272 r27270 r27271))))) (OptReplay.join certDb 27272 27284 27297 (OptReplay.join certDb 27272 27278 27284 (OptReplay.join certDb 27272 27275 27278 (OptReplay.join certDb 27272 27273 27275 r27272 (OptReplay.join certDb 27273 27274 27275 r27273 r27274)) (OptReplay.join certDb 27275 27276 27278 r27275 (OptReplay.join certDb 27276 27277 27278 r27276 r27277))) (OptReplay.join certDb 27278 27281 27284 (OptReplay.join certDb 27278 27279 27281 r27278 (OptReplay.join certDb 27279 27280 27281 r27279 r27280)) (OptReplay.join certDb 27281 27282 27284 r27281 (OptReplay.join certDb 27282 27283 27284 r27282 r27283)))) (OptReplay.join certDb 27284 27290 27297 (OptReplay.join certDb 27284 27287 27290 (OptReplay.join certDb 27284 27285 27287 r27284 (OptReplay.join certDb 27285 27286 27287 r27285 r27286)) (OptReplay.join certDb 27287 27288 27290 r27287 (OptReplay.join certDb 27288 27289 27290 r27288 r27289))) (OptReplay.join certDb 27290 27293 27297 (OptReplay.join certDb 27290 27291 27293 r27290 (OptReplay.join certDb 27291 27292 27293 r27291 r27292)) (OptReplay.join certDb 27293 27295 27297 (OptReplay.join certDb 27293 27294 27295 r27293 r27294) (OptReplay.join certDb 27295 27296 27297 r27295 r27296))))))) (OptReplay.join certDb 27297 27347 27397 (OptReplay.join certDb 27297 27322 27347 (OptReplay.join certDb 27297 27309 27322 (OptReplay.join certDb 27297 27303 27309 (OptReplay.join certDb 27297 27300 27303 (OptReplay.join certDb 27297 27298 27300 r27297 (OptReplay.join certDb 27298 27299 27300 r27298 r27299)) (OptReplay.join certDb 27300 27301 27303 r27300 (OptReplay.join certDb 27301 27302 27303 r27301 r27302))) (OptReplay.join certDb 27303 27306 27309 (OptReplay.join certDb 27303 27304 27306 r27303 (OptReplay.join certDb 27304 27305 27306 r27304 r27305)) (OptReplay.join certDb 27306 27307 27309 r27306 (OptReplay.join certDb 27307 27308 27309 r27307 r27308)))) (OptReplay.join certDb 27309 27315 27322 (OptReplay.join certDb 27309 27312 27315 (OptReplay.join certDb 27309 27310 27312 r27309 (OptReplay.join certDb 27310 27311 27312 r27310 r27311)) (OptReplay.join certDb 27312 27313 27315 r27312 (OptReplay.join certDb 27313 27314 27315 r27313 r27314))) (OptReplay.join certDb 27315 27318 27322 (OptReplay.join certDb 27315 27316 27318 r27315 (OptReplay.join certDb 27316 27317 27318 r27316 r27317)) (OptReplay.join certDb 27318 27320 27322 (OptReplay.join certDb 27318 27319 27320 r27318 r27319) (OptReplay.join certDb 27320 27321 27322 r27320 r27321))))) (OptReplay.join certDb 27322 27334 27347 (OptReplay.join certDb 27322 27328 27334 (OptReplay.join certDb 27322 27325 27328 (OptReplay.join certDb 27322 27323 27325 r27322 (OptReplay.join certDb 27323 27324 27325 r27323 r27324)) (OptReplay.join certDb 27325 27326 27328 r27325 (OptReplay.join certDb 27326 27327 27328 r27326 r27327))) (OptReplay.join certDb 27328 27331 27334 (OptReplay.join certDb 27328 27329 27331 r27328 (OptReplay.join certDb 27329 27330 27331 r27329 r27330)) (OptReplay.join certDb 27331 27332 27334 r27331 (OptReplay.join certDb 27332 27333 27334 r27332 r27333)))) (OptReplay.join certDb 27334 27340 27347 (OptReplay.join certDb 27334 27337 27340 (OptReplay.join certDb 27334 27335 27337 r27334 (OptReplay.join certDb 27335 27336 27337 r27335 r27336)) (OptReplay.join certDb 27337 27338 27340 r27337 (OptReplay.join certDb 27338 27339 27340 r27338 r27339))) (OptReplay.join certDb 27340 27343 27347 (OptReplay.join certDb 27340 27341 27343 r27340 (OptReplay.join certDb 27341 27342 27343 r27341 r27342)) (OptReplay.join certDb 27343 27345 27347 (OptReplay.join certDb 27343 27344 27345 r27343 r27344) (OptReplay.join certDb 27345 27346 27347 r27345 r27346)))))) (OptReplay.join certDb 27347 27372 27397 (OptReplay.join certDb 27347 27359 27372 (OptReplay.join certDb 27347 27353 27359 (OptReplay.join certDb 27347 27350 27353 (OptReplay.join certDb 27347 27348 27350 r27347 (OptReplay.join certDb 27348 27349 27350 r27348 r27349)) (OptReplay.join certDb 27350 27351 27353 r27350 (OptReplay.join certDb 27351 27352 27353 r27351 r27352))) (OptReplay.join certDb 27353 27356 27359 (OptReplay.join certDb 27353 27354 27356 r27353 (OptReplay.join certDb 27354 27355 27356 r27354 r27355)) (OptReplay.join certDb 27356 27357 27359 r27356 (OptReplay.join certDb 27357 27358 27359 r27357 r27358)))) (OptReplay.join certDb 27359 27365 27372 (OptReplay.join certDb 27359 27362 27365 (OptReplay.join certDb 27359 27360 27362 r27359 (OptReplay.join certDb 27360 27361 27362 r27360 r27361)) (OptReplay.join certDb 27362 27363 27365 r27362 (OptReplay.join certDb 27363 27364 27365 r27363 r27364))) (OptReplay.join certDb 27365 27368 27372 (OptReplay.join certDb 27365 27366 27368 r27365 (OptReplay.join certDb 27366 27367 27368 r27366 r27367)) (OptReplay.join certDb 27368 27370 27372 (OptReplay.join certDb 27368 27369 27370 r27368 r27369) (OptReplay.join certDb 27370 27371 27372 r27370 r27371))))) (OptReplay.join certDb 27372 27384 27397 (OptReplay.join certDb 27372 27378 27384 (OptReplay.join certDb 27372 27375 27378 (OptReplay.join certDb 27372 27373 27375 r27372 (OptReplay.join certDb 27373 27374 27375 r27373 r27374)) (OptReplay.join certDb 27375 27376 27378 r27375 (OptReplay.join certDb 27376 27377 27378 r27376 r27377))) (OptReplay.join certDb 27378 27381 27384 (OptReplay.join certDb 27378 27379 27381 r27378 (OptReplay.join certDb 27379 27380 27381 r27379 r27380)) (OptReplay.join certDb 27381 27382 27384 r27381 (OptReplay.join certDb 27382 27383 27384 r27382 r27383)))) (OptReplay.join certDb 27384 27390 27397 (OptReplay.join certDb 27384 27387 27390 (OptReplay.join certDb 27384 27385 27387 r27384 (OptReplay.join certDb 27385 27386 27387 r27385 r27386)) (OptReplay.join certDb 27387 27388 27390 r27387 (OptReplay.join certDb 27388 27389 27390 r27388 r27389))) (OptReplay.join certDb 27390 27393 27397 (OptReplay.join certDb 27390 27391 27393 r27390 (OptReplay.join certDb 27391 27392 27393 r27391 r27392)) (OptReplay.join certDb 27393 27395 27397 (OptReplay.join certDb 27393 27394 27395 r27393 r27394) (OptReplay.join certDb 27395 27396 27397 r27395 r27396)))))))) (OptReplay.join certDb 27397 27497 27597 (OptReplay.join certDb 27397 27447 27497 (OptReplay.join certDb 27397 27422 27447 (OptReplay.join certDb 27397 27409 27422 (OptReplay.join certDb 27397 27403 27409 (OptReplay.join certDb 27397 27400 27403 (OptReplay.join certDb 27397 27398 27400 r27397 (OptReplay.join certDb 27398 27399 27400 r27398 r27399)) (OptReplay.join certDb 27400 27401 27403 r27400 (OptReplay.join certDb 27401 27402 27403 r27401 r27402))) (OptReplay.join certDb 27403 27406 27409 (OptReplay.join certDb 27403 27404 27406 r27403 (OptReplay.join certDb 27404 27405 27406 r27404 r27405)) (OptReplay.join certDb 27406 27407 27409 r27406 (OptReplay.join certDb 27407 27408 27409 r27407 r27408)))) (OptReplay.join certDb 27409 27415 27422 (OptReplay.join certDb 27409 27412 27415 (OptReplay.join certDb 27409 27410 27412 r27409 (OptReplay.join certDb 27410 27411 27412 r27410 r27411)) (OptReplay.join certDb 27412 27413 27415 r27412 (OptReplay.join certDb 27413 27414 27415 r27413 r27414))) (OptReplay.join certDb 27415 27418 27422 (OptReplay.join certDb 27415 27416 27418 r27415 (OptReplay.join certDb 27416 27417 27418 r27416 r27417)) (OptReplay.join certDb 27418 27420 27422 (OptReplay.join certDb 27418 27419 27420 r27418 r27419) (OptReplay.join certDb 27420 27421 27422 r27420 r27421))))) (OptReplay.join certDb 27422 27434 27447 (OptReplay.join certDb 27422 27428 27434 (OptReplay.join certDb 27422 27425 27428 (OptReplay.join certDb 27422 27423 27425 r27422 (OptReplay.join certDb 27423 27424 27425 r27423 r27424)) (OptReplay.join certDb 27425 27426 27428 r27425 (OptReplay.join certDb 27426 27427 27428 r27426 r27427))) (OptReplay.join certDb 27428 27431 27434 (OptReplay.join certDb 27428 27429 27431 r27428 (OptReplay.join certDb 27429 27430 27431 r27429 r27430)) (OptReplay.join certDb 27431 27432 27434 r27431 (OptReplay.join certDb 27432 27433 27434 r27432 r27433)))) (OptReplay.join certDb 27434 27440 27447 (OptReplay.join certDb 27434 27437 27440 (OptReplay.join certDb 27434 27435 27437 r27434 (OptReplay.join certDb 27435 27436 27437 r27435 r27436)) (OptReplay.join certDb 27437 27438 27440 r27437 (OptReplay.join certDb 27438 27439 27440 r27438 r27439))) (OptReplay.join certDb 27440 27443 27447 (OptReplay.join certDb 27440 27441 27443 r27440 (OptReplay.join certDb 27441 27442 27443 r27441 r27442)) (OptReplay.join certDb 27443 27445 27447 (OptReplay.join certDb 27443 27444 27445 r27443 r27444) (OptReplay.join certDb 27445 27446 27447 r27445 r27446)))))) (OptReplay.join certDb 27447 27472 27497 (OptReplay.join certDb 27447 27459 27472 (OptReplay.join certDb 27447 27453 27459 (OptReplay.join certDb 27447 27450 27453 (OptReplay.join certDb 27447 27448 27450 r27447 (OptReplay.join certDb 27448 27449 27450 r27448 r27449)) (OptReplay.join certDb 27450 27451 27453 r27450 (OptReplay.join certDb 27451 27452 27453 r27451 r27452))) (OptReplay.join certDb 27453 27456 27459 (OptReplay.join certDb 27453 27454 27456 r27453 (OptReplay.join certDb 27454 27455 27456 r27454 r27455)) (OptReplay.join certDb 27456 27457 27459 r27456 (OptReplay.join certDb 27457 27458 27459 r27457 r27458)))) (OptReplay.join certDb 27459 27465 27472 (OptReplay.join certDb 27459 27462 27465 (OptReplay.join certDb 27459 27460 27462 r27459 (OptReplay.join certDb 27460 27461 27462 r27460 r27461)) (OptReplay.join certDb 27462 27463 27465 r27462 (OptReplay.join certDb 27463 27464 27465 r27463 r27464))) (OptReplay.join certDb 27465 27468 27472 (OptReplay.join certDb 27465 27466 27468 r27465 (OptReplay.join certDb 27466 27467 27468 r27466 r27467)) (OptReplay.join certDb 27468 27470 27472 (OptReplay.join certDb 27468 27469 27470 r27468 r27469) (OptReplay.join certDb 27470 27471 27472 r27470 r27471))))) (OptReplay.join certDb 27472 27484 27497 (OptReplay.join certDb 27472 27478 27484 (OptReplay.join certDb 27472 27475 27478 (OptReplay.join certDb 27472 27473 27475 r27472 (OptReplay.join certDb 27473 27474 27475 r27473 r27474)) (OptReplay.join certDb 27475 27476 27478 r27475 (OptReplay.join certDb 27476 27477 27478 r27476 r27477))) (OptReplay.join certDb 27478 27481 27484 (OptReplay.join certDb 27478 27479 27481 r27478 (OptReplay.join certDb 27479 27480 27481 r27479 r27480)) (OptReplay.join certDb 27481 27482 27484 r27481 (OptReplay.join certDb 27482 27483 27484 r27482 r27483)))) (OptReplay.join certDb 27484 27490 27497 (OptReplay.join certDb 27484 27487 27490 (OptReplay.join certDb 27484 27485 27487 r27484 (OptReplay.join certDb 27485 27486 27487 r27485 r27486)) (OptReplay.join certDb 27487 27488 27490 r27487 (OptReplay.join certDb 27488 27489 27490 r27488 r27489))) (OptReplay.join certDb 27490 27493 27497 (OptReplay.join certDb 27490 27491 27493 r27490 (OptReplay.join certDb 27491 27492 27493 r27491 r27492)) (OptReplay.join certDb 27493 27495 27497 (OptReplay.join certDb 27493 27494 27495 r27493 r27494) (OptReplay.join certDb 27495 27496 27497 r27495 r27496))))))) (OptReplay.join certDb 27497 27547 27597 (OptReplay.join certDb 27497 27522 27547 (OptReplay.join certDb 27497 27509 27522 (OptReplay.join certDb 27497 27503 27509 (OptReplay.join certDb 27497 27500 27503 (OptReplay.join certDb 27497 27498 27500 r27497 (OptReplay.join certDb 27498 27499 27500 r27498 r27499)) (OptReplay.join certDb 27500 27501 27503 r27500 (OptReplay.join certDb 27501 27502 27503 r27501 r27502))) (OptReplay.join certDb 27503 27506 27509 (OptReplay.join certDb 27503 27504 27506 r27503 (OptReplay.join certDb 27504 27505 27506 r27504 r27505)) (OptReplay.join certDb 27506 27507 27509 r27506 (OptReplay.join certDb 27507 27508 27509 r27507 r27508)))) (OptReplay.join certDb 27509 27515 27522 (OptReplay.join certDb 27509 27512 27515 (OptReplay.join certDb 27509 27510 27512 r27509 (OptReplay.join certDb 27510 27511 27512 r27510 r27511)) (OptReplay.join certDb 27512 27513 27515 r27512 (OptReplay.join certDb 27513 27514 27515 r27513 r27514))) (OptReplay.join certDb 27515 27518 27522 (OptReplay.join certDb 27515 27516 27518 r27515 (OptReplay.join certDb 27516 27517 27518 r27516 r27517)) (OptReplay.join certDb 27518 27520 27522 (OptReplay.join certDb 27518 27519 27520 r27518 r27519) (OptReplay.join certDb 27520 27521 27522 r27520 r27521))))) (OptReplay.join certDb 27522 27534 27547 (OptReplay.join certDb 27522 27528 27534 (OptReplay.join certDb 27522 27525 27528 (OptReplay.join certDb 27522 27523 27525 r27522 (OptReplay.join certDb 27523 27524 27525 r27523 r27524)) (OptReplay.join certDb 27525 27526 27528 r27525 (OptReplay.join certDb 27526 27527 27528 r27526 r27527))) (OptReplay.join certDb 27528 27531 27534 (OptReplay.join certDb 27528 27529 27531 r27528 (OptReplay.join certDb 27529 27530 27531 r27529 r27530)) (OptReplay.join certDb 27531 27532 27534 r27531 (OptReplay.join certDb 27532 27533 27534 r27532 r27533)))) (OptReplay.join certDb 27534 27540 27547 (OptReplay.join certDb 27534 27537 27540 (OptReplay.join certDb 27534 27535 27537 r27534 (OptReplay.join certDb 27535 27536 27537 r27535 r27536)) (OptReplay.join certDb 27537 27538 27540 r27537 (OptReplay.join certDb 27538 27539 27540 r27538 r27539))) (OptReplay.join certDb 27540 27543 27547 (OptReplay.join certDb 27540 27541 27543 r27540 (OptReplay.join certDb 27541 27542 27543 r27541 r27542)) (OptReplay.join certDb 27543 27545 27547 (OptReplay.join certDb 27543 27544 27545 r27543 r27544) (OptReplay.join certDb 27545 27546 27547 r27545 r27546)))))) (OptReplay.join certDb 27547 27572 27597 (OptReplay.join certDb 27547 27559 27572 (OptReplay.join certDb 27547 27553 27559 (OptReplay.join certDb 27547 27550 27553 (OptReplay.join certDb 27547 27548 27550 r27547 (OptReplay.join certDb 27548 27549 27550 r27548 r27549)) (OptReplay.join certDb 27550 27551 27553 r27550 (OptReplay.join certDb 27551 27552 27553 r27551 r27552))) (OptReplay.join certDb 27553 27556 27559 (OptReplay.join certDb 27553 27554 27556 r27553 (OptReplay.join certDb 27554 27555 27556 r27554 r27555)) (OptReplay.join certDb 27556 27557 27559 r27556 (OptReplay.join certDb 27557 27558 27559 r27557 r27558)))) (OptReplay.join certDb 27559 27565 27572 (OptReplay.join certDb 27559 27562 27565 (OptReplay.join certDb 27559 27560 27562 r27559 (OptReplay.join certDb 27560 27561 27562 r27560 r27561)) (OptReplay.join certDb 27562 27563 27565 r27562 (OptReplay.join certDb 27563 27564 27565 r27563 r27564))) (OptReplay.join certDb 27565 27568 27572 (OptReplay.join certDb 27565 27566 27568 r27565 (OptReplay.join certDb 27566 27567 27568 r27566 r27567)) (OptReplay.join certDb 27568 27570 27572 (OptReplay.join certDb 27568 27569 27570 r27568 r27569) (OptReplay.join certDb 27570 27571 27572 r27570 r27571))))) (OptReplay.join certDb 27572 27584 27597 (OptReplay.join certDb 27572 27578 27584 (OptReplay.join certDb 27572 27575 27578 (OptReplay.join certDb 27572 27573 27575 r27572 (OptReplay.join certDb 27573 27574 27575 r27573 r27574)) (OptReplay.join certDb 27575 27576 27578 r27575 (OptReplay.join certDb 27576 27577 27578 r27576 r27577))) (OptReplay.join certDb 27578 27581 27584 (OptReplay.join certDb 27578 27579 27581 r27578 (OptReplay.join certDb 27579 27580 27581 r27579 r27580)) (OptReplay.join certDb 27581 27582 27584 r27581 (OptReplay.join certDb 27582 27583 27584 r27582 r27583)))) (OptReplay.join certDb 27584 27590 27597 (OptReplay.join certDb 27584 27587 27590 (OptReplay.join certDb 27584 27585 27587 r27584 (OptReplay.join certDb 27585 27586 27587 r27585 r27586)) (OptReplay.join certDb 27587 27588 27590 r27587 (OptReplay.join certDb 27588 27589 27590 r27588 r27589))) (OptReplay.join certDb 27590 27593 27597 (OptReplay.join certDb 27590 27591 27593 r27590 (OptReplay.join certDb 27591 27592 27593 r27591 r27592)) (OptReplay.join certDb 27593 27595 27597 (OptReplay.join certDb 27593 27594 27595 r27593 r27594) (OptReplay.join certDb 27595 27596 27597 r27595 r27596))))))))))))

example : OptReplay.Span certDb 24397 27597 := @solution

#print axioms solution
