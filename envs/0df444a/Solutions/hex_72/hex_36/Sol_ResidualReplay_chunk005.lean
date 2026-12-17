-- Prove2me | solution 1 for ResidualReplay.chunk005
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:57:54.011227+00:00
-- url     : https://prove2.me/submissions/80c565c3-c8a1-474b-aafe-b254c1649a73

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r36877 : OptReplay.Span certDb 36877 36878 :=
  OptReplay.advanceRup certDb 36877 [(35209,153), (36876,137), (7362,200), (967,209), (5502,249), (7421,512)] (by decide +kernel)
private theorem r36878 : OptReplay.Span certDb 36878 36879 :=
  OptReplay.advanceRup certDb 36878 [(36877,240), (35207,512)] (by decide +kernel)
private theorem r36879 : OptReplay.Span certDb 36879 36880 :=
  OptReplay.advanceRup certDb 36879 [(7376,408), (14024,392), (369,512)] (by decide +kernel)
private theorem r36880 : OptReplay.Span certDb 36880 36881 :=
  OptReplay.advanceRup certDb 36880 [(868,237), (981,141), (6169,149), (7365,512)] (by decide +kernel)
private theorem r36881 : OptReplay.Span certDb 36881 36882 :=
  OptReplay.advanceRup certDb 36881 [(241,473), (931,221), (991,149), (7369,400), (369,393), (370,385), (3093,425), (2951,465), (14024,140), (7390,172), (6122,213), (1027,133), (14004,512)] (by decide +kernel)
private theorem r36882 : OptReplay.Span certDb 36882 36883 :=
  OptReplay.advanceRup certDb 36882 [(7415,456), (36881,197), (7408,448), (1726,505), (3077,401), (7442,252), (7369,148), (782,237), (5443,229), (7413,512)] (by decide +kernel)
private theorem r36883 : OptReplay.Span certDb 36883 36884 :=
  OptReplay.advanceRup certDb 36883 [(3067,441), (1726,505), (24291,496), (19275,385), (3077,401), (7442,252), (23591,489), (7369,148), (14054,236), (783,173), (5427,181), (5420,213), (7396,512)] (by decide +kernel)
private theorem r36884 : OptReplay.Span certDb 36884 36885 :=
  OptReplay.advanceRup certDb 36884 [(241,473), (23626,441), (3092,417), (7551,512)] (by decide +kernel)
private theorem r36885 : OptReplay.Span certDb 36885 36886 :=
  OptReplay.advanceRup certDb 36885 [(872,237), (5471,253), (7442,504), (68,441), (1656,489), (14054,512)] (by decide +kernel)
private theorem r36886 : OptReplay.Span certDb 36886 36887 :=
  OptReplay.advanceRup certDb 36886 [(7415,456), (241,473), (36882,189), (36883,449), (7408,196), (36884,425), (7390,172), (36885,149), (7369,400), (369,393), (2444,489), (23348,416), (3084,441), (14054,236), (875,141), (5855,221), (14024,512)] (by decide +kernel)
private theorem r36887 : OptReplay.Span certDb 36887 36888 :=
  OptReplay.advanceRup certDb 36887 [(7551,416), (14024,392), (2978,465), (27380,385), (14004,512)] (by decide +kernel)
private theorem r36888 : OptReplay.Span certDb 36888 36889 :=
  OptReplay.advanceRup certDb 36888 [(7408,196), (783,253), (875,141), (5865,213), (5855,221), (7442,504), (35004,244), (8562,133), (36887,472), (62,465), (35702,385), (14004,512)] (by decide +kernel)
private theorem r36889 : OptReplay.Span certDb 36889 36890 :=
  OptReplay.advanceRup certDb 36889 [(1025,165), (1027,133), (14004,212), (962,181), (5972,229), (8569,245), (7386,512)] (by decide +kernel)
private theorem r36890 : OptReplay.Span certDb 36890 36891 :=
  OptReplay.advanceRup certDb 36890 [(7408,196), (36888,237), (14054,488), (163,393), (2429,465), (2423,473), (2446,385), (36889,141), (7365,244), (14024,220), (832,213), (35016,133), (14004,512)] (by decide +kernel)
private theorem r36891 : OptReplay.Span certDb 36891 36892 :=
  OptReplay.advanceRup certDb 36891 [(7408,196), (36890,148), (960,213), (872,237), (993,133), (1037,141), (6069,221), (14054,488), (36887,472), (2423,512)] (by decide +kernel)
private theorem r36892 : OptReplay.Span certDb 36892 36893 :=
  OptReplay.advanceRup certDb 36892 [(7408,196), (7376,156), (36891,401), (7369,148), (7546,432), (872,237), (5473,253), (275,465), (14054,488), (7442,504), (7527,384), (34995,512)] (by decide +kernel)
private theorem r36893 : OptReplay.Span certDb 36893 36894 :=
  OptReplay.advanceRup certDb 36893 [(7369,148), (1037,141), (5473,253), (6069,221), (7442,504), (23597,417), (1729,393), (19480,473), (14024,512)] (by decide +kernel)
private theorem r36894 : OptReplay.Span certDb 36894 36895 :=
  OptReplay.advanceRup certDb 36894 [(2948,465), (1025,165), (36889,384), (23741,505), (7442,252), (5439,229), (5474,181), (8516,245), (7386,512)] (by decide +kernel)
private theorem r36895 : OptReplay.Span certDb 36895 36896 :=
  OptReplay.advanceRup certDb 36895 [(7408,196), (7376,156), (36892,440), (36893,400), (3086,393), (2827,473), (2948,465), (36894,141), (14024,220), (35016,133), (5449,253), (927,213), (14004,384), (7442,504), (23741,512)] (by decide +kernel)
private theorem r36896 : OptReplay.Span certDb 36896 36897 :=
  OptReplay.advanceRup certDb 36896 [(295,433), (35952,212), (5424,253), (867,229), (5856,221), (5642,245), (7442,504), (32959,164), (34736,393), (1696,473), (8611,141), (14024,512)] (by decide +kernel)
private theorem r36897 : OptReplay.Span certDb 36897 36898 :=
  OptReplay.advanceRup certDb 36897 [(7376,156), (7408,196), (36895,173), (7390,424), (162,489), (36896,237), (14054,440), (36893,400), (3083,512)] (by decide +kernel)
private theorem r36898 : OptReplay.Span certDb 36898 36899 :=
  OptReplay.advanceRup certDb 36898 [(960,213), (993,133), (14004,512)] (by decide +kernel)
private theorem r36899 : OptReplay.Span certDb 36899 36900 :=
  OptReplay.advanceRup certDb 36899 [(35902,504), (1725,425), (7390,172), (24979,473), (7376,156), (3079,393), (32649,489), (14054,236), (875,141), (5858,221), (14024,512)] (by decide +kernel)
private theorem r36900 : OptReplay.Span certDb 36900 36901 :=
  OptReplay.advanceRup certDb 36900 [(36897,448), (24984,465), (7376,156), (19275,385), (35902,504), (1725,425), (7390,172), (36899,401), (7369,148), (1038,133), (6131,213), (14004,512)] (by decide +kernel)
private theorem r36901 : OptReplay.Span certDb 36901 36902 :=
  OptReplay.advanceRup certDb 36901 [(7376,156), (36897,448), (36900,440), (312,401), (3068,393), (3066,425), (7369,148), (23528,505), (7390,172), (5478,253), (7442,512)] (by decide +kernel)
private theorem r36902 : OptReplay.Span certDb 36902 36903 :=
  OptReplay.advanceRup certDb 36902 [(1009,149), (7369,400), (934,221), (7415,456), (24984,465), (24979,473), (26481,385), (3073,425), (3079,393), (7390,172), (14024,140), (873,237), (5988,229), (36889,197), (7413,512)] (by decide +kernel)
private theorem r36903 : OptReplay.Span certDb 36903 36904 :=
  OptReplay.advanceRup certDb 36903 [(62,465), (35702,385), (14004,512)] (by decide +kernel)
private theorem r36904 : OptReplay.Span certDb 36904 36905 :=
  OptReplay.advanceRup certDb 36904 [(31451,461), (7415,456), (35687,405), (350,429), (2587,413), (1472,509), (182,453), (36886,409), (7376,156), (36901,188), (934,221), (1009,149), (1006,181), (792,253), (7369,400), (7442,504), (36902,449), (7408,196), (990,165), (6123,213), (5985,229), (36353,172), (7386,244), (35014,133), (8573,141), (36903,473), (36887,440), (14024,392), (3086,512)] (by decide +kernel)
private theorem r36905 : OptReplay.Span certDb 36905 36906 :=
  OptReplay.advanceRup certDb 36905 [(791,253), (931,221), (5984,229), (7366,140), (7355,132), (1027,512)] (by decide +kernel)
private theorem r36906 : OptReplay.Span certDb 36906 36907 :=
  OptReplay.advanceRup certDb 36906 [(5471,173), (5440,229), (7390,424), (7430,480), (2650,512)] (by decide +kernel)
private theorem r36907 : OptReplay.Span certDb 36907 36908 :=
  OptReplay.advanceRup certDb 36907 [(2440,489), (3067,449), (14071,512)] (by decide +kernel)
private theorem r36908 : OptReplay.Span certDb 36908 36909 :=
  OptReplay.advanceRup certDb 36908 [(198,481), (3077,449), (2444,489), (3093,425), (7430,228), (7390,172), (5984,197), (873,237), (14071,512)] (by decide +kernel)
private theorem r36909 : OptReplay.Span certDb 36909 36910 :=
  OptReplay.advanceRup certDb 36909 [(7415,456), (7413,228), (14071,448), (5988,173), (3073,425), (7390,512)] (by decide +kernel)
private theorem r36910 : OptReplay.Span certDb 36910 36911 :=
  OptReplay.advanceRup certDb 36910 [(5985,229), (6123,213), (7430,480), (7419,464), (2640,512)] (by decide +kernel)
private theorem r36911 : OptReplay.Span certDb 36911 36912 :=
  OptReplay.advanceRup certDb 36911 [(7415,456), (7413,228), (36909,488), (5988,173), (162,425), (7390,512)] (by decide +kernel)
private theorem r36912 : OptReplay.Span certDb 36912 36913 :=
  OptReplay.advanceRup certDb 36912 [(7415,456), (36908,409), (7376,156), (934,221), (1006,181), (792,253), (36910,197), (36911,236), (5652,245), (873,173), (5839,229), (35020,212), (7390,424), (7430,480), (7386,164), (8613,133), (1681,505), (34896,385), (14006,512)] (by decide +kernel)
private theorem r36913 : OptReplay.Span certDb 36913 36914 :=
  OptReplay.advanceRup certDb 36913 [(35908,477), (7543,512)] (by decide +kernel)
private theorem r36914 : OptReplay.Span certDb 36914 36915 :=
  OptReplay.advanceRup certDb 36914 [(3068,449), (163,489), (3085,417), (24271,409), (14030,432), (275,465), (25784,512)] (by decide +kernel)
private theorem r36915 : OptReplay.Span certDb 36915 36916 :=
  OptReplay.advanceRup certDb 36915 [(936,221), (784,253), (867,237), (36811,213), (7397,172), (36839,245), (7424,512)] (by decide +kernel)
private theorem r36916 : OptReplay.Span certDb 36916 36917 :=
  OptReplay.advanceRup certDb 36916 [(36425,389), (36867,468), (36869,412), (20273,492), (1436,512)] (by decide +kernel)
private theorem r36917 : OptReplay.Span certDb 36917 36918 :=
  OptReplay.advanceRup certDb 36917 [(936,221), (5848,237), (36915,197), (7397,172), (7387,164), (5992,512)] (by decide +kernel)
private theorem r36918 : OptReplay.Span certDb 36918 36919 :=
  OptReplay.advanceRup certDb 36918 [(3085,417), (24271,409), (2650,481), (31708,496), (2153,512)] (by decide +kernel)
private theorem r36919 : OptReplay.Span certDb 36919 36920 :=
  OptReplay.advanceRup certDb 36919 [(1145,95), (1168,55), (1169,47), (6724,111), (6297,127), (7067,39), (7068,31), (1255,222), (35311,167), (1240,512)] (by decide +kernel)
private theorem r36920 : OptReplay.Span certDb 36920 36921 :=
  OptReplay.advanceRup certDb 36920 [(36919,87), (1252,214), (36829,512)] (by decide +kernel)
private theorem r36921 : OptReplay.Span certDb 36921 36922 :=
  OptReplay.advanceRup certDb 36921 [(36920,22), (35813,87), (6879,103), (6986,95), (1114,111), (1252,214), (1258,230), (1255,222), (1261,238), (5776,512)] (by decide +kernel)
private theorem r36922 : OptReplay.Span certDb 36922 36923 :=
  OptReplay.advanceRup certDb 36922 [(1255,222), (33310,247), (6029,151), (923,159), (35984,512)] (by decide +kernel)
private theorem r36923 : OptReplay.Span certDb 36923 36924 :=
  OptReplay.advanceRup certDb 36923 [(1252,214), (915,223), (1255,94), (36835,191), (5940,231), (5809,239), (1246,62), (1258,102), (1261,110), (19402,15), (23547,512)] (by decide +kernel)
private theorem r36924 : OptReplay.Span certDb 36924 36925 :=
  OptReplay.advanceRup certDb 36924 [(35813,79), (35467,111), (27462,55), (36785,95), (7086,47), (1261,238), (33569,512)] (by decide +kernel)
private theorem r36925 : OptReplay.Span certDb 36925 36926 :=
  OptReplay.advanceRup certDb 36925 [(35770,46), (6970,512)] (by decide +kernel)
private theorem r36926 : OptReplay.Span certDb 36926 36927 :=
  OptReplay.advanceRup certDb 36926 [(163,489), (7559,424), (295,433), (27480,496), (358,385), (20185,449), (125,401), (27311,512)] (by decide +kernel)
private theorem r36927 : OptReplay.Span certDb 36927 36928 :=
  OptReplay.advanceRup certDb 36927 [(784,253), (36917,512)] (by decide +kernel)
private theorem r36928 : OptReplay.Span certDb 36928 36929 :=
  OptReplay.advanceRup certDb 36928 [(6125,181), (8569,245), (6126,165), (7386,512)] (by decide +kernel)
private theorem r36929 : OptReplay.Span certDb 36929 36930 :=
  OptReplay.advanceRup certDb 36929 [(2321,493), (3169,405), (7542,500), (36843,512)] (by decide +kernel)
private theorem r36930 : OptReplay.Span certDb 36930 36931 :=
  OptReplay.advanceRup certDb 36930 [(902,165), (5960,221), (36811,197), (7387,512)] (by decide +kernel)
private theorem r36931 : OptReplay.Span certDb 36931 36932 :=
  OptReplay.advanceRup certDb 36931 [(962,181), (960,149), (7374,512)] (by decide +kernel)
private theorem r36932 : OptReplay.Span certDb 36932 36933 :=
  OptReplay.advanceRup certDb 36932 [(35793,127), (35813,23), (1168,55), (1169,47), (1234,150), (7288,30), (7309,110), (36835,207), (33360,247), (6485,119), (1264,512)] (by decide +kernel)
private theorem r36933 : OptReplay.Span certDb 36933 36934 :=
  OptReplay.advanceRup certDb 36933 [(1246,190), (36932,79), (1249,206), (36835,151), (1234,22), (1087,119), (35088,247), (1264,512)] (by decide +kernel)
private theorem r36934 : OptReplay.Span certDb 36934 36935 :=
  OptReplay.advanceRup certDb 36934 [(1249,206), (36925,95), (1255,222), (918,159), (1237,30), (6543,119), (34111,55), (7085,47), (1264,246), (35279,103), (33163,512)] (by decide +kernel)
private theorem r36935 : OptReplay.Span certDb 36935 36936 :=
  OptReplay.advanceRup certDb 36935 [(36933,62), (36934,78), (1145,95), (35813,23), (6724,111), (7067,39), (1255,222), (1234,150), (1261,238), (1240,166), (5806,512)] (by decide +kernel)
private theorem r36936 : OptReplay.Span certDb 36936 36937 :=
  OptReplay.advanceRup certDb 36936 [(6879,103), (6986,95), (1114,111), (1258,230), (1255,222), (1261,238), (5776,512)] (by decide +kernel)
private theorem r36937 : OptReplay.Span certDb 36937 36938 :=
  OptReplay.advanceRup certDb 36937 [(7355,132), (964,213), (6558,31), (6552,71), (1237,158), (35120,167), (923,223), (32800,512)] (by decide +kernel)
private theorem r36938 : OptReplay.Span certDb 36938 36939 :=
  OptReplay.advanceRup certDb 36938 [(7355,132), (964,213), (1252,214), (5639,245), (36937,119), (1264,246), (7330,126), (32454,70), (5618,159), (24109,38), (7208,31), (1237,512)] (by decide +kernel)
private theorem r36939 : OptReplay.Span certDb 36939 36940 :=
  OptReplay.advanceRup certDb 36939 [(1246,190), (7355,132), (964,213), (1252,214), (5879,149), (6066,197), (5639,245), (1027,141), (35044,95), (36938,23), (1234,150), (35043,70), (6029,223), (822,247), (8904,126), (1264,118), (6210,512)] (by decide +kernel)
private theorem r36940 : OptReplay.Span certDb 36940 36941 :=
  OptReplay.advanceRup certDb 36940 [(7355,132), (964,213), (1252,214), (5879,149), (1027,141), (7366,220), (5857,165), (1246,190), (36939,79), (1249,206), (6103,151), (6101,167), (1234,22), (1240,38), (35810,512)] (by decide +kernel)
private theorem r36941 : OptReplay.Span certDb 36941 36942 :=
  OptReplay.advanceRup certDb 36941 [(1252,214), (915,223), (35810,39), (1240,166), (19062,127), (5611,247), (8904,512)] (by decide +kernel)
private theorem r36942 : OptReplay.Span certDb 36942 36943 :=
  OptReplay.advanceRup certDb 36942 [(1252,214), (1249,206), (36941,23), (1234,150), (6103,191), (6104,159), (34996,54), (1237,30), (34111,512)] (by decide +kernel)
private theorem r36943 : OptReplay.Span certDb 36943 36944 :=
  OptReplay.advanceRup certDb 36943 [(1252,214), (822,247), (5940,231), (32964,126), (1258,102), (1046,512)] (by decide +kernel)
private theorem r36944 : OptReplay.Span certDb 36944 36945 :=
  OptReplay.advanceRup certDb 36944 [(1046,103), (6213,31), (1258,230), (1237,158), (5946,512)] (by decide +kernel)
private theorem r36945 : OptReplay.Span certDb 36945 36946 :=
  OptReplay.advanceRup certDb 36945 [(1252,214), (822,247), (1264,118), (36944,127), (8904,222), (6035,167), (5796,239), (1240,38), (36589,512)] (by decide +kernel)
private theorem r36946 : OptReplay.Span certDb 36946 36947 :=
  OptReplay.advanceRup certDb 36946 [(5879,149), (7355,132), (1027,141), (7366,220), (5857,165), (5639,245), (964,213), (1252,214), (36940,62), (36942,78), (36945,151), (1234,22), (6879,103), (1258,230), (35145,39), (24109,127), (24439,31), (34156,159), (1237,512)] (by decide +kernel)
private theorem r36947 : OptReplay.Span certDb 36947 36948 :=
  OptReplay.advanceRup certDb 36947 [(35813,79), (1087,119), (36784,39), (1249,206), (1264,246), (1240,166), (35641,174), (5623,512)] (by decide +kernel)
private theorem r36948 : OptReplay.Span certDb 36948 36949 :=
  OptReplay.advanceRup certDb 36948 [(5632,191), (35914,63), (1246,512)] (by decide +kernel)
private theorem r36949 : OptReplay.Span certDb 36949 36950 :=
  OptReplay.advanceRup certDb 36949 [(1048,127), (1086,55), (1246,190), (7288,30), (32738,111), (7309,46), (35122,512)] (by decide +kernel)
private theorem r36950 : OptReplay.Span certDb 36950 36951 :=
  OptReplay.advanceRup certDb 36950 [(1234,150), (1240,166), (36948,247), (1264,118), (34619,95), (1086,55), (1048,127), (36949,62), (6480,111), (6543,31), (6538,71), (6541,47), (7321,102), (36682,512)] (by decide +kernel)
private theorem r36951 : OptReplay.Span certDb 36951 36952 :=
  OptReplay.advanceRup certDb 36951 [(1264,118), (6542,63), (1086,55), (1048,127), (1246,190), (7288,30), (36604,255), (6038,223), (35149,512)] (by decide +kernel)
private theorem r36952 : OptReplay.Span certDb 36952 36953 :=
  OptReplay.advanceRup certDb 36952 [(36947,23), (1234,150), (1249,206), (36950,38), (36951,246), (5589,231), (5626,159), (1258,102), (1237,30), (35110,111), (30186,512)] (by decide +kernel)
private theorem r36953 : OptReplay.Span certDb 36953 36954 :=
  OptReplay.advanceRup certDb 36953 [(1167,71), (6535,119), (7067,63), (1264,246), (23989,512)] (by decide +kernel)
private theorem r36954 : OptReplay.Span certDb 36954 36955 :=
  OptReplay.advanceRup certDb 36954 [(7374,148), (7396,212), (5435,253), (5836,237), (7397,512)] (by decide +kernel)
private theorem r36955 : OptReplay.Span certDb 36955 36956 :=
  OptReplay.advanceRup certDb 36955 [(27415,427), (27317,451), (1236,410), (32586,395), (28552,490), (27421,418), (32756,107), (1095,51), (18151,483), (8900,458), (19967,403), (2927,443), (25092,512)] (by decide +kernel)
private theorem r36956 : OptReplay.Span certDb 36956 36957 :=
  OptReplay.advanceRup certDb 36956 [(1236,410), (27421,418), (32391,98), (36955,115), (1263,498), (34965,459), (26063,50), (2001,483), (32136,512)] (by decide +kernel)
private theorem r36957 : OptReplay.Span certDb 36957 36958 :=
  OptReplay.advanceRup certDb 36957 [(1251,466), (27415,427), (1242,42), (1236,410), (32712,35), (35160,59), (7298,90), (36956,19), (7269,2), (1221,11), (1076,123), (32117,115), (1263,498), (32119,99), (2001,483), (1257,512)] (by decide +kernel)
private theorem r36958 : OptReplay.Span certDb 36958 36959 :=
  OptReplay.advanceRup certDb 36958 [(1189,51), (18151,483), (26063,499), (1257,98), (1263,114), (27424,90), (32485,512)] (by decide +kernel)
private theorem r36959 : OptReplay.Span certDb 36959 36960 :=
  OptReplay.advanceRup certDb 36959 [(27817,123), (32117,3), (7270,98), (1118,107), (36315,512)] (by decide +kernel)
private theorem r36960 : OptReplay.Span certDb 36960 36961 :=
  OptReplay.advanceRup certDb 36960 [(36959,91), (27424,99), (21524,512)] (by decide +kernel)
private theorem r36961 : OptReplay.Span certDb 36961 36962 :=
  OptReplay.advanceRup certDb 36961 [(1236,410), (324,437), (1411,501), (1251,466), (27415,427), (27421,418), (27317,451), (1242,42), (32586,395), (28552,490), (36958,75), (32712,35), (36957,66), (35160,59), (36960,115), (1263,498), (26063,50), (2001,483), (23165,90), (6918,99), (1257,512)] (by decide +kernel)
private theorem r36962 : OptReplay.Span certDb 36962 36963 :=
  OptReplay.advanceRup certDb 36962 [(1157,91), (28439,11), (7280,74), (27812,114), (26022,512)] (by decide +kernel)
private theorem r36963 : OptReplay.Span certDb 36963 36964 :=
  OptReplay.advanceRup certDb 36963 [(26022,115), (27883,91), (1177,51), (1263,498), (1254,474), (22983,512)] (by decide +kernel)
private theorem r36964 : OptReplay.Span certDb 36964 36965 :=
  OptReplay.advanceRup certDb 36964 [(7280,10), (25305,106), (22983,50), (35069,512)] (by decide +kernel)
private theorem r36965 : OptReplay.Span certDb 36965 36966 :=
  OptReplay.advanceRup certDb 36965 [(1236,410), (1254,474), (7280,10), (36964,499), (27344,451), (1263,114), (34818,466), (35165,483), (35067,107), (34747,459), (8900,512)] (by decide +kernel)
private theorem r36966 : OptReplay.Span certDb 36966 36967 :=
  OptReplay.advanceRup certDb 36966 [(1101,19), (1100,51), (7287,512)] (by decide +kernel)
private theorem r36967 : OptReplay.Span certDb 36967 36968 :=
  OptReplay.advanceRup certDb 36967 [(324,437), (1411,501), (1236,410), (36961,82), (36962,67), (36963,75), (36965,90), (27746,59), (35791,123), (36966,115), (31654,443), (1263,498), (31628,106), (25255,395), (35819,99), (1257,482), (28486,451), (28547,512)] (by decide +kernel)
private theorem r36968 : OptReplay.Span certDb 36968 36969 :=
  OptReplay.advanceRup certDb 36968 [(27746,59), (1157,67), (23542,99), (20120,115), (1257,482), (1263,498), (102,419), (24204,512)] (by decide +kernel)
private theorem r36969 : OptReplay.Span certDb 36969 36970 :=
  OptReplay.advanceRup certDb 36969 [(1254,474), (1263,498), (27812,10), (25186,426), (103,467), (27828,491), (1192,75), (28458,67), (1227,19), (2015,459), (1260,106), (34942,43), (21394,50), (35069,512)] (by decide +kernel)
private theorem r36970 : OptReplay.Span certDb 36970 36971 :=
  OptReplay.advanceRup certDb 36970 [(36968,91), (1254,474), (36969,114), (1101,19), (25944,43), (21306,59), (26022,75), (1063,123), (1100,51), (6656,11), (18102,99), (1242,426), (17176,458), (31529,512)] (by decide +kernel)
private theorem r36971 : OptReplay.Span certDb 36971 36972 :=
  OptReplay.advanceRup certDb 36971 [(822,215), (814,239), (5633,175), (1252,86), (1261,110), (1243,46), (22803,512)] (by decide +kernel)
private theorem r36972 : OptReplay.Span certDb 36972 36973 :=
  OptReplay.advanceRup certDb 36972 [(5602,223), (5626,159), (5624,175), (1255,94), (1237,30), (1243,46), (6977,512)] (by decide +kernel)
private theorem r36973 : OptReplay.Span certDb 36973 36974 :=
  OptReplay.advanceRup certDb 36973 [(35810,78), (6522,95), (6567,63), (1079,111), (1255,222), (1246,190), (1261,238), (5794,512)] (by decide +kernel)
private theorem r36974 : OptReplay.Span certDb 36974 36975 :=
  OptReplay.advanceRup certDb 36974 [(36973,119), (1264,246), (36354,111), (818,223), (1261,238), (1255,94), (5568,191), (1152,63), (1246,512)] (by decide +kernel)
private theorem r36975 : OptReplay.Span certDb 36975 36976 :=
  OptReplay.advanceRup certDb 36975 [(818,223), (5611,207), (5617,191), (1255,94), (1249,78), (1246,62), (6986,512)] (by decide +kernel)
private theorem r36976 : OptReplay.Span certDb 36976 36977 :=
  OptReplay.advanceRup certDb 36976 [(7374,180), (36930,213), (5444,253), (830,245), (7424,220), (7365,140), (36413,512)] (by decide +kernel)
private theorem r36977 : OptReplay.Span certDb 36977 36978 :=
  OptReplay.advanceRup certDb 36977 [(36422,405), (36424,512)] (by decide +kernel)
private theorem r36978 : OptReplay.Span certDb 36978 36979 :=
  OptReplay.advanceRup certDb 36978 [(1240,166), (35309,183), (36947,87), (1264,118), (1079,111), (1089,55), (19068,127), (1261,238), (32964,207), (33967,231), (1249,78), (16471,102), (6507,512)] (by decide +kernel)
private theorem r36979 : OptReplay.Span certDb 36979 36980 :=
  OptReplay.advanceRup certDb 36979 [(36947,87), (1252,214), (36976,148), (1240,166), (36978,246), (822,151), (818,223), (5611,207), (825,143), (5617,191), (1249,78), (1246,62), (36033,95), (24102,55), (24109,127), (24439,31), (7153,15), (34343,512)] (by decide +kernel)
private theorem r36980 : OptReplay.Span certDb 36980 36981 :=
  OptReplay.advanceRup certDb 36980 [(822,151), (1237,158), (5618,191), (1246,62), (34208,54), (1201,512)] (by decide +kernel)
private theorem r36981 : OptReplay.Span certDb 36981 36982 :=
  OptReplay.advanceRup certDb 36981 [(35810,78), (34843,7), (36976,148), (36980,30), (34823,111), (20453,63), (7160,47), (24439,126), (6576,119), (7144,71), (1052,103), (35089,206), (32453,512)] (by decide +kernel)
private theorem r36982 : OptReplay.Span certDb 36982 36983 :=
  OptReplay.advanceRup certDb 36982 [(36976,148), (32943,220), (36947,87), (1252,214), (36979,38), (36981,247), (1264,118), (6567,63), (1079,111), (6562,71), (1246,190), (1261,238), (35045,207), (5794,223), (22860,512)] (by decide +kernel)
private theorem r36983 : OptReplay.Span certDb 36983 36984 :=
  OptReplay.advanceRup certDb 36983 [(1090,15), (1088,55), (1249,78), (6535,87), (6484,111), (6557,31), (6551,71), (32079,127), (35056,512)] (by decide +kernel)
private theorem r36984 : OptReplay.Span certDb 36984 36985 :=
  OptReplay.advanceRup certDb 36984 [(1088,55), (6220,63), (6229,31), (7288,512)] (by decide +kernel)
private theorem r36985 : OptReplay.Span certDb 36985 36986 :=
  OptReplay.advanceRup certDb 36985 [(1264,118), (1088,55), (36983,206), (36984,127), (32964,86), (36951,151), (6535,79), (6542,63), (6539,71), (36048,175), (35045,215), (8894,512)] (by decide +kernel)
private theorem r36986 : OptReplay.Span certDb 36986 36987 :=
  OptReplay.advanceRup certDb 36986 [(34627,7), (36429,95), (1088,55), (1090,15), (36984,127), (6535,79), (6542,63), (6539,71), (6544,47), (35947,103), (36482,512)] (by decide +kernel)
private theorem r36987 : OptReplay.Span certDb 36987 36988 :=
  OptReplay.advanceRup certDb 36987 [(36429,95), (34627,7), (36986,119), (36472,63), (1246,190), (35793,127), (33443,30), (36479,110), (33609,103), (36478,78), (7070,15), (1169,47), (1167,71), (33365,512)] (by decide +kernel)
private theorem r36988 : OptReplay.Span certDb 36988 36989 :=
  OptReplay.advanceRup certDb 36988 [(1027,141), (36976,148), (32943,220), (36987,87), (1252,214), (36980,30), (5566,239), (34823,111), (1261,512)] (by decide +kernel)
private theorem r36989 : OptReplay.Span certDb 36989 36990 :=
  OptReplay.advanceRup certDb 36989 [(36982,23), (36985,246), (36988,207), (1249,78), (36983,119), (35856,86), (7067,63), (1167,71), (33359,512)] (by decide +kernel)
private theorem r36990 : OptReplay.Span certDb 36990 36991 :=
  OptReplay.advanceRup certDb 36990 [(819,223), (825,143), (32943,220), (1249,78), (7368,158), (1145,95), (1168,55), (1167,71), (5634,151), (5631,191), (32980,110), (34208,30), (32462,512)] (by decide +kernel)
private theorem r36991 : OptReplay.Span certDb 36991 36992 :=
  OptReplay.advanceRup certDb 36991 [(36990,206), (5625,159), (5571,239), (1237,30), (1261,110), (20164,95), (29251,55), (25625,78), (32787,118), (6478,512)] (by decide +kernel)
private theorem r36992 : OptReplay.Span certDb 36992 36993 :=
  OptReplay.advanceRup certDb 36992 [(33605,127), (6735,111), (7134,71), (7149,47), (34073,512)] (by decide +kernel)
private theorem r36993 : OptReplay.Span certDb 36993 36994 :=
  OptReplay.advanceRup certDb 36993 [(36976,148), (32943,220), (817,231), (36991,87), (1252,214), (822,151), (762,255), (5611,207), (5617,191), (5619,175), (1249,78), (1246,62), (7399,238), (36992,31), (8886,54), (1185,47), (6733,111), (6315,127), (16477,512)] (by decide +kernel)
private theorem r36994 : OptReplay.Span certDb 36994 36995 :=
  OptReplay.advanceRup certDb 36994 [(1261,238), (1237,158), (35056,70), (34074,151), (6559,55), (8886,512)] (by decide +kernel)
private theorem r36995 : OptReplay.Span certDb 36995 36996 :=
  OptReplay.advanceRup certDb 36995 [(1237,158), (36994,126), (6211,55), (23560,71), (34208,150), (33253,512)] (by decide +kernel)
private theorem r36996 : OptReplay.Span certDb 36996 36997 :=
  OptReplay.advanceRup certDb 36996 [(1237,158), (1261,238), (36995,190), (5785,231), (34167,126), (8901,70), (6211,55), (23560,512)] (by decide +kernel)
private theorem r36997 : OptReplay.Span certDb 36997 36998 :=
  OptReplay.advanceRup certDb 36997 [(1264,118), (1240,166), (35309,183), (32668,62), (36996,110), (6714,95), (1106,103), (1045,127), (1109,47), (6733,55), (1080,15), (34350,151), (34161,231), (16471,512)] (by decide +kernel)
private theorem r36998 : OptReplay.Span certDb 36998 36999 :=
  OptReplay.advanceRup certDb 36998 [(1252,214), (1264,118), (1240,166), (35309,183), (32943,220), (1249,78), (36997,30), (33605,127), (33606,55), (35286,103), (8904,222), (16471,230), (5929,512)] (by decide +kernel)
private theorem r36999 : OptReplay.Span certDb 36999 37000 :=
  OptReplay.advanceRup certDb 36999 [(36982,23), (36989,39), (1240,166), (36993,247), (1264,118), (35309,183), (36976,148), (1252,214), (36998,206), (32964,126), (6101,191), (5939,231), (1046,103), (1246,62), (16471,54), (6219,512)] (by decide +kernel)
private theorem r37000 : OptReplay.Span certDb 37000 37001 :=
  OptReplay.advanceRup certDb 37000 [(1048,127), (1086,55), (34619,95), (35947,14), (6503,71), (6505,31), (6502,79), (6504,47), (1080,111), (7300,62), (36682,512)] (by decide +kernel)
private theorem r37001 : OptReplay.Span certDb 37001 37002 :=
  OptReplay.advanceRup certDb 37001 [(890,159), (5939,215), (5948,191), (5950,175), (1237,30), (1246,62), (8894,78), (7068,512)] (by decide +kernel)
private theorem r37002 : OptReplay.Span certDb 37002 37003 :=
  OptReplay.advanceRup certDb 37002 [(6478,111), (36739,512)] (by decide +kernel)
private theorem r37003 : OptReplay.Span certDb 37003 37004 :=
  OptReplay.advanceRup certDb 37003 [(36982,23), (36989,39), (1240,166), (35309,183), (36993,247), (1264,118), (36999,86), (1086,55), (37000,103), (16471,230), (37001,207), (1249,78), (37002,512)] (by decide +kernel)
private theorem r37004 : OptReplay.Span certDb 37004 37005 :=
  OptReplay.advanceRup certDb 37004 [(31435,429), (36929,389), (24112,512)] (by decide +kernel)
private theorem r37005 : OptReplay.Span certDb 37005 37006 :=
  OptReplay.advanceRup certDb 37005 [(37002,79), (1249,206), (1086,55), (34619,95), (36947,23), (1240,166), (37000,103), (35309,183), (37001,231), (22384,15), (33709,246), (7282,30), (33194,239), (25625,111), (1261,512)] (by decide +kernel)
private theorem r37006 : OptReplay.Span certDb 37006 37007 :=
  OptReplay.advanceRup certDb 37006 [(1086,55), (1048,127), (37002,79), (1249,206), (37005,38), (34627,7), (6542,63), (6539,71), (6544,47), (1246,190), (32801,159), (35045,215), (33197,230), (8894,174), (5947,512)] (by decide +kernel)
private theorem r37007 : OptReplay.Span certDb 37007 37008 :=
  OptReplay.advanceRup certDb 37007 [(1264,246), (33194,239), (33192,231), (33191,159), (35399,512)] (by decide +kernel)
private theorem r37008 : OptReplay.Span certDb 37008 37009 :=
  OptReplay.advanceRup certDb 37008 [(1172,47), (36429,95), (35110,103), (35410,512)] (by decide +kernel)
private theorem r37009 : OptReplay.Span certDb 37009 37010 :=
  OptReplay.advanceRup certDb 37009 [(1264,246), (1249,206), (36472,63), (1246,190), (36479,110), (36475,71), (23989,151), (37007,54), (37008,39), (20160,94), (1240,166), (32931,239), (35398,512)] (by decide +kernel)
private theorem r37010 : OptReplay.Span certDb 37010 37011 :=
  OptReplay.advanceRup certDb 37010 [(1145,95), (36206,7), (1167,71), (1169,47), (1264,246), (36947,23), (36472,63), (35793,127), (24483,103), (7300,38), (33365,14), (22561,512)] (by decide +kernel)
private theorem r37011 : OptReplay.Span certDb 37011 37012 :=
  OptReplay.advanceRup certDb 37011 [(37006,119), (1264,246), (37009,78), (1167,71), (37010,207), (32980,110), (33359,62), (6724,512)] (by decide +kernel)
private theorem r37012 : OptReplay.Span certDb 37012 37013 :=
  OptReplay.advanceRup certDb 37012 [(32980,110), (1114,23), (6714,95), (7272,6), (36206,512)] (by decide +kernel)
private theorem r37013 : OptReplay.Span certDb 37013 37014 :=
  OptReplay.advanceRup certDb 37013 [(37012,70), (26696,95), (6312,127), (7330,512)] (by decide +kernel)
private theorem r37014 : OptReplay.Span certDb 37014 37015 :=
  OptReplay.advanceRup certDb 37014 [(37013,63), (1246,190), (33359,70), (33357,239), (1108,111), (1261,512)] (by decide +kernel)
private theorem r37015 : OptReplay.Span certDb 37015 37016 :=
  OptReplay.advanceRup certDb 37015 [(1108,111), (34277,31), (1261,238), (22859,512)] (by decide +kernel)
private theorem r37016 : OptReplay.Span certDb 37016 37017 :=
  OptReplay.advanceRup certDb 37016 [(32450,222), (36328,512)] (by decide +kernel)
private theorem r37017 : OptReplay.Span certDb 37017 37018 :=
  OptReplay.advanceRup certDb 37017 [(1264,246), (36811,197), (1246,190), (37015,71), (23989,151), (37016,239), (1261,110), (8883,14), (36573,39), (34311,512)] (by decide +kernel)
private theorem r37018 : OptReplay.Span certDb 37018 37019 :=
  OptReplay.advanceRup certDb 37018 [(1114,23), (6714,95), (7272,6), (36206,512)] (by decide +kernel)
private theorem r37019 : OptReplay.Span certDb 37019 37020 :=
  OptReplay.advanceRup certDb 37019 [(34017,231), (5571,167), (5572,159), (35563,512)] (by decide +kernel)
private theorem r37020 : OptReplay.Span certDb 37020 37021 :=
  OptReplay.advanceRup certDb 37020 [(1264,246), (36811,197), (37014,206), (37017,62), (37019,239), (1261,110), (28772,71), (37018,512)] (by decide +kernel)
private theorem r37021 : OptReplay.Span certDb 37021 37022 :=
  OptReplay.advanceRup certDb 37021 [(1264,246), (1114,23), (28772,71), (7272,6), (25742,15), (6755,31), (33184,159), (1237,512)] (by decide +kernel)
private theorem r37022 : OptReplay.Span certDb 37022 37023 :=
  OptReplay.advanceRup certDb 37022 [(1249,206), (1264,246), (37021,111), (1261,238), (5572,159), (33194,54), (1237,30), (34111,512)] (by decide +kernel)
private theorem r37023 : OptReplay.Span certDb 37023 37024 :=
  OptReplay.advanceRup certDb 37023 [(1249,206), (5571,167), (33194,54), (22859,30), (1240,38), (33549,512)] (by decide +kernel)
private theorem r37024 : OptReplay.Span certDb 37024 37025 :=
  OptReplay.advanceRup certDb 37024 [(1264,246), (1240,166), (34311,15), (5632,151), (8883,512)] (by decide +kernel)
private theorem r37025 : OptReplay.Span certDb 37025 37026 :=
  OptReplay.advanceRup certDb 37025 [(36976,148), (32943,220), (36811,197), (962,181), (789,253), (5974,165), (964,133), (21793,141), (37011,87), (1264,246), (37020,79), (37022,63), (1246,190), (37023,239), (1261,110), (37024,38), (35810,23), (33443,30), (34823,512)] (by decide +kernel)
private theorem r37026 : OptReplay.Span certDb 37026 37027 :=
  OptReplay.advanceRup certDb 37026 [(1045,127), (6492,55), (6496,7), (33192,231), (33191,159), (33197,512)] (by decide +kernel)
private theorem r37027 : OptReplay.Span certDb 37027 37028 :=
  OptReplay.advanceRup certDb 37027 [(1045,127), (1079,23), (962,181), (32943,220), (37026,31), (33839,39), (17244,512)] (by decide +kernel)
private theorem r37028 : OptReplay.Span certDb 37028 37029 :=
  OptReplay.advanceRup certDb 37028 [(1249,206), (5974,165), (962,181), (32943,220), (37027,247), (33090,159), (1237,30), (34823,39), (6492,55), (35109,103), (1240,166), (30384,183), (16471,230), (5948,512)] (by decide +kernel)
private theorem r37029 : OptReplay.Span certDb 37029 37030 :=
  OptReplay.advanceRup certDb 37029 [(1249,206), (37025,118), (36976,148), (32943,220), (36811,197), (962,181), (789,253), (5974,165), (964,133), (21793,141), (37011,87), (1246,190), (37028,111), (1261,238), (36486,246), (37023,512)] (by decide +kernel)
private theorem r37030 : OptReplay.Span certDb 37030 37031 :=
  OptReplay.advanceRup certDb 37030 [(1249,206), (857,199), (37023,191), (36328,223), (5571,167), (7389,512)] (by decide +kernel)
private theorem r37031 : OptReplay.Span certDb 37031 37032 :=
  OptReplay.advanceRup certDb 37031 [(23559,95), (7282,14), (24374,7), (31853,103), (6560,71), (21520,39), (32408,512)] (by decide +kernel)
private theorem r37032 : OptReplay.Span certDb 37032 37033 :=
  OptReplay.advanceRup certDb 37032 [(1249,206), (35636,183), (33742,231), (37030,247), (33709,512)] (by decide +kernel)
private theorem r37033 : OptReplay.Span certDb 37033 37034 :=
  OptReplay.advanceRup certDb 37033 [(37025,118), (36976,148), (32943,220), (36811,197), (962,181), (789,253), (5974,165), (964,133), (21793,141), (37011,87), (37029,62), (37031,30), (34111,55), (6566,39), (6513,103), (37032,239), (23915,111), (1261,512)] (by decide +kernel)
private theorem r37034 : OptReplay.Span certDb 37034 37035 :=
  OptReplay.advanceRup certDb 37034 [(6213,127), (33606,55), (7151,39), (35286,103), (6485,111), (7134,71), (7149,47), (1240,166), (1261,238), (33960,230), (5789,175), (33701,512)] (by decide +kernel)
private theorem r37035 : OptReplay.Span certDb 37035 37036 :=
  OptReplay.advanceRup certDb 37035 [(34152,150), (5959,512)] (by decide +kernel)
private theorem r37036 : OptReplay.Span certDb 37036 37037 :=
  OptReplay.advanceRup certDb 37036 [(5974,165), (1240,166), (35309,183), (1237,158), (962,181), (37035,231), (33709,246), (814,151), (5575,191), (8886,512)] (by decide +kernel)
private theorem r37037 : OptReplay.Span certDb 37037 37038 :=
  OptReplay.advanceRup certDb 37037 [(789,253), (5974,165), (37034,31), (1261,238), (37036,54), (1185,47), (6984,95), (1089,23), (6315,127), (7148,15), (6550,71), (34097,512)] (by decide +kernel)
private theorem r37038 : OptReplay.Span certDb 37038 37039 :=
  OptReplay.advanceRup certDb 37038 [(789,253), (5974,165), (37034,31), (37037,110), (1114,23), (6714,95), (1045,127), (6733,55), (34350,151), (37036,239), (34358,512)] (by decide +kernel)
private theorem r37039 : OptReplay.Span certDb 37039 37040 :=
  OptReplay.advanceRup certDb 37039 [(789,253), (5974,165), (37034,31), (37038,102), (6507,23), (1046,127), (24062,95), (6512,47), (1106,111), (6508,15), (25983,71), (34077,231), (1261,238), (34083,512)] (by decide +kernel)
private theorem r37040 : OptReplay.Span certDb 37040 37041 :=
  OptReplay.advanceRup certDb 37040 [(5974,165), (789,253), (36811,197), (37034,31), (1237,158), (37039,38), (36429,95), (1088,55), (1090,15), (6484,111), (26727,103), (6551,71), (6555,47), (6220,127), (6567,23), (29578,223), (34137,150), (34070,231), (34095,512)] (by decide +kernel)
private theorem r37041 : OptReplay.Span certDb 37041 37042 :=
  OptReplay.advanceRup certDb 37041 [(36449,253), (5639,245), (5857,165), (5855,197), (7386,180), (5879,149), (36946,86), (36947,23), (36952,78), (1234,150), (1145,95), (1167,71), (37002,119), (36953,39), (36206,7), (1264,246), (1240,166), (7300,62), (20453,31), (5634,159), (1237,512)] (by decide +kernel)
private theorem r37042 : OptReplay.Span certDb 37042 37043 :=
  OptReplay.advanceRup certDb 37042 [(36947,23), (1169,47), (37002,119), (1234,150), (1243,174), (1264,246), (5629,191), (814,239), (1246,62), (8889,126), (6297,512)] (by decide +kernel)
private theorem r37043 : OptReplay.Span certDb 37043 37044 :=
  OptReplay.advanceRup certDb 37043 [(1264,246), (821,183), (36435,159), (1237,30), (7375,190), (1224,15), (5568,239), (8883,512)] (by decide +kernel)
private theorem r37044 : OptReplay.Span certDb 37044 37045 :=
  OptReplay.advanceRup certDb 37044 [(37042,87), (1252,214), (36945,151), (1234,22), (37043,118), (36434,39), (6556,47), (1240,166), (19068,127), (35054,512)] (by decide +kernel)
private theorem r37045 : OptReplay.Span certDb 37045 37046 :=
  OptReplay.advanceRup certDb 37045 [(36442,119), (950,175), (1264,246), (1243,46), (5585,231), (36450,103), (1258,512)] (by decide +kernel)
private theorem r37046 : OptReplay.Span certDb 37046 37047 :=
  OptReplay.advanceRup certDb 37046 [(1264,246), (36448,512)] (by decide +kernel)
private theorem r37047 : OptReplay.Span certDb 37047 37048 :=
  OptReplay.advanceRup certDb 37047 [(37041,173), (36449,253), (37044,79), (1249,206), (37045,215), (1252,86), (36947,23), (1234,150), (36950,38), (36429,95), (34627,7), (37046,118), (1086,55), (1048,127), (1090,15), (6542,63), (6539,71), (6544,47), (7309,110), (35947,103), (34561,239), (36347,512)] (by decide +kernel)
private theorem r37048 : OptReplay.Span certDb 37048 37049 :=
  OptReplay.advanceRup certDb 37048 [(5419,253), (32959,164), (34186,512)] (by decide +kernel)
private theorem r37049 : OptReplay.Span certDb 37049 37050 :=
  OptReplay.advanceRup certDb 37049 [(23693,493), (24350,512)] (by decide +kernel)
private theorem r37050 : OptReplay.Span certDb 37050 37051 :=
  OptReplay.advanceRup certDb 37050 [(1243,174), (26753,23), (7308,54), (858,239), (1234,150), (1081,103), (1088,39), (1261,110), (1258,230), (34141,30), (6492,512)] (by decide +kernel)
private theorem r37051 : OptReplay.Span certDb 37051 37052 :=
  OptReplay.advanceRup certDb 37051 [(890,159), (33742,239), (1237,30), (1261,110), (6477,95), (34823,39), (1255,222), (1240,166), (5932,512)] (by decide +kernel)
private theorem r37052 : OptReplay.Span certDb 37052 37053 :=
  OptReplay.advanceRup certDb 37052 [(7397,252), (37050,46), (37051,231), (1258,102), (34845,39), (6512,63), (35708,111), (1240,166), (1246,190), (1261,238), (5816,512)] (by decide +kernel)
private theorem r37053 : OptReplay.Span certDb 37053 37054 :=
  OptReplay.advanceRup certDb 37053 [(819,223), (5571,239), (5625,159), (5623,175), (1255,94), (1261,110), (1237,30), (1243,46), (6721,512)] (by decide +kernel)
private theorem r37054 : OptReplay.Span certDb 37054 37055 :=
  OptReplay.advanceRup certDb 37054 [(27225,7), (1131,71), (7272,512)] (by decide +kernel)
private theorem r37055 : OptReplay.Span certDb 37055 37056 :=
  OptReplay.advanceRup certDb 37055 [(7374,180), (835,245), (37052,119), (1264,246), (37053,167), (1240,38), (35810,23), (1234,150), (37054,103), (5589,231), (1258,512)] (by decide +kernel)
private theorem r37056 : OptReplay.Span certDb 37056 37057 :=
  OptReplay.advanceRup certDb 37056 [(7413,196), (960,149), (7374,180), (6124,165), (835,245), (36931,173), (1249,206), (37055,86), (36947,23), (36934,63), (1234,150), (1246,190), (36972,247), (6038,223), (1264,118), (1255,94), (34619,512)] (by decide +kernel)
private theorem r37057 : OptReplay.Span certDb 37057 37058 :=
  OptReplay.advanceRup certDb 37057 [(36947,23), (1145,95), (37002,119), (1234,150), (1255,222), (1264,246), (814,239), (5607,191), (1261,110), (1246,62), (6724,512)] (by decide +kernel)
private theorem r37058 : OptReplay.Span certDb 37058 37059 :=
  OptReplay.advanceRup certDb 37058 [(1264,246), (35856,39), (23484,47), (1240,166), (1243,174), (5633,512)] (by decide +kernel)
private theorem r37059 : OptReplay.Span certDb 37059 37060 :=
  OptReplay.advanceRup certDb 37059 [(6484,39), (1106,103), (6483,55), (34350,512)] (by decide +kernel)
private theorem r37060 : OptReplay.Span certDb 37060 37061 :=
  OptReplay.advanceRup certDb 37060 [(21617,223), (5792,231), (1255,94), (1258,102), (6497,512)] (by decide +kernel)
private theorem r37061 : OptReplay.Span certDb 37061 37062 :=
  OptReplay.advanceRup certDb 37061 [(7397,252), (1234,150), (37058,118), (37059,111), (1261,238), (35636,183), (863,191), (814,247), (1246,62), (37060,167), (1240,38), (7388,230), (26727,103), (6551,71), (6555,47), (7152,15), (1088,55), (36984,127), (22562,95), (6557,31), (34087,512)] (by decide +kernel)
private theorem r37062 : OptReplay.Span certDb 37062 37063 :=
  OptReplay.advanceRup certDb 37062 [(1079,111), (6507,103), (6556,47), (6558,31), (1261,238), (1258,230), (1243,174), (1237,158), (5790,512)] (by decide +kernel)
private theorem r37063 : OptReplay.Span certDb 37063 37064 :=
  OptReplay.advanceRup certDb 37063 [(1264,246), (34017,231), (36328,223), (1258,102), (1255,94), (28826,63), (1128,71), (6857,39), (6258,127), (1246,190), (32957,207), (33357,512)] (by decide +kernel)
private theorem r37064 : OptReplay.Span certDb 37064 37065 :=
  OptReplay.advanceRup certDb 37064 [(7413,196), (960,149), (36931,173), (37056,78), (7374,180), (835,245), (6124,165), (37057,87), (37061,22), (37062,119), (1264,246), (37063,239), (1261,110), (1106,103), (6716,95), (1114,63), (1258,230), (1255,222), (1246,190), (5582,512)] (by decide +kernel)
private theorem r37065 : OptReplay.Span certDb 37065 37066 :=
  OptReplay.advanceRup certDb 37065 [(279,425), (7559,504), (28581,449), (24844,512)] (by decide +kernel)
private theorem r37066 : OptReplay.Span certDb 37066 37067 :=
  OptReplay.advanceRup certDb 37066 [(6507,103), (6556,47), (6552,71), (1258,230), (1243,174), (5943,167), (1240,38), (6567,63), (1246,190), (8898,222), (6028,512)] (by decide +kernel)
private theorem r37067 : OptReplay.Span certDb 37067 37068 :=
  OptReplay.advanceRup certDb 37067 [(37066,119), (1264,246), (7330,126), (822,151), (821,183), (36435,159), (7375,190), (5568,239), (5616,175), (8883,14), (1243,46), (6337,512)] (by decide +kernel)
private theorem r37068 : OptReplay.Span certDb 37068 37069 :=
  OptReplay.advanceRup certDb 37068 [(7354,132), (35051,95), (7396,180), (6071,165), (936,141), (788,253), (37042,87), (1252,214), (37067,23), (1234,150), (37058,118), (37059,111), (822,247), (954,183), (36439,167), (36442,207), (1240,38), (7388,230), (26727,103), (6555,47), (1088,55), (1090,15), (36984,127), (33623,512)] (by decide +kernel)
private theorem r37069 : OptReplay.Span certDb 37069 37070 :=
  OptReplay.advanceRup certDb 37069 [(36442,119), (1264,246), (822,151), (5611,167), (1234,22), (1240,38), (35810,512)] (by decide +kernel)
private theorem r37070 : OptReplay.Span certDb 37070 37071 :=
  OptReplay.advanceRup certDb 37070 [(36986,39), (36948,167), (1240,512)] (by decide +kernel)
private theorem r37071 : OptReplay.Span certDb 37071 37072 :=
  OptReplay.advanceRup certDb 37071 [(36985,246), (36986,512)] (by decide +kernel)
private theorem r37072 : OptReplay.Span certDb 37072 37073 :=
  OptReplay.advanceRup certDb 37072 [(5659,245), (5968,165), (36947,23), (1249,206), (5832,237), (788,253), (36412,172), (5966,197), (903,181), (1086,55), (1048,127), (34619,95), (37071,39), (1240,166), (35401,191), (1246,62), (6543,31), (6538,71), (6541,47), (6480,111), (19266,102), (17258,247), (36683,512)] (by decide +kernel)
private theorem r37073 : OptReplay.Span certDb 37073 37074 :=
  OptReplay.advanceRup certDb 37073 [(5659,245), (5832,237), (35309,183), (35401,191), (5571,239), (5625,159), (1246,62), (35916,151), (7375,512)] (by decide +kernel)
private theorem r37074 : OptReplay.Span certDb 37074 37075 :=
  OptReplay.advanceRup certDb 37074 [(1264,246), (1201,55), (33194,239), (33195,151), (1261,110), (8883,14), (6752,512)] (by decide +kernel)
private theorem r37075 : OptReplay.Span certDb 37075 37076 :=
  OptReplay.advanceRup certDb 37075 [(1249,206), (36475,71), (37008,55), (36476,512)] (by decide +kernel)
private theorem r37076 : OptReplay.Span certDb 37076 37077 :=
  OptReplay.advanceRup certDb 37076 [(1249,206), (5659,245), (5968,165), (5832,237), (903,181), (936,141), (36947,23), (37072,119), (1264,246), (37073,167), (1240,38), (36429,95), (37074,63), (1246,190), (35793,127), (33443,30), (35279,103), (37075,111), (32130,15), (7281,512)] (by decide +kernel)
private theorem r37077 : OptReplay.Span certDb 37077 37078 :=
  OptReplay.advanceRup certDb 37077 [(1249,206), (1264,246), (37030,239), (822,151), (5612,159), (5585,231), (1261,110), (35399,512)] (by decide +kernel)
private theorem r37078 : OptReplay.Span certDb 37078 37079 :=
  OptReplay.advanceRup certDb 37078 [(1249,206), (5968,165), (5832,237), (903,181), (37030,239), (37073,167), (1261,110), (1240,38), (20440,71), (23791,512)] (by decide +kernel)
private theorem r37079 : OptReplay.Span certDb 37079 37080 :=
  OptReplay.advanceRup certDb 37079 [(5659,245), (5968,165), (5832,237), (905,133), (903,181), (936,141), (788,253), (1249,206), (37076,87), (1252,214), (37077,118), (37078,247), (32964,126), (1045,111), (17720,63), (1261,238), (1246,190), (5808,512)] (by decide +kernel)
private theorem r37080 : OptReplay.Span certDb 37080 37081 :=
  OptReplay.advanceRup certDb 37080 [(35636,183), (37002,87), (1252,214), (32964,126), (5808,191), (33742,231), (1046,103), (6214,15), (6213,31), (6211,55), (1246,62), (16471,38), (32079,22), (6567,512)] (by decide +kernel)
private theorem r37081 : OptReplay.Span certDb 37081 37082 :=
  OptReplay.advanceRup certDb 37081 [(631,263), (28567,279), (7370,272), (24653,265), (36491,286), (7360,270), (4949,319), (26875,303), (23770,383), (23538,367), (7497,512)] (by decide +kernel)
private theorem r37082 : OptReplay.Span certDb 37082 37083 :=
  OptReplay.advanceRup certDb 37082 [(633,311), (4945,335), (13981,512)] (by decide +kernel)
private theorem r37083 : OptReplay.Span certDb 37083 37084 :=
  OptReplay.advanceRup certDb 37083 [(631,263), (28567,279), (37081,334), (7370,272), (505,367), (628,311), (23667,319), (24653,265), (23990,302), (26875,271), (7360,512)] (by decide +kernel)
private theorem r37084 : OptReplay.Span certDb 37084 37085 :=
  OptReplay.advanceRup certDb 37084 [(628,311), (583,351), (7312,306), (7333,346), (5161,267), (4866,275), (7278,270), (7286,278), (4945,512)] (by decide +kernel)
private theorem r37085 : OptReplay.Span certDb 37085 37086 :=
  OptReplay.advanceRup certDb 37085 [(1261,238), (37002,87), (1252,214), (8904,222), (33967,231), (35056,70), (5796,151), (36751,158), (1128,103), (6559,55), (1193,39), (6552,23), (34203,512)] (by decide +kernel)
private theorem r37086 : OptReplay.Span certDb 37086 37087 :=
  OptReplay.advanceRup certDb 37086 [(31435,429), (27415,427), (1242,42), (1076,123), (7192,75), (1220,35), (6601,107), (27824,91), (35160,59), (27742,512)] (by decide +kernel)
private theorem r37087 : OptReplay.Span certDb 37087 37088 :=
  OptReplay.advanceRup certDb 37087 [(31654,443), (1263,498), (34512,490), (19475,59), (19984,459), (99,483), (23165,90), (1257,98), (32491,512)] (by decide +kernel)
private theorem r37088 : OptReplay.Span certDb 37088 37089 :=
  OptReplay.advanceRup certDb 37088 [(1045,111), (6213,31), (36984,39), (32980,206), (33057,512)] (by decide +kernel)
private theorem r37089 : OptReplay.Span certDb 37089 37090 :=
  OptReplay.advanceRup certDb 37089 [(7416,328), (575,305), (36495,312), (4719,273), (36028,302), (20215,368), (4729,297), (7370,278), (3337,311), (4103,337), (16704,512)] (by decide +kernel)
private theorem r37090 : OptReplay.Span certDb 37090 37091 :=
  OptReplay.advanceRup certDb 37090 [(7416,328), (7443,382), (37089,353), (7431,358), (36699,310), (382,287), (3281,279), (36491,273), (7370,512)] (by decide +kernel)
private theorem r37091 : OptReplay.Span certDb 37091 37092 :=
  OptReplay.advanceRup certDb 37091 [(762,255), (1108,111), (6210,127), (1261,238), (5568,191), (5569,175), (1246,62), (16477,46), (7133,512)] (by decide +kernel)
private theorem r37092 : OptReplay.Span certDb 37092 37093 :=
  OptReplay.advanceRup certDb 37092 [(1264,246), (822,151), (5612,159), (5585,231), (5566,239), (35399,111), (1261,512)] (by decide +kernel)
private theorem r37093 : OptReplay.Span certDb 37093 37094 :=
  OptReplay.advanceRup certDb 37093 [(1264,246), (37092,207), (37014,86), (1167,71), (32968,110), (33359,62), (6724,512)] (by decide +kernel)
private theorem r37094 : OptReplay.Span certDb 37094 37095 :=
  OptReplay.advanceRup certDb 37094 [(1145,95), (36206,7), (1167,71), (1169,47), (6240,127), (1106,103), (6724,63), (7273,30), (33359,206), (33365,14), (32492,512)] (by decide +kernel)
private theorem r37095 : OptReplay.Span certDb 37095 37096 :=
  OptReplay.advanceRup certDb 37095 [(875,237), (36928,197), (7413,512)] (by decide +kernel)
private theorem r37096 : OptReplay.Span certDb 37096 37097 :=
  OptReplay.advanceRup certDb 37096 [(222,477), (3126,413), (16663,512)] (by decide +kernel)
private theorem r37097 : OptReplay.Span certDb 37097 37098 :=
  OptReplay.advanceRup certDb 37097 [(794,133), (1037,149), (7354,196), (5472,165), (5474,181), (36839,245), (7386,512)] (by decide +kernel)
private theorem r37098 : OptReplay.Span certDb 37098 37099 :=
  OptReplay.advanceRup certDb 37098 [(36933,62), (36947,23), (37057,79), (36925,95), (1234,150), (1249,206), (1255,222), (5602,512)] (by decide +kernel)
private theorem r37099 : OptReplay.Span certDb 37099 37100 :=
  OptReplay.advanceRup certDb 37099 [(37098,87), (1252,214), (822,151), (1234,22), (36975,167), (36974,39), (1240,512)] (by decide +kernel)
private theorem r37100 : OptReplay.Span certDb 37100 37101 :=
  OptReplay.advanceRup certDb 37100 [(1037,149), (1039,133), (829,237), (7354,196), (7397,172), (36839,512)] (by decide +kernel)
private theorem r37101 : OptReplay.Span certDb 37101 37102 :=
  OptReplay.advanceRup certDb 37101 [(784,253), (5672,245), (5977,213), (7424,512)] (by decide +kernel)
private theorem r37102 : OptReplay.Span certDb 37102 37103 :=
  OptReplay.advanceRup certDb 37102 [(325,429), (34711,453), (7390,424), (7408,448), (2663,512)] (by decide +kernel)
private theorem r37103 : OptReplay.Span certDb 37103 37104 :=
  OptReplay.advanceRup certDb 37103 [(36936,63), (6558,31), (32668,512)] (by decide +kernel)
private theorem r37104 : OptReplay.Span certDb 37104 37105 :=
  OptReplay.advanceRup certDb 37104 [(36973,39), (1079,111), (1261,238), (37103,79), (26753,46), (6564,63), (1246,190), (36486,207), (5794,223), (36922,94), (22860,70), (6524,512)] (by decide +kernel)
private theorem r37105 : OptReplay.Span certDb 37105 37106 :=
  OptReplay.advanceRup certDb 37105 [(1047,127), (1246,190), (1261,238), (7309,46), (5794,223), (6529,55), (22860,70), (35084,103), (1258,230), (8895,166), (5785,512)] (by decide +kernel)
private theorem r37106 : OptReplay.Span certDb 37106 37107 :=
  OptReplay.advanceRup certDb 37106 [(1246,190), (37104,23), (36922,94), (37105,110), (6476,47), (35111,103), (6474,71), (1243,174), (1258,230), (5943,167), (6028,223), (8898,512)] (by decide +kernel)
private theorem r37107 : OptReplay.Span certDb 37107 37108 :=
  OptReplay.advanceRup certDb 37107 [(1264,118), (37104,23), (1246,190), (37106,206), (915,223), (35045,70), (35401,167), (1255,94), (35084,103), (6523,55), (8895,512)] (by decide +kernel)
private theorem r37108 : OptReplay.Span certDb 37108 37109 :=
  OptReplay.advanceRup certDb 37108 [(950,175), (915,223), (1243,46), (1255,94), (6527,512)] (by decide +kernel)
private theorem r37109 : OptReplay.Span certDb 37109 37110 :=
  OptReplay.advanceRup certDb 37109 [(6475,111), (6527,47), (26696,71), (1261,238), (1243,174), (8901,230), (5782,512)] (by decide +kernel)
private theorem r37110 : OptReplay.Span certDb 37110 37111 :=
  OptReplay.advanceRup certDb 37110 [(1255,222), (5795,239), (6033,159), (1261,110), (8882,14), (1080,512)] (by decide +kernel)
private theorem r37111 : OptReplay.Span certDb 37111 37112 :=
  OptReplay.advanceRup certDb 37111 [(5698,245), (1264,118), (6176,173), (6171,197), (929,221), (980,181), (982,141), (899,229), (37107,62), (37108,207), (37109,95), (1255,222), (36922,191), (768,255), (37110,175), (1243,46), (7399,238), (35512,230), (5776,512)] (by decide +kernel)
private theorem r37112 : OptReplay.Span certDb 37112 37113 :=
  OptReplay.advanceRup certDb 37112 [(34619,95), (1048,127), (1086,55), (37002,79), (6543,31), (6538,71), (6541,47), (6542,39), (6480,111), (35355,159), (19266,102), (34926,206), (1261,238), (36751,150), (35883,512)] (by decide +kernel)
private theorem r37113 : OptReplay.Span certDb 37113 37114 :=
  OptReplay.advanceRup certDb 37113 [(21801,237), (5698,245), (929,221), (980,181), (899,229), (1264,118), (37111,215), (1252,86), (1086,55), (34619,95), (1255,222), (37112,63), (1246,190), (32667,30), (922,167), (6505,103), (8895,512)] (by decide +kernel)
private theorem r37114 : OptReplay.Span certDb 37114 37115 :=
  OptReplay.advanceRup certDb 37114 [(34619,95), (32667,30), (1255,222), (6505,103), (5582,231), (1258,512)] (by decide +kernel)
private theorem r37115 : OptReplay.Span certDb 37115 37116 :=
  OptReplay.advanceRup certDb 37115 [(36328,239), (5607,151), (5606,175), (1261,110), (8883,14), (1243,46), (34739,512)] (by decide +kernel)
private theorem r37116 : OptReplay.Span certDb 37116 37117 :=
  OptReplay.advanceRup certDb 37116 [(929,221), (982,141), (899,229), (1246,190), (35793,127), (37114,119), (37115,223), (1255,94), (24611,71), (35113,206), (8898,166), (35401,512)] (by decide +kernel)
private theorem r37117 : OptReplay.Span certDb 37117 37118 :=
  OptReplay.advanceRup certDb 37117 [(1145,79), (36925,512)] (by decide +kernel)
private theorem r37118 : OptReplay.Span certDb 37118 37119 :=
  OptReplay.advanceRup certDb 37118 [(1255,222), (36328,239), (1261,110), (761,255), (37115,191), (33863,207), (7399,174), (32894,46), (22842,14), (34739,512)] (by decide +kernel)
private theorem r37119 : OptReplay.Span certDb 37119 37120 :=
  OptReplay.advanceRup certDb 37119 [(37113,246), (929,221), (5698,245), (7424,252), (6176,173), (21801,237), (6171,197), (980,181), (982,141), (1252,86), (37116,62), (37117,95), (1255,222), (36328,239), (1261,110), (6724,79), (1050,127), (6730,55), (37118,118), (37112,512)] (by decide +kernel)
private theorem r37120 : OptReplay.Span certDb 37120 37121 :=
  OptReplay.advanceRup certDb 37120 [(929,221), (818,223), (1255,94), (37117,87), (19402,15), (35024,127), (32550,31), (26696,71), (822,151), (5698,245), (6171,197), (899,229), (33070,238), (33836,207), (34017,231), (32968,110), (1258,102), (6690,512)] (by decide +kernel)
private theorem r37121 : OptReplay.Span certDb 37121 37122 :=
  OptReplay.advanceRup certDb 37121 [(929,221), (818,223), (1255,94), (6176,173), (6171,197), (37120,118), (37108,207), (37109,512)] (by decide +kernel)
private theorem r37122 : OptReplay.Span certDb 37122 37123 :=
  OptReplay.advanceRup certDb 37122 [(929,221), (6171,197), (21801,237), (6176,173), (7387,164), (37113,246), (37119,214), (818,223), (1255,94), (37121,63), (1246,190), (5617,167), (5568,239), (5616,175), (8898,70), (1261,110), (1243,46), (6717,512)] (by decide +kernel)
private theorem r37123 : OptReplay.Span certDb 37123 37124 :=
  OptReplay.advanceRup certDb 37123 [(822,151), (5617,167), (5568,239), (1234,22), (1240,38), (1261,110), (6722,512)] (by decide +kernel)
private theorem r37124 : OptReplay.Span certDb 37124 37125 :=
  OptReplay.advanceRup certDb 37124 [(982,141), (899,229), (7365,244), (5697,165), (37123,215), (1252,86), (36034,23), (1234,150), (33360,206), (36780,512)] (by decide +kernel)
private theorem r37125 : OptReplay.Span certDb 37125 37126 :=
  OptReplay.advanceRup certDb 37125 [(929,221), (868,197), (35951,512)] (by decide +kernel)
private theorem r37126 : OptReplay.Span certDb 37126 37127 :=
  OptReplay.advanceRup certDb 37126 [(382,287), (21497,295), (7291,282), (7296,290), (5166,512)] (by decide +kernel)
private theorem r37127 : OptReplay.Span certDb 37127 37128 :=
  OptReplay.advanceRup certDb 37127 [(547,327), (29666,287), (7319,322), (7291,282), (5148,512)] (by decide +kernel)
private theorem r37128 : OptReplay.Span certDb 37128 37129 :=
  OptReplay.advanceRup certDb 37128 [(1255,222), (818,215), (36328,239), (819,167), (1252,86), (1261,110), (1240,38), (35467,23), (35110,103), (1234,150), (1258,230), (5607,191), (35935,14), (1246,62), (6752,512)] (by decide +kernel)
private theorem r37129 : OptReplay.Span certDb 37129 37130 :=
  OptReplay.advanceRup certDb 37129 [(36315,106), (36817,512)] (by decide +kernel)
private theorem r37130 : OptReplay.Span certDb 37130 37131 :=
  OptReplay.advanceRup certDb 37130 [(574,321), (430,369), (7502,322), (7522,370), (4017,512)] (by decide +kernel)
private theorem r37131 : OptReplay.Span certDb 37131 37132 :=
  OptReplay.advanceRup certDb 37131 [(547,327), (29666,287), (7319,322), (7291,282), (4873,512)] (by decide +kernel)
private theorem r37132 : OptReplay.Span certDb 37132 37133 :=
  OptReplay.advanceRup certDb 37132 [(1255,222), (922,167), (923,159), (1240,38), (35984,150), (863,239), (36835,207), (1261,110), (8882,14), (35110,103), (34737,55), (8895,512)] (by decide +kernel)
private theorem r37133 : OptReplay.Span certDb 37133 37134 :=
  OptReplay.advanceRup certDb 37133 [(35212,289), (17286,295), (7381,512)] (by decide +kernel)
private theorem r37134 : OptReplay.Span certDb 37134 37135 :=
  OptReplay.advanceRup certDb 37134 [(1255,222), (6035,167), (954,183), (5796,239), (1240,38), (7388,230), (1261,110), (35939,14), (6752,512)] (by decide +kernel)
private theorem r37135 : OptReplay.Span certDb 37135 37136 :=
  OptReplay.advanceRup certDb 37135 [(424,339), (3594,267), (3518,363), (7328,342), (7278,270), (7339,366), (3246,512)] (by decide +kernel)
private theorem r37136 : OptReplay.Span certDb 37136 37137 :=
  OptReplay.advanceRup certDb 37136 [(382,287), (36318,335), (18225,351), (32722,311), (7469,270), (28596,342), (3246,512)] (by decide +kernel)
private theorem r37137 : OptReplay.Span certDb 37137 37138 :=
  OptReplay.advanceRup certDb 37137 [(35810,78), (6857,512)] (by decide +kernel)
private theorem r37138 : OptReplay.Span certDb 37138 37139 :=
  OptReplay.advanceRup certDb 37138 [(29417,265), (3716,281), (7360,270), (23444,297), (665,303), (7391,512)] (by decide +kernel)
private theorem r37139 : OptReplay.Span certDb 37139 37140 :=
  OptReplay.advanceRup certDb 37139 [(27489,257), (28524,305), (3716,281), (21379,306), (23444,297), (671,299), (7488,512)] (by decide +kernel)
private theorem r37140 : OptReplay.Span certDb 37140 37141 :=
  OptReplay.advanceRup certDb 37140 [(37122,149), (982,141), (37125,237), (7365,244), (5697,165), (929,221), (899,229), (37128,94), (37124,191), (822,215), (1246,62), (1252,86), (37117,512)] (by decide +kernel)
private theorem r37141 : OptReplay.Span certDb 37141 37142 :=
  OptReplay.advanceRup certDb 37141 [(4523,359), (4942,295), (4944,287), (4216,367), (34709,318), (23657,271), (7381,288), (7377,280), (7360,264), (36606,512)] (by decide +kernel)
private theorem r37142 : OptReplay.Span certDb 37142 37143 :=
  OptReplay.advanceRup certDb 37142 [(7286,274), (7458,342), (4866,347), (384,351), (7333,512)] (by decide +kernel)
private theorem r37143 : OptReplay.Span certDb 37143 37144 :=
  OptReplay.advanceRup certDb 37143 [(607,347), (3589,379), (5144,299), (5150,267), (26815,370), (32299,512)] (by decide +kernel)
private theorem r37144 : OptReplay.Span certDb 37144 37145 :=
  OptReplay.advanceRup certDb 37144 [(26330,123), (36817,99), (1120,75), (23669,59), (32756,19), (17080,51), (6600,35), (32445,91), (26049,512)] (by decide +kernel)
private theorem r37145 : OptReplay.Span certDb 37145 37146 :=
  OptReplay.advanceRup certDb 37145 [(36919,22), (35813,512)] (by decide +kernel)
private theorem r37146 : OptReplay.Span certDb 37146 37147 :=
  OptReplay.advanceRup certDb 37146 [(1114,111), (23557,47), (1170,71), (36784,39), (27462,55), (1261,238), (33765,512)] (by decide +kernel)
private theorem r37147 : OptReplay.Span certDb 37147 37148 :=
  OptReplay.advanceRup certDb 37147 [(7391,302), (35990,512)] (by decide +kernel)
private theorem r37148 : OptReplay.Span certDb 37148 37149 :=
  OptReplay.advanceRup certDb 37148 [(27811,35), (27307,59), (7057,51), (7047,19), (32485,75), (6919,99), (8892,466), (34789,512)] (by decide +kernel)
private theorem r37149 : OptReplay.Span certDb 37149 37150 :=
  OptReplay.advanceRup certDb 37149 [(1242,42), (37148,91), (1254,474), (36375,499), (36853,58), (34747,467), (36849,51), (7166,75), (8892,512)] (by decide +kernel)
private theorem r37150 : OptReplay.Span certDb 37150 37151 :=
  OptReplay.advanceRup certDb 37150 [(22518,114), (37149,67), (20120,91), (7269,18), (36375,499), (36853,58), (1211,512)] (by decide +kernel)
private theorem r37151 : OptReplay.Span certDb 37151 37152 :=
  OptReplay.advanceRup certDb 37151 [(258,461), (32744,75), (33397,98), (33452,59), (1095,51), (1245,442), (22677,403), (19654,512)] (by decide +kernel)
private theorem r37152 : OptReplay.Span certDb 37152 37153 :=
  OptReplay.advanceRup certDb 37152 [(1245,442), (24562,75), (7287,50), (36959,91), (24631,512)] (by decide +kernel)
private theorem r37153 : OptReplay.Span certDb 37153 37154 :=
  OptReplay.advanceRup certDb 37153 [(37152,58), (33452,74), (34528,99), (36793,512)] (by decide +kernel)
private theorem r37154 : OptReplay.Span certDb 37154 37155 :=
  OptReplay.advanceRup certDb 37154 [(34711,445), (20273,492), (2314,429), (1242,42), (32579,501), (258,461), (222,477), (22518,114), (21501,411), (37150,27), (37151,19), (1233,402), (7269,66), (37153,512)] (by decide +kernel)
private theorem r37155 : OptReplay.Span certDb 37155 37156 :=
  OptReplay.advanceRup certDb 37155 [(34711,445), (20273,492), (2314,429), (32579,501), (258,461), (1242,42), (37154,82), (1178,75), (1181,51), (8892,466), (19984,499), (19967,403), (1263,114), (1233,18), (1101,512)] (by decide +kernel)
private theorem r37156 : OptReplay.Span certDb 37156 37157 :=
  OptReplay.advanceRup certDb 37156 [(31447,35), (1105,11), (7268,42), (21501,411), (32744,75), (21382,482), (37151,26), (25645,402), (25628,499), (33467,512)] (by decide +kernel)
private theorem r37157 : OptReplay.Span certDb 37157 37158 :=
  OptReplay.advanceRup certDb 37157 [(36778,507), (27415,467), (23233,491), (25963,419), (293,395), (32579,501), (37156,19), (1233,402), (23291,443), (23492,451), (1245,58), (7553,474), (23551,51), (17902,11), (31529,98), (27813,35), (34528,43), (7268,512)] (by decide +kernel)
private theorem r37158 : OptReplay.Span certDb 37158 37159 :=
  OptReplay.advanceRup certDb 37158 [(1263,498), (36373,512)] (by decide +kernel)
private theorem r37159 : OptReplay.Span certDb 37159 37160 :=
  OptReplay.advanceRup certDb 37159 [(32579,501), (37158,114), (293,395), (36778,507), (25963,419), (37157,106), (26333,123), (36817,99), (1257,482), (7270,26), (25645,402), (25628,499), (24604,42), (27737,512)] (by decide +kernel)
private theorem r37160 : OptReplay.Span certDb 37160 37161 :=
  OptReplay.advanceRup certDb 37160 [(222,477), (34711,445), (20273,492), (2314,429), (32579,501), (37158,114), (305,389), (37159,427), (1242,42), (37155,106), (21501,411), (1120,75), (1124,59), (26333,123), (8876,482), (32756,19), (1245,442), (1233,402), (2608,512)] (by decide +kernel)
private theorem r37161 : OptReplay.Span certDb 37161 37162 :=
  OptReplay.advanceRup certDb 37161 [(1257,482), (1242,42), (33491,107), (28565,19), (1221,11), (1076,123), (27825,74), (1233,402), (32485,91), (1189,51), (17742,419), (8893,512)] (by decide +kernel)
private theorem r37162 : OptReplay.Span certDb 37162 37163 :=
  OptReplay.advanceRup certDb 37162 [(34711,445), (20273,492), (2314,429), (32579,501), (3121,437), (1515,509), (222,477), (37158,114), (37160,2), (34448,99), (1257,482), (28486,451), (148,491), (25628,499), (37161,426), (27415,467), (36778,507), (25963,419), (21381,402), (21682,50), (32598,443), (1245,58), (31525,91), (36849,512)] (by decide +kernel)
private theorem r37163 : OptReplay.Span certDb 37163 37164 :=
  OptReplay.advanceRup certDb 37163 [(27819,122), (6450,512)] (by decide +kernel)
private theorem r37164 : OptReplay.Span certDb 37164 37165 :=
  OptReplay.advanceRup certDb 37164 [(1257,482), (28486,451), (21381,402), (22389,507), (7571,474), (8893,418), (21742,411), (23230,491), (17892,11), (31525,91), (8880,512)] (by decide +kernel)
private theorem r37165 : OptReplay.Span certDb 37165 37166 :=
  OptReplay.advanceRup certDb 37165 [(27415,467), (1248,74), (2314,429), (34711,445), (222,477), (34448,99), (1257,482), (28486,451), (21381,402), (37163,51), (21821,443), (1245,58), (37164,498), (100,491), (36375,90), (31525,512)] (by decide +kernel)
private theorem r37166 : OptReplay.Span certDb 37166 37167 :=
  OptReplay.advanceRup certDb 37166 [(22942,443), (100,491), (36375,90), (1245,58), (31525,512)] (by decide +kernel)
private theorem r37167 : OptReplay.Span certDb 37167 37168 :=
  OptReplay.advanceRup certDb 37167 [(27811,35), (1099,11), (32485,43), (7268,512)] (by decide +kernel)
private theorem r37168 : OptReplay.Span certDb 37168 37169 :=
  OptReplay.advanceRup certDb 37168 [(26022,83), (31862,27), (23685,123), (36382,99), (7270,512)] (by decide +kernel)
private theorem r37169 : OptReplay.Span certDb 37169 37170 :=
  OptReplay.advanceRup certDb 37169 [(1248,74), (2314,429), (32579,501), (34711,445), (222,477), (37165,3), (37167,91), (37168,59), (36375,499), (36853,512)] (by decide +kernel)
private theorem r37170 : OptReplay.Span certDb 37170 37171 :=
  OptReplay.advanceRup certDb 37170 [(1263,498), (1254,474), (27812,10), (27828,491), (24256,443), (1245,58), (17892,512)] (by decide +kernel)
private theorem r37171 : OptReplay.Span certDb 37171 37172 :=
  OptReplay.advanceRup certDb 37171 [(1248,74), (22389,507), (2314,429), (32579,501), (34711,445), (222,477), (27415,467), (37169,115), (1263,498), (27850,395), (37170,90), (27345,59), (1245,442), (31259,411), (25258,512)] (by decide +kernel)
private theorem r37172 : OptReplay.Span certDb 37172 37173 :=
  OptReplay.advanceRup certDb 37172 [(37170,90), (27717,443), (27345,59), (1245,512)] (by decide +kernel)
private theorem r37173 : OptReplay.Span certDb 37173 37174 :=
  OptReplay.advanceRup certDb 37173 [(21385,466), (17863,402), (18296,442), (2783,512)] (by decide +kernel)
private theorem r37174 : OptReplay.Span certDb 37174 37175 :=
  OptReplay.advanceRup certDb 37174 [(23043,10), (332,411), (6662,67), (23374,35), (7298,58), (36382,99), (23358,51), (21821,512)] (by decide +kernel)
private theorem r37175 : OptReplay.Span certDb 37175 37176 :=
  OptReplay.advanceRup certDb 37175 [(26022,83), (25132,477), (1254,474), (325,429), (1192,27), (6662,67), (1191,43), (1105,19), (7269,2), (37163,51), (23487,99), (23488,123), (7287,58), (33894,419), (21665,512)] (by decide +kernel)
private theorem r37176 : OptReplay.Span certDb 37176 37177 :=
  OptReplay.advanceRup certDb 37176 [(37164,50), (37168,2), (37163,512)] (by decide +kernel)
private theorem r37177 : OptReplay.Span certDb 37177 37178 :=
  OptReplay.advanceRup certDb 37177 [(36382,99), (37176,512)] (by decide +kernel)
private theorem r37178 : OptReplay.Span certDb 37178 37179 :=
  OptReplay.advanceRup certDb 37178 [(27415,467), (37049,461), (1248,74), (25132,477), (1254,474), (31269,437), (325,429), (37174,443), (37175,11), (8880,410), (19423,491), (23489,395), (2025,499), (3211,419), (24402,482), (37177,59), (34838,35), (32780,123), (8888,42), (1189,51), (17980,99), (20260,512)] (by decide +kernel)
private theorem r37179 : OptReplay.Span certDb 37179 37180 :=
  OptReplay.advanceRup certDb 37179 [(34747,467), (22399,507), (19518,483), (25713,512)] (by decide +kernel)
private theorem r37180 : OptReplay.Span certDb 37180 37181 :=
  OptReplay.advanceRup certDb 37180 [(1096,35), (24607,19), (36382,59), (23222,512)] (by decide +kernel)
private theorem r37181 : OptReplay.Span certDb 37181 37182 :=
  OptReplay.advanceRup certDb 37181 [(1169,87), (1252,214), (37063,118), (5808,207), (6521,95), (36922,512)] (by decide +kernel)
private theorem r37182 : OptReplay.Span certDb 37182 37183 :=
  OptReplay.advanceRup certDb 37182 [(863,151), (923,159), (36751,512)] (by decide +kernel)
private theorem r37183 : OptReplay.Span certDb 37183 37184 :=
  OptReplay.advanceRup certDb 37183 [(1237,30), (33274,167), (6977,87), (7008,55), (1252,214), (5568,247), (1264,118), (8895,102), (6500,512)] (by decide +kernel)
private theorem r37184 : OptReplay.Span certDb 37184 37185 :=
  OptReplay.advanceRup certDb 37184 [(3521,323), (3529,275), (21387,512)] (by decide +kernel)
private theorem r37185 : OptReplay.Span certDb 37185 37186 :=
  OptReplay.advanceRup certDb 37185 [(5694,245), (31853,15), (25084,119), (24308,55), (1264,246), (36453,46), (822,151), (6896,31), (33810,512)] (by decide +kernel)
private theorem r37186 : OptReplay.Span certDb 37186 37187 :=
  OptReplay.advanceRup certDb 37186 [(34017,247), (5776,223), (5782,175), (1264,118), (1255,94), (1243,46), (6527,512)] (by decide +kernel)
private theorem r37187 : OptReplay.Span certDb 37187 37188 :=
  OptReplay.advanceRup certDb 37187 [(5694,245), (928,221), (868,237), (1252,214), (37186,231), (1258,102), (37185,6), (6863,95), (36206,118), (6897,47), (37108,207), (37110,175), (1243,512)] (by decide +kernel)
private theorem r37188 : OptReplay.Span certDb 37188 37189 :=
  OptReplay.advanceRup certDb 37188 [(6724,79), (1050,127), (6730,55), (37117,95), (6480,119), (1264,246), (37118,512)] (by decide +kernel)
private theorem r37189 : OptReplay.Span certDb 37189 37190 :=
  OptReplay.advanceRup certDb 37189 [(1264,246), (37115,223), (1255,94), (6711,47), (6689,103), (1243,174), (1258,230), (5594,512)] (by decide +kernel)
private theorem r37190 : OptReplay.Span certDb 37190 37191 :=
  OptReplay.advanceRup certDb 37190 [(37188,63), (1246,190), (35793,127), (37189,118), (34619,95), (32667,30), (1080,15), (6505,103), (22850,231), (1258,512)] (by decide +kernel)
private theorem r37191 : OptReplay.Span certDb 37191 37192 :=
  OptReplay.advanceRup certDb 37191 [(1255,222), (36922,206), (915,512)] (by decide +kernel)
private theorem r37192 : OptReplay.Span certDb 37192 37193 :=
  OptReplay.advanceRup certDb 37192 [(6476,47), (6477,31), (1243,174), (1237,158), (6112,512)] (by decide +kernel)
private theorem r37193 : OptReplay.Span certDb 37193 37194 :=
  OptReplay.advanceRup certDb 37193 [(37191,94), (37192,119), (26750,15), (1264,246), (5568,239), (822,151), (8883,512)] (by decide +kernel)
private theorem r37194 : OptReplay.Span certDb 37194 37195 :=
  OptReplay.advanceRup certDb 37194 [(5694,245), (928,221), (868,237), (37190,87), (1252,214), (37193,191), (1246,62), (1114,23), (37187,239), (28772,71), (7272,6), (25742,15), (6755,31), (23547,103), (1237,158), (1258,230), (766,255), (5944,175), (7399,512)] (by decide +kernel)
private theorem r37195 : OptReplay.Span certDb 37195 37196 :=
  OptReplay.advanceRup certDb 37195 [(1246,62), (37187,512)] (by decide +kernel)
private theorem r37196 : OptReplay.Span certDb 37196 37197 :=
  OptReplay.advanceRup certDb 37196 [(37117,63), (34619,119), (35034,247), (1264,512)] (by decide +kernel)
private theorem r37197 : OptReplay.Span certDb 37197 37198 :=
  OptReplay.advanceRup certDb 37197 [(37196,95), (1255,222), (37182,191), (36328,247), (1246,62), (1264,118), (6514,23), (37000,512)] (by decide +kernel)
private theorem r37198 : OptReplay.Span certDb 37198 37199 :=
  OptReplay.advanceRup certDb 37198 [(37197,38), (6853,95), (34845,47), (30186,31), (1255,222), (1243,174), (1237,158), (5805,512)] (by decide +kernel)
private theorem r37199 : OptReplay.Span certDb 37199 37200 :=
  OptReplay.advanceRup certDb 37199 [(1261,238), (37198,103), (1258,230), (33742,207), (34017,247), (1264,118), (34619,95), (37002,79), (1086,55), (36757,47), (22384,15), (8882,158), (32880,512)] (by decide +kernel)
private theorem r37200 : OptReplay.Span certDb 37200 37201 :=
  OptReplay.advanceRup certDb 37200 [(7280,10), (27424,99), (7270,122), (6357,512)] (by decide +kernel)
private theorem r37201 : OptReplay.Span certDb 37201 37202 :=
  OptReplay.advanceRup certDb 37201 [(34747,467), (36778,427), (32168,483), (17079,99), (1257,512)] (by decide +kernel)
private theorem r37202 : OptReplay.Span certDb 37202 37203 :=
  OptReplay.advanceRup certDb 37202 [(27817,123), (1248,458), (32117,43), (24604,512)] (by decide +kernel)
private theorem r37203 : OptReplay.Span certDb 37203 37204 :=
  OptReplay.advanceRup certDb 37203 [(27817,123), (27821,99), (1257,482), (23565,19), (1233,402), (37202,74), (27222,58), (37163,51), (23682,107), (24618,512)] (by decide +kernel)
private theorem r37204 : OptReplay.Span certDb 37204 37205 :=
  OptReplay.advanceRup certDb 37204 [(1248,458), (1257,482), (7270,26), (20416,419), (25628,499), (7057,51), (8893,512)] (by decide +kernel)
private theorem r37205 : OptReplay.Span certDb 37205 37206 :=
  OptReplay.advanceRup certDb 37205 [(1263,498), (1233,18), (8881,10), (36813,59), (6968,35), (25313,512)] (by decide +kernel)
private theorem r37206 : OptReplay.Span certDb 37206 37207 :=
  OptReplay.advanceRup certDb 37206 [(1263,498), (24647,491), (25628,483), (1257,98), (37205,402), (2016,475), (23509,418), (1254,90), (34965,512)] (by decide +kernel)
private theorem r37207 : OptReplay.Span certDb 37207 37208 :=
  OptReplay.advanceRup certDb 37207 [(382,359), (3302,335), (20475,366), (7431,352), (7416,328), (23818,327), (574,321), (7409,512)] (by decide +kernel)
private theorem r37208 : OptReplay.Span certDb 37208 37209 :=
  OptReplay.advanceRup certDb 37208 [(3246,367), (34516,334), (27371,278), (4945,512)] (by decide +kernel)
private theorem r37209 : OptReplay.Span certDb 37209 37210 :=
  OptReplay.advanceRup certDb 37209 [(631,263), (33936,310), (13938,302), (695,512)] (by decide +kernel)
private theorem r37210 : OptReplay.Span certDb 37210 37211 :=
  OptReplay.advanceRup certDb 37210 [(1121,107), (27345,59), (31036,19), (23244,512)] (by decide +kernel)
private theorem r37211 : OptReplay.Span certDb 37211 37212 :=
  OptReplay.advanceRup certDb 37211 [(32268,345), (37138,335), (32257,272), (574,353), (29417,265), (3725,297), (7431,358), (7360,270), (14028,286), (7391,302), (4562,512)] (by decide +kernel)
private theorem r37212 : OptReplay.Span certDb 37212 37213 :=
  OptReplay.advanceRup certDb 37212 [(7416,334), (382,287), (3273,303), (3262,351), (7391,296), (16667,280), (3732,512)] (by decide +kernel)
private theorem r37213 : OptReplay.Span certDb 37213 37214 :=
  OptReplay.advanceRup certDb 37213 [(37211,329), (7416,334), (32268,345), (7360,264), (28549,304), (37212,359), (7431,352), (25626,281), (36029,302), (3323,287), (3287,351), (16667,512)] (by decide +kernel)
private theorem r37214 : OptReplay.Span certDb 37214 37215 :=
  OptReplay.advanceRup certDb 37214 [(37211,329), (7416,334), (37213,270), (28691,359), (665,303), (7431,352), (36029,512)] (by decide +kernel)
private theorem r37215 : OptReplay.Span certDb 37215 37216 :=
  OptReplay.advanceRup certDb 37215 [(28691,359), (33499,287), (7431,352), (14012,256), (578,512)] (by decide +kernel)
private theorem r37216 : OptReplay.Span certDb 37216 37217 :=
  OptReplay.advanceRup certDb 37216 [(29419,257), (618,345), (14012,358), (14028,334), (3267,512)] (by decide +kernel)
private theorem r37217 : OptReplay.Span certDb 37217 37218 :=
  OptReplay.advanceRup certDb 37217 [(7360,270), (37216,329), (7416,334), (628,311), (3301,319), (4945,279), (7475,512)] (by decide +kernel)
private theorem r37218 : OptReplay.Span certDb 37218 37219 :=
  OptReplay.advanceRup certDb 37218 [(37217,264), (28492,257), (29417,329), (14012,358), (7416,334), (3267,512)] (by decide +kernel)
private theorem r37219 : OptReplay.Span certDb 37219 37220 :=
  OptReplay.advanceRup certDb 37219 [(1261,238), (8901,70), (34982,63), (6498,119), (1246,190), (1264,246), (5568,512)] (by decide +kernel)
private theorem r37220 : OptReplay.Span certDb 37220 37221 :=
  OptReplay.advanceRup certDb 37220 [(898,229), (6167,197), (5872,237), (6064,221), (838,245), (1258,102), (1255,94), (37219,110), (35708,119), (6717,71), (6690,63), (1264,246), (33359,512)] (by decide +kernel)
private theorem r37221 : OptReplay.Span certDb 37221 37222 :=
  OptReplay.advanceRup certDb 37221 [(23500,310), (628,335), (4524,359), (632,303), (7416,328), (7431,352), (7391,296), (3661,345), (29729,512)] (by decide +kernel)
private theorem r37222 : OptReplay.Span certDb 37222 37223 :=
  OptReplay.advanceRup certDb 37222 [(928,221), (33810,30), (1255,94), (32550,512)] (by decide +kernel)
private theorem r37223 : OptReplay.Span certDb 37223 37224 :=
  OptReplay.advanceRup certDb 37223 [(952,135), (951,151), (6107,191), (7356,166), (1246,62), (5615,247), (1200,55), (8886,30), (7149,79), (32550,95), (35281,118), (6513,103), (1255,220), (35284,229), (1258,512)] (by decide +kernel)
private theorem r37224 : OptReplay.Span certDb 37224 37225 :=
  OptReplay.advanceRup certDb 37224 [(930,141), (5854,237), (7353,164), (7397,252), (5964,229), (36480,118), (1258,102), (6512,512)] (by decide +kernel)
private theorem r37225 : OptReplay.Span certDb 37225 37226 :=
  OptReplay.advanceRup certDb 37225 [(5694,245), (37185,190), (1264,246), (5568,512)] (by decide +kernel)
private theorem r37226 : OptReplay.Span certDb 37226 37227 :=
  OptReplay.advanceRup certDb 37226 [(37220,181), (1200,55), (37224,221), (1255,94), (37117,87), (26696,71), (6527,119), (1152,39), (32550,31), (7004,7), (7272,22), (7299,102), (1114,111), (37225,197), (7387,164), (8901,236), (5646,245), (1264,246), (5568,191), (822,151), (8886,512)] (by decide +kernel)
private theorem r37227 : OptReplay.Span certDb 37227 37228 :=
  OptReplay.advanceRup certDb 37227 [(575,305), (36029,302), (3661,345), (33560,313), (26474,288), (29729,297), (35411,337), (3683,265), (16704,310), (7360,270), (14028,286), (5288,512)] (by decide +kernel)
private theorem r37228 : OptReplay.Span certDb 37228 37229 :=
  OptReplay.advanceRup certDb 37228 [(37221,343), (37227,353), (7431,358), (382,287), (36668,303), (7391,296), (677,265), (29814,345), (14028,512)] (by decide +kernel)
private theorem r37229 : OptReplay.Span certDb 37229 37230 :=
  OptReplay.advanceRup certDb 37229 [(547,359), (23667,319), (7431,352), (36029,302), (5079,279), (36576,512)] (by decide +kernel)
private theorem r37230 : OptReplay.Span certDb 37230 37231 :=
  OptReplay.advanceRup certDb 37230 [(37221,343), (37229,335), (7416,328), (37228,512)] (by decide +kernel)
private theorem r37231 : OptReplay.Span certDb 37231 37232 :=
  OptReplay.advanceRup certDb 37231 [(7431,352), (14012,286), (35172,361), (23663,279), (7370,272), (36026,369), (30660,337), (7511,344), (32640,313), (31125,289), (7490,296), (677,265), (7360,270), (3343,303), (33714,295), (16653,512)] (by decide +kernel)
private theorem r37232 : OptReplay.Span certDb 37232 37233 :=
  OptReplay.advanceRup certDb 37232 [(36490,263), (37230,377), (37090,257), (37231,358), (382,287), (21497,295), (36668,303), (36492,369), (7391,296), (656,337), (677,265), (7511,344), (16653,288), (31125,512)] (by decide +kernel)
private theorem r37233 : OptReplay.Span certDb 37233 37234 :=
  OptReplay.advanceRup certDb 37233 [(36490,263), (37230,377), (37232,334), (547,359), (36025,375), (36031,287), (7431,352), (14012,256), (575,305), (36027,369), (20215,512)] (by decide +kernel)
private theorem r37234 : OptReplay.Span certDb 37234 37235 :=
  OptReplay.advanceRup certDb 37234 [(36490,263), (37230,377), (37233,329), (7416,334), (547,359), (36025,375), (36031,287), (7431,352), (14012,256), (36493,369), (582,281), (36028,302), (36032,270), (665,512)] (by decide +kernel)
private theorem r37235 : OptReplay.Span certDb 37235 37236 :=
  OptReplay.advanceRup certDb 37235 [(7368,158), (1243,46), (7398,214), (37220,181), (37223,199), (7409,326), (7414,238), (37226,63), (1246,190), (863,151), (764,255), (5568,247), (7388,166), (8601,135), (36490,263), (37230,377), (37234,342), (37207,287), (23500,310), (28567,279), (628,335), (4524,359), (7370,272), (7416,328), (37231,256), (36491,512)] (by decide +kernel)
private theorem r37236 : OptReplay.Span certDb 37236 37237 :=
  OptReplay.advanceRup certDb 37236 [(7368,158), (37235,182), (35309,167), (35636,239), (1000,191), (7356,134), (7399,254), (776,512)] (by decide +kernel)
private theorem r37237 : OptReplay.Span certDb 37237 37238 :=
  OptReplay.advanceRup certDb 37237 [(26561,7), (1056,127), (6977,95), (7085,63), (8877,252), (1255,220), (36489,512)] (by decide +kernel)
private theorem r37238 : OptReplay.Span certDb 37238 37239 :=
  OptReplay.advanceRup certDb 37238 [(868,237), (897,229), (5694,245), (6167,181), (7397,252), (7386,164), (8527,141), (37194,111), (1261,238), (37199,87), (37195,190), (37182,512)] (by decide +kernel)
private theorem r37239 : OptReplay.Span certDb 37239 37240 :=
  OptReplay.advanceRup certDb 37239 [(36490,263), (37234,342), (37230,377), (37207,287), (37218,512)] (by decide +kernel)
private theorem r37240 : OptReplay.Span certDb 37240 37241 :=
  OptReplay.advanceRup certDb 37240 [(37207,287), (37218,512)] (by decide +kernel)
private theorem r37241 : OptReplay.Span certDb 37241 37242 :=
  OptReplay.advanceRup certDb 37241 [(29419,257), (29417,265), (618,345), (14012,358), (7360,270), (14028,334), (28685,294), (34515,512)] (by decide +kernel)
private theorem r37242 : OptReplay.Span certDb 37242 37243 :=
  OptReplay.advanceRup certDb 37242 [(37241,329), (7416,334), (37215,271), (7360,264), (28492,257), (14012,358), (3273,303), (7391,296), (14053,304), (4164,369), (17608,512)] (by decide +kernel)
private theorem r37243 : OptReplay.Span certDb 37243 37244 :=
  OptReplay.advanceRup certDb 37243 [(36490,263), (37240,343), (7458,278), (37242,286), (382,359), (23663,334), (3323,303), (743,271), (7431,352), (7391,296), (7360,264), (4725,512)] (by decide +kernel)
private theorem r37244 : OptReplay.Span certDb 37244 37245 :=
  OptReplay.advanceRup certDb 37244 [(37243,376), (32268,345), (37211,329), (37214,342), (7416,334), (384,351), (34628,375), (37207,287), (628,311), (3267,359), (7486,294), (7431,352), (37208,271), (25626,281), (16667,512)] (by decide +kernel)
private theorem r37245 : OptReplay.Span certDb 37245 37246 :=
  OptReplay.advanceRup certDb 37245 [(37239,327), (37244,512)] (by decide +kernel)
private theorem r37246 : OptReplay.Span certDb 37246 37247 :=
  OptReplay.advanceRup certDb 37246 [(1261,110), (35111,119), (1107,71), (6689,87), (6690,63), (6693,15), (1252,214), (35043,151), (8883,512)] (by decide +kernel)
private theorem r37247 : OptReplay.Span certDb 37247 37248 :=
  OptReplay.advanceRup certDb 37247 [(35636,183), (37182,191), (35772,151), (5805,159), (7375,512)] (by decide +kernel)
private theorem r37248 : OptReplay.Span certDb 37248 37249 :=
  OptReplay.advanceRup certDb 37248 [(34628,375), (7381,288), (7486,310), (35212,257), (3311,287), (14012,512)] (by decide +kernel)
private theorem r37249 : OptReplay.Span certDb 37249 37250 :=
  OptReplay.advanceRup certDb 37249 [(34957,451), (102,483), (25311,443), (1257,98), (34958,475), (1245,58), (1254,90), (34528,43), (36821,512)] (by decide +kernel)
private theorem r37250 : OptReplay.Span certDb 37250 37251 :=
  OptReplay.advanceRup certDb 37250 [(34957,451), (1263,498), (102,483), (35353,427), (25311,443), (34958,475), (1245,58), (1254,90), (27345,75), (22513,459), (1248,512)] (by decide +kernel)
private theorem r37251 : OptReplay.Span certDb 37251 37252 :=
  OptReplay.advanceRup certDb 37251 [(890,207), (894,183), (1252,86), (7398,174), (37117,63), (5954,191), (1246,512)] (by decide +kernel)
private theorem r37252 : OptReplay.Span certDb 37252 37253 :=
  OptReplay.advanceRup certDb 37252 [(1237,158), (5944,175), (1243,46), (766,255), (1246,62), (7399,238), (1200,55), (37186,244), (8886,180), (5398,512)] (by decide +kernel)
private theorem r37253 : OptReplay.Span certDb 37253 37254 :=
  OptReplay.advanceRup certDb 37253 [(5786,239), (5955,167), (1261,236), (8895,180), (5421,512)] (by decide +kernel)
private theorem r37254 : OptReplay.Span certDb 37254 37255 :=
  OptReplay.advanceRup certDb 37254 [(35109,103), (6477,95), (6485,79), (6492,55), (1080,15), (22850,191), (1246,62), (6566,39), (23915,512)] (by decide +kernel)
private theorem r37255 : OptReplay.Span certDb 37255 37256 :=
  OptReplay.advanceRup certDb 37255 [(33742,207), (1255,222), (5779,159), (5776,215), (8882,14), (1252,86), (6547,512)] (by decide +kernel)
private theorem r37256 : OptReplay.Span certDb 37256 37257 :=
  OptReplay.advanceRup certDb 37256 [(505,367), (665,271), (5079,279), (7468,512)] (by decide +kernel)
private theorem r37257 : OptReplay.Span certDb 37257 37258 :=
  OptReplay.advanceRup certDb 37257 [(628,311), (23500,512)] (by decide +kernel)
private theorem r37258 : OptReplay.Span certDb 37258 37259 :=
  OptReplay.advanceRup certDb 37258 [(693,289), (28468,345), (14050,512)] (by decide +kernel)
private theorem r37259 : OptReplay.Span certDb 37259 37260 :=
  OptReplay.advanceRup certDb 37259 [(36574,376), (444,512)] (by decide +kernel)
private theorem r37260 : OptReplay.Span certDb 37260 37261 :=
  OptReplay.advanceRup certDb 37260 [(37182,191), (5776,215), (1246,62), (1252,86), (6543,512)] (by decide +kernel)
private theorem r37261 : OptReplay.Span certDb 37261 37262 :=
  OptReplay.advanceRup certDb 37261 [(5319,279), (699,319), (14031,512)] (by decide +kernel)
private theorem r37262 : OptReplay.Span certDb 37262 37263 :=
  OptReplay.advanceRup certDb 37262 [(7381,294), (3829,375), (5090,319), (36031,327), (14050,512)] (by decide +kernel)
private theorem r37263 : OptReplay.Span certDb 37263 37264 :=
  OptReplay.advanceRup certDb 37263 [(37227,342), (26474,288), (3661,345), (3683,265), (3681,297), (7360,270), (14028,286), (7391,302), (33500,512)] (by decide +kernel)
private theorem r37264 : OptReplay.Span certDb 37264 37265 :=
  OptReplay.advanceRup certDb 37264 [(37083,257), (4525,303), (24292,270), (26472,288), (7391,296), (33501,287), (677,265), (3694,345), (14028,512)] (by decide +kernel)
private theorem r37265 : OptReplay.Span certDb 37265 37266 :=
  OptReplay.advanceRup certDb 37265 [(23641,279), (4562,287), (36715,512)] (by decide +kernel)
private theorem r37266 : OptReplay.Span certDb 37266 37267 :=
  OptReplay.advanceRup certDb 37266 [(7503,360), (31445,280), (3658,512)] (by decide +kernel)
private theorem r37267 : OptReplay.Span certDb 37267 37268 :=
  OptReplay.advanceRup certDb 37267 [(3657,257), (3648,337), (14010,512)] (by decide +kernel)
private theorem r37268 : OptReplay.Span certDb 37268 37269 :=
  OptReplay.advanceRup certDb 37268 [(28597,507), (23491,443), (25628,483), (23509,403), (1245,58), (7561,426), (1257,98), (35081,475), (36814,512)] (by decide +kernel)
private theorem r37269 : OptReplay.Span certDb 37269 37270 :=
  OptReplay.advanceRup certDb 37269 [(1138,99), (36404,512)] (by decide +kernel)
private theorem r37270 : OptReplay.Span certDb 37270 37271 :=
  OptReplay.advanceRup certDb 37270 [(148,483), (24647,499), (21384,512)] (by decide +kernel)
private theorem r37271 : OptReplay.Span certDb 37271 37272 :=
  OptReplay.advanceRup certDb 37271 [(33471,10), (33437,512)] (by decide +kernel)
private theorem r37272 : OptReplay.Span certDb 37272 37273 :=
  OptReplay.advanceRup certDb 37272 [(1248,458), (7324,330), (672,283), (671,299), (7476,410), (7305,42), (21501,512)] (by decide +kernel)
private theorem r37273 : OptReplay.Span certDb 37273 37274 :=
  OptReplay.advanceRup certDb 37273 [(1246,62), (1237,158), (1261,110), (37246,95), (23547,14), (6697,55), (1255,222), (1080,119), (8886,150), (1264,246), (5610,512)] (by decide +kernel)
private theorem r37274 : OptReplay.Span certDb 37274 37275 :=
  OptReplay.advanceRup certDb 37274 [(814,247), (5807,223), (1264,118), (1255,94), (6499,512)] (by decide +kernel)
private theorem r37275 : OptReplay.Span certDb 37275 37276 :=
  OptReplay.advanceRup certDb 37275 [(1246,62), (1237,158), (37273,238), (37274,151), (8886,54), (1081,119), (1132,39), (28828,86), (37197,512)] (by decide +kernel)
private theorem r37276 : OptReplay.Span certDb 37276 37277 :=
  OptReplay.advanceRup certDb 37276 [(1237,158), (1246,62), (37275,103), (1258,230), (7321,110), (1050,127), (7273,6), (6731,87), (1252,214), (37031,119), (5587,247), (1264,512)] (by decide +kernel)
private theorem r37277 : OptReplay.Span certDb 37277 37278 :=
  OptReplay.advanceRup certDb 37277 [(923,223), (5786,239), (5955,167), (5595,247), (1261,110), (8898,62), (1264,118), (6475,512)] (by decide +kernel)
private theorem r37278 : OptReplay.Span certDb 37278 37279 :=
  OptReplay.advanceRup certDb 37278 [(1237,158), (37276,190), (923,223), (1255,94), (37277,231), (1258,102), (37246,238), (5576,247), (1264,118), (24062,22), (26753,512)] (by decide +kernel)
private theorem r37279 : OptReplay.Span certDb 37279 37280 :=
  OptReplay.advanceRup certDb 37279 [(37191,94), (5618,247), (6523,119), (1264,512)] (by decide +kernel)
private theorem r37280 : OptReplay.Span certDb 37280 37281 :=
  OptReplay.advanceRup certDb 37280 [(1237,158), (37278,70), (34439,87), (1252,214), (7308,54), (37279,191), (1246,62), (26696,95), (28772,111), (6559,119), (1193,39), (1255,222), (1261,238), (34436,512)] (by decide +kernel)
private theorem r37281 : OptReplay.Span certDb 37281 37282 :=
  OptReplay.advanceRup certDb 37281 [(1246,62), (32550,95), (34111,55), (1255,222), (7308,86), (6543,119), (35775,15), (1264,246), (22842,175), (36328,239), (761,255), (7399,512)] (by decide +kernel)
private theorem r37282 : OptReplay.Span certDb 37282 37283 :=
  OptReplay.advanceRup certDb 37282 [(1255,222), (37191,215), (5582,231), (1252,86), (1258,102), (35279,512)] (by decide +kernel)
private theorem r37283 : OptReplay.Span certDb 37283 37284 :=
  OptReplay.advanceRup certDb 37283 [(1264,246), (37282,94), (28972,71), (32550,63), (33503,15), (1055,127), (33359,206), (7309,110), (35045,215), (35109,103), (6723,23), (33395,38), (1252,86), (6973,55), (33313,512)] (by decide +kernel)
private theorem r37284 : OptReplay.Span certDb 37284 37285 :=
  OptReplay.advanceRup certDb 37284 [(32550,63), (1055,127), (6477,111), (7309,512)] (by decide +kernel)
private theorem r37285 : OptReplay.Span certDb 37285 37286 :=
  OptReplay.advanceRup certDb 37285 [(37280,30), (37281,190), (37283,118), (37284,95), (1255,222), (37191,215), (922,167), (1252,86), (6543,63), (1086,55), (6547,15), (35947,103), (37114,247), (8895,512)] (by decide +kernel)
private theorem r37286 : OptReplay.Span certDb 37286 37287 :=
  OptReplay.advanceRup certDb 37286 [(1255,222), (37191,215), (37182,239), (1252,86), (1261,110), (6481,512)] (by decide +kernel)
private theorem r37287 : OptReplay.Span certDb 37287 37288 :=
  OptReplay.advanceRup certDb 37287 [(37286,94), (6500,103), (6477,111), (1258,230), (1261,238), (5786,159), (37183,512)] (by decide +kernel)
private theorem r37288 : OptReplay.Span certDb 37288 37289 :=
  OptReplay.advanceRup certDb 37288 [(37287,119), (1264,246), (37282,94), (28972,71), (32550,63), (33503,15), (1055,127), (6977,87), (6721,111), (7013,39), (33359,206), (32953,512)] (by decide +kernel)
private theorem r37289 : OptReplay.Span certDb 37289 37290 :=
  OptReplay.advanceRup certDb 37289 [(7386,164), (37288,191), (1246,62), (32550,95), (6896,103), (34111,55), (7085,87), (23558,70), (1255,222), (1258,230), (1252,214), (28772,111), (21606,512)] (by decide +kernel)
private theorem r37290 : OptReplay.Span certDb 37290 37291 :=
  OptReplay.advanceRup certDb 37290 [(1246,62), (37275,103), (37276,70), (1057,127), (7197,7), (7273,512)] (by decide +kernel)
private theorem r37291 : OptReplay.Span certDb 37291 37292 :=
  OptReplay.advanceRup certDb 37291 [(23559,119), (37117,87), (1264,246), (1252,214), (5618,512)] (by decide +kernel)
private theorem r37292 : OptReplay.Span certDb 37292 37293 :=
  OptReplay.advanceRup certDb 37292 [(923,223), (1255,94), (5618,247), (6102,207), (1264,118), (6476,111), (37104,23), (37105,512)] (by decide +kernel)
private theorem r37293 : OptReplay.Span certDb 37293 37294 :=
  OptReplay.advanceRup certDb 37293 [(37285,46), (37289,31), (1237,158), (37290,190), (923,223), (774,255), (1255,94), (37291,63), (37292,215), (1252,86), (7425,246), (34619,119), (33498,39), (1172,55), (33272,512)] (by decide +kernel)
private theorem r37294 : OptReplay.Span certDb 37294 37295 :=
  OptReplay.advanceRup certDb 37294 [(37182,223), (1255,94), (1148,31), (1145,87), (1147,71), (1237,158), (37063,118), (37277,231), (6497,103), (1258,512)] (by decide +kernel)
private theorem r37295 : OptReplay.Span certDb 37295 37296 :=
  OptReplay.advanceRup certDb 37295 [(923,223), (37277,95), (1255,512)] (by decide +kernel)
private theorem r37296 : OptReplay.Span certDb 37296 37297 :=
  OptReplay.advanceRup certDb 37296 [(37294,239), (1261,110), (1106,103), (1108,71), (1258,230), (37295,159), (1237,30), (1148,95), (6740,7), (22850,14), (32492,512)] (by decide +kernel)
private theorem r37297 : OptReplay.Span certDb 37297 37298 :=
  OptReplay.advanceRup certDb 37297 [(1106,103), (1109,47), (6735,31), (6714,95), (1050,127), (6724,87), (1258,230), (1237,158), (34159,215), (1252,512)] (by decide +kernel)
private theorem r37298 : OptReplay.Span certDb 37298 37299 :=
  OptReplay.advanceRup certDb 37298 [(37296,191), (1237,158), (37275,103), (1258,230), (34017,247), (5779,223), (5793,151), (1264,118), (1255,94), (8886,54), (6520,512)] (by decide +kernel)
private theorem r37299 : OptReplay.Span certDb 37299 37300 :=
  OptReplay.advanceRup certDb 37299 [(37293,78), (37296,191), (1246,62), (37297,111), (1261,238), (37298,30), (1148,95), (33606,55), (7149,47), (20453,6), (7068,87), (7151,39), (1135,103), (1059,127), (29335,15), (1225,23), (33955,512)] (by decide +kernel)
private theorem r37300 : OptReplay.Span certDb 37300 37301 :=
  OptReplay.advanceRup certDb 37300 [(5854,237), (785,253), (8639,173), (7397,512)] (by decide +kernel)
private theorem r37301 : OptReplay.Span certDb 37301 37302 :=
  OptReplay.advanceRup certDb 37301 [(993,197), (7387,164), (904,229), (1043,141), (35185,181), (37299,244), (8514,512)] (by decide +kernel)
private theorem r37302 : OptReplay.Span certDb 37302 37303 :=
  OptReplay.advanceRup certDb 37302 [(37301,253), (7424,244), (7397,172), (5696,512)] (by decide +kernel)
private theorem r37303 : OptReplay.Span certDb 37303 37304 :=
  OptReplay.advanceRup certDb 37303 [(31661,500), (325,429), (34711,453), (36929,389), (25282,461), (23642,437), (7562,512)] (by decide +kernel)
private theorem r37304 : OptReplay.Span certDb 37304 37305 :=
  OptReplay.advanceRup certDb 37304 [(36913,412), (27726,493), (7568,452), (1515,512)] (by decide +kernel)
private theorem r37305 : OptReplay.Span certDb 37305 37306 :=
  OptReplay.advanceRup certDb 37305 [(26100,389), (36916,404), (36869,412), (23696,492), (27806,512)] (by decide +kernel)
private theorem r37306 : OptReplay.Span certDb 37306 37307 :=
  OptReplay.advanceRup certDb 37306 [(37299,253), (7424,512)] (by decide +kernel)
private theorem r37307 : OptReplay.Span certDb 37307 37308 :=
  OptReplay.advanceRup certDb 37307 [(7416,328), (37211,321), (37263,353), (7409,326), (7431,358), (24432,311), (37264,343), (7496,302), (37265,271), (7360,264), (19436,337), (677,297), (31223,305), (16704,512)] (by decide +kernel)
private theorem r37308 : OptReplay.Span certDb 37308 37309 :=
  OptReplay.advanceRup certDb 37308 [(37245,321), (37236,512)] (by decide +kernel)
private theorem r37309 : OptReplay.Span certDb 37309 37310 :=
  OptReplay.advanceRup certDb 37309 [(1234,22), (35101,103), (36840,207), (35467,87), (27738,15), (1258,230), (8882,158), (1252,214), (5930,512)] (by decide +kernel)
private theorem r37310 : OptReplay.Span certDb 37310 37311 :=
  OptReplay.advanceRup certDb 37310 [(818,247), (6035,167), (35939,231), (954,183), (7388,512)] (by decide +kernel)
private theorem r37311 : OptReplay.Span certDb 37311 37312 :=
  OptReplay.advanceRup certDb 37311 [(35947,103), (1258,230), (35935,247), (1240,38), (8895,54), (6736,79), (23600,63), (35938,512)] (by decide +kernel)
private theorem r37312 : OptReplay.Span certDb 37312 37313 :=
  OptReplay.advanceRup certDb 37312 [(7424,244), (37310,215), (1252,86), (35947,103), (1258,230), (37311,166), (6049,159), (5932,207), (8882,512)] (by decide +kernel)
private theorem r37313 : OptReplay.Span certDb 37313 37314 :=
  OptReplay.advanceRup certDb 37313 [(34743,127), (34739,47), (8889,512)] (by decide +kernel)
private theorem r37314 : OptReplay.Span certDb 37314 37315 :=
  OptReplay.advanceRup certDb 37314 [(7424,244), (37309,150), (37312,512)] (by decide +kernel)
private theorem r37315 : OptReplay.Span certDb 37315 37316 :=
  OptReplay.advanceRup certDb 37315 [(37313,15), (8889,126), (1053,87), (1047,119), (1055,31), (6235,79), (6238,23), (6237,39), (35024,63), (25251,71), (35104,103), (34273,207), (33429,512)] (by decide +kernel)
private theorem r37316 : OptReplay.Span certDb 37316 37317 :=
  OptReplay.advanceRup certDb 37316 [(37313,15), (37314,94), (37315,46), (6720,39), (1051,127), (6711,87), (6721,31), (1240,166), (35103,231), (34198,151), (1237,158), (921,199), (35738,207), (7414,512)] (by decide +kernel)
private theorem r37317 : OptReplay.Span certDb 37317 37318 :=
  OptReplay.advanceRup certDb 37317 [(931,221), (1255,94), (871,237), (1261,110), (5466,253), (897,229), (957,213), (990,165), (6720,39), (1051,127), (6711,87), (6721,31), (1240,166), (35103,231), (35260,246), (1252,214), (5615,199), (5611,207), (7414,512)] (by decide +kernel)
private theorem r37318 : OptReplay.Span certDb 37318 37319 :=
  OptReplay.advanceRup certDb 37318 [(957,213), (931,221), (5466,253), (7424,244), (6165,157), (897,229), (7355,132), (8570,141), (6163,181), (6164,173), (991,149), (990,165), (871,237), (1261,110), (37316,223), (1255,94), (37317,47), (1243,174), (8889,126), (1053,87), (6237,39), (1252,214), (1240,166), (35438,512)] (by decide +kernel)
private theorem r37319 : OptReplay.Span certDb 37319 37320 :=
  OptReplay.advanceRup certDb 37319 [(1255,94), (21804,151), (1234,22), (36057,78), (36033,512)] (by decide +kernel)
private theorem r37320 : OptReplay.Span certDb 37320 37321 :=
  OptReplay.advanceRup certDb 37320 [(6977,31), (27462,55), (8886,512)] (by decide +kernel)
private theorem r37321 : OptReplay.Span certDb 37321 37322 :=
  OptReplay.advanceRup certDb 37321 [(1148,79), (32550,63), (1055,127), (6723,111), (6532,119), (7015,39), (6998,71), (1249,206), (1261,238), (1264,246), (32957,512)] (by decide +kernel)
private theorem r37322 : OptReplay.Span certDb 37322 37323 :=
  OptReplay.advanceRup certDb 37322 [(20197,310), (695,512)] (by decide +kernel)
private theorem r37323 : OptReplay.Span certDb 37323 37324 :=
  OptReplay.advanceRup certDb 37323 [(7391,302), (3282,295), (3283,271), (14008,512)] (by decide +kernel)
private theorem r37324 : OptReplay.Span certDb 37324 37325 :=
  OptReplay.advanceRup certDb 37324 [(3251,367), (392,263), (37322,303), (23569,295), (23198,271), (7457,512)] (by decide +kernel)
private theorem r37325 : OptReplay.Span certDb 37325 37326 :=
  OptReplay.advanceRup certDb 37325 [(36947,87), (1252,214), (818,247), (915,207), (1264,118), (1249,78), (37062,512)] (by decide +kernel)
private theorem r37326 : OptReplay.Span certDb 37326 37327 :=
  OptReplay.advanceRup certDb 37326 [(1252,214), (5796,239), (915,207), (1249,78), (36828,512)] (by decide +kernel)
private theorem r37327 : OptReplay.Span certDb 37327 37328 :=
  OptReplay.advanceRup certDb 37327 [(818,247), (915,207), (6035,167), (1264,118), (1249,78), (1240,38), (6535,512)] (by decide +kernel)
private theorem r37328 : OptReplay.Span certDb 37328 37329 :=
  OptReplay.advanceRup certDb 37328 [(29666,287), (21488,295), (7377,280), (7381,288), (3726,512)] (by decide +kernel)
private theorem r37329 : OptReplay.Span certDb 37329 37330 :=
  OptReplay.advanceRup certDb 37329 [(7381,288), (3726,281), (3703,337), (7377,286), (7420,342), (664,311), (3808,375), (7486,512)] (by decide +kernel)
private theorem r37330 : OptReplay.Span certDb 37330 37331 :=
  OptReplay.advanceRup certDb 37330 [(34481,361), (37328,359), (37329,294), (20443,303), (14055,312), (3673,353), (444,281), (3702,337), (16660,262), (7420,342), (37141,512)] (by decide +kernel)
private theorem r37331 : OptReplay.Span certDb 37331 37332 :=
  OptReplay.advanceRup certDb 37331 [(36025,375), (36031,512)] (by decide +kernel)
private theorem r37332 : OptReplay.Span certDb 37332 37333 :=
  OptReplay.advanceRup certDb 37332 [(7377,286), (382,359), (37324,319), (3251,367), (37331,335), (7405,312), (20475,343), (23663,279), (14073,360), (7420,336), (14031,304), (4472,512)] (by decide +kernel)
private theorem r37333 : OptReplay.Span certDb 37333 37334 :=
  OptReplay.advanceRup certDb 37333 [(27831,10), (23487,512)] (by decide +kernel)
private theorem r37334 : OptReplay.Span certDb 37334 37335 :=
  OptReplay.advanceRup certDb 37334 [(23818,367), (20475,512)] (by decide +kernel)
private theorem r37335 : OptReplay.Span certDb 37335 37336 :=
  OptReplay.advanceRup certDb 37335 [(34481,361), (27489,257), (7377,286), (7405,318), (14055,302), (18506,263), (4957,343), (4551,359), (16660,352), (7420,336), (3666,512)] (by decide +kernel)
private theorem r37336 : OptReplay.Span certDb 37336 37337 :=
  OptReplay.advanceRup certDb 37336 [(631,327), (32175,303), (25388,279), (35321,512)] (by decide +kernel)
private theorem r37337 : OptReplay.Span certDb 37337 37338 :=
  OptReplay.advanceRup certDb 37337 [(7377,286), (27489,257), (34481,361), (37330,335), (37335,312), (33575,329), (692,273), (3673,353), (3702,337), (20173,369), (34625,289), (34687,304), (7420,342), (7381,294), (37336,263), (16660,358), (4563,279), (4529,303), (24430,327), (35321,512)] (by decide +kernel)
private theorem r37338 : OptReplay.Span certDb 37338 37339 :=
  OptReplay.advanceRup certDb 37338 [(646,339), (5161,267), (3558,347), (31791,275), (35372,371), (23914,512)] (by decide +kernel)
private theorem r37339 : OptReplay.Span certDb 37339 37340 :=
  OptReplay.advanceRup certDb 37339 [(3311,343), (3226,375), (33916,295), (13967,512)] (by decide +kernel)
private theorem r37340 : OptReplay.Span certDb 37340 37341 :=
  OptReplay.advanceRup certDb 37340 [(499,289), (497,337), (7381,294), (7420,342), (25755,265), (37208,271), (7360,512)] (by decide +kernel)
private theorem r37341 : OptReplay.Span certDb 37341 37342 :=
  OptReplay.advanceRup certDb 37341 [(33452,26), (23437,91), (34528,99), (28409,11), (1257,482), (27822,512)] (by decide +kernel)
private theorem r37342 : OptReplay.Span certDb 37342 37343 :=
  OptReplay.advanceRup certDb 37342 [(3341,295), (3343,271), (13942,512)] (by decide +kernel)
private theorem r37343 : OptReplay.Span certDb 37343 37344 :=
  OptReplay.advanceRup certDb 37343 [(3344,279), (3283,359), (7286,274), (7336,354), (23648,512)] (by decide +kernel)
private theorem r37344 : OptReplay.Span certDb 37344 37345 :=
  OptReplay.advanceRup certDb 37344 [(527,363), (645,339), (3481,371), (7520,360), (7510,336), (7522,368), (4077,512)] (by decide +kernel)
private theorem r37345 : OptReplay.Span certDb 37345 37346 :=
  OptReplay.advanceRup certDb 37345 [(22749,451), (158,403), (21381,512)] (by decide +kernel)
private theorem r37346 : OptReplay.Span certDb 37346 37347 :=
  OptReplay.advanceRup certDb 37346 [(158,491), (36557,442), (3171,512)] (by decide +kernel)
private theorem r37347 : OptReplay.Span certDb 37347 37348 :=
  OptReplay.advanceRup certDb 37347 [(34737,55), (30015,512)] (by decide +kernel)
private theorem r37348 : OptReplay.Span certDb 37348 37349 :=
  OptReplay.advanceRup certDb 37348 [(4866,275), (13961,314), (36522,370), (4018,512)] (by decide +kernel)
private theorem r37349 : OptReplay.Span certDb 37349 37350 :=
  OptReplay.advanceRup certDb 37349 [(5271,315), (24540,275), (13961,512)] (by decide +kernel)
private theorem r37350 : OptReplay.Span certDb 37350 37351 :=
  OptReplay.advanceRup certDb 37350 [(7320,98), (6621,27), (34528,43), (33382,3), (22634,501), (36326,512)] (by decide +kernel)
private theorem r37351 : OptReplay.Span certDb 37351 37352 :=
  OptReplay.advanceRup certDb 37351 [(27344,498), (2017,512)] (by decide +kernel)
private theorem r37352 : OptReplay.Span certDb 37352 37353 :=
  OptReplay.advanceRup certDb 37352 [(21387,400), (7510,464), (280,512)] (by decide +kernel)
private theorem r37353 : OptReplay.Span certDb 37353 37354 :=
  OptReplay.advanceRup certDb 37353 [(36806,213), (1252,214), (35103,252), (5944,175), (5399,173), (1243,512)] (by decide +kernel)
private theorem r37354 : OptReplay.Span certDb 37354 37355 :=
  OptReplay.advanceRup certDb 37354 [(899,157), (28772,63), (7288,54), (6742,47), (6486,119), (34439,87), (1108,79), (37347,15), (25251,127), (33839,39), (17245,173), (1243,174), (1264,246), (17246,167), (1240,164), (5964,221), (5979,189), (5982,141), (5969,213), (1246,190), (37193,215), (1252,512)] (by decide +kernel)
private theorem r37355 : OptReplay.Span certDb 37355 37356 :=
  OptReplay.advanceRup certDb 37355 [(28772,63), (7288,54), (6486,119), (34439,87), (1108,79), (37347,15), (25251,127), (33839,39), (17245,173), (6742,47), (1107,103), (37354,244), (36806,213), (778,253), (831,165), (35054,167), (1240,512)] (by decide +kernel)
private theorem r37356 : OptReplay.Span certDb 37356 37357 :=
  OptReplay.advanceRup certDb 37356 [(28772,63), (7288,54), (6486,119), (6742,47), (34439,87), (37347,15), (25251,127), (1108,79), (33839,39), (1107,103), (17245,173), (1243,174), (37355,205), (1249,206), (34274,212), (32868,151), (6158,191), (6161,167), (1234,148), (34999,252), (1240,164), (21605,512)] (by decide +kernel)
private theorem r37357 : OptReplay.Span certDb 37357 37358 :=
  OptReplay.advanceRup certDb 37357 [(28772,63), (7288,54), (6486,119), (6742,47), (34439,87), (37347,15), (25251,127), (1108,79), (33839,39), (1107,103), (37356,229), (1258,230), (890,207), (1249,204), (37353,245), (1264,246), (5587,215), (17252,172), (1252,212), (959,512)] (by decide +kernel)
private theorem r37358 : OptReplay.Span certDb 37358 37359 :=
  OptReplay.advanceRup certDb 37358 [(959,173), (36806,245), (17252,247), (1264,512)] (by decide +kernel)
private theorem r37359 : OptReplay.Span certDb 37359 37360 :=
  OptReplay.advanceRup certDb 37359 [(982,141), (37358,213), (35103,252), (5400,245), (792,189), (5422,237), (7365,148), (37122,512)] (by decide +kernel)
private theorem r37360 : OptReplay.Span certDb 37360 37361 :=
  OptReplay.advanceRup certDb 37360 [(33839,39), (37359,205), (1249,206), (36089,150), (33614,512)] (by decide +kernel)
private theorem r37361 : OptReplay.Span certDb 37361 37362 :=
  OptReplay.advanceRup certDb 37361 [(37347,15), (25251,127), (1107,103), (28772,63), (1108,79), (7288,54), (34439,87), (33839,39), (37357,159), (6742,47), (6486,119), (1237,156), (37360,231), (1258,228), (17245,173), (37355,205), (903,181), (784,253), (1243,174), (1249,206), (7396,212), (34999,190), (950,215), (34273,223), (34275,245), (5962,221), (773,255), (16486,512)] (by decide +kernel)
private theorem r37362 : OptReplay.Span certDb 37362 37363 :=
  OptReplay.advanceRup certDb 37362 [(784,253), (905,133), (8877,512)] (by decide +kernel)
private theorem r37363 : OptReplay.Span certDb 37363 37364 :=
  OptReplay.advanceRup certDb 37363 [(8877,132), (1258,228), (37362,157), (1249,206), (964,173), (7397,188), (36612,221), (1255,222), (7366,140), (915,215), (6041,175), (8646,181), (8894,512)] (by decide +kernel)
private theorem r37364 : OptReplay.Span certDb 37364 37365 :=
  OptReplay.advanceRup certDb 37364 [(1249,206), (34039,237), (1258,228), (8877,132), (904,165), (1240,166), (37363,213), (1252,214), (32964,246), (17228,512)] (by decide +kernel)
private theorem r37365 : OptReplay.Span certDb 37365 37366 :=
  OptReplay.advanceRup certDb 37365 [(778,245), (915,223), (1255,220), (32399,164), (5432,512)] (by decide +kernel)
private theorem r37366 : OptReplay.Span certDb 37366 37367 :=
  OptReplay.advanceRup certDb 37366 [(1249,206), (34039,237), (1258,228), (37362,157), (37364,252), (778,245), (37365,215), (1252,212), (36811,197), (789,173), (5434,165), (786,221), (1240,166), (7387,188), (37053,247), (35309,183), (5460,181), (16471,512)] (by decide +kernel)
private theorem r37367 : OptReplay.Span certDb 37367 37368 :=
  OptReplay.advanceRup certDb 37367 [(1258,228), (1249,206), (37366,158), (918,223), (1255,220), (32638,151), (32397,164), (1234,148), (933,189), (6072,181), (6058,213), (5432,253), (1246,190), (32964,246), (33191,512)] (by decide +kernel)
private theorem r37368 : OptReplay.Span certDb 37368 37369 :=
  OptReplay.advanceRup certDb 37368 [(5964,221), (831,245), (5969,213), (7424,512)] (by decide +kernel)
private theorem r37369 : OptReplay.Span certDb 37369 37370 :=
  OptReplay.advanceRup certDb 37369 [(1258,228), (37368,165), (1240,166), (923,191), (34022,239), (6048,175), (770,255), (7399,512)] (by decide +kernel)
private theorem r37370 : OptReplay.Span certDb 37370 37371 :=
  OptReplay.advanceRup certDb 37370 [(1258,228), (37368,165), (1240,166), (37369,223), (1255,220), (926,213), (5963,189), (34167,191), (1246,512)] (by decide +kernel)
private theorem r37371 : OptReplay.Span certDb 37371 37372 :=
  OptReplay.advanceRup certDb 37371 [(5429,221), (5433,213), (5436,189), (37286,191), (1246,512)] (by decide +kernel)
private theorem r37372 : OptReplay.Span certDb 37372 37373 :=
  OptReplay.advanceRup certDb 37372 [(1258,228), (37368,165), (1240,166), (35309,183), (898,181), (34022,239), (819,247), (35967,150), (16471,244), (34198,212), (5660,512)] (by decide +kernel)
private theorem r37373 : OptReplay.Span certDb 37373 37374 :=
  OptReplay.advanceRup certDb 37373 [(7308,46), (7330,118), (1258,228), (34039,237), (37367,204), (37371,253), (37370,159), (8877,132), (37372,223), (1255,220), (5963,189), (33956,148), (37300,512)] (by decide +kernel)
private theorem r37374 : OptReplay.Span certDb 37374 37375 :=
  OptReplay.advanceRup certDb 37374 [(1252,214), (32964,207), (8904,222), (33785,512)] (by decide +kernel)
private theorem r37375 : OptReplay.Span certDb 37375 37376 :=
  OptReplay.advanceRup certDb 37375 [(35907,413), (25132,421), (31992,469), (20104,500), (26505,388), (21449,509), (1924,429), (35182,405), (7442,504), (7390,424), (7369,400), (1735,512)] (by decide +kernel)
private theorem r37376 : OptReplay.Span certDb 37376 37377 :=
  OptReplay.advanceRup certDb 37376 [(31200,505), (2117,409), (2112,385), (7528,512)] (by decide +kernel)
private theorem r37377 : OptReplay.Span certDb 37377 37378 :=
  OptReplay.advanceRup certDb 37377 [(1901,397), (1949,429), (35179,512)] (by decide +kernel)
private theorem r37378 : OptReplay.Span certDb 37378 37379 :=
  OptReplay.advanceRup certDb 37378 [(1401,509), (27357,405), (7442,504), (23455,388), (7369,400), (1964,429), (1735,425), (7390,512)] (by decide +kernel)
private theorem r37379 : OptReplay.Span certDb 37379 37380 :=
  OptReplay.advanceRup certDb 37379 [(321,445), (27862,512)] (by decide +kernel)
private theorem r37380 : OptReplay.Span certDb 37380 37381 :=
  OptReplay.advanceRup certDb 37380 [(5507,249), (6097,217), (7421,512)] (by decide +kernel)
private theorem r37381 : OptReplay.Span certDb 37381 37382 :=
  OptReplay.advanceRup certDb 37381 [(881,137), (5902,217), (14017,512)] (by decide +kernel)
private theorem r37382 : OptReplay.Span certDb 37382 37383 :=
  OptReplay.advanceRup certDb 37382 [(37380,177), (7392,512)] (by decide +kernel)
private theorem r37383 : OptReplay.Span certDb 37383 37384 :=
  OptReplay.advanceRup certDb 37383 [(7438,500), (14075,468), (94,405), (258,453), (7369,400), (7408,448), (1735,512)] (by decide +kernel)
private theorem r37384 : OptReplay.Span certDb 37384 37385 :=
  OptReplay.advanceRup certDb 37384 [(25714,493), (36060,453), (37377,485), (1421,413), (20,477), (1401,437), (1411,445), (34702,420), (35171,59), (24901,512)] (by decide +kernel)
private theorem r37385 : OptReplay.Span certDb 37385 37386 :=
  OptReplay.advanceRup certDb 37385 [(1704,505), (357,385), (2854,409), (7528,512)] (by decide +kernel)
private theorem r37386 : OptReplay.Span certDb 37386 37387 :=
  OptReplay.advanceRup certDb 37386 [(1698,449), (59,489), (1696,457), (7566,512)] (by decide +kernel)
private theorem r37387 : OptReplay.Span certDb 37387 37388 :=
  OptReplay.advanceRup certDb 37387 [(937,217), (34385,161), (970,193), (974,145), (7383,184), (7361,136), (21789,512)] (by decide +kernel)
private theorem r37388 : OptReplay.Span certDb 37388 37389 :=
  OptReplay.advanceRup certDb 37388 [(23959,137), (7361,144), (997,193), (1013,185), (6089,217), (22864,161), (7383,512)] (by decide +kernel)
private theorem r37389 : OptReplay.Span certDb 37389 37390 :=
  OptReplay.advanceRup certDb 37389 [(37388,177), (37387,209), (21789,137), (21803,217), (7361,144), (7421,248), (6013,225), (8550,161), (7382,512)] (by decide +kernel)
private theorem r37390 : OptReplay.Span certDb 37390 37391 :=
  OptReplay.advanceRup certDb 37390 [(1090,15), (1088,55), (35810,23), (36599,95), (36984,127), (34056,237), (8882,140), (7282,30), (1261,110), (5982,229), (35109,103), (6566,63), (6493,47), (8895,180), (1246,188), (33418,512)] (by decide +kernel)
private theorem r37391 : OptReplay.Span certDb 37391 37392 :=
  OptReplay.advanceRup certDb 37391 [(1088,55), (37002,87), (6557,31), (6484,111), (26727,103), (36589,126), (6551,71), (1252,212), (1237,156), (1047,95), (6220,63), (35816,512)] (by decide +kernel)
private theorem r37392 : OptReplay.Span certDb 37392 37393 :=
  OptReplay.advanceRup certDb 37392 [(1090,15), (1088,55), (1249,204), (36599,95), (37390,220), (34056,237), (7282,30), (5964,229), (6063,181), (1261,110), (35109,103), (8895,512)] (by decide +kernel)
private theorem r37393 : OptReplay.Span certDb 37393 37394 :=
  OptReplay.advanceRup certDb 37393 [(1088,55), (1090,15), (37392,78), (6557,31), (6484,111), (26727,103), (36589,126), (1237,156), (1261,236), (1047,95), (6220,63), (17519,173), (17520,253), (34056,205), (1246,188), (933,221), (17622,213), (35020,512)] (by decide +kernel)
private theorem r37394 : OptReplay.Span certDb 37394 37395 :=
  OptReplay.advanceRup certDb 37394 [(17520,253), (17521,173), (35020,212), (17622,189), (34078,149), (8882,140), (34063,181), (36927,229), (8895,512)] (by decide +kernel)
private theorem r37395 : OptReplay.Span certDb 37395 37396 :=
  OptReplay.advanceRup certDb 37395 [(37002,87), (7153,23), (32510,47), (6214,127), (17599,512)] (by decide +kernel)
private theorem r37396 : OptReplay.Span certDb 37396 37397 :=
  OptReplay.advanceRup certDb 37396 [(37394,220), (5832,229), (6071,181), (8895,512)] (by decide +kernel)
private theorem r37397 : OptReplay.Span certDb 37397 37398 :=
  OptReplay.advanceRup certDb 37397 [(919,207), (1249,78), (924,167), (1240,164), (925,159), (820,247), (1237,156), (32668,62), (37395,15), (37396,512)] (by decide +kernel)
private theorem r37398 : OptReplay.Span certDb 37398 37399 :=
  OptReplay.advanceRup certDb 37398 [(820,247), (1264,118), (919,207), (1249,78), (37002,87), (924,167), (1240,164), (17520,253), (37397,30), (6558,23), (6213,127), (17599,46), (7149,63), (1246,188), (933,221), (17622,213), (7424,512)] (by decide +kernel)
private theorem r37399 : OptReplay.Span certDb 37399 37400 :=
  OptReplay.advanceRup certDb 37399 [(1261,236), (6211,127), (31333,15), (1185,47), (33606,31), (34078,149), (1237,156), (34068,212), (34101,512)] (by decide +kernel)
private theorem r37400 : OptReplay.Span certDb 37400 37401 :=
  OptReplay.advanceRup certDb 37400 [(1261,236), (820,247), (1264,118), (919,207), (1249,78), (37002,87), (924,167), (1240,164), (925,159), (37399,55), (37398,102), (28600,47), (1046,127), (35286,31), (29161,15), (1237,156), (34078,149), (34068,212), (34101,512)] (by decide +kernel)
private theorem r37401 : OptReplay.Span certDb 37401 37402 :=
  OptReplay.advanceRup certDb 37401 [(919,207), (1249,78), (924,167), (1240,164), (820,247), (1264,118), (1261,236), (37400,94), (1047,127), (6497,103), (6521,47), (6520,55), (17563,512)] (by decide +kernel)
private theorem r37402 : OptReplay.Span certDb 37402 37403 :=
  OptReplay.advanceRup certDb 37402 [(820,247), (1264,118), (919,207), (1249,78), (37002,87), (37401,110), (1079,23), (1045,127), (1106,103), (6483,55), (6473,95), (37059,151), (34358,512)] (by decide +kernel)
private theorem r37403 : OptReplay.Span certDb 37403 37404 :=
  OptReplay.advanceRup certDb 37403 [(7299,118), (1045,127), (1079,23), (37002,87), (37059,151), (34358,512)] (by decide +kernel)
private theorem r37404 : OptReplay.Span certDb 37404 37405 :=
  OptReplay.advanceRup certDb 37404 [(7299,118), (1240,164), (35127,181), (5964,229), (8895,512)] (by decide +kernel)
private theorem r37405 : OptReplay.Span certDb 37405 37406 :=
  OptReplay.advanceRup certDb 37405 [(1240,164), (7299,118), (1080,15), (34056,237), (37403,79), (23915,63), (7282,30), (32738,87), (33702,46), (37404,221), (8882,140), (5982,229), (35972,149), (8895,180), (6166,197), (839,245), (35184,512)] (by decide +kernel)
private theorem r37406 : OptReplay.Span certDb 37406 37407 :=
  OptReplay.advanceRup certDb 37406 [(34737,15), (6483,79), (6492,31), (7282,512)] (by decide +kernel)
private theorem r37407 : OptReplay.Span certDb 37407 37408 :=
  OptReplay.advanceRup certDb 37407 [(925,159), (919,207), (5646,245), (34610,189), (869,173), (34056,14), (6569,47), (6563,63), (1243,174), (1246,190), (6045,512)] (by decide +kernel)
private theorem r37408 : OptReplay.Span certDb 37408 37409 :=
  OptReplay.advanceRup certDb 37408 [(925,159), (36751,150), (865,512)] (by decide +kernel)
private theorem r37409 : OptReplay.Span certDb 37409 37410 :=
  OptReplay.advanceRup certDb 37409 [(37406,111), (1086,87), (1089,23), (919,207), (924,167), (925,159), (1240,164), (37408,239), (1261,236), (37407,205), (1249,78), (6550,71), (6211,127), (1185,47), (33606,31), (6554,15), (1237,156), (34078,149), (34091,230), (33626,245), (1234,150), (34069,215), (5937,183), (37402,190), (7398,174), (6045,512)] (by decide +kernel)
private theorem r37410 : OptReplay.Span certDb 37410 37411 :=
  OptReplay.advanceRup certDb 37410 [(1255,220), (37406,111), (1261,236), (36449,253), (1086,87), (1089,23), (6550,71), (6211,127), (1185,47), (33606,31), (34117,215), (8904,212), (7425,254), (34102,512)] (by decide +kernel)
private theorem r37411 : OptReplay.Span certDb 37411 37412 :=
  OptReplay.advanceRup certDb 37411 [(826,247), (37406,111), (1261,236), (1089,23), (37410,79), (1249,206), (34419,175), (34048,166), (5948,191), (5361,255), (7399,512)] (by decide +kernel)
private theorem r37412 : OptReplay.Span certDb 37412 37413 :=
  OptReplay.advanceRup certDb 37412 [(1255,220), (36449,253), (5832,157), (5829,213), (1237,30), (8904,126), (33702,46), (6329,512)] (by decide +kernel)
private theorem r37413 : OptReplay.Span certDb 37413 37414 :=
  OptReplay.advanceRup certDb 37413 [(826,247), (37409,223), (1255,220), (37406,111), (1261,236), (36449,253), (1086,87), (1089,23), (37412,229), (1258,230), (37410,79), (37411,204), (7282,30), (34048,166), (869,173), (929,157), (926,213), (33482,245), (5852,189), (5854,149), (34111,63), (35123,512)] (by decide +kernel)
private theorem r37414 : OptReplay.Span certDb 37414 37415 :=
  OptReplay.advanceRup certDb 37414 [(37409,223), (1255,220), (37406,111), (1261,236), (36449,253), (1086,87), (37413,14), (6554,79), (6563,63), (33951,31), (30860,213), (30858,149), (1237,156), (37125,205), (5832,229), (1249,206), (36943,512)] (by decide +kernel)
private theorem r37415 : OptReplay.Span certDb 37415 37416 :=
  OptReplay.advanceRup certDb 37415 [(37409,223), (1255,220), (37406,111), (1086,87), (1089,23), (1261,236), (36449,253), (37414,151), (1234,148), (5851,213), (5860,157), (5859,165), (1237,30), (1240,166), (34111,63), (33606,79), (33951,15), (33702,46), (6329,127), (825,247), (37374,512)] (by decide +kernel)
private theorem r37416 : OptReplay.Span certDb 37416 37417 :=
  OptReplay.advanceRup certDb 37416 [(37389,185), (36579,153), (37388,177), (7371,144), (997,193), (7382,224), (7383,216), (803,249), (8649,169), (7393,512)] (by decide +kernel)
private theorem r37417 : OptReplay.Span certDb 37417 37418 :=
  OptReplay.advanceRup certDb 37417 [(1255,220), (35152,39), (6063,165), (1240,512)] (by decide +kernel)
private theorem r37418 : OptReplay.Span certDb 37418 37419 :=
  OptReplay.advanceRup certDb 37418 [(34017,247), (958,213), (5673,245), (6060,189), (1264,118), (37260,512)] (by decide +kernel)
private theorem r37419 : OptReplay.Span certDb 37419 37420 :=
  OptReplay.advanceRup certDb 37419 [(37182,191), (35799,62), (6543,512)] (by decide +kernel)
private theorem r37420 : OptReplay.Span certDb 37420 37421 :=
  OptReplay.advanceRup certDb 37420 [(1249,204), (898,229), (980,157), (958,213), (979,173), (1258,230), (1237,30), (34017,247), (37417,222), (36751,150), (5776,215), (1252,86), (35638,23), (37418,221), (37419,119), (1264,244), (837,165), (838,149), (1240,38), (33417,141), (8882,14), (32130,110), (1216,47), (7082,71), (7090,55), (35775,63), (34230,512)] (by decide +kernel)
private theorem r37421 : OptReplay.Span certDb 37421 37422 :=
  OptReplay.advanceRup certDb 37421 [(35636,183), (37420,206), (33742,231), (1258,228), (7388,246), (902,165), (903,157), (36328,223), (814,151), (1240,38), (1237,30), (1255,220), (35810,23), (34831,7), (1234,148), (32898,512)] (by decide +kernel)
private theorem r37422 : OptReplay.Span certDb 37422 37423 :=
  OptReplay.advanceRup certDb 37422 [(963,213), (6072,165), (1252,86), (1240,38), (33609,103), (33537,127), (37421,512)] (by decide +kernel)
private theorem r37423 : OptReplay.Span certDb 37423 37424 :=
  OptReplay.advanceRup certDb 37423 [(35810,39), (35641,87), (1240,164), (1252,212), (6054,512)] (by decide +kernel)
private theorem r37424 : OptReplay.Span certDb 37424 37425 :=
  OptReplay.advanceRup certDb 37424 [(35636,183), (33742,231), (858,175), (7388,246), (5572,159), (5566,215), (814,151), (37423,23), (1234,148), (1019,157), (37422,31), (1237,512)] (by decide +kernel)
private theorem r37425 : OptReplay.Span certDb 37425 37426 :=
  OptReplay.advanceRup certDb 37425 [(34627,7), (1019,157), (1237,30), (33609,103), (33537,127), (1258,228), (32898,512)] (by decide +kernel)
private theorem r37426 : OptReplay.Span certDb 37426 37427 :=
  OptReplay.advanceRup certDb 37426 [(34627,7), (1007,189), (1019,157), (963,213), (33609,103), (33537,127), (1258,228), (5842,237), (33185,14), (1261,110), (7082,71), (35775,63), (36477,512)] (by decide +kernel)
private theorem r37427 : OptReplay.Span certDb 37427 37428 :=
  OptReplay.advanceRup certDb 37427 [(37425,158), (6068,197), (37426,31), (34439,71), (32985,111), (33005,228), (1261,236), (5842,512)] (by decide +kernel)
private theorem r37428 : OptReplay.Span certDb 37428 37429 :=
  OptReplay.advanceRup certDb 37428 [(1007,189), (1246,62), (1193,71), (7282,14), (32985,111), (1216,47), (34904,236), (8889,172), (5879,512)] (by decide +kernel)
private theorem r37429 : OptReplay.Span certDb 37429 37430 :=
  OptReplay.advanceRup certDb 37429 [(34627,7), (1007,189), (5453,253), (6068,197), (37425,158), (36587,255), (37427,191), (7399,174), (1246,62), (1193,71), (6304,127), (37428,30), (33609,103), (35775,15), (23558,47), (1258,228), (33865,512)] (by decide +kernel)
private theorem r37430 : OptReplay.Span certDb 37430 37431 :=
  OptReplay.advanceRup certDb 37430 [(33537,127), (33609,103), (1255,220), (36986,119), (34627,7), (8898,62), (23558,47), (1201,55), (35775,15), (33727,237), (33733,512)] (by decide +kernel)
private theorem r37431 : OptReplay.Span certDb 37431 37432 :=
  OptReplay.advanceRup certDb 37431 [(1255,220), (1234,148), (6072,165), (1240,38), (1007,189), (1019,157), (6068,197), (838,245), (37424,239), (37417,205), (36986,119), (37429,230), (890,159), (1237,30), (37430,70), (7077,63), (34974,110), (36475,512)] (by decide +kernel)
private theorem r37432 : OptReplay.Span certDb 37432 37433 :=
  OptReplay.advanceRup certDb 37432 [(1255,220), (37424,239), (1234,148), (963,213), (6072,165), (1019,157), (1240,38), (37431,87), (37054,103), (1252,214), (5612,159), (5585,231), (1237,30), (1258,228), (34823,111), (5842,237), (1261,512)] (by decide +kernel)
private theorem r37433 : OptReplay.Span certDb 37433 37434 :=
  OptReplay.advanceRup certDb 37433 [(954,183), (822,247), (7388,512)] (by decide +kernel)
private theorem r37434 : OptReplay.Span certDb 37434 37435 :=
  OptReplay.advanceRup certDb 37434 [(6072,165), (1240,38), (1007,189), (5453,253), (6068,197), (6064,205), (838,245), (963,213), (37433,215), (1252,86), (36953,79), (37425,158), (1249,206), (5626,247), (36951,512)] (by decide +kernel)
private theorem r37435 : OptReplay.Span certDb 37435 37436 :=
  OptReplay.advanceRup certDb 37435 [(36953,79), (1249,206), (36951,246), (5589,512)] (by decide +kernel)
private theorem r37436 : OptReplay.Span certDb 37436 37437 :=
  OptReplay.advanceRup certDb 37436 [(963,213), (838,245), (6064,205), (6068,197), (6072,165), (1019,157), (5453,253), (1007,189), (1240,38), (37434,230), (37435,87), (1252,214), (822,247), (5946,159), (5940,207), (1264,118), (1237,30), (1249,78), (6557,512)] (by decide +kernel)
private theorem r37437 : OptReplay.Span certDb 37437 37438 :=
  OptReplay.advanceRup certDb 37437 [(35856,118), (36984,127), (36589,512)] (by decide +kernel)
private theorem r37438 : OptReplay.Span certDb 37438 37439 :=
  OptReplay.advanceRup certDb 37438 [(37417,222), (6060,189), (35157,63), (6029,191), (1246,512)] (by decide +kernel)
private theorem r37439 : OptReplay.Span certDb 37439 37440 :=
  OptReplay.advanceRup certDb 37439 [(37436,149), (1252,214), (5783,239), (5946,159), (5940,207), (37438,205), (1249,78), (37437,39), (1240,164), (935,141), (837,245), (6071,157), (902,229), (5452,253), (7365,236), (1264,118), (1237,30), (7355,132), (36944,127), (35286,103), (37059,111), (33606,55), (21589,46), (8904,222), (23810,7), (7149,63), (24346,15), (34221,512)] (by decide +kernel)
private theorem r37440 : OptReplay.Span certDb 37440 37441 :=
  OptReplay.advanceRup certDb 37440 [(37437,238), (6557,31), (5793,159), (1237,512)] (by decide +kernel)
private theorem r37441 : OptReplay.Span certDb 37441 37442 :=
  OptReplay.advanceRup certDb 37441 [(37439,212), (926,205), (927,197), (832,245), (6055,157), (5960,229), (6054,165), (1264,118), (7413,236), (1240,38), (1090,15), (37054,103), (37440,79), (30860,62), (7282,30), (6566,512)] (by decide +kernel)
private theorem r37442 : OptReplay.Span certDb 37442 37443 :=
  OptReplay.advanceRup certDb 37442 [(37441,246), (34017,239), (5589,207), (822,215), (1252,212), (926,205), (6054,165), (1249,78), (1240,38), (37437,512)] (by decide +kernel)
private theorem r37443 : OptReplay.Span certDb 37443 37444 :=
  OptReplay.advanceRup certDb 37443 [(36668,383), (4525,343), (504,367), (37265,271), (24432,311), (7420,336), (7435,360), (7360,264), (7401,304), (5064,281), (4898,345), (34693,512)] (by decide +kernel)
private theorem r37444 : OptReplay.Span certDb 37444 37445 :=
  OptReplay.advanceRup certDb 37444 [(7409,192), (31370,265), (6141,137), (7360,512)] (by decide +kernel)
private theorem r37445 : OptReplay.Span certDb 37445 37446 :=
  OptReplay.advanceRup certDb 37445 [(676,281), (36069,337), (7377,152), (7420,208), (37444,320), (29419,257), (28524,512)] (by decide +kernel)
private theorem r37446 : OptReplay.Span certDb 37446 37447 :=
  OptReplay.advanceRup certDb 37446 [(25751,264), (25752,512)] (by decide +kernel)
private theorem r37447 : OptReplay.Span certDb 37447 37448 :=
  OptReplay.advanceRup certDb 37447 [(23959,129), (21798,241), (7347,256), (7439,368), (4144,512)] (by decide +kernel)
private theorem r37448 : OptReplay.Span certDb 37448 37449 :=
  OptReplay.advanceRup certDb 37448 [(23735,313), (31098,512)] (by decide +kernel)
private theorem r37449 : OptReplay.Span certDb 37449 37450 :=
  OptReplay.advanceRup certDb 37449 [(29417,321), (678,281), (7409,192), (7377,152), (6201,161), (6139,209), (7381,288), (7420,336), (37448,512)] (by decide +kernel)
private theorem r37450 : OptReplay.Span certDb 37450 37451 :=
  OptReplay.advanceRup certDb 37450 [(32084,321), (24149,281), (7409,192), (7377,152), (6201,161), (1042,129), (7381,288), (7347,256), (25137,369), (31834,512)] (by decide +kernel)
private theorem r37451 : OptReplay.Span certDb 37451 37452 :=
  OptReplay.advanceRup certDb 37451 [(7377,152), (34686,321), (6139,193), (7409,512)] (by decide +kernel)
private theorem r37452 : OptReplay.Span certDb 37452 37453 :=
  OptReplay.advanceRup certDb 37452 [(24162,376), (3634,512)] (by decide +kernel)
private theorem r37453 : OptReplay.Span certDb 37453 37454 :=
  OptReplay.advanceRup certDb 37453 [(670,285), (463,365), (23519,357), (32736,325), (7456,380), (396,341), (32087,277), (7455,512)] (by decide +kernel)
private theorem r37454 : OptReplay.Span certDb 37454 37455 :=
  OptReplay.advanceRup certDb 37454 [(670,285), (27577,349), (31896,512)] (by decide +kernel)
private theorem r37455 : OptReplay.Span certDb 37455 37456 :=
  OptReplay.advanceRup certDb 37455 [(183,485), (3113,437), (7554,512)] (by decide +kernel)
private theorem r37456 : OptReplay.Span certDb 37456 37457 :=
  OptReplay.advanceRup certDb 37456 [(36430,468), (23507,512)] (by decide +kernel)
private theorem r37457 : OptReplay.Span certDb 37457 37458 :=
  OptReplay.advanceRup certDb 37457 [(36507,460), (260,512)] (by decide +kernel)
private theorem r37458 : OptReplay.Span certDb 37458 37459 :=
  OptReplay.advanceRup certDb 37458 [(515,357), (640,261), (3858,373), (24547,292), (14099,268), (4323,512)] (by decide +kernel)
private theorem r37459 : OptReplay.Span certDb 37459 37460 :=
  OptReplay.advanceRup certDb 37459 [(682,263), (5079,303), (5085,271), (7457,512)] (by decide +kernel)
private theorem r37460 : OptReplay.Span certDb 37460 37461 :=
  OptReplay.advanceRup certDb 37460 [(18587,30), (24439,512)] (by decide +kernel)
private theorem r37461 : OptReplay.Span certDb 37461 37462 :=
  OptReplay.advanceRup certDb 37461 [(10538,121), (24005,81), (24215,113), (13341,89), (7327,512)] (by decide +kernel)
private theorem r37462 : OptReplay.Span certDb 37462 37463 :=
  OptReplay.advanceRup certDb 37462 [(13340,25), (13335,49), (7285,512)] (by decide +kernel)
private theorem r37463 : OptReplay.Span certDb 37463 37464 :=
  OptReplay.advanceRup certDb 37463 [(24005,81), (22529,57), (37462,89), (7327,112), (11887,25), (11881,49), (7285,512)] (by decide +kernel)
private theorem r37464 : OptReplay.Span certDb 37464 37465 :=
  OptReplay.advanceRup certDb 37464 [(37463,120), (10537,25), (10526,49), (10517,57), (7285,512)] (by decide +kernel)
private theorem r37465 : OptReplay.Span certDb 37465 37466 :=
  OptReplay.advanceRup certDb 37465 [(5083,287), (17624,512)] (by decide +kernel)
private theorem r37466 : OptReplay.Span certDb 37466 37467 :=
  OptReplay.advanceRup certDb 37466 [(547,359), (505,367), (587,271), (586,287), (7468,374), (26332,512)] (by decide +kernel)
private theorem r37467 : OptReplay.Span certDb 37467 37468 :=
  OptReplay.advanceRup certDb 37467 [(3374,381), (4341,261), (14091,512)] (by decide +kernel)
private theorem r37468 : OptReplay.Span certDb 37468 37469 :=
  OptReplay.advanceRup certDb 37468 [(37461,17), (37464,512)] (by decide +kernel)
private theorem r37469 : OptReplay.Span certDb 37469 37470 :=
  OptReplay.advanceRup certDb 37469 [(644,341), (401,381), (1250,336), (4451,345), (4078,369), (8902,512)] (by decide +kernel)
private theorem r37470 : OptReplay.Span certDb 37470 37471 :=
  OptReplay.advanceRup certDb 37470 [(24189,285), (31709,380), (402,512)] (by decide +kernel)
private theorem r37471 : OptReplay.Span certDb 37471 37472 :=
  OptReplay.advanceRup certDb 37471 [(320,447), (2224,495), (3007,431), (7565,512)] (by decide +kernel)
private theorem r37472 : OptReplay.Span certDb 37472 37473 :=
  OptReplay.advanceRup certDb 37472 [(383,263), (37136,367), (3283,271), (31993,512)] (by decide +kernel)
private theorem r37473 : OptReplay.Span certDb 37473 37474 :=
  OptReplay.advanceRup certDb 37473 [(2628,473), (2641,457), (204,409), (7539,512)] (by decide +kernel)
private theorem r37474 : OptReplay.Span certDb 37474 37475 :=
  OptReplay.advanceRup certDb 37474 [(34560,456), (34995,512)] (by decide +kernel)
private theorem r37475 : OptReplay.Span certDb 37475 37476 :=
  OptReplay.advanceRup certDb 37475 [(33537,31), (33532,512)] (by decide +kernel)
private theorem r37476 : OptReplay.Span certDb 37476 37477 :=
  OptReplay.advanceRup certDb 37476 [(36504,460), (37379,512)] (by decide +kernel)
private theorem r37477 : OptReplay.Span certDb 37477 37478 :=
  OptReplay.advanceRup certDb 37477 [(26688,400), (23751,512)] (by decide +kernel)
private theorem r37478 : OptReplay.Span certDb 37478 37479 :=
  OptReplay.advanceRup certDb 37478 [(186,421), (183,453), (2275,493), (2578,445), (35844,469), (7555,476), (18629,429), (19786,512)] (by decide +kernel)
private theorem r37479 : OptReplay.Span certDb 37479 37480 :=
  OptReplay.advanceRup certDb 37479 [(11390,33), (34701,512)] (by decide +kernel)
private theorem r37480 : OptReplay.Span certDb 37480 37481 :=
  OptReplay.advanceRup certDb 37480 [(1238,288), (714,305), (4161,369), (16469,512)] (by decide +kernel)
private theorem r37481 : OptReplay.Span certDb 37481 37482 :=
  OptReplay.advanceRup certDb 37481 [(705,317), (5130,285), (19927,261), (7456,512)] (by decide +kernel)
private theorem r37482 : OptReplay.Span certDb 37482 37483 :=
  OptReplay.advanceRup certDb 37482 [(22389,458), (34245,491), (36778,427), (1260,106), (33491,512)] (by decide +kernel)
private theorem r37483 : OptReplay.Span certDb 37483 37484 :=
  OptReplay.advanceRup certDb 37483 [(26809,475), (2607,419), (1254,90), (1239,34), (25633,512)] (by decide +kernel)
private theorem r37484 : OptReplay.Span certDb 37484 37485 :=
  OptReplay.advanceRup certDb 37484 [(7542,396), (186,421), (183,453), (1236,26), (26878,11), (21382,482), (37483,459), (1248,74), (27672,35), (26022,83), (22460,403), (27222,91), (1138,99), (1190,51), (32039,66), (33897,42), (21381,466), (1233,18), (34865,512)] (by decide +kernel)
private theorem r37485 : OptReplay.Span certDb 37485 37486 :=
  OptReplay.advanceRup certDb 37485 [(27344,451), (332,403), (34672,483), (21381,466), (1233,18), (21384,418), (27415,427), (21498,43), (1242,512)] (by decide +kernel)
private theorem r37486 : OptReplay.Span certDb 37486 37487 :=
  OptReplay.advanceRup certDb 37486 [(1263,114), (37482,507), (27344,451), (186,421), (37485,411), (1236,26), (37484,58), (35196,107), (6676,35), (6621,99), (1208,51), (1260,490), (20389,512)] (by decide +kernel)
private theorem r37487 : OptReplay.Span certDb 37487 37488 :=
  OptReplay.advanceRup certDb 37487 [(35196,107), (6676,35), (27307,91), (1260,490), (1239,418), (1254,474), (2366,512)] (by decide +kernel)
private theorem r37488 : OptReplay.Span certDb 37488 37489 :=
  OptReplay.advanceRup certDb 37488 [(24205,459), (2350,491), (1248,74), (1260,106), (23658,512)] (by decide +kernel)
private theorem r37489 : OptReplay.Span certDb 37489 37490 :=
  OptReplay.advanceRup certDb 37489 [(1239,34), (27673,90), (25633,512)] (by decide +kernel)
private theorem r37490 : OptReplay.Span certDb 37490 37491 :=
  OptReplay.advanceRup certDb 37490 [(37488,483), (21382,410), (24402,475), (1254,90), (7571,466), (27222,75), (19967,459), (1248,512)] (by decide +kernel)
private theorem r37491 : OptReplay.Span certDb 37491 37492 :=
  OptReplay.advanceRup certDb 37491 [(21381,466), (1233,18), (27415,427), (25092,99), (1242,42), (23565,91), (32744,75), (1254,474), (1248,458), (34747,512)] (by decide +kernel)
private theorem r37492 : OptReplay.Span certDb 37492 37493 :=
  OptReplay.advanceRup certDb 37492 [(186,421), (183,453), (26100,509), (23507,461), (2535,477), (22430,405), (7555,444), (2264,493), (2575,429), (2573,437), (33449,413), (36874,499), (27344,451), (1263,114), (37486,443), (37482,507), (37491,402), (37489,418), (37490,58), (31609,123), (37487,27), (31996,42), (34528,99), (33452,74), (36790,35), (28377,512)] (by decide +kernel)
private theorem r37493 : OptReplay.Span certDb 37493 37494 :=
  OptReplay.advanceRup certDb 37493 [(37492,469), (186,421), (20438,405), (2573,437), (37456,461), (19019,509), (24494,477), (24644,512)] (by decide +kernel)
private theorem r37494 : OptReplay.Span certDb 37494 37495 :=
  OptReplay.advanceRup certDb 37494 [(183,453), (186,421), (37493,445), (7555,476), (37492,469), (7562,428), (2270,493), (352,397), (28000,509), (36500,413), (36013,411), (1236,26), (36014,114), (36015,442), (36016,59), (35203,483), (35204,512)] (by decide +kernel)
private theorem r37495 : OptReplay.Span certDb 37495 37496 :=
  OptReplay.advanceRup certDb 37495 [(37478,405), (26412,512)] (by decide +kernel)
private theorem r37496 : OptReplay.Span certDb 37496 37497 :=
  OptReplay.advanceRup certDb 37496 [(31197,471), (2202,399), (7513,342), (7465,270), (23567,512)] (by decide +kernel)
private theorem r37497 : OptReplay.Span certDb 37497 37498 :=
  OptReplay.advanceRup certDb 37497 [(6,511), (2230,423), (2199,479), (20201,471), (7573,512)] (by decide +kernel)
private theorem r37498 : OptReplay.Span certDb 37498 37499 :=
  OptReplay.advanceRup certDb 37498 [(136,407), (349,391), (26603,486), (7536,470), (24991,512)] (by decide +kernel)
private theorem r37499 : OptReplay.Span certDb 37499 37500 :=
  OptReplay.advanceRup certDb 37499 [(24338,121), (27684,97), (12328,1), (7266,512)] (by decide +kernel)
private theorem r37500 : OptReplay.Span certDb 37500 37501 :=
  OptReplay.advanceRup certDb 37500 [(27847,121), (25554,33), (7264,40), (7266,96), (11062,512)] (by decide +kernel)
private theorem r37501 : OptReplay.Span certDb 37501 37502 :=
  OptReplay.advanceRup certDb 37501 [(32304,81), (24479,0), (21766,512)] (by decide +kernel)
private theorem r37502 : OptReplay.Span certDb 37502 37503 :=
  OptReplay.advanceRup certDb 37502 [(12061,1), (11674,97), (9401,121), (7266,512)] (by decide +kernel)
private theorem r37503 : OptReplay.Span certDb 37503 37504 :=
  OptReplay.advanceRup certDb 37503 [(22747,320), (36559,512)] (by decide +kernel)
private theorem r37504 : OptReplay.Span certDb 37504 37505 :=
  OptReplay.advanceRup certDb 37504 [(653,339), (712,283), (5275,299), (4880,347), (4675,355), (3604,379), (690,323), (26739,371), (7512,512)] (by decide +kernel)
private theorem r37505 : OptReplay.Span certDb 37505 37506 :=
  OptReplay.advanceRup certDb 37505 [(646,307), (647,299), (21379,432), (7488,424), (295,512)] (by decide +kernel)
private theorem r37506 : OptReplay.Span certDb 37506 37507 :=
  OptReplay.advanceRup certDb 37506 [(295,433), (21379,306), (5161,267), (37338,379), (7460,392), (7524,504), (34736,512)] (by decide +kernel)
private theorem r37507 : OptReplay.Span certDb 37507 37508 :=
  OptReplay.advanceRup certDb 37507 [(5164,283), (4656,355), (427,379), (31175,512)] (by decide +kernel)
private theorem r37508 : OptReplay.Span certDb 37508 37509 :=
  OptReplay.advanceRup certDb 37508 [(1712,465), (1682,481), (21391,338), (7518,354), (4643,512)] (by decide +kernel)
private theorem r37509 : OptReplay.Span certDb 37509 37510 :=
  OptReplay.advanceRup certDb 37509 [(22389,507), (163,489), (37507,299), (37508,505), (7524,378), (7559,440), (3589,323), (3518,363), (3068,449), (14124,512)] (by decide +kernel)
private theorem r37510 : OptReplay.Span certDb 37510 37511 :=
  OptReplay.advanceRup certDb 37510 [(22389,507), (37506,425), (37509,393), (7460,266), (674,283), (673,299), (3594,379), (5161,307), (4660,355), (5014,339), (21379,432), (26735,512)] (by decide +kernel)
private theorem r37511 : OptReplay.Span certDb 37511 37512 :=
  OptReplay.advanceRup certDb 37511 [(1167,87), (1108,111), (1147,95), (19080,127), (7145,31), (34909,512)] (by decide +kernel)
private theorem r37512 : OptReplay.Span certDb 37512 37513 :=
  OptReplay.advanceRup certDb 37512 [(21379,306), (671,299), (646,339), (21391,512)] (by decide +kernel)
private theorem r37513 : OptReplay.Span certDb 37513 37514 :=
  OptReplay.advanceRup certDb 37513 [(11221,33), (31228,41), (11222,1), (7264,512)] (by decide +kernel)
private theorem r37514 : OptReplay.Span certDb 37514 37515 :=
  OptReplay.advanceRup certDb 37514 [(1168,55), (37002,119), (34627,39), (20463,103), (7299,512)] (by decide +kernel)
private theorem r37515 : OptReplay.Span certDb 37515 37516 :=
  OptReplay.advanceRup certDb 37515 [(7296,38), (34843,23), (6738,111), (7286,274), (7339,362), (651,307), (4392,299), (4350,355), (535,267), (29629,512)] (by decide +kernel)
private theorem r37516 : OptReplay.Span certDb 37516 37517 :=
  OptReplay.advanceRup certDb 37516 [(7067,39), (6724,111), (7296,290), (7339,362), (4427,512)] (by decide +kernel)
private theorem r37517 : OptReplay.Span certDb 37517 37518 :=
  OptReplay.advanceRup certDb 37517 [(653,275), (5010,291), (7286,22), (7296,38), (35810,512)] (by decide +kernel)
private theorem r37518 : OptReplay.Span certDb 37518 37519 :=
  OptReplay.advanceRup certDb 37518 [(21379,432), (26735,512)] (by decide +kernel)
private theorem r37519 : OptReplay.Span certDb 37519 37520 :=
  OptReplay.advanceRup certDb 37519 [(61,481), (24071,496), (7518,352), (1632,393), (4739,265), (7460,512)] (by decide +kernel)
private theorem r37520 : OptReplay.Span certDb 37520 37521 :=
  OptReplay.advanceRup certDb 37520 [(61,481), (7518,352), (37519,441), (7500,312), (4728,512)] (by decide +kernel)
private theorem r37521 : OptReplay.Span certDb 37521 37522 :=
  OptReplay.advanceRup certDb 37521 [(444,313), (35411,337), (35430,273), (25626,321), (7448,512)] (by decide +kernel)
private theorem r37522 : OptReplay.Span certDb 37522 37523 :=
  OptReplay.advanceRup certDb 37522 [(19600,412), (22433,512)] (by decide +kernel)
private theorem r37523 : OptReplay.Span certDb 37523 37524 :=
  OptReplay.advanceRup certDb 37523 [(28442,458), (31772,512)] (by decide +kernel)
private theorem r37524 : OptReplay.Span certDb 37524 37525 :=
  OptReplay.advanceRup certDb 37524 [(17123,506), (22399,512)] (by decide +kernel)
private theorem r37525 : OptReplay.Span certDb 37525 37526 :=
  OptReplay.advanceRup certDb 37525 [(18538,445), (7563,512)] (by decide +kernel)
private theorem r37526 : OptReplay.Span certDb 37526 37527 :=
  OptReplay.advanceRup certDb 37526 [(19942,443), (21383,512)] (by decide +kernel)
private theorem r37527 : OptReplay.Span certDb 37527 37528 :=
  OptReplay.advanceRup certDb 37527 [(18531,508), (24358,512)] (by decide +kernel)
private theorem r37528 : OptReplay.Span certDb 37528 37529 :=
  OptReplay.advanceRup certDb 37528 [(17482,368), (4087,512)] (by decide +kernel)
private theorem r37529 : OptReplay.Span certDb 37529 37530 :=
  OptReplay.advanceRup certDb 37529 [(19479,72), (34648,512)] (by decide +kernel)
private theorem r37530 : OptReplay.Span certDb 37530 37531 :=
  OptReplay.advanceRup certDb 37530 [(19260,360), (539,512)] (by decide +kernel)
private theorem r37531 : OptReplay.Span certDb 37531 37532 :=
  OptReplay.advanceRup certDb 37531 [(17245,38), (33443,512)] (by decide +kernel)
private theorem r37532 : OptReplay.Span certDb 37532 37533 :=
  OptReplay.advanceRup certDb 37532 [(21685,403), (37179,512)] (by decide +kernel)
private theorem r37533 : OptReplay.Span certDb 37533 37534 :=
  OptReplay.advanceRup certDb 37533 [(22108,411), (1236,512)] (by decide +kernel)
private theorem r37534 : OptReplay.Span certDb 37534 37535 :=
  OptReplay.advanceRup certDb 37534 [(22105,18), (33436,512)] (by decide +kernel)
private theorem r37535 : OptReplay.Span certDb 37535 37536 :=
  OptReplay.advanceRup certDb 37535 [(22475,477), (7572,512)] (by decide +kernel)
private theorem r37536 : OptReplay.Span certDb 37536 37537 :=
  OptReplay.advanceRup certDb 37536 [(22410,420), (31664,512)] (by decide +kernel)
private theorem r37537 : OptReplay.Span certDb 37537 37538 :=
  OptReplay.advanceRup certDb 37537 [(22991,114), (31447,512)] (by decide +kernel)
private theorem r37538 : OptReplay.Span certDb 37538 37539 :=
  OptReplay.advanceRup certDb 37538 [(22996,506), (28597,512)] (by decide +kernel)
private theorem r37539 : OptReplay.Span certDb 37539 37540 :=
  OptReplay.advanceRup certDb 37539 [(23011,506), (22389,512)] (by decide +kernel)
private theorem r37540 : OptReplay.Span certDb 37540 37541 :=
  OptReplay.advanceRup certDb 37540 [(23147,114), (25649,512)] (by decide +kernel)
private theorem r37541 : OptReplay.Span certDb 37541 37542 :=
  OptReplay.advanceRup certDb 37541 [(23123,506), (22389,512)] (by decide +kernel)
private theorem r37542 : OptReplay.Span certDb 37542 37543 :=
  OptReplay.advanceRup certDb 37542 [(23263,304), (36555,512)] (by decide +kernel)
private theorem r37543 : OptReplay.Span certDb 37543 37544 :=
  OptReplay.advanceRup certDb 37543 [(23469,450), (27344,512)] (by decide +kernel)
private theorem r37544 : OptReplay.Span certDb 37544 37545 :=
  OptReplay.advanceRup certDb 37544 [(17249,38), (33443,512)] (by decide +kernel)
private theorem r37545 : OptReplay.Span certDb 37545 37546 :=
  OptReplay.advanceRup certDb 37545 [(19496,114), (36814,512)] (by decide +kernel)
private theorem r37546 : OptReplay.Span certDb 37546 37547 :=
  OptReplay.advanceRup certDb 37546 [(19902,508), (29,512)] (by decide +kernel)
private theorem r37547 : OptReplay.Span certDb 37547 37548 :=
  OptReplay.advanceRup certDb 37547 [(21419,506), (28597,512)] (by decide +kernel)
private theorem r37548 : OptReplay.Span certDb 37548 37549 :=
  OptReplay.advanceRup certDb 37548 [(21418,466), (34512,512)] (by decide +kernel)
private theorem r37549 : OptReplay.Span certDb 37549 37550 :=
  OptReplay.advanceRup certDb 37549 [(19912,114), (22634,512)] (by decide +kernel)
private theorem r37550 : OptReplay.Span certDb 37550 37551 :=
  OptReplay.advanceRup certDb 37550 [(16860,498), (21284,512)] (by decide +kernel)
private theorem r37551 : OptReplay.Span certDb 37551 37552 :=
  OptReplay.advanceRup certDb 37551 [(19620,466), (34512,512)] (by decide +kernel)
private theorem r37552 : OptReplay.Span certDb 37552 37553 :=
  OptReplay.advanceRup certDb 37552 [(18240,412), (2269,512)] (by decide +kernel)
private theorem r37553 : OptReplay.Span certDb 37553 37554 :=
  OptReplay.advanceRup certDb 37553 [(20172,458), (23602,512)] (by decide +kernel)
private theorem r37554 : OptReplay.Span certDb 37554 37555 :=
  OptReplay.advanceRup certDb 37554 [(21417,466), (34512,512)] (by decide +kernel)
private theorem r37555 : OptReplay.Span certDb 37555 37556 :=
  OptReplay.advanceRup certDb 37555 [(19617,466), (28552,512)] (by decide +kernel)
private theorem r37556 : OptReplay.Span certDb 37556 37557 :=
  OptReplay.advanceRup certDb 37556 [(20171,394), (31257,512)] (by decide +kernel)
private theorem r37557 : OptReplay.Span certDb 37557 37558 :=
  OptReplay.advanceRup certDb 37557 [(20398,59), (1245,512)] (by decide +kernel)
private theorem r37558 : OptReplay.Span certDb 37558 37559 :=
  OptReplay.advanceRup certDb 37558 [(18640,365), (25245,512)] (by decide +kernel)
private theorem r37559 : OptReplay.Span certDb 37559 37560 :=
  OptReplay.advanceRup certDb 37559 [(17750,442), (2034,512)] (by decide +kernel)
private theorem r37560 : OptReplay.Span certDb 37560 37561 :=
  OptReplay.advanceRup certDb 37560 [(19888,394), (31257,512)] (by decide +kernel)
private theorem r37561 : OptReplay.Span certDb 37561 37562 :=
  OptReplay.advanceRup certDb 37561 [(21416,506), (22389,512)] (by decide +kernel)
private theorem r37562 : OptReplay.Span certDb 37562 37563 :=
  OptReplay.advanceRup certDb 37562 [(17968,506), (22399,512)] (by decide +kernel)
private theorem r37563 : OptReplay.Span certDb 37563 37564 :=
  OptReplay.advanceRup certDb 37563 [(17849,466), (34512,512)] (by decide +kernel)
private theorem r37564 : OptReplay.Span certDb 37564 37565 :=
  OptReplay.advanceRup certDb 37564 [(21415,394), (31257,512)] (by decide +kernel)
private theorem r37565 : OptReplay.Span certDb 37565 37566 :=
  OptReplay.advanceRup certDb 37565 [(19960,440), (2098,512)] (by decide +kernel)
private theorem r37566 : OptReplay.Span certDb 37566 37567 :=
  OptReplay.advanceRup certDb 37566 [(17528,166), (35309,512)] (by decide +kernel)
private theorem r37567 : OptReplay.Span certDb 37567 37568 :=
  OptReplay.advanceRup certDb 37567 [(17283,173), (17260,512)] (by decide +kernel)
private theorem r37568 : OptReplay.Span certDb 37568 37569 :=
  OptReplay.advanceRup certDb 37568 [(17533,182), (35636,512)] (by decide +kernel)
private theorem r37569 : OptReplay.Span certDb 37569 37570 :=
  OptReplay.advanceRup certDb 37569 [(18253,26), (37271,512)] (by decide +kernel)
private theorem r37570 : OptReplay.Span certDb 37570 37571 :=
  OptReplay.advanceRup certDb 37570 [(18249,18), (33436,512)] (by decide +kernel)
private theorem r37571 : OptReplay.Span certDb 37571 37572 :=
  OptReplay.advanceRup certDb 37571 [(20254,474), (26607,512)] (by decide +kernel)
private theorem r37572 : OptReplay.Span certDb 37572 37573 :=
  OptReplay.advanceRup certDb 37572 [(18073,82), (18054,512)] (by decide +kernel)
private theorem r37573 : OptReplay.Span certDb 37573 37574 :=
  OptReplay.advanceRup certDb 37573 [(17175,442), (26809,512)] (by decide +kernel)
private theorem r37574 : OptReplay.Span certDb 37574 37575 :=
  OptReplay.advanceRup certDb 37574 [(20099,114), (26333,512)] (by decide +kernel)
private theorem r37575 : OptReplay.Span certDb 37575 37576 :=
  OptReplay.advanceRup certDb 37575 [(19910,508), (19,512)] (by decide +kernel)
private theorem r37576 : OptReplay.Span certDb 37576 37577 :=
  OptReplay.advanceRup certDb 37576 [(18179,82), (18054,512)] (by decide +kernel)
private theorem r37577 : OptReplay.Span certDb 37577 37578 :=
  OptReplay.advanceRup certDb 37577 [(20105,492), (2253,512)] (by decide +kernel)
private theorem r37578 : OptReplay.Span certDb 37578 37579 :=
  OptReplay.advanceRup certDb 37578 [(20068,506), (22399,512)] (by decide +kernel)
private theorem r37579 : OptReplay.Span certDb 37579 37580 :=
  OptReplay.advanceRup certDb 37579 [(19945,508), (37526,512)] (by decide +kernel)
private theorem r37580 : OptReplay.Span certDb 37580 37581 :=
  OptReplay.advanceRup certDb 37580 [(18550,56), (18558,512)] (by decide +kernel)
private theorem r37581 : OptReplay.Span certDb 37581 37582 :=
  OptReplay.advanceRup certDb 37581 [(21420,450), (27344,512)] (by decide +kernel)
private theorem r37582 : OptReplay.Span certDb 37582 37583 :=
  OptReplay.advanceRup certDb 37582 [(21651,508), (33929,512)] (by decide +kernel)
private theorem r37583 : OptReplay.Span certDb 37583 37584 :=
  OptReplay.advanceRup certDb 37583 [(21595,128), (1044,512)] (by decide +kernel)
private theorem r37584 : OptReplay.Span certDb 37584 37585 :=
  OptReplay.advanceRup certDb 37584 [(21710,396), (31450,512)] (by decide +kernel)
private theorem r37585 : OptReplay.Span certDb 37585 37586 :=
  OptReplay.advanceRup certDb 37585 [(21640,508), (1483,512)] (by decide +kernel)
private theorem r37586 : OptReplay.Span certDb 37586 37587 :=
  OptReplay.advanceRup certDb 37586 [(21907,114), (21927,512)] (by decide +kernel)
private theorem r37587 : OptReplay.Span certDb 37587 37588 :=
  OptReplay.advanceRup certDb 37587 [(21951,450), (27317,512)] (by decide +kernel)
private theorem r37588 : OptReplay.Span certDb 37588 37589 :=
  OptReplay.advanceRup certDb 37588 [(22346,426), (26206,512)] (by decide +kernel)
private theorem r37589 : OptReplay.Span certDb 37589 37590 :=
  OptReplay.advanceRup certDb 37589 [(22978,444), (23644,512)] (by decide +kernel)
private theorem r37590 : OptReplay.Span certDb 37590 37591 :=
  OptReplay.advanceRup certDb 37590 [(23003,506), (28597,512)] (by decide +kernel)
private theorem r37591 : OptReplay.Span certDb 37591 37592 :=
  OptReplay.advanceRup certDb 37591 [(23148,458), (24647,512)] (by decide +kernel)
private theorem r37592 : OptReplay.Span certDb 37592 37593 :=
  OptReplay.advanceRup certDb 37592 [(23254,449), (27318,512)] (by decide +kernel)
private theorem r37593 : OptReplay.Span certDb 37593 37594 :=
  OptReplay.advanceRup certDb 37593 [(23138,506), (22389,512)] (by decide +kernel)
private theorem r37594 : OptReplay.Span certDb 37594 37595 :=
  OptReplay.advanceRup certDb 37594 [(23108,506), (22389,512)] (by decide +kernel)
private theorem r37595 : OptReplay.Span certDb 37595 37596 :=
  OptReplay.advanceRup certDb 37595 [(23033,506), (22389,512)] (by decide +kernel)
private theorem r37596 : OptReplay.Span certDb 37596 37597 :=
  OptReplay.advanceRup certDb 37596 [(23436,506), (28597,512)] (by decide +kernel)
private theorem r37597 : OptReplay.Span certDb 37597 37598 :=
  OptReplay.advanceRup certDb 37597 [(19035,38), (33443,512)] (by decide +kernel)
private theorem r37598 : OptReplay.Span certDb 37598 37599 :=
  OptReplay.advanceRup certDb 37598 [(19375,114), (36858,512)] (by decide +kernel)
private theorem r37599 : OptReplay.Span certDb 37599 37600 :=
  OptReplay.advanceRup certDb 37599 [(20113,498), (99,512)] (by decide +kernel)
private theorem r37600 : OptReplay.Span certDb 37600 37601 :=
  OptReplay.advanceRup certDb 37600 [(19862,450), (27317,512)] (by decide +kernel)
private theorem r37601 : OptReplay.Span certDb 37601 37602 :=
  OptReplay.advanceRup certDb 37601 [(16967,469), (1251,512)] (by decide +kernel)
private theorem r37602 : OptReplay.Span certDb 37602 37603 :=
  OptReplay.advanceRup certDb 37602 [(18529,508), (24,512)] (by decide +kernel)
private theorem r37603 : OptReplay.Span certDb 37603 37604 :=
  OptReplay.advanceRup certDb 37603 [(19445,34), (35316,512)] (by decide +kernel)
private theorem r37604 : OptReplay.Span certDb 37604 37605 :=
  OptReplay.advanceRup certDb 37604 [(20002,362), (3981,512)] (by decide +kernel)
private theorem r37605 : OptReplay.Span certDb 37605 37606 :=
  OptReplay.advanceRup certDb 37605 [(19188,38), (33443,512)] (by decide +kernel)
private theorem r37606 : OptReplay.Span certDb 37606 37607 :=
  OptReplay.advanceRup certDb 37606 [(17276,172), (17268,512)] (by decide +kernel)
private theorem r37607 : OptReplay.Span certDb 37607 37608 :=
  OptReplay.advanceRup certDb 37607 [(18069,82), (18054,512)] (by decide +kernel)
private theorem r37608 : OptReplay.Span certDb 37608 37609 :=
  OptReplay.advanceRup certDb 37608 [(17153,508), (32,512)] (by decide +kernel)
private theorem r37609 : OptReplay.Span certDb 37609 37610 :=
  OptReplay.advanceRup certDb 37609 [(17163,444), (321,512)] (by decide +kernel)
private theorem r37610 : OptReplay.Span certDb 37610 37611 :=
  OptReplay.advanceRup certDb 37610 [(21318,452), (262,512)] (by decide +kernel)
private theorem r37611 : OptReplay.Span certDb 37611 37612 :=
  OptReplay.advanceRup certDb 37611 [(18072,82), (26022,512)] (by decide +kernel)
private theorem r37612 : OptReplay.Span certDb 37612 37613 :=
  OptReplay.advanceRup certDb 37612 [(19642,493), (1260,512)] (by decide +kernel)
private theorem r37613 : OptReplay.Span certDb 37613 37614 :=
  OptReplay.advanceRup certDb 37613 [(18511,466), (34512,512)] (by decide +kernel)
private theorem r37614 : OptReplay.Span certDb 37614 37615 :=
  OptReplay.advanceRup certDb 37614 [(17774,466), (34512,512)] (by decide +kernel)
private theorem r37615 : OptReplay.Span certDb 37615 37616 :=
  OptReplay.advanceRup certDb 37615 [(18369,297), (1241,512)] (by decide +kernel)
private theorem r37616 : OptReplay.Span certDb 37616 37617 :=
  OptReplay.advanceRup certDb 37616 [(21692,166), (5958,512)] (by decide +kernel)
private theorem r37617 : OptReplay.Span certDb 37617 37618 :=
  OptReplay.advanceRup certDb 37617 [(21716,223), (34070,512)] (by decide +kernel)
private theorem r37618 : OptReplay.Span certDb 37618 37619 :=
  OptReplay.advanceRup certDb 37618 [(22121,410), (32760,512)] (by decide +kernel)
private theorem r37619 : OptReplay.Span certDb 37619 37620 :=
  OptReplay.advanceRup certDb 37619 [(22113,18), (33436,512)] (by decide +kernel)
private theorem r37620 : OptReplay.Span certDb 37620 37621 :=
  OptReplay.advanceRup certDb 37620 [(22114,18), (33436,512)] (by decide +kernel)
private theorem r37621 : OptReplay.Span certDb 37621 37622 :=
  OptReplay.advanceRup certDb 37621 [(22412,31), (34439,512)] (by decide +kernel)
private theorem r37622 : OptReplay.Span certDb 37622 37623 :=
  OptReplay.advanceRup certDb 37622 [(22449,508), (34305,512)] (by decide +kernel)
private theorem r37623 : OptReplay.Span certDb 37623 37624 :=
  OptReplay.advanceRup certDb 37623 [(22934,420), (31661,512)] (by decide +kernel)
private theorem r37624 : OptReplay.Span certDb 37624 37625 :=
  OptReplay.advanceRup certDb 37624 [(23128,508), (24358,512)] (by decide +kernel)
private theorem r37625 : OptReplay.Span certDb 37625 37626 :=
  OptReplay.advanceRup certDb 37625 [(23201,506), (28597,512)] (by decide +kernel)
private theorem r37626 : OptReplay.Span certDb 37626 37627 :=
  OptReplay.advanceRup certDb 37626 [(23258,304), (497,512)] (by decide +kernel)
private theorem r37627 : OptReplay.Span certDb 37627 37628 :=
  OptReplay.advanceRup certDb 37627 [(16559,6), (36206,512)] (by decide +kernel)
private theorem r37628 : OptReplay.Span certDb 37628 37629 :=
  OptReplay.advanceRup certDb 37628 [(16579,38), (33443,512)] (by decide +kernel)
private theorem r37629 : OptReplay.Span certDb 37629 37630 :=
  OptReplay.advanceRup certDb 37629 [(16558,38), (33839,512)] (by decide +kernel)
private theorem r37630 : OptReplay.Span certDb 37630 37631 :=
  OptReplay.advanceRup certDb 37630 [(16548,98), (34482,512)] (by decide +kernel)
private theorem r37631 : OptReplay.Span certDb 37631 37632 :=
  OptReplay.advanceRup certDb 37631 [(16575,122), (25274,512)] (by decide +kernel)
private theorem r37632 : OptReplay.Span certDb 37632 37633 :=
  OptReplay.advanceRup certDb 37632 [(17900,428), (17821,512)] (by decide +kernel)
private theorem r37633 : OptReplay.Span certDb 37633 37634 :=
  OptReplay.advanceRup certDb 37633 [(17176,428), (31449,512)] (by decide +kernel)
private theorem r37634 : OptReplay.Span certDb 37634 37635 :=
  OptReplay.advanceRup certDb 37634 [(18715,495), (7521,512)] (by decide +kernel)
private theorem r37635 : OptReplay.Span certDb 37635 37636 :=
  OptReplay.advanceRup certDb 37635 [(16552,18), (33436,512)] (by decide +kernel)
private theorem r37636 : OptReplay.Span certDb 37636 37637 :=
  OptReplay.advanceRup certDb 37636 [(16553,26), (32733,512)] (by decide +kernel)
private theorem r37637 : OptReplay.Span certDb 37637 37638 :=
  OptReplay.advanceRup certDb 37637 [(17450,296), (539,512)] (by decide +kernel)
private theorem r37638 : OptReplay.Span certDb 37638 37639 :=
  OptReplay.advanceRup certDb 37638 [(18347,349), (26346,512)] (by decide +kernel)
private theorem r37639 : OptReplay.Span certDb 37639 37640 :=
  OptReplay.advanceRup certDb 37639 [(19391,464), (281,512)] (by decide +kernel)
private theorem r37640 : OptReplay.Span certDb 37640 37641 :=
  OptReplay.advanceRup certDb 37640 [(19419,464), (281,512)] (by decide +kernel)
private theorem r37641 : OptReplay.Span certDb 37641 37642 :=
  OptReplay.advanceRup certDb 37641 [(17526,182), (37566,512)] (by decide +kernel)
private theorem r37642 : OptReplay.Span certDb 37642 37643 :=
  OptReplay.advanceRup certDb 37642 [(19747,490), (148,512)] (by decide +kernel)
private theorem r37643 : OptReplay.Span certDb 37643 37644 :=
  OptReplay.advanceRup certDb 37643 [(17857,466), (34512,512)] (by decide +kernel)
private theorem r37644 : OptReplay.Span certDb 37644 37645 :=
  OptReplay.advanceRup certDb 37644 [(16853,420), (31661,512)] (by decide +kernel)
private theorem r37645 : OptReplay.Span certDb 37645 37646 :=
  OptReplay.advanceRup certDb 37645 [(16848,420), (31661,512)] (by decide +kernel)
private theorem r37646 : OptReplay.Span certDb 37646 37647 :=
  OptReplay.advanceRup certDb 37646 [(19526,466), (34512,512)] (by decide +kernel)
private theorem r37647 : OptReplay.Span certDb 37647 37648 :=
  OptReplay.advanceRup certDb 37647 [(18368,297), (1241,512)] (by decide +kernel)
private theorem r37648 : OptReplay.Span certDb 37648 37649 :=
  OptReplay.advanceRup certDb 37648 [(18568,316), (18559,512)] (by decide +kernel)
private theorem r37649 : OptReplay.Span certDb 37649 37650 :=
  OptReplay.advanceRup certDb 37649 [(21558,18), (33436,512)] (by decide +kernel)
private theorem r37650 : OptReplay.Span certDb 37650 37651 :=
  OptReplay.advanceRup certDb 37650 [(21684,475), (22634,512)] (by decide +kernel)
private theorem r37651 : OptReplay.Span certDb 37651 37652 :=
  OptReplay.advanceRup certDb 37651 [(21589,165), (1240,512)] (by decide +kernel)
private theorem r37652 : OptReplay.Span certDb 37652 37653 :=
  OptReplay.advanceRup certDb 37652 [(21717,182), (1017,512)] (by decide +kernel)
private theorem r37653 : OptReplay.Span certDb 37653 37654 :=
  OptReplay.advanceRup certDb 37653 [(32657,452), (32579,512)] (by decide +kernel)
private theorem r37654 : OptReplay.Span certDb 37654 37655 :=
  OptReplay.advanceRup certDb 37654 [(16894,98), (6621,512)] (by decide +kernel)
private theorem r37655 : OptReplay.Span certDb 37655 37656 :=
  OptReplay.advanceRup certDb 37655 [(19485,477), (1254,512)] (by decide +kernel)
private theorem r37656 : OptReplay.Span certDb 37656 37657 :=
  OptReplay.advanceRup certDb 37656 [(17106,500), (23079,512)] (by decide +kernel)
private theorem r37657 : OptReplay.Span certDb 37657 37658 :=
  OptReplay.advanceRup certDb 37657 [(19614,461), (1248,512)] (by decide +kernel)
private theorem r37658 : OptReplay.Span certDb 37658 37659 :=
  OptReplay.advanceRup certDb 37658 [(18842,462), (24409,512)] (by decide +kernel)
private theorem r37659 : OptReplay.Span certDb 37659 37660 :=
  OptReplay.advanceRup certDb 37659 [(18988,446), (1385,512)] (by decide +kernel)
private theorem r37660 : OptReplay.Span certDb 37660 37661 :=
  OptReplay.advanceRup certDb 37660 [(19992,450), (27317,512)] (by decide +kernel)
private theorem r37661 : OptReplay.Span certDb 37661 37662 :=
  OptReplay.advanceRup certDb 37661 [(17564,238), (33592,512)] (by decide +kernel)
private theorem r37662 : OptReplay.Span certDb 37662 37663 :=
  OptReplay.advanceRup certDb 37662 [(18501,508), (20,512)] (by decide +kernel)
private theorem r37663 : OptReplay.Span certDb 37663 37664 :=
  OptReplay.advanceRup certDb 37663 [(17172,452), (24509,512)] (by decide +kernel)
private theorem r37664 : OptReplay.Span certDb 37664 37665 :=
  OptReplay.advanceRup certDb 37664 [(16987,58), (16993,512)] (by decide +kernel)
private theorem r37665 : OptReplay.Span certDb 37665 37666 :=
  OptReplay.advanceRup certDb 37665 [(18535,468), (260,512)] (by decide +kernel)
private theorem r37666 : OptReplay.Span certDb 37666 37667 :=
  OptReplay.advanceRup certDb 37666 [(20135,506), (22399,512)] (by decide +kernel)
private theorem r37667 : OptReplay.Span certDb 37667 37668 :=
  OptReplay.advanceRup certDb 37667 [(18827,325), (22821,512)] (by decide +kernel)
private theorem r37668 : OptReplay.Span certDb 37668 37669 :=
  OptReplay.advanceRup certDb 37668 [(21713,508), (35383,512)] (by decide +kernel)
private theorem r37669 : OptReplay.Span certDb 37669 37670 :=
  OptReplay.advanceRup certDb 37669 [(21706,50), (35711,512)] (by decide +kernel)
private theorem r37670 : OptReplay.Span certDb 37670 37671 :=
  OptReplay.advanceRup certDb 37670 [(21727,50), (7179,512)] (by decide +kernel)
private theorem r37671 : OptReplay.Span certDb 37671 37672 :=
  OptReplay.advanceRup certDb 37671 [(21881,450), (27344,512)] (by decide +kernel)
private theorem r37672 : OptReplay.Span certDb 37672 37673 :=
  OptReplay.advanceRup certDb 37672 [(22479,493), (7568,512)] (by decide +kernel)
private theorem r37673 : OptReplay.Span certDb 37673 37674 :=
  OptReplay.advanceRup certDb 37673 [(18798,350), (589,512)] (by decide +kernel)
private theorem r37674 : OptReplay.Span certDb 37674 37675 :=
  OptReplay.advanceRup certDb 37674 [(17170,107), (7279,512)] (by decide +kernel)
private theorem r37675 : OptReplay.Span certDb 37675 37676 :=
  OptReplay.advanceRup certDb 37675 [(17173,27), (26204,512)] (by decide +kernel)
private theorem r37676 : OptReplay.Span certDb 37676 37677 :=
  OptReplay.advanceRup certDb 37676 [(17162,107), (7279,512)] (by decide +kernel)
private theorem r37677 : OptReplay.Span certDb 37677 37678 :=
  OptReplay.advanceRup certDb 37677 [(18746,494), (18734,512)] (by decide +kernel)
private theorem r37678 : OptReplay.Span certDb 37678 37679 :=
  OptReplay.advanceRup certDb 37678 [(20017,506), (22399,512)] (by decide +kernel)
private theorem r37679 : OptReplay.Span certDb 37679 37680 :=
  OptReplay.advanceRup certDb 37679 [(18554,25), (1235,512)] (by decide +kernel)
private theorem r37680 : OptReplay.Span certDb 37680 37681 :=
  OptReplay.advanceRup certDb 37680 [(17570,182), (17601,512)] (by decide +kernel)
private theorem r37681 : OptReplay.Span certDb 37681 37682 :=
  OptReplay.advanceRup certDb 37681 [(17551,246), (5575,512)] (by decide +kernel)
private theorem r37682 : OptReplay.Span certDb 37682 37683 :=
  OptReplay.advanceRup certDb 37682 [(19854,99), (32391,512)] (by decide +kernel)
private theorem r37683 : OptReplay.Span certDb 37683 37684 :=
  OptReplay.advanceRup certDb 37683 [(17169,492), (37663,512)] (by decide +kernel)
private theorem r37684 : OptReplay.Span certDb 37684 37685 :=
  OptReplay.advanceRup certDb 37684 [(18105,420), (89,512)] (by decide +kernel)
private theorem r37685 : OptReplay.Span certDb 37685 37686 :=
  OptReplay.advanceRup certDb 37685 [(18780,398), (215,512)] (by decide +kernel)
private theorem r37686 : OptReplay.Span certDb 37686 37687 :=
  OptReplay.advanceRup certDb 37686 [(20328,356), (561,512)] (by decide +kernel)
private theorem r37687 : OptReplay.Span certDb 37687 37688 :=
  OptReplay.advanceRup certDb 37687 [(17590,238), (17532,512)] (by decide +kernel)
private theorem r37688 : OptReplay.Span certDb 37688 37689 :=
  OptReplay.advanceRup certDb 37688 [(17591,182), (17601,512)] (by decide +kernel)
private theorem r37689 : OptReplay.Span certDb 37689 37690 :=
  OptReplay.advanceRup certDb 37689 [(21649,75), (7306,512)] (by decide +kernel)
private theorem r37690 : OptReplay.Span certDb 37690 37691 :=
  OptReplay.advanceRup certDb 37690 [(21882,450), (27344,512)] (by decide +kernel)
private theorem r37691 : OptReplay.Span certDb 37691 37692 :=
  OptReplay.advanceRup certDb 37691 [(18695,300), (701,512)] (by decide +kernel)
private theorem r37692 : OptReplay.Span certDb 37692 37693 :=
  OptReplay.advanceRup certDb 37692 [(18697,348), (4837,512)] (by decide +kernel)
private theorem r37693 : OptReplay.Span certDb 37693 37694 :=
  OptReplay.advanceRup certDb 37693 [(19905,115), (1263,512)] (by decide +kernel)
private theorem r37694 : OptReplay.Span certDb 37694 37695 :=
  OptReplay.advanceRup certDb 37694 [(18227,268), (31275,512)] (by decide +kernel)
private theorem r37695 : OptReplay.Span certDb 37695 37696 :=
  OptReplay.advanceRup certDb 37695 [(27592,450), (27317,512)] (by decide +kernel)
private theorem r37696 : OptReplay.Span certDb 37696 37697 :=
  OptReplay.advanceRup certDb 37696 [(17544,230), (5785,512)] (by decide +kernel)
private theorem r37697 : OptReplay.Span certDb 37697 37698 :=
  OptReplay.advanceRup certDb 37697 [(17549,254), (5350,512)] (by decide +kernel)
private theorem r37698 : OptReplay.Span certDb 37698 37699 :=
  OptReplay.advanceRup certDb 37698 [(6224,119), (1059,7), (33951,15), (6251,111), (1052,103), (7281,22), (6322,71), (7321,78), (1185,47), (7271,38), (6331,512)] (by decide +kernel)
private theorem r37699 : OptReplay.Span certDb 37699 37700 :=
  OptReplay.advanceRup certDb 37699 [(6691,95), (17733,47), (1132,55), (6707,15), (1131,71), (1106,79), (7308,86), (7282,30), (6876,23), (1135,7), (23547,63), (6505,119), (33537,127), (33351,512)] (by decide +kernel)
private theorem r37700 : OptReplay.Span certDb 37700 37701 :=
  OptReplay.advanceRup certDb 37700 [(4461,313), (626,281), (545,297), (540,329), (491,369), (546,273), (625,289), (7471,304), (4898,337), (4698,353), (27523,512)] (by decide +kernel)
private theorem r37701 : OptReplay.Span certDb 37701 37702 :=
  OptReplay.advanceRup certDb 37701 [(1061,99), (26333,107), (7320,66), (27817,91), (7280,26), (6456,19), (32707,35), (1063,83), (23552,51), (23276,59), (7306,42), (34789,467), (1251,468), (1248,458), (17187,427), (8892,436), (37610,389), (21453,509), (34948,451), (34475,491), (1260,492), (28560,413), (27224,501), (34571,421), (35193,512)] (by decide +kernel)
private theorem r37702 : OptReplay.Span certDb 37702 37703 :=
  OptReplay.advanceRup certDb 37702 [(1245,442), (23034,492), (23655,461), (7543,412), (22993,107), (22994,67), (7320,74), (31583,27), (31044,50), (23907,3), (7270,122), (6414,91), (7258,11), (23043,512)] (by decide +kernel)
private theorem r37703 : OptReplay.Span certDb 37703 37704 :=
  OptReplay.advanceRup certDb 37703 [(37351,403), (37271,27), (27317,426), (27344,498), (2015,459), (1248,460), (28486,483), (25787,491), (1260,492), (33436,19), (1233,404), (34957,419), (25714,501), (23575,445), (32742,508), (1436,413), (232,443), (27298,477), (23334,437), (8885,512)] (by decide +kernel)
private theorem r37704 : OptReplay.Span certDb 37704 37705 :=
  OptReplay.advanceRup certDb 37704 [(22102,483), (33436,19), (24402,403), (37179,459), (37703,451), (7567,490), (28410,429), (21381,466), (27415,427), (1242,512)] (by decide +kernel)
private theorem r37705 : OptReplay.Span certDb 37705 37706 :=
  OptReplay.advanceRup certDb 37705 [(21509,452), (7554,420), (7563,492), (18481,397), (7572,468), (7548,412), (37162,459), (37171,512)] (by decide +kernel)
private theorem r37706 : OptReplay.Span certDb 37706 37707 :=
  OptReplay.advanceRup certDb 37706 [(1099,91), (35067,107), (35843,98), (36321,512)] (by decide +kernel)
private theorem r37707 : OptReplay.Span certDb 37707 37708 :=
  OptReplay.advanceRup certDb 37707 [(7002,63), (34861,70), (24611,87), (25141,119), (33503,31), (35070,126), (34729,512)] (by decide +kernel)
private theorem r37708 : OptReplay.Span certDb 37708 37709 :=
  OptReplay.advanceRup certDb 37708 [(18701,478), (31197,512)] (by decide +kernel)
private theorem r37709 : OptReplay.Span certDb 37709 37710 :=
  OptReplay.advanceRup certDb 37709 [(21683,252), (5461,512)] (by decide +kernel)
private theorem r37710 : OptReplay.Span certDb 37710 37711 :=
  OptReplay.advanceRup certDb 37710 [(21644,476), (37689,512)] (by decide +kernel)
private theorem r37711 : OptReplay.Span certDb 37711 37712 :=
  OptReplay.advanceRup certDb 37711 [(18595,420), (31435,512)] (by decide +kernel)
private theorem r37712 : OptReplay.Span certDb 37712 37713 :=
  OptReplay.advanceRup certDb 37712 [(18773,494), (18734,512)] (by decide +kernel)
private theorem r37713 : OptReplay.Span certDb 37713 37714 :=
  OptReplay.advanceRup certDb 37713 [(18990,301), (7493,512)] (by decide +kernel)
private theorem r37714 : OptReplay.Span certDb 37714 37715 :=
  OptReplay.advanceRup certDb 37714 [(18890,268), (18845,512)] (by decide +kernel)
private theorem r37715 : OptReplay.Span certDb 37715 37716 :=
  OptReplay.advanceRup certDb 37715 [(17567,167), (7388,512)] (by decide +kernel)
private theorem r37716 : OptReplay.Span certDb 37716 37717 :=
  OptReplay.advanceRup certDb 37716 [(18694,478), (31197,512)] (by decide +kernel)
private theorem r37717 : OptReplay.Span certDb 37717 37718 :=
  OptReplay.advanceRup certDb 37717 [(18771,422), (24341,512)] (by decide +kernel)
private theorem r37718 : OptReplay.Span certDb 37718 37719 :=
  OptReplay.advanceRup certDb 37718 [(20330,406), (363,512)] (by decide +kernel)
private theorem r37719 : OptReplay.Span certDb 37719 37720 :=
  OptReplay.advanceRup certDb 37719 [(18757,494), (18740,512)] (by decide +kernel)
private theorem r37720 : OptReplay.Span certDb 37720 37721 :=
  OptReplay.advanceRup certDb 37720 [(18727,495), (7521,512)] (by decide +kernel)
private theorem r37721 : OptReplay.Span certDb 37721 37722 :=
  OptReplay.advanceRup certDb 37721 [(18759,365), (7521,512)] (by decide +kernel)
private theorem r37722 : OptReplay.Span certDb 37722 37723 :=
  OptReplay.advanceRup certDb 37722 [(18725,495), (7521,512)] (by decide +kernel)
private theorem r37723 : OptReplay.Span certDb 37723 37724 :=
  OptReplay.advanceRup certDb 37723 [(431,345), (31122,337), (31105,305), (31115,512)] (by decide +kernel)
private theorem r37724 : OptReplay.Span certDb 37724 37725 :=
  OptReplay.advanceRup certDb 37724 [(31094,105), (31141,512)] (by decide +kernel)
private theorem r37725 : OptReplay.Span certDb 37725 37726 :=
  OptReplay.advanceRup certDb 37725 [(32,509), (24365,512)] (by decide +kernel)
private theorem r37726 : OptReplay.Span certDb 37726 37727 :=
  OptReplay.advanceRup certDb 37726 [(26664,345), (441,337), (23901,512)] (by decide +kernel)
private theorem r37727 : OptReplay.Span certDb 37727 37728 :=
  OptReplay.advanceRup certDb 37727 [(521,365), (22910,372), (34638,512)] (by decide +kernel)
private theorem r37728 : OptReplay.Span certDb 37728 37729 :=
  OptReplay.advanceRup certDb 37728 [(23886,297), (37503,512)] (by decide +kernel)
private theorem r37729 : OptReplay.Span certDb 37729 37730 :=
  OptReplay.advanceRup certDb 37729 [(736,265), (737,257), (25293,273), (543,361), (17288,369), (7461,512)] (by decide +kernel)
private theorem r37730 : OptReplay.Span certDb 37730 37731 :=
  OptReplay.advanceRup certDb 37730 [(4708,337), (4430,345), (28580,512)] (by decide +kernel)
private theorem r37731 : OptReplay.Span certDb 37731 37732 :=
  OptReplay.advanceRup certDb 37731 [(21391,338), (7508,330), (24082,370), (480,512)] (by decide +kernel)
private theorem r37732 : OptReplay.Span certDb 37732 37733 :=
  OptReplay.advanceRup certDb 37732 [(28555,267), (7463,370), (4888,283), (4864,331), (33358,512)] (by decide +kernel)
private theorem r37733 : OptReplay.Span certDb 37733 37734 :=
  OptReplay.advanceRup certDb 37733 [(32769,490), (2357,512)] (by decide +kernel)
private theorem r37734 : OptReplay.Span certDb 37734 37735 :=
  OptReplay.advanceRup certDb 37734 [(23485,507), (28486,483), (21382,410), (23492,459), (2802,475), (7508,330), (7516,346), (4864,299), (37731,512)] (by decide +kernel)
private theorem r37735 : OptReplay.Span certDb 37735 37736 :=
  OptReplay.advanceRup certDb 37735 [(31072,370), (3489,512)] (by decide +kernel)
private theorem r37736 : OptReplay.Span certDb 37736 37737 :=
  OptReplay.advanceRup certDb 37736 [(488,371), (535,363), (21390,290), (32405,298), (733,512)] (by decide +kernel)
private theorem r37737 : OptReplay.Span certDb 37737 37738 :=
  OptReplay.advanceRup certDb 37737 [(1118,99), (17080,51), (6800,91), (6378,123), (36130,115), (7329,512)] (by decide +kernel)
private theorem r37738 : OptReplay.Span certDb 37738 37739 :=
  OptReplay.advanceRup certDb 37738 [(7269,66), (1118,99), (37737,27), (7287,50), (7270,122), (35076,512)] (by decide +kernel)
private theorem r37739 : OptReplay.Span certDb 37739 37740 :=
  OptReplay.advanceRup certDb 37739 [(2338,491), (24256,499), (234,419), (36554,493), (1260,106), (31446,507), (2803,427), (27735,466), (231,459), (35847,11), (37738,2), (35800,123), (36713,43), (1242,428), (36669,35), (1239,420), (31435,461), (34418,512)] (by decide +kernel)
private theorem r37740 : OptReplay.Span certDb 37740 37741 :=
  OptReplay.advanceRup certDb 37740 [(19512,263), (20388,383), (25263,512)] (by decide +kernel)
private theorem r37741 : OptReplay.Span certDb 37741 37742 :=
  OptReplay.advanceRup certDb 37741 [(24256,499), (234,419), (1242,42), (36075,114), (25944,512)] (by decide +kernel)
private theorem r37742 : OptReplay.Span certDb 37742 37743 :=
  OptReplay.advanceRup certDb 37742 [(24256,499), (234,419), (36553,404), (36143,115), (1263,500), (36075,428), (1958,445), (1949,461), (36076,75), (1248,512)] (by decide +kernel)
private theorem r37743 : OptReplay.Span certDb 37743 37744 :=
  OptReplay.advanceRup certDb 37743 [(7278,270), (13938,302), (5256,512)] (by decide +kernel)
private theorem r37744 : OptReplay.Span certDb 37744 37745 :=
  OptReplay.advanceRup certDb 37744 [(26336,471), (20317,512)] (by decide +kernel)
private theorem r37745 : OptReplay.Span certDb 37745 37746 :=
  OptReplay.advanceRup certDb 37745 [(2228,423), (2227,431), (73,399), (1769,391), (7535,512)] (by decide +kernel)
private theorem r37746 : OptReplay.Span certDb 37746 37747 :=
  OptReplay.advanceRup certDb 37746 [(132,407), (2985,391), (26814,415), (23904,512)] (by decide +kernel)
private theorem r37747 : OptReplay.Span certDb 37747 37748 :=
  OptReplay.advanceRup certDb 37747 [(24508,404), (366,512)] (by decide +kernel)
private theorem r37748 : OptReplay.Span certDb 37748 37749 :=
  OptReplay.advanceRup certDb 37748 [(2201,479), (23628,512)] (by decide +kernel)
private theorem r37749 : OptReplay.Span certDb 37749 37750 :=
  OptReplay.advanceRup certDb 37749 [(22665,115), (7297,34), (1121,11), (26569,59), (6797,91), (1245,442), (34031,512)] (by decide +kernel)
private theorem r37750 : OptReplay.Span certDb 37750 37751 :=
  OptReplay.advanceRup certDb 37750 [(22665,115), (7297,34), (37749,75), (25321,443), (1248,458), (1245,58), (2609,427), (36512,91), (1124,43), (34336,512)] (by decide +kernel)
private theorem r37751 : OptReplay.Span certDb 37751 37752 :=
  OptReplay.advanceRup certDb 37751 [(7554,500), (1257,482), (37750,107), (1260,490), (2350,403), (2342,443), (2336,475), (148,459), (1233,18), (1245,58), (1254,90), (1248,74), (7035,512)] (by decide +kernel)
private theorem r37752 : OptReplay.Span certDb 37752 37753 :=
  OptReplay.advanceRup certDb 37752 [(7554,500), (27720,59), (26608,115), (36513,443), (1245,512)] (by decide +kernel)
private theorem r37753 : OptReplay.Span certDb 37753 37754 :=
  OptReplay.advanceRup certDb 37753 [(1260,490), (28426,427), (27344,451), (7554,500), (32574,459), (21385,466), (37752,91), (1254,474), (37733,403), (234,443), (1233,18), (1245,58), (6958,35), (24608,512)] (by decide +kernel)
private theorem r37754 : OptReplay.Span certDb 37754 37755 :=
  OptReplay.advanceRup certDb 37754 [(7554,500), (27586,499), (1260,490), (37753,75), (25321,443), (1248,458), (1245,58), (31782,512)] (by decide +kernel)
private theorem r37755 : OptReplay.Span certDb 37755 37756 :=
  OptReplay.advanceRup certDb 37755 [(25321,443), (1245,58), (36512,91), (27724,512)] (by decide +kernel)
private theorem r37756 : OptReplay.Span certDb 37756 37757 :=
  OptReplay.advanceRup certDb 37756 [(7554,500), (27586,499), (37751,98), (37754,106), (37755,74), (1121,11), (1120,43), (20412,90), (23543,512)] (by decide +kernel)
private theorem r37757 : OptReplay.Span certDb 37757 37758 :=
  OptReplay.advanceRup certDb 37757 [(7033,59), (36513,443), (1245,512)] (by decide +kernel)
private theorem r37758 : OptReplay.Span certDb 37758 37759 :=
  OptReplay.advanceRup certDb 37758 [(7554,500), (1177,83), (1189,43), (22672,115), (37757,91), (1254,474), (7329,122), (234,443), (6448,59), (1245,512)] (by decide +kernel)
private theorem r37759 : OptReplay.Span certDb 37759 37760 :=
  OptReplay.advanceRup certDb 37759 [(7554,500), (27586,499), (1248,458), (27719,443), (1245,58), (36512,91), (27724,512)] (by decide +kernel)
private theorem r37760 : OptReplay.Span certDb 37760 37761 :=
  OptReplay.advanceRup certDb 37760 [(37758,419), (1177,83), (1239,34), (21384,482), (1251,466), (23652,18), (1141,99), (27416,442), (23034,512)] (by decide +kernel)
private theorem r37761 : OptReplay.Span certDb 37761 37762 :=
  OptReplay.advanceRup certDb 37761 [(28081,458), (26809,512)] (by decide +kernel)
private theorem r37762 : OptReplay.Span certDb 37762 37763 :=
  OptReplay.advanceRup certDb 37762 [(25282,445), (24169,452), (27951,442), (24171,59), (24895,115), (36513,91), (34006,499), (1254,474), (27344,451), (37761,512)] (by decide +kernel)
private theorem r37763 : OptReplay.Span certDb 37763 37764 :=
  OptReplay.advanceRup certDb 37763 [(2579,485), (3193,413), (37476,389), (28004,509), (7534,512)] (by decide +kernel)
private theorem r37764 : OptReplay.Span certDb 37764 37765 :=
  OptReplay.advanceRup certDb 37764 [(1248,458), (31772,491), (34747,467), (8892,426), (2797,419), (31529,98), (36527,512)] (by decide +kernel)
private theorem r37765 : OptReplay.Span certDb 37765 37766 :=
  OptReplay.advanceRup certDb 37765 [(23650,493), (1248,458), (27373,115), (23642,437), (23644,477), (27833,469), (7562,428), (7543,412), (20414,485), (1960,421), (31282,405), (34747,467), (37179,402), (31772,491), (1251,82), (2016,499), (1260,106), (37764,50), (31578,35), (1182,19), (1181,43), (35076,123), (1239,418), (17154,10), (23706,483), (20159,67), (26203,91), (35069,512)] (by decide +kernel)
private theorem r37766 : OptReplay.Span certDb 37766 37767 :=
  OptReplay.advanceRup certDb 37766 [(34957,451), (1254,90), (27373,115), (21381,402), (1251,82), (32182,506), (32678,395), (31613,123), (1182,19), (1181,43), (16854,499), (36334,106), (26203,11), (26536,99), (16462,490), (23602,512)] (by decide +kernel)
private theorem r37767 : OptReplay.Span certDb 37767 37768 :=
  OptReplay.advanceRup certDb 37767 [(1254,90), (37766,466), (19984,499), (2599,483), (19967,403), (1257,98), (1233,18), (1141,35), (24046,512)] (by decide +kernel)
private theorem r37768 : OptReplay.Span certDb 37768 37769 :=
  OptReplay.advanceRup certDb 37768 [(1254,90), (37767,419), (1239,34), (37270,491), (36527,99), (7059,27), (1165,11), (6421,123), (1260,106), (7270,2), (35806,512)] (by decide +kernel)
private theorem r37769 : OptReplay.Span certDb 37769 37770 :=
  OptReplay.advanceRup certDb 37769 [(37270,491), (36527,99), (20087,402), (8893,498), (23509,512)] (by decide +kernel)
private theorem r37770 : OptReplay.Span certDb 37770 37771 :=
  OptReplay.advanceRup certDb 37770 [(1248,458), (2609,427), (2599,467), (8892,512)] (by decide +kernel)
private theorem r37771 : OptReplay.Span certDb 37771 37772 :=
  OptReplay.advanceRup certDb 37771 [(1248,458), (32182,506), (8892,426), (36778,512)] (by decide +kernel)
private theorem r37772 : OptReplay.Span certDb 37772 37773 :=
  OptReplay.advanceRup certDb 37772 [(27489,321), (32449,345), (35985,305), (18297,265), (7516,472), (21379,432), (7460,392), (2399,489), (34935,401), (22420,449), (36799,384), (34298,512)] (by decide +kernel)
private theorem r37773 : OptReplay.Span certDb 37773 37774 :=
  OptReplay.advanceRup certDb 37773 [(496,369), (625,289), (36803,305), (7479,512)] (by decide +kernel)
private theorem r37774 : OptReplay.Span certDb 37774 37775 :=
  OptReplay.advanceRup certDb 37774 [(28573,321), (66,385), (1724,401), (31800,312), (21378,256), (7470,272), (4927,512)] (by decide +kernel)
private theorem r37775 : OptReplay.Span certDb 37775 37776 :=
  OptReplay.advanceRup certDb 37775 [(5089,303), (4940,343), (34782,512)] (by decide +kernel)
private theorem r37776 : OptReplay.Span certDb 37776 37777 :=
  OptReplay.advanceRup certDb 37776 [(7324,334), (37271,42), (37775,279), (7286,18), (7224,35), (6951,99), (7296,294), (7336,358), (4533,512)] (by decide +kernel)
private theorem r37777 : OptReplay.Span certDb 37777 37778 :=
  OptReplay.advanceRup certDb 37777 [(37776,74), (1138,99), (7176,19), (7174,35), (7336,358), (7286,278), (7296,294), (4554,512)] (by decide +kernel)
private theorem r37778 : OptReplay.Span certDb 37778 37779 :=
  OptReplay.advanceRup certDb 37778 [(1200,63), (34861,70), (6891,512)] (by decide +kernel)
private theorem r37779 : OptReplay.Span certDb 37779 37780 :=
  OptReplay.advanceRup certDb 37779 [(1212,39), (1185,79), (1133,31), (1081,119), (37778,15), (24039,6), (7282,94), (24965,512)] (by decide +kernel)
private theorem r37780 : OptReplay.Span certDb 37780 37781 :=
  OptReplay.advanceRup certDb 37780 [(34678,75), (21564,512)] (by decide +kernel)
private theorem r37781 : OptReplay.Span certDb 37781 37782 :=
  OptReplay.advanceRup certDb 37781 [(698,311), (13971,358), (7342,374), (3785,512)] (by decide +kernel)
private theorem r37782 : OptReplay.Span certDb 37782 37783 :=
  OptReplay.advanceRup certDb 37782 [(1212,39), (1172,87), (1185,79), (1051,111), (33538,31), (27470,103), (7321,70), (23654,23), (25398,512)] (by decide +kernel)
private theorem r37783 : OptReplay.Span certDb 37783 37784 :=
  OptReplay.advanceRup certDb 37783 [(6945,59), (6918,91), (19706,43), (7307,512)] (by decide +kernel)
private theorem r37784 : OptReplay.Span certDb 37784 37785 :=
  OptReplay.advanceRup certDb 37784 [(1072,83), (19706,67), (7269,512)] (by decide +kernel)
private theorem r37785 : OptReplay.Span certDb 37785 37786 :=
  OptReplay.advanceRup certDb 37785 [(6966,27), (6413,19), (6393,91), (37784,512)] (by decide +kernel)
private theorem r37786 : OptReplay.Span certDb 37786 37787 :=
  OptReplay.advanceRup certDb 37786 [(6738,7), (23639,512)] (by decide +kernel)
private theorem r37787 : OptReplay.Span certDb 37787 37788 :=
  OptReplay.advanceRup certDb 37787 [(633,311), (384,351), (23292,512)] (by decide +kernel)
private theorem r37788 : OptReplay.Span certDb 37788 37789 :=
  OptReplay.advanceRup certDb 37788 [(7312,50), (13967,114), (1095,512)] (by decide +kernel)
private theorem r37789 : OptReplay.Span certDb 37789 37790 :=
  OptReplay.advanceRup certDb 37789 [(23571,35), (24608,19), (19685,3), (1067,27), (37784,512)] (by decide +kernel)
private theorem r37790 : OptReplay.Span certDb 37790 37791 :=
  OptReplay.advanceRup certDb 37790 [(2,479), (1837,455), (1375,447), (83,423), (7557,512)] (by decide +kernel)
private theorem r37791 : OptReplay.Span certDb 37791 37792 :=
  OptReplay.advanceRup certDb 37791 [(478,371), (7278,14), (26815,346), (18449,63), (4637,315), (7315,512)] (by decide +kernel)
private theorem r37792 : OptReplay.Span certDb 37792 37793 :=
  OptReplay.advanceRup certDb 37792 [(1052,127), (1148,95), (20453,63), (36317,15), (35286,119), (7330,86), (35947,512)] (by decide +kernel)
private theorem r37793 : OptReplay.Span certDb 37793 37794 :=
  OptReplay.advanceRup certDb 37793 [(37792,79), (6876,23), (35279,94), (26679,15), (24261,512)] (by decide +kernel)
private theorem r37794 : OptReplay.Span certDb 37794 37795 :=
  OptReplay.advanceRup certDb 37794 [(4411,323), (3530,379), (22674,346), (7319,70), (4371,339), (23636,306), (34277,110), (29171,355), (5161,331), (30050,512)] (by decide +kernel)
private theorem r37795 : OptReplay.Span certDb 37795 37796 :=
  OptReplay.advanceRup certDb 37795 [(37699,39), (35107,512)] (by decide +kernel)
private theorem r37796 : OptReplay.Span certDb 37796 37797 :=
  OptReplay.advanceRup certDb 37796 [(32787,54), (7271,46), (23493,512)] (by decide +kernel)
private theorem r37797 : OptReplay.Span certDb 37797 37798 :=
  OptReplay.advanceRup certDb 37797 [(36311,2), (6359,512)] (by decide +kernel)
private theorem r37798 : OptReplay.Span certDb 37798 37799 :=
  OptReplay.advanceRup certDb 37798 [(28449,50), (21536,512)] (by decide +kernel)
private theorem r37799 : OptReplay.Span certDb 37799 37800 :=
  OptReplay.advanceRup certDb 37799 [(35705,83), (1118,99), (6834,27), (35800,123), (6594,115), (21515,91), (7329,512)] (by decide +kernel)
private theorem r37800 : OptReplay.Span certDb 37800 37801 :=
  OptReplay.advanceRup certDb 37800 [(23545,42), (1220,512)] (by decide +kernel)
private theorem r37801 : OptReplay.Span certDb 37801 37802 :=
  OptReplay.advanceRup certDb 37801 [(1199,19), (37798,11), (7279,114), (1061,123), (37129,91), (6617,59), (19685,43), (7307,512)] (by decide +kernel)
private theorem r37802 : OptReplay.Span certDb 37802 37803 :=
  OptReplay.advanceRup certDb 37802 [(1199,19), (37798,11), (7279,114), (37800,35), (6670,51), (37801,99), (35705,83), (7306,74), (1158,91), (7177,27), (6447,123), (33897,508), (33900,420), (34536,445), (33884,477), (17748,429), (1254,474), (1242,426), (34551,499), (27415,467), (33930,419), (1251,468), (34269,492), (17894,512)] (by decide +kernel)
private theorem r37803 : OptReplay.Span certDb 37803 37804 :=
  OptReplay.advanceRup certDb 37803 [(37802,42), (7173,75), (37798,11), (1199,19), (7279,114), (1076,123), (32117,91), (7280,26), (7215,59), (37800,35), (6670,51), (37801,99), (35705,83), (21950,458), (26809,475), (19540,483), (23491,499), (1254,476), (22634,501), (28563,508), (28590,512)] (by decide +kernel)
private theorem r37804 : OptReplay.Span certDb 37804 37805 :=
  OptReplay.advanceRup certDb 37804 [(37802,42), (7173,75), (37798,11), (1199,19), (7279,114), (1076,123), (32117,91), (7280,26), (7215,59), (37800,35), (6670,51), (37801,99), (35705,83), (1245,442), (37803,493), (1260,490), (24895,501), (34522,403), (34250,466), (1233,404), (34523,498), (34500,429), (34789,460), (32768,508), (23165,512)] (by decide +kernel)
private theorem r37805 : OptReplay.Span certDb 37805 37806 :=
  OptReplay.advanceRup certDb 37805 [(36694,451), (7280,26), (7279,114), (34522,403), (1233,404), (21381,466), (35665,397), (34789,460), (23544,477), (21524,411), (23043,443), (21383,512)] (by decide +kernel)
private theorem r37806 : OptReplay.Span certDb 37806 37807 :=
  OptReplay.advanceRup certDb 37806 [(37798,11), (35705,83), (1199,19), (7279,114), (37801,99), (37802,42), (37804,444), (6670,51), (37800,35), (7173,75), (1076,123), (32117,91), (7280,26), (7215,59), (36694,451), (37805,491), (1260,492), (21950,458), (37803,443), (24358,509), (34512,467), (21322,468), (21381,402), (20281,461), (24597,477), (20260,421), (23650,501), (1254,474), (1239,418), (25259,426), (2797,512)] (by decide +kernel)
private theorem r37807 : OptReplay.Span certDb 37807 37808 :=
  OptReplay.advanceRup certDb 37807 [(37806,106), (6831,43), (35800,123), (35705,83), (37799,50), (7170,75), (6594,115), (1118,99), (1199,19), (36698,35), (7211,59), (36694,451), (36693,453), (6834,27), (37798,11), (21531,421), (35351,499), (1239,418), (1263,500), (21534,482), (36688,460), (18275,429), (36687,512)] (by decide +kernel)
private theorem r37808 : OptReplay.Span certDb 37808 37809 :=
  OptReplay.advanceRup certDb 37808 [(1199,19), (35705,83), (37798,11), (37806,106), (1118,99), (6834,27), (35800,123), (6831,43), (6594,115), (37799,50), (36698,35), (7170,75), (7211,59), (37807,445), (1245,442), (35340,418), (36667,500), (21534,482), (21535,512)] (by decide +kernel)
private theorem r37809 : OptReplay.Span certDb 37809 37810 :=
  OptReplay.advanceRup certDb 37809 [(4682,283), (23660,512)] (by decide +kernel)
private theorem r37810 : OptReplay.Span certDb 37810 37811 :=
  OptReplay.advanceRup certDb 37810 [(3994,339), (412,379), (4001,323), (33527,346), (4024,512)] (by decide +kernel)
private theorem r37811 : OptReplay.Span certDb 37811 37812 :=
  OptReplay.advanceRup certDb 37811 [(7465,398), (7454,292), (16958,309), (3153,439), (7499,512)] (by decide +kernel)
private theorem r37812 : OptReplay.Span certDb 37812 37813 :=
  OptReplay.advanceRup certDb 37812 [(4326,365), (640,341), (3943,309), (32736,333), (7494,512)] (by decide +kernel)
private theorem r37813 : OptReplay.Span certDb 37813 37814 :=
  OptReplay.advanceRup certDb 37813 [(318,447), (136,495), (28048,463), (7557,478), (7569,486), (2723,431), (1319,511), (7565,512)] (by decide +kernel)
private theorem r37814 : OptReplay.Span certDb 37814 37815 :=
  OptReplay.advanceRup certDb 37814 [(37813,422), (23526,512)] (by decide +kernel)
private theorem r37815 : OptReplay.Span certDb 37815 37816 :=
  OptReplay.advanceRup certDb 37815 [(477,363), (17704,512)] (by decide +kernel)
private theorem r37816 : OptReplay.Span certDb 37816 37817 :=
  OptReplay.advanceRup certDb 37816 [(1220,3), (6600,107), (36311,512)] (by decide +kernel)
private theorem r37817 : OptReplay.Span certDb 37817 37818 :=
  OptReplay.advanceRup certDb 37817 [(7279,18), (23190,509), (37540,492), (35777,512)] (by decide +kernel)
private theorem r37818 : OptReplay.Span certDb 37818 37819 :=
  OptReplay.advanceRup certDb 37818 [(1245,442), (37589,485), (1257,482), (20086,411), (1236,412), (31044,493), (31551,418), (1260,490), (2342,512)] (by decide +kernel)
private theorem r37819 : OptReplay.Span certDb 37819 37820 :=
  OptReplay.advanceRup certDb 37819 [(7298,34), (37816,115), (7279,18), (7320,74), (23655,461), (34860,27), (1178,83), (37817,445), (1245,442), (35769,500), (26491,469), (34006,499), (1251,466), (27344,451), (27415,427), (37818,477), (1254,474), (20264,405), (234,419), (26607,491), (26809,459), (27289,411), (37733,403), (36553,512)] (by decide +kernel)
private theorem r37820 : OptReplay.Span certDb 37820 37821 :=
  OptReplay.advanceRup certDb 37820 [(27344,451), (36718,512)] (by decide +kernel)
private theorem r37821 : OptReplay.Span certDb 37821 37822 :=
  OptReplay.advanceRup certDb 37821 [(1254,474), (1245,444), (37820,498), (21284,509), (34373,396), (33405,421), (98,405), (1953,453), (1233,402), (16479,450), (37351,512)] (by decide +kernel)
private theorem r37822 : OptReplay.Span certDb 37822 37823 :=
  OptReplay.advanceRup certDb 37822 [(7336,358), (32083,382), (3270,512)] (by decide +kernel)
private theorem r37823 : OptReplay.Span certDb 37823 37824 :=
  OptReplay.advanceRup certDb 37823 [(635,263), (3271,383), (13940,512)] (by decide +kernel)
private theorem r37824 : OptReplay.Span certDb 37824 37825 :=
  OptReplay.advanceRup certDb 37824 [(18403,375), (25120,287), (7468,366), (31190,318), (4199,351), (25776,335), (7469,512)] (by decide +kernel)
private theorem r37825 : OptReplay.Span certDb 37825 37826 :=
  OptReplay.advanceRup certDb 37825 [(3246,383), (4182,263), (13940,512)] (by decide +kernel)
private theorem r37826 : OptReplay.Span certDb 37826 37827 :=
  OptReplay.advanceRup certDb 37826 [(25298,379), (653,259), (7452,512)] (by decide +kernel)
private theorem r37827 : OptReplay.Span certDb 37827 37828 :=
  OptReplay.advanceRup certDb 37827 [(23648,298), (5307,512)] (by decide +kernel)
private theorem r37828 : OptReplay.Span certDb 37828 37829 :=
  OptReplay.advanceRup certDb 37828 [(22634,474), (28449,11), (25714,493), (24895,443), (27373,459), (1260,490), (1245,444), (27828,499), (31528,509), (33999,429), (23544,477), (21384,482), (21669,421), (32724,402), (23380,411), (31642,468), (8880,396), (32036,512)] (by decide +kernel)
private theorem r37829 : OptReplay.Span certDb 37829 37830 :=
  OptReplay.advanceRup certDb 37829 [(7320,66), (22634,474), (28441,419), (37828,461), (1248,458), (27373,492), (26809,443), (23650,445), (1245,512)] (by decide +kernel)
private theorem r37830 : OptReplay.Span certDb 37830 37831 :=
  OptReplay.advanceRup certDb 37830 [(3353,373), (31991,301), (639,341), (5114,333), (23856,309), (7494,512)] (by decide +kernel)
private theorem r37831 : OptReplay.Span certDb 37831 37832 :=
  OptReplay.advanceRup certDb 37831 [(7544,502), (7549,438), (21495,512)] (by decide +kernel)
private theorem r37832 : OptReplay.Span certDb 37832 37833 :=
  OptReplay.advanceRup certDb 37832 [(1815,479), (19450,423), (7557,512)] (by decide +kernel)
private theorem r37833 : OptReplay.Span certDb 37833 37834 :=
  OptReplay.advanceRup certDb 37833 [(100,499), (27344,451), (158,395), (1251,466), (25661,115), (31519,122), (37733,475), (32628,483), (7279,10), (1254,90), (1257,98), (6393,512)] (by decide +kernel)
private theorem r37834 : OptReplay.Span certDb 37834 37835 :=
  OptReplay.advanceRup certDb 37834 [(23247,99), (20403,512)] (by decide +kernel)
private theorem r37835 : OptReplay.Span certDb 37835 37836 :=
  OptReplay.advanceRup certDb 37835 [(1233,402), (156,443), (100,499), (27344,451), (37833,82), (37834,91), (1254,474), (21541,419), (31772,459), (18296,426), (16479,66), (19423,10), (28439,512)] (by decide +kernel)
private theorem r37836 : OptReplay.Span certDb 37836 37837 :=
  OptReplay.advanceRup certDb 37836 [(1260,490), (1182,51), (25943,98), (24608,90), (23542,27), (35831,123), (1157,67), (36334,42), (18151,483), (1236,410), (18164,402), (8900,458), (2382,512)] (by decide +kernel)
private theorem r37837 : OptReplay.Span certDb 37837 37838 :=
  OptReplay.advanceRup certDb 37837 [(1251,466), (2350,483), (31519,122), (19967,459), (1257,98), (18534,512)] (by decide +kernel)
private theorem r37838 : OptReplay.Span certDb 37838 37839 :=
  OptReplay.advanceRup certDb 37838 [(1260,490), (7307,42), (31642,483), (8900,66), (17962,27), (7044,51), (34294,512)] (by decide +kernel)
private theorem r37839 : OptReplay.Span certDb 37839 37840 :=
  OptReplay.advanceRup certDb 37839 [(27245,42), (18152,512)] (by decide +kernel)
private theorem r37840 : OptReplay.Span certDb 37840 37841 :=
  OptReplay.advanceRup certDb 37840 [(1251,466), (1239,418), (37839,123), (21322,459), (37838,512)] (by decide +kernel)
private theorem r37841 : OptReplay.Span certDb 37841 37842 :=
  OptReplay.advanceRup certDb 37841 [(1260,490), (7554,500), (37835,18), (23655,35), (1239,418), (37836,83), (37840,91), (1254,474), (24608,99), (2336,483), (1257,512)] (by decide +kernel)
private theorem r37842 : OptReplay.Span certDb 37842 37843 :=
  OptReplay.advanceRup certDb 37842 [(1260,490), (1211,27), (24641,35), (1209,51), (18151,483), (25768,90), (8900,66), (1161,512)] (by decide +kernel)
private theorem r37843 : OptReplay.Span certDb 37843 37844 :=
  OptReplay.advanceRup certDb 37843 [(325,421), (321,437), (7554,500), (25396,493), (32,509), (1260,490), (37841,58), (24026,115), (31782,459), (37842,19), (1233,402), (7279,10), (37833,82), (28439,67), (8900,482), (2350,419), (2352,411), (1239,34), (1236,26), (7240,512)] (by decide +kernel)
private theorem r37844 : OptReplay.Span certDb 37844 37845 :=
  OptReplay.advanceRup certDb 37844 [(156,443), (22665,115), (26569,75), (1065,123), (31782,459), (32032,82), (31599,90), (6814,3), (26759,512)] (by decide +kernel)
private theorem r37845 : OptReplay.Span certDb 37845 37846 :=
  OptReplay.advanceRup certDb 37845 [(325,421), (321,437), (7554,500), (35819,99), (1257,482), (36518,512)] (by decide +kernel)
private theorem r37846 : OptReplay.Span certDb 37846 37847 :=
  OptReplay.advanceRup certDb 37846 [(100,499), (27344,451), (156,443), (1254,474), (2366,419), (2367,411), (27866,512)] (by decide +kernel)
private theorem r37847 : OptReplay.Span certDb 37847 37848 :=
  OptReplay.advanceRup certDb 37847 [(32,509), (25396,493), (325,421), (321,437), (7554,500), (37843,106), (37844,59), (100,499), (27344,451), (156,443), (22665,115), (37846,90), (36514,75), (36516,82), (37845,512)] (by decide +kernel)
private theorem r37848 : OptReplay.Span certDb 37848 37849 :=
  OptReplay.advanceRup certDb 37848 [(37843,106), (32,509), (100,499), (37847,458), (31772,475), (23602,98), (1254,90), (26536,512)] (by decide +kernel)
private theorem r37849 : OptReplay.Span certDb 37849 37850 :=
  OptReplay.advanceRup certDb 37849 [(1233,402), (32678,395), (16462,498), (23509,418), (16906,507), (34564,512)] (by decide +kernel)
private theorem r37850 : OptReplay.Span certDb 37850 37851 :=
  OptReplay.advanceRup certDb 37850 [(1089,119), (27462,87), (7330,126), (1212,39), (37782,14), (34859,512)] (by decide +kernel)
private theorem r37851 : OptReplay.Span certDb 37851 37852 :=
  OptReplay.advanceRup certDb 37851 [(37849,459), (8880,512)] (by decide +kernel)
private theorem r37852 : OptReplay.Span certDb 37852 37853 :=
  OptReplay.advanceRup certDb 37852 [(25129,15), (1185,79), (6531,95), (7282,30), (20410,512)] (by decide +kernel)
private theorem r37853 : OptReplay.Span certDb 37853 37854 :=
  OptReplay.advanceRup certDb 37853 [(1123,67), (26675,59), (7298,90), (6806,27), (20467,123), (25332,98), (26063,499), (35819,83), (26536,474), (1251,466), (34294,491), (234,443), (34512,512)] (by decide +kernel)
private theorem r37854 : OptReplay.Span certDb 37854 37855 :=
  OptReplay.advanceRup certDb 37854 [(26675,59), (25132,421), (6781,99), (6844,35), (1182,83), (26672,90), (6822,75), (23565,115), (26520,43), (1239,418), (35073,2), (6806,27), (35348,499), (33933,427), (1263,500), (1242,428), (23644,460), (26533,512)] (by decide +kernel)
private theorem r37855 : OptReplay.Span certDb 37855 37856 :=
  OptReplay.advanceRup certDb 37855 [(20104,500), (31258,437), (26533,429), (33423,512)] (by decide +kernel)
private theorem r37856 : OptReplay.Span certDb 37856 37857 :=
  OptReplay.advanceRup certDb 37856 [(25132,421), (6805,35), (6798,75), (21514,115), (1239,418), (25332,98), (37855,461), (23644,501), (1248,458), (1263,498), (34965,512)] (by decide +kernel)
private theorem r37857 : OptReplay.Span certDb 37857 37858 :=
  OptReplay.advanceRup certDb 37857 [(26675,59), (1123,67), (37854,51), (35803,3), (37856,91), (26565,99), (7298,34), (7270,26), (23655,461), (31447,115), (6824,75), (23644,501), (1248,458), (1263,498), (34949,451), (34960,419), (19984,467), (23509,403), (21381,512)] (by decide +kernel)
private theorem r37858 : OptReplay.Span certDb 37858 37859 :=
  OptReplay.advanceRup certDb 37858 [(23190,509), (23644,501), (1263,498), (224,413), (37540,492), (25396,429), (2253,485), (24597,469), (22956,59), (1257,482), (31654,443), (22840,491), (25389,402), (25628,459), (25255,395), (28550,467), (2013,411), (1248,74), (1251,82), (1236,26), (6430,512)] (by decide +kernel)
private theorem r37859 : OptReplay.Span certDb 37859 37860 :=
  OptReplay.advanceRup certDb 37859 [(7297,98), (24608,512)] (by decide +kernel)
private theorem r37860 : OptReplay.Span certDb 37860 37861 :=
  OptReplay.advanceRup certDb 37860 [(25649,35), (24608,99), (7307,42), (7298,66), (32744,75), (19719,26), (1248,458), (34876,466), (21868,507), (2599,483), (34877,411), (21382,512)] (by decide +kernel)
private theorem r37861 : OptReplay.Span certDb 37861 37862 :=
  OptReplay.advanceRup certDb 37861 [(25132,421), (221,453), (224,413), (20104,500), (31258,437), (26533,429), (31992,469), (21449,509), (37855,114), (22329,493), (1891,485), (23624,405), (36387,512)] (by decide +kernel)
private theorem r37862 : OptReplay.Span certDb 37862 37863 :=
  OptReplay.advanceRup certDb 37862 [(27817,123), (1101,83), (23565,98), (36821,42), (21322,459), (32485,75), (1248,512)] (by decide +kernel)
private theorem r37863 : OptReplay.Span certDb 37863 37864 :=
  OptReplay.advanceRup certDb 37863 [(1079,23), (6488,71), (7288,30), (34850,39), (33494,512)] (by decide +kernel)
private theorem r37864 : OptReplay.Span certDb 37864 37865 :=
  OptReplay.advanceRup certDb 37864 [(3608,291), (32199,347), (13973,512)] (by decide +kernel)
private theorem r37865 : OptReplay.Span certDb 37865 37866 :=
  OptReplay.advanceRup certDb 37865 [(27312,322), (3568,347), (5238,291), (13973,512)] (by decide +kernel)
private theorem r37866 : OptReplay.Span certDb 37866 37867 :=
  OptReplay.advanceRup certDb 37866 [(25132,421), (7060,35), (7037,75), (37861,461), (7044,67), (1239,418), (1248,458), (7320,98), (23644,501), (1095,115), (1263,498), (34965,512)] (by decide +kernel)
private theorem r37867 : OptReplay.Span certDb 37867 37868 :=
  OptReplay.advanceRup certDb 37867 [(37866,91), (1182,83), (25387,11), (7329,122), (35782,3), (6409,99), (21828,43), (37858,35), (7268,512)] (by decide +kernel)
private theorem r37868 : OptReplay.Span certDb 37868 37869 :=
  OptReplay.advanceRup certDb 37868 [(25387,11), (1209,59), (25649,35), (23552,123), (7298,66), (7307,42), (7217,512)] (by decide +kernel)
private theorem r37869 : OptReplay.Span certDb 37869 37870 :=
  OptReplay.advanceRup certDb 37869 [(23544,67), (7320,106), (221,453), (20104,500), (26533,429), (23624,405), (31992,469), (31258,437), (22329,493), (1891,485), (224,413), (25132,421), (21449,509), (36387,115), (34049,443), (34371,512)] (by decide +kernel)
private theorem r37870 : OptReplay.Span certDb 37870 37871 :=
  OptReplay.advanceRup certDb 37870 [(7287,26), (1192,11), (23235,106), (1178,43), (34002,512)] (by decide +kernel)
private theorem r37871 : OptReplay.Span certDb 37871 37872 :=
  OptReplay.advanceRup certDb 37871 [(483,339), (413,379), (13992,512)] (by decide +kernel)
private theorem r37872 : OptReplay.Span certDb 37872 37873 :=
  OptReplay.advanceRup certDb 37872 [(6531,95), (1225,31), (24538,15), (6556,79), (7282,512)] (by decide +kernel)
private theorem r37873 : OptReplay.Span certDb 37873 37874 :=
  OptReplay.advanceRup certDb 37873 [(1057,127), (23557,94), (37117,87), (7003,15), (25086,119), (7342,370), (483,339), (35372,379), (13992,512)] (by decide +kernel)
private theorem r37874 : OptReplay.Span certDb 37874 37875 :=
  OptReplay.advanceRup certDb 37874 [(690,323), (32165,346), (27423,371), (32155,362), (4382,512)] (by decide +kernel)
private theorem r37875 : OptReplay.Span certDb 37875 37876 :=
  OptReplay.advanceRup certDb 37875 [(34730,127), (1216,39), (26679,95), (13992,86), (33497,512)] (by decide +kernel)
private theorem r37876 : OptReplay.Span certDb 37876 37877 :=
  OptReplay.advanceRup certDb 37876 [(3604,379), (4637,355), (4026,371), (34983,512)] (by decide +kernel)
private theorem r37877 : OptReplay.Span certDb 37877 37878 :=
  OptReplay.advanceRup certDb 37877 [(37707,15), (24854,119), (24039,512)] (by decide +kernel)
private theorem r37878 : OptReplay.Span certDb 37878 37879 :=
  OptReplay.advanceRup certDb 37878 [(35810,78), (6989,512)] (by decide +kernel)
private theorem r37879 : OptReplay.Span certDb 37879 37880 :=
  OptReplay.advanceRup certDb 37879 [(4369,347), (5036,275), (7333,94), (7286,22), (7006,512)] (by decide +kernel)
private theorem r37880 : OptReplay.Span certDb 37880 37881 :=
  OptReplay.advanceRup certDb 37880 [(5036,339), (3612,379), (35317,346), (20188,512)] (by decide +kernel)
private theorem r37881 : OptReplay.Span certDb 37881 37882 :=
  OptReplay.advanceRup certDb 37881 [(22088,102), (6904,512)] (by decide +kernel)
private theorem r37882 : OptReplay.Span certDb 37882 37883 :=
  OptReplay.advanceRup certDb 37882 [(607,347), (3597,379), (36763,512)] (by decide +kernel)
private theorem r37883 : OptReplay.Span certDb 37883 37884 :=
  OptReplay.advanceRup certDb 37883 [(37808,67), (6359,35), (7298,512)] (by decide +kernel)
private theorem r37884 : OptReplay.Span certDb 37884 37885 :=
  OptReplay.advanceRup certDb 37884 [(34843,39), (24538,15), (13938,512)] (by decide +kernel)
private theorem r37885 : OptReplay.Span certDb 37885 37886 :=
  OptReplay.advanceRup certDb 37885 [(37878,39), (32530,15), (13938,512)] (by decide +kernel)
private theorem r37886 : OptReplay.Span certDb 37886 37887 :=
  OptReplay.advanceRup certDb 37886 [(23276,115), (1248,458), (1263,498), (34960,512)] (by decide +kernel)
private theorem r37887 : OptReplay.Span certDb 37887 37888 :=
  OptReplay.advanceRup certDb 37887 [(25396,429), (34293,512)] (by decide +kernel)
private theorem r37888 : OptReplay.Span certDb 37888 37889 :=
  OptReplay.advanceRup certDb 37888 [(34957,451), (1236,410), (32586,395), (26022,83), (34536,509), (37887,493), (1260,490), (34291,99), (34245,507), (28426,427), (34475,466), (1242,428), (33907,483), (34248,443), (8900,458), (25713,475), (34240,512)] (by decide +kernel)
private theorem r37889 : OptReplay.Span certDb 37889 37890 :=
  OptReplay.advanceRup certDb 37889 [(7268,2), (37808,67), (25132,421), (1239,418), (26022,83), (221,453), (224,413), (37888,106), (35078,51), (36817,99), (21629,428), (33890,512)] (by decide +kernel)
private theorem r37890 : OptReplay.Span certDb 37890 37891 :=
  OptReplay.advanceRup certDb 37890 [(25132,421), (1239,418), (26022,83), (7268,2), (37889,26), (1190,51), (6840,107), (6621,99), (34567,499), (21629,428), (32,509), (321,437), (35205,469), (33886,395), (18415,482), (33875,512)] (by decide +kernel)
private theorem r37891 : OptReplay.Span certDb 37891 37892 :=
  OptReplay.advanceRup certDb 37891 [(26022,83), (25132,421), (221,453), (224,413), (34528,99), (28377,436), (32778,27), (324,405), (24436,469), (1236,410), (1233,402), (7533,388), (26177,508), (19019,512)] (by decide +kernel)
private theorem r37892 : OptReplay.Span certDb 37892 37893 :=
  OptReplay.advanceRup certDb 37892 [(26022,83), (25132,421), (224,413), (37891,43), (37890,10), (35847,107), (24115,27), (35711,51), (34536,509), (1236,410), (31442,98), (37887,493), (34291,512)] (by decide +kernel)
private theorem r37893 : OptReplay.Span certDb 37893 37894 :=
  OptReplay.advanceRup certDb 37893 [(25132,421), (221,453), (224,413), (26022,83), (37892,34), (6676,27), (1102,51), (27857,11), (1096,99), (6819,107), (36792,67), (32747,43), (1236,410), (34567,499), (34536,509), (37888,419), (27344,451), (35707,429), (21384,482), (32586,395), (36858,468), (18155,403), (24838,474), (32203,512)] (by decide +kernel)
private theorem r37894 : OptReplay.Span certDb 37894 37895 :=
  OptReplay.advanceRup certDb 37894 [(23289,35), (23669,107), (37271,27), (1236,410), (7280,10), (3060,427), (21564,3), (6669,67), (34493,490), (37350,474), (31772,512)] (by decide +kernel)
private theorem r37895 : OptReplay.Span certDb 37895 37896 :=
  OptReplay.advanceRup certDb 37895 [(1206,51), (34528,99), (23644,501), (25132,421), (22347,11), (23289,35), (1239,418), (1248,458), (2046,499), (34532,474), (27425,467), (37179,402), (34804,512)] (by decide +kernel)
private theorem r37896 : OptReplay.Span certDb 37896 37897 :=
  OptReplay.advanceRup certDb 37896 [(23644,501), (25132,421), (224,413), (37893,75), (23669,107), (1248,458), (23289,35), (1239,418), (34957,451), (37894,42), (22347,11), (34528,99), (23629,83), (37895,411), (26044,402), (34374,491), (19967,467), (1260,492), (1251,468), (16893,509), (24597,512)] (by decide +kernel)
private theorem r37897 : OptReplay.Span certDb 37897 37898 :=
  OptReplay.advanceRup certDb 37897 [(23644,501), (1263,498), (25132,421), (1248,458), (34960,419), (24647,491), (19984,467), (1239,34), (23509,403), (1233,404), (21381,450), (18197,10), (36816,493), (6837,107), (1260,512)] (by decide +kernel)
private theorem r37898 : OptReplay.Span certDb 37898 37899 :=
  OptReplay.advanceRup certDb 37898 [(23644,501), (37896,115), (1263,498), (7329,82), (34084,443), (31686,67), (37897,74), (23651,107), (34573,98), (1177,51), (1178,43), (34477,429), (34578,491), (1138,27), (34536,509), (8888,512)] (by decide +kernel)
private theorem r37899 : OptReplay.Span certDb 37899 37900 :=
  OptReplay.advanceRup certDb 37899 [(6600,35), (6585,67), (7298,512)] (by decide +kernel)
private theorem r37900 : OptReplay.Span certDb 37900 37901 :=
  OptReplay.advanceRup certDb 37900 [(1216,39), (34859,512)] (by decide +kernel)
private theorem r37901 : OptReplay.Span certDb 37901 37902 :=
  OptReplay.advanceRup certDb 37901 [(25132,421), (221,453), (21485,397), (24957,512)] (by decide +kernel)
private theorem r37902 : OptReplay.Span certDb 37902 37903 :=
  OptReplay.advanceRup certDb 37902 [(21514,50), (1100,512)] (by decide +kernel)
private theorem r37903 : OptReplay.Span certDb 37903 37904 :=
  OptReplay.advanceRup certDb 37903 [(35791,123), (37861,461), (23644,501), (37901,509), (221,453), (26203,11), (35819,99), (37902,115), (1263,498), (24647,491), (19984,467), (25628,483), (1257,484), (37493,389), (2253,493), (19786,428), (7533,404), (24434,437), (25291,397), (18197,402), (17168,427), (23509,418), (2057,411), (18259,26), (17046,512)] (by decide +kernel)
private theorem r37904 : OptReplay.Span certDb 37904 37905 :=
  OptReplay.advanceRup certDb 37904 [(1157,67), (37861,461), (23644,501), (25132,421), (1248,458), (37903,107), (7320,98), (37834,58), (34980,35), (23437,115), (1239,418), (1263,498), (34965,512)] (by decide +kernel)
private theorem r37905 : OptReplay.Span certDb 37905 37906 :=
  OptReplay.advanceRup certDb 37905 [(27883,26), (26022,115), (25623,512)] (by decide +kernel)
private theorem r37906 : OptReplay.Span certDb 37906 37907 :=
  OptReplay.advanceRup certDb 37906 [(37904,74), (37905,512)] (by decide +kernel)
private theorem r37907 : OptReplay.Span certDb 37907 37908 :=
  OptReplay.advanceRup certDb 37907 [(7495,300), (7456,356), (4821,349), (21484,373), (7514,512)] (by decide +kernel)
private theorem r37908 : OptReplay.Span certDb 37908 37909 :=
  OptReplay.advanceRup certDb 37908 [(2996,415), (2997,407), (32308,512)] (by decide +kernel)
private theorem r37909 : OptReplay.Span certDb 37909 37910 :=
  OptReplay.advanceRup certDb 37909 [(2718,479), (18398,512)] (by decide +kernel)
private theorem r37910 : OptReplay.Span certDb 37910 37911 :=
  OptReplay.advanceRup certDb 37910 [(7544,406), (7545,478), (2684,512)] (by decide +kernel)
private theorem r37911 : OptReplay.Span certDb 37911 37912 :=
  OptReplay.advanceRup certDb 37911 [(34669,328), (37503,273), (24840,512)] (by decide +kernel)
private theorem r37912 : OptReplay.Span certDb 37912 37913 :=
  OptReplay.advanceRup certDb 37912 [(32571,309), (23524,512)] (by decide +kernel)
private theorem r37913 : OptReplay.Span certDb 37913 37914 :=
  OptReplay.advanceRup certDb 37913 [(26552,257), (32084,321), (33560,353), (23874,289), (26472,512)] (by decide +kernel)
private theorem r37914 : OptReplay.Span certDb 37914 37915 :=
  OptReplay.advanceRup certDb 37914 [(9420,33), (9419,41), (9422,1), (9421,9), (7264,512)] (by decide +kernel)
private theorem r37915 : OptReplay.Span certDb 37915 37916 :=
  OptReplay.advanceRup certDb 37915 [(9519,1), (9516,41), (9518,9), (9517,33), (7264,512)] (by decide +kernel)
private theorem r37916 : OptReplay.Span certDb 37916 37917 :=
  OptReplay.advanceRup certDb 37916 [(24470,32), (11382,512)] (by decide +kernel)
private theorem r37917 : OptReplay.Span certDb 37917 37918 :=
  OptReplay.advanceRup certDb 37917 [(23562,291), (4062,307), (31212,323), (7472,274), (7482,346), (4026,512)] (by decide +kernel)
private theorem r37918 : OptReplay.Span certDb 37918 37919 :=
  OptReplay.advanceRup certDb 37918 [(248,409), (27380,385), (1707,505), (34935,481), (7528,512)] (by decide +kernel)
private theorem r37919 : OptReplay.Span certDb 37919 37920 :=
  OptReplay.advanceRup certDb 37919 [(37918,401), (2421,489), (21711,440), (22557,512)] (by decide +kernel)
private theorem r37920 : OptReplay.Span certDb 37920 37921 :=
  OptReplay.advanceRup certDb 37920 [(362,385), (244,449), (33849,512)] (by decide +kernel)
private theorem r37921 : OptReplay.Span certDb 37921 37922 :=
  OptReplay.advanceRup certDb 37921 [(37920,417), (119,497), (2633,481), (28467,504), (7550,432), (31194,512)] (by decide +kernel)
private theorem r37922 : OptReplay.Span certDb 37922 37923 :=
  OptReplay.advanceRup certDb 37922 [(5161,267), (37338,379), (690,275), (24063,371), (607,347), (23914,512)] (by decide +kernel)
private theorem r37923 : OptReplay.Span certDb 37923 37924 :=
  OptReplay.advanceRup certDb 37923 [(37338,379), (4399,363), (35788,512)] (by decide +kernel)
private theorem r37924 : OptReplay.Span certDb 37924 37925 :=
  OptReplay.advanceRup certDb 37924 [(646,339), (672,283), (31147,267), (7452,354), (7450,290), (29321,512)] (by decide +kernel)
private theorem r37925 : OptReplay.Span certDb 37925 37926 :=
  OptReplay.advanceRup certDb 37925 [(673,267), (417,363), (3481,371), (3597,275), (7463,512)] (by decide +kernel)
private theorem r37926 : OptReplay.Span certDb 37926 37927 :=
  OptReplay.advanceRup certDb 37926 [(427,379), (707,315), (723,291), (4062,371), (4871,347), (32090,512)] (by decide +kernel)
private theorem r37927 : OptReplay.Span certDb 37927 37928 :=
  OptReplay.advanceRup certDb 37927 [(7045,91), (28449,50), (21525,512)] (by decide +kernel)
private theorem r37928 : OptReplay.Span certDb 37928 37929 :=
  OptReplay.advanceRup certDb 37928 [(1181,43), (1100,115), (1177,75), (1242,428), (1263,500), (1248,460), (26194,512)] (by decide +kernel)
private theorem r37929 : OptReplay.Span certDb 37929 37930 :=
  OptReplay.advanceRup certDb 37929 [(4864,331), (21313,512)] (by decide +kernel)
private theorem r37930 : OptReplay.Span certDb 37930 37931 :=
  OptReplay.advanceRup certDb 37930 [(27380,401), (362,417), (358,425), (371,409), (7470,402), (7478,418), (7488,426), (7476,410), (3211,512)] (by decide +kernel)
private theorem r37931 : OptReplay.Span certDb 37931 37932 :=
  OptReplay.advanceRup certDb 37931 [(27415,467), (35353,499), (7571,506), (22389,458), (36778,512)] (by decide +kernel)
private theorem r37932 : OptReplay.Span certDb 37932 37933 :=
  OptReplay.advanceRup certDb 37932 [(36422,484), (37495,512)] (by decide +kernel)
private theorem r37933 : OptReplay.Span certDb 37933 37934 :=
  OptReplay.advanceRup certDb 37933 [(28000,429), (26100,469), (35,413), (7562,460), (7548,404), (37932,512)] (by decide +kernel)
private theorem r37934 : OptReplay.Span certDb 37934 37935 :=
  OptReplay.advanceRup certDb 37934 [(35,413), (35093,493), (19019,445), (37933,436), (1527,405), (1526,421), (24313,461), (18955,477), (7555,452), (36863,512)] (by decide +kernel)
private theorem r37935 : OptReplay.Span certDb 37935 37936 :=
  OptReplay.advanceRup certDb 37935 [(740,293), (748,285), (14111,372), (24132,317), (19953,365), (24139,381), (7495,512)] (by decide +kernel)
private theorem r37936 : OptReplay.Span certDb 37936 37937 :=
  OptReplay.advanceRup certDb 37936 [(505,367), (631,263), (23500,383), (23667,319), (7497,512)] (by decide +kernel)
private theorem r37937 : OptReplay.Span certDb 37937 37938 :=
  OptReplay.advanceRup certDb 37937 [(583,351), (30606,382), (34950,319), (18295,279), (3302,287), (7475,512)] (by decide +kernel)
private theorem r37938 : OptReplay.Span certDb 37938 37939 :=
  OptReplay.advanceRup certDb 37938 [(3341,295), (33595,512)] (by decide +kernel)
private theorem r37939 : OptReplay.Span certDb 37939 37940 :=
  OptReplay.advanceRup certDb 37939 [(740,261), (473,373), (4323,325), (31959,277), (7455,512)] (by decide +kernel)
private theorem r37940 : OptReplay.Span certDb 37940 37941 :=
  OptReplay.advanceRup certDb 37940 [(31273,486), (2191,495), (2475,479), (7521,364), (7517,348), (4296,512)] (by decide +kernel)
private theorem r37941 : OptReplay.Span certDb 37941 37942 :=
  OptReplay.advanceRup certDb 37941 [(27305,407), (7473,276), (37940,399), (7465,268), (25724,487), (4625,357), (7519,512)] (by decide +kernel)
private theorem r37942 : OptReplay.Span certDb 37942 37943 :=
  OptReplay.advanceRup certDb 37942 [(553,287), (28698,335), (7469,512)] (by decide +kernel)
private theorem r37943 : OptReplay.Span certDb 37943 37944 :=
  OptReplay.advanceRup certDb 37943 [(27305,471), (2731,479), (7573,512)] (by decide +kernel)
private theorem r37944 : OptReplay.Span certDb 37944 37945 :=
  OptReplay.advanceRup certDb 37944 [(23521,478), (2705,512)] (by decide +kernel)
private theorem r37945 : OptReplay.Span certDb 37945 37946 :=
  OptReplay.advanceRup certDb 37945 [(7465,268), (746,285), (31275,261), (14102,332), (37453,373), (37454,380), (32061,512)] (by decide +kernel)
private theorem r37946 : OptReplay.Span certDb 37946 37947 :=
  OptReplay.advanceRup certDb 37946 [(31275,261), (27577,349), (37453,373), (31896,380), (32061,512)] (by decide +kernel)
private theorem r37947 : OptReplay.Span certDb 37947 37948 :=
  OptReplay.advanceRup certDb 37947 [(31451,461), (368,413), (186,485), (305,453), (35382,493), (7568,512)] (by decide +kernel)
private theorem r37948 : OptReplay.Span certDb 37948 37949 :=
  OptReplay.advanceRup certDb 37948 [(1245,442), (31299,411), (24935,499), (26809,475), (33386,403), (8897,418), (32635,512)] (by decide +kernel)
private theorem r37949 : OptReplay.Span certDb 37949 37950 :=
  OptReplay.advanceRup certDb 37949 [(37793,118), (6505,512)] (by decide +kernel)
private theorem r37950 : OptReplay.Span certDb 37950 37951 :=
  OptReplay.advanceRup certDb 37950 [(36157,55), (1048,119), (37475,39), (7299,512)] (by decide +kernel)
private theorem r37951 : OptReplay.Span certDb 37951 37952 :=
  OptReplay.advanceRup certDb 37951 [(29251,55), (7299,512)] (by decide +kernel)
private theorem r37952 : OptReplay.Span certDb 37952 37953 :=
  OptReplay.advanceRup certDb 37952 [(27751,379), (25152,355), (13967,306), (4062,299), (32299,512)] (by decide +kernel)
private theorem r37953 : OptReplay.Span certDb 37953 37954 :=
  OptReplay.advanceRup certDb 37953 [(4018,347), (5271,267), (13956,512)] (by decide +kernel)
private theorem r37954 : OptReplay.Span certDb 37954 37955 :=
  OptReplay.advanceRup certDb 37954 [(37950,127), (36206,118), (34627,39), (26561,47), (32242,31), (37514,79), (32667,62), (19334,512)] (by decide +kernel)
private theorem r37955 : OptReplay.Span certDb 37955 37956 :=
  OptReplay.advanceRup certDb 37955 [(19551,323), (25076,275), (13939,512)] (by decide +kernel)
private theorem r37956 : OptReplay.Span certDb 37956 37957 :=
  OptReplay.advanceRup certDb 37956 [(7291,282), (4855,259), (4343,355), (16554,512)] (by decide +kernel)
private theorem r37957 : OptReplay.Span certDb 37957 37958 :=
  OptReplay.advanceRup certDb 37957 [(6551,71), (6558,23), (7272,512)] (by decide +kernel)
private theorem r37958 : OptReplay.Span certDb 37958 37959 :=
  OptReplay.advanceRup certDb 37958 [(23238,378), (3583,512)] (by decide +kernel)
private theorem r37959 : OptReplay.Span certDb 37959 37960 :=
  OptReplay.advanceRup certDb 37959 [(6285,127), (6884,103), (22088,47), (7006,63), (6716,111), (7309,512)] (by decide +kernel)
private theorem r37960 : OptReplay.Span certDb 37960 37961 :=
  OptReplay.advanceRup certDb 37960 [(7291,282), (33498,39), (25700,363), (7296,290), (32739,274), (23671,378), (3502,512)] (by decide +kernel)
private theorem r37961 : OptReplay.Span certDb 37961 37962 :=
  OptReplay.advanceRup certDb 37961 [(34619,87), (23559,63), (1047,127), (1079,23), (13992,378), (7288,54), (37361,71), (426,315), (31781,323), (13969,512)] (by decide +kernel)
private theorem r37962 : OptReplay.Span certDb 37962 37963 :=
  OptReplay.advanceRup certDb 37962 [(34781,259), (3481,323), (3502,275), (7451,512)] (by decide +kernel)
private theorem r37963 : OptReplay.Span certDb 37963 37964 :=
  OptReplay.advanceRup certDb 37963 [(7291,282), (7324,330), (25700,363), (7339,110), (37961,119), (7342,370), (37960,87), (37962,379), (13992,126), (35024,63), (33442,39), (7296,290), (23561,259), (24110,512)] (by decide +kernel)
private theorem r37964 : OptReplay.Span certDb 37964 37965 :=
  OptReplay.advanceRup certDb 37964 [(607,323), (7451,258), (7286,22), (35810,39), (7296,290), (23637,306), (37923,512)] (by decide +kernel)
private theorem r37965 : OptReplay.Span certDb 37965 37966 :=
  OptReplay.advanceRup certDb 37965 [(34606,62), (6553,15), (20405,55), (23560,512)] (by decide +kernel)
private theorem r37966 : OptReplay.Span certDb 37966 37967 :=
  OptReplay.advanceRup certDb 37966 [(36812,489), (27379,385), (7566,448), (7526,424), (1735,512)] (by decide +kernel)
private theorem r37967 : OptReplay.Span certDb 37967 37968 :=
  OptReplay.advanceRup certDb 37967 [(25242,126), (35075,512)] (by decide +kernel)
private theorem r37968 : OptReplay.Span certDb 37968 37969 :=
  OptReplay.advanceRup certDb 37968 [(34277,71), (7281,14), (7300,38), (37967,512)] (by decide +kernel)
private theorem r37969 : OptReplay.Span certDb 37969 37970 :=
  OptReplay.advanceRup certDb 37969 [(30312,70), (34974,512)] (by decide +kernel)
private theorem r37970 : OptReplay.Span certDb 37970 37971 :=
  OptReplay.advanceRup certDb 37970 [(4296,365), (31901,285), (23514,309), (1259,360), (34733,512)] (by decide +kernel)
private theorem r37971 : OptReplay.Span certDb 37971 37972 :=
  OptReplay.advanceRup certDb 37971 [(7467,332), (31896,512)] (by decide +kernel)
private theorem r37972 : OptReplay.Span certDb 37972 37973 :=
  OptReplay.advanceRup certDb 37972 [(2698,479), (23521,512)] (by decide +kernel)
private theorem r37973 : OptReplay.Span certDb 37973 37974 :=
  OptReplay.advanceRup certDb 37973 [(424,379), (26803,346), (7524,506), (23814,267), (31446,395), (7460,512)] (by decide +kernel)
private theorem r37974 : OptReplay.Span certDb 37974 37975 :=
  OptReplay.advanceRup certDb 37974 [(31966,372), (3353,512)] (by decide +kernel)
private theorem r37975 : OptReplay.Span certDb 37975 37976 :=
  OptReplay.advanceRup certDb 37975 [(7478,418), (34957,451), (37931,474), (35353,499), (234,443), (7522,370), (14110,346), (480,512)] (by decide +kernel)
private theorem r37976 : OptReplay.Span certDb 37976 37977 :=
  OptReplay.advanceRup certDb 37976 [(23653,490), (21385,458), (23233,512)] (by decide +kernel)
private theorem r37977 : OptReplay.Span certDb 37977 37978 :=
  OptReplay.advanceRup certDb 37977 [(25248,11), (25973,476), (224,413), (25132,421), (1236,26), (1239,34), (6676,512)] (by decide +kernel)
private theorem r37978 : OptReplay.Span certDb 37978 37979 :=
  OptReplay.advanceRup certDb 37978 [(1163,91), (23289,74), (27228,512)] (by decide +kernel)
private theorem r37979 : OptReplay.Span certDb 37979 37980 :=
  OptReplay.advanceRup certDb 37979 [(27415,427), (25186,475), (22634,501), (22942,403), (17758,469), (31661,508), (33496,429), (37934,389), (1242,42), (36569,107), (7533,404), (34528,99), (32485,91), (20265,512)] (by decide +kernel)
private theorem r37980 : OptReplay.Span certDb 37980 37981 :=
  OptReplay.advanceRup certDb 37980 [(21868,507), (27421,411), (21382,482), (99,491), (27416,442), (22942,403), (27415,427), (25186,475), (27317,451), (27714,114), (25248,11), (21927,453), (22634,501), (36135,51), (37977,445), (37978,35), (1239,420), (37979,75), (1248,460), (23356,19), (23669,107), (23437,91), (31435,429), (1233,404), (1260,492), (1254,476), (32768,508), (34305,512)] (by decide +kernel)
private theorem r37981 : OptReplay.Span certDb 37981 37982 :=
  OptReplay.advanceRup certDb 37981 [(650,307), (7472,282), (423,379), (652,259), (3994,371), (31841,347), (32090,512)] (by decide +kernel)
private theorem r37982 : OptReplay.Span certDb 37982 37983 :=
  OptReplay.advanceRup certDb 37982 [(32189,286), (28617,335), (696,311), (699,303), (4949,343), (7496,512)] (by decide +kernel)
private theorem r37983 : OptReplay.Span certDb 37983 37984 :=
  OptReplay.advanceRup certDb 37983 [(34850,22), (34843,512)] (by decide +kernel)
private theorem r37984 : OptReplay.Span certDb 37984 37985 :=
  OptReplay.advanceRup certDb 37984 [(1158,91), (7174,27), (7168,51), (7175,11), (7270,122), (24562,43), (20259,18), (31433,83), (6377,107), (23545,115), (33945,492), (23655,461), (23190,509), (33948,429), (35777,445), (1242,426), (1245,442), (27415,467), (33949,477), (34502,498), (1254,474), (24256,512)] (by decide +kernel)
private theorem r37985 : OptReplay.Span certDb 37985 37986 :=
  OptReplay.advanceRup certDb 37985 [(23235,18), (23655,461), (37984,67), (36311,115), (16550,82), (33945,492), (34051,501), (35769,444), (37624,476), (37858,512)] (by decide +kernel)
private theorem r37986 : OptReplay.Span certDb 37986 37987 :=
  OptReplay.advanceRup certDb 37986 [(23603,422), (3190,512)] (by decide +kernel)
private theorem r37987 : OptReplay.Span certDb 37987 37988 :=
  OptReplay.advanceRup certDb 37987 [(639,341), (596,349), (3934,373), (7514,380), (32061,512)] (by decide +kernel)
private theorem r37988 : OptReplay.Span certDb 37988 37989 :=
  OptReplay.advanceRup certDb 37988 [(24856,261), (22924,357), (37481,301), (7456,284), (7495,364), (23850,341), (25000,512)] (by decide +kernel)
private theorem r37989 : OptReplay.Span certDb 37989 37990 :=
  OptReplay.advanceRup certDb 37989 [(349,431), (2191,495), (31266,512)] (by decide +kernel)
private theorem r37990 : OptReplay.Span certDb 37990 37991 :=
  OptReplay.advanceRup certDb 37990 [(33,445), (1516,453), (31436,421), (7555,512)] (by decide +kernel)
private theorem r37991 : OptReplay.Span certDb 37991 37992 :=
  OptReplay.advanceRup certDb 37991 [(365,415), (24341,479), (23587,494), (22817,512)] (by decide +kernel)
private theorem r37992 : OptReplay.Span certDb 37992 37993 :=
  OptReplay.advanceRup certDb 37992 [(26556,495), (28416,512)] (by decide +kernel)
private theorem r37993 : OptReplay.Span certDb 37993 37994 :=
  OptReplay.advanceRup certDb 37993 [(516,325), (25269,372), (23515,512)] (by decide +kernel)
private theorem r37994 : OptReplay.Span certDb 37994 37995 :=
  OptReplay.advanceRup certDb 37994 [(24431,263), (382,383), (36714,319), (7497,512)] (by decide +kernel)
private theorem r37995 : OptReplay.Span certDb 37995 37996 :=
  OptReplay.advanceRup certDb 37995 [(1245,442), (31654,114), (27734,427), (1105,11), (1242,42), (23043,90), (19387,107), (32391,98), (22980,66), (6618,512)] (by decide +kernel)
private theorem r37996 : OptReplay.Span certDb 37996 37997 :=
  OptReplay.advanceRup certDb 37996 [(37995,58), (35779,83), (26675,107), (25150,11), (1211,27), (1251,466), (27415,427), (1242,42), (32697,75), (33397,98), (7280,90), (24390,512)] (by decide +kernel)
private theorem r37997 : OptReplay.Span certDb 37997 37998 :=
  OptReplay.advanceRup certDb 37997 [(34528,115), (24390,91), (27854,82), (1263,498), (27802,459), (31439,66), (31686,512)] (by decide +kernel)
private theorem r37998 : OptReplay.Span certDb 37998 37999 :=
  OptReplay.advanceRup certDb 37998 [(1260,490), (7568,460), (1206,51), (37997,99), (1257,482), (7297,114), (34519,91), (27426,83), (1254,474), (1251,466), (2334,512)] (by decide +kernel)
private theorem r37999 : OptReplay.Span certDb 37999 38000 :=
  OptReplay.advanceRup certDb 37999 [(7568,460), (1260,490), (37998,43), (1242,426), (27415,467), (1251,82), (23233,459), (31686,67), (21306,115), (8900,482), (1263,498), (99,512)] (by decide +kernel)
private theorem r38000 : OptReplay.Span certDb 38000 38001 :=
  OptReplay.advanceRup certDb 38000 [(37999,106), (36569,75), (1124,43), (23669,115), (1242,426), (1263,498), (27415,467), (1251,82), (6814,3), (7268,10), (26759,91), (6836,51), (1254,474), (21394,458), (2015,512)] (by decide +kernel)
private theorem r38001 : OptReplay.Span certDb 38001 38002 :=
  OptReplay.advanceRup certDb 38001 [(25,485), (27583,437), (7554,420), (1515,453), (27948,429), (31434,397), (29,477), (33,445), (16942,507), (28594,469), (7568,460), (19377,123), (19386,35), (37996,19), (38000,59), (1245,442), (31654,114), (27734,427), (1242,42), (19387,107), (22980,66), (1260,490), (37808,3), (26607,475), (1254,90), (37167,75), (24893,27), (36959,512)] (by decide +kernel)
private theorem r38002 : OptReplay.Span certDb 38002 38003 :=
  OptReplay.advanceRup certDb 38002 [(1245,442), (19932,459), (22942,499), (1248,74), (1263,114), (36853,90), (28332,512)] (by decide +kernel)
private theorem r38003 : OptReplay.Span certDb 38003 38004 :=
  OptReplay.advanceRup certDb 38003 [(37852,47), (20410,94), (37284,512)] (by decide +kernel)
private theorem r38004 : OptReplay.Span certDb 38004 38005 :=
  OptReplay.advanceRup certDb 38004 [(7286,274), (724,307), (7312,54), (1201,63), (1088,119), (33379,79), (33442,512)] (by decide +kernel)
private theorem r38005 : OptReplay.Span certDb 38005 38006 :=
  OptReplay.advanceRup certDb 38005 [(532,315), (733,267), (30136,338), (34237,370), (28504,322), (4387,512)] (by decide +kernel)
private theorem r38006 : OptReplay.Span certDb 38006 38007 :=
  OptReplay.advanceRup certDb 38006 [(7305,298), (29655,259), (38005,291), (16556,266), (34760,512)] (by decide +kernel)
private theorem r38007 : OptReplay.Span certDb 38007 38008 :=
  OptReplay.advanceRup certDb 38007 [(34330,111), (1088,119), (34122,15), (1212,47), (7339,362), (7305,298), (417,379), (38006,306), (25079,267), (3981,371), (34237,512)] (by decide +kernel)
private theorem r38008 : OptReplay.Span certDb 38008 38009 :=
  OptReplay.advanceRup certDb 38008 [(571,355), (7305,298), (723,291), (650,339), (22781,370), (4062,259), (3981,363), (36068,267), (7339,110), (16556,14), (36573,512)] (by decide +kernel)
private theorem r38009 : OptReplay.Span certDb 38009 38010 :=
  OptReplay.advanceRup certDb 38009 [(38004,22), (35810,78), (38007,55), (7312,306), (38008,46), (1216,15), (1109,111), (6556,119), (7339,362), (20277,291), (31771,323), (34760,267), (27417,371), (34237,512)] (by decide +kernel)
private theorem r38010 : OptReplay.Span certDb 38010 38011 :=
  OptReplay.advanceRup certDb 38010 [(7312,306), (724,275), (723,299), (31812,371), (5308,267), (3608,379), (7286,22), (7305,46), (7345,126), (19068,119), (34730,15), (13954,512)] (by decide +kernel)
private theorem r38011 : OptReplay.Span certDb 38011 38012 :=
  OptReplay.advanceRup certDb 38011 [(724,275), (723,299), (3608,379), (7286,22), (7305,46), (7345,126), (23654,102), (37850,94), (6260,512)] (by decide +kernel)
private theorem r38012 : OptReplay.Span certDb 38012 38013 :=
  OptReplay.advanceRup certDb 38012 [(1089,119), (23654,102), (37850,94), (6260,127), (37778,15), (7345,378), (31785,323), (28383,371), (25707,267), (34237,512)] (by decide +kernel)
private theorem r38013 : OptReplay.Span certDb 38013 38014 :=
  OptReplay.advanceRup certDb 38013 [(7296,290), (23493,111), (1185,79), (7339,362), (38012,23), (37877,95), (7286,274), (37779,103), (7282,14), (5242,323), (4381,347), (476,371), (7273,126), (6228,119), (16593,354), (21516,338), (4350,512)] (by decide +kernel)
private theorem r38014 : OptReplay.Span certDb 38014 38015 :=
  OptReplay.advanceRup certDb 38014 [(32317,342), (7291,282), (38009,39), (7296,290), (38010,54), (38011,307), (38013,47), (7271,14), (7305,298), (34737,111), (711,315), (37880,275), (7339,362), (29438,79), (7286,22), (30136,338), (26753,119), (6903,103), (4349,355), (23802,371), (16593,512)] (by decide +kernel)
private theorem r38015 : OptReplay.Span certDb 38015 38016 :=
  OptReplay.advanceRup certDb 38015 [(371,409), (34670,456), (7476,280), (2140,449), (19876,321), (7502,512)] (by decide +kernel)
private theorem r38016 : OptReplay.Span certDb 38016 38017 :=
  OptReplay.advanceRup certDb 38016 [(23414,105), (27359,73), (18288,97), (12048,65), (7318,512)] (by decide +kernel)
private theorem r38017 : OptReplay.Span certDb 38017 38018 :=
  OptReplay.advanceRup certDb 38017 [(502,265), (31122,377), (32183,353), (31205,281), (662,257), (7449,512)] (by decide +kernel)
private theorem r38018 : OptReplay.Span certDb 38018 38019 :=
  OptReplay.advanceRup certDb 38018 [(2432,465), (2453,409), (7510,336), (7476,280), (22555,361), (24149,512)] (by decide +kernel)
private theorem r38019 : OptReplay.Span certDb 38019 38020 :=
  OptReplay.advanceRup certDb 38019 [(708,315), (723,299), (1055,127), (31823,362), (7345,378), (3508,347), (31668,512)] (by decide +kernel)
private theorem r38020 : OptReplay.Span certDb 38020 38021 :=
  OptReplay.advanceRup certDb 38020 [(13393,89), (13526,81), (10587,121), (11942,113), (7327,512)] (by decide +kernel)
private theorem r38021 : OptReplay.Span certDb 38021 38022 :=
  OptReplay.advanceRup certDb 38021 [(35172,353), (23664,313), (1256,96), (1244,56), (38020,512)] (by decide +kernel)
private theorem r38022 : OptReplay.Span certDb 38022 38023 :=
  OptReplay.advanceRup certDb 38022 [(24277,281), (656,337), (7476,408), (7510,464), (31832,512)] (by decide +kernel)
private theorem r38023 : OptReplay.Span certDb 38023 38024 :=
  OptReplay.advanceRup certDb 38023 [(657,321), (5059,313), (14110,512)] (by decide +kernel)
private theorem r38024 : OptReplay.Span certDb 38024 38025 :=
  OptReplay.advanceRup certDb 38024 [(35212,353), (693,321), (4092,361), (36496,329), (7503,512)] (by decide +kernel)
private theorem r38025 : OptReplay.Span certDb 38025 38026 :=
  OptReplay.advanceRup certDb 38025 [(7520,488), (18171,337), (2434,465), (7510,512)] (by decide +kernel)
private theorem r38026 : OptReplay.Span certDb 38026 38027 :=
  OptReplay.advanceRup certDb 38026 [(7500,440), (38024,257), (21378,384), (38025,360), (24071,505), (24148,329), (24418,457), (7508,512)] (by decide +kernel)
private theorem r38027 : OptReplay.Span certDb 38027 38028 :=
  OptReplay.advanceRup certDb 38027 [(26894,299), (535,275), (7305,46), (7286,22), (35810,78), (7160,512)] (by decide +kernel)
private theorem r38028 : OptReplay.Span certDb 38028 38029 :=
  OptReplay.advanceRup certDb 38028 [(23434,449), (2062,473), (32058,417), (2075,441), (7551,512)] (by decide +kernel)
private theorem r38029 : OptReplay.Span certDb 38029 38030 :=
  OptReplay.advanceRup certDb 38029 [(12872,105), (34735,512)] (by decide +kernel)
private theorem r38030 : OptReplay.Span certDb 38030 38031 :=
  OptReplay.advanceRup certDb 38030 [(32084,321), (23672,361), (38028,489), (7520,512)] (by decide +kernel)
private theorem r38031 : OptReplay.Span certDb 38031 38032 :=
  OptReplay.advanceRup certDb 38031 [(715,305), (31711,336), (624,345), (444,377), (31774,257), (31130,264), (21378,384), (4493,361), (31828,408), (31827,489), (7520,512)] (by decide +kernel)
private theorem r38032 : OptReplay.Span certDb 38032 38033 :=
  OptReplay.advanceRup certDb 38032 [(499,305), (26790,265), (25137,337), (21379,432), (7460,392), (7510,464), (2971,512)] (by decide +kernel)
private theorem r38033 : OptReplay.Span certDb 38033 38034 :=
  OptReplay.advanceRup certDb 38033 [(737,297), (5285,313), (446,377), (7490,512)] (by decide +kernel)
private theorem r38034 : OptReplay.Span certDb 38034 38035 :=
  OptReplay.advanceRup certDb 38034 [(35721,118), (1079,512)] (by decide +kernel)
private theorem r38035 : OptReplay.Span certDb 38035 38036 :=
  OptReplay.advanceRup certDb 38035 [(26880,321), (26424,512)] (by decide +kernel)
private theorem r38036 : OptReplay.Span certDb 38036 38037 :=
  OptReplay.advanceRup certDb 38036 [(676,305), (38035,256), (20215,376), (446,512)] (by decide +kernel)
private theorem r38037 : OptReplay.Span certDb 38037 38038 :=
  OptReplay.advanceRup certDb 38037 [(7508,456), (23297,496), (2069,489), (2123,465), (241,473), (2144,417), (7520,360), (7510,336), (38023,273), (23617,313), (31445,377), (31765,305), (7471,512)] (by decide +kernel)
private theorem r38038 : OptReplay.Span certDb 38038 38039 :=
  OptReplay.advanceRup certDb 38038 [(31915,369), (31834,512)] (by decide +kernel)
private theorem r38039 : OptReplay.Span certDb 38039 38040 :=
  OptReplay.advanceRup certDb 38039 [(36157,87), (37698,31), (33552,39), (37877,22), (19061,102), (6260,512)] (by decide +kernel)
private theorem r38040 : OptReplay.Span certDb 38040 38041 :=
  OptReplay.advanceRup certDb 38040 [(31668,346), (3508,512)] (by decide +kernel)
private theorem r38041 : OptReplay.Span certDb 38041 38042 :=
  OptReplay.advanceRup certDb 38041 [(7451,338), (28504,512)] (by decide +kernel)
private theorem r38042 : OptReplay.Span certDb 38042 38043 :=
  OptReplay.advanceRup certDb 38042 [(477,371), (23106,512)] (by decide +kernel)
private theorem r38043 : OptReplay.Span certDb 38043 38044 :=
  OptReplay.advanceRup certDb 38043 [(742,265), (38038,329), (25243,345), (7462,512)] (by decide +kernel)
private theorem r38044 : OptReplay.Span certDb 38044 38045 :=
  OptReplay.advanceRup certDb 38044 [(37900,94), (6983,87), (7207,71), (19402,63), (13969,512)] (by decide +kernel)
private theorem r38045 : OptReplay.Span certDb 38045 38046 :=
  OptReplay.advanceRup certDb 38045 [(37305,421), (258,453), (7555,512)] (by decide +kernel)
private theorem r38046 : OptReplay.Span certDb 38046 38047 :=
  OptReplay.advanceRup certDb 38046 [(6,511), (2204,479), (7573,512)] (by decide +kernel)
private theorem r38047 : OptReplay.Span certDb 38047 38048 :=
  OptReplay.advanceRup certDb 38047 [(36394,491), (36403,512)] (by decide +kernel)
private theorem r38048 : OptReplay.Span certDb 38048 38049 :=
  OptReplay.advanceRup certDb 38048 [(31661,421), (7562,428), (34462,413), (38047,512)] (by decide +kernel)
private theorem r38049 : OptReplay.Span certDb 38049 38050 :=
  OptReplay.advanceRup certDb 38049 [(1245,442), (24866,115), (31654,512)] (by decide +kernel)
private theorem r38050 : OptReplay.Span certDb 38050 38051 :=
  OptReplay.advanceRup certDb 38050 [(1248,74), (7554,484), (1263,498), (31654,443), (36014,27), (27345,91), (27828,475), (25255,395), (24860,83), (19501,512)] (by decide +kernel)
private theorem r38051 : OptReplay.Span certDb 38051 38052 :=
  OptReplay.advanceRup certDb 38051 [(417,379), (29655,259), (7345,126), (36157,87), (38039,95), (13944,338), (7333,346), (4369,512)] (by decide +kernel)
private theorem r38052 : OptReplay.Span certDb 38052 38053 :=
  OptReplay.advanceRup certDb 38052 [(7333,346), (37850,23), (4381,275), (7286,512)] (by decide +kernel)
private theorem r38053 : OptReplay.Span certDb 38053 38054 :=
  OptReplay.advanceRup certDb 38053 [(32179,347), (23631,512)] (by decide +kernel)
private theorem r38054 : OptReplay.Span certDb 38054 38055 :=
  OptReplay.advanceRup certDb 38054 [(1200,63), (1212,39), (7333,94), (13969,70), (37707,15), (28378,103), (6523,119), (23654,23), (24039,512)] (by decide +kernel)
private theorem r38055 : OptReplay.Span certDb 38055 38056 :=
  OptReplay.advanceRup certDb 38055 [(1172,87), (37852,7), (1089,23), (6523,71), (7272,512)] (by decide +kernel)
private theorem r38056 : OptReplay.Span certDb 38056 38057 :=
  OptReplay.advanceRup certDb 38056 [(460,375), (34364,358), (4549,512)] (by decide +kernel)
private theorem r38057 : OptReplay.Span certDb 38057 38058 :=
  OptReplay.advanceRup certDb 38057 [(37707,15), (7278,270), (37782,127), (38055,119), (38056,327), (7319,70), (6997,7), (28972,31), (31332,103), (7273,512)] (by decide +kernel)
private theorem r38058 : OptReplay.Span certDb 38058 38059 :=
  OptReplay.advanceRup certDb 38058 [(34111,63), (33377,23), (37698,127), (7330,86), (37968,110), (6727,512)] (by decide +kernel)
private theorem r38059 : OptReplay.Span certDb 38059 38060 :=
  OptReplay.advanceRup certDb 38059 [(755,263), (743,287), (34793,319), (587,335), (22181,367), (7496,342), (37787,383), (7497,512)] (by decide +kernel)
private theorem r38060 : OptReplay.Span certDb 38060 38061 :=
  OptReplay.advanceRup certDb 38060 [(38053,259), (3508,291), (7450,512)] (by decide +kernel)
private theorem r38061 : OptReplay.Span certDb 38061 38062 :=
  OptReplay.advanceRup certDb 38061 [(1095,115), (1141,35), (24608,19), (34482,512)] (by decide +kernel)
private theorem r38062 : OptReplay.Span certDb 38062 38063 :=
  OptReplay.advanceRup certDb 38062 [(34982,63), (6891,47), (7315,58), (7305,42), (1206,512)] (by decide +kernel)
private theorem r38063 : OptReplay.Span certDb 38063 38064 :=
  OptReplay.advanceRup certDb 38063 [(723,307), (29655,512)] (by decide +kernel)
private theorem r38064 : OptReplay.Span certDb 38064 38065 :=
  OptReplay.advanceRup certDb 38064 [(1095,115), (1189,43), (1177,83), (23543,91), (38061,10), (7329,122), (6401,512)] (by decide +kernel)
private theorem r38065 : OptReplay.Span certDb 38065 38066 :=
  OptReplay.advanceRup certDb 38065 [(1209,19), (6954,3), (6945,67), (7269,512)] (by decide +kernel)
private theorem r38066 : OptReplay.Span certDb 38066 38067 :=
  OptReplay.advanceRup certDb 38066 [(1141,35), (38061,10), (7298,66), (28439,512)] (by decide +kernel)
private theorem r38067 : OptReplay.Span certDb 38067 38068 :=
  OptReplay.advanceRup certDb 38067 [(1182,19), (38066,90), (35819,107), (37834,512)] (by decide +kernel)
private theorem r38068 : OptReplay.Span certDb 38068 38069 :=
  OptReplay.advanceRup certDb 38068 [(7291,286), (4957,343), (4551,359), (34772,279), (5255,263), (7458,326), (37324,383), (13940,512)] (by decide +kernel)
private theorem r38069 : OptReplay.Span certDb 38069 38070 :=
  OptReplay.advanceRup certDb 38069 [(34743,111), (35075,31), (31849,7), (38063,299), (572,355), (32530,95), (6316,63), (36317,103), (24346,47), (7305,302), (695,311), (699,295), (38068,282), (23561,338), (4390,315), (4853,347), (23562,371), (28657,307), (7333,350), (26604,278), (3800,375), (37788,54), (7342,118), (23457,512)] (by decide +kernel)
private theorem r38070 : OptReplay.Span certDb 38070 38071 :=
  OptReplay.advanceRup certDb 38070 [(4760,351), (5072,327), (7333,94), (7319,70), (37707,55), (25130,512)] (by decide +kernel)
private theorem r38071 : OptReplay.Span certDb 38071 38072 :=
  OptReplay.advanceRup certDb 38071 [(38063,299), (653,275), (4390,315), (4853,347), (649,323), (23562,371), (38070,303), (7305,46), (34730,54), (6228,119), (37707,95), (37850,23), (7342,374), (7333,350), (7286,278), (3794,512)] (by decide +kernel)
private theorem r38072 : OptReplay.Span certDb 38072 38073 :=
  OptReplay.advanceRup certDb 38072 [(38063,299), (4399,331), (25125,267), (34743,111), (35075,31), (38069,79), (7324,334), (38071,339), (20473,323), (23561,283), (7491,306), (7464,346), (7291,286), (4885,275), (708,315), (34772,279), (5090,295), (5088,303), (586,351), (7286,22), (7305,46), (38044,512)] (by decide +kernel)
private theorem r38073 : OptReplay.Span certDb 38073 38074 :=
  OptReplay.advanceRup certDb 38073 [(7207,23), (6891,103), (7286,278), (13985,366), (511,512)] (by decide +kernel)
private theorem r38074 : OptReplay.Span certDb 38074 38075 :=
  OptReplay.advanceRup certDb 38074 [(38063,299), (4399,331), (572,355), (25125,267), (20473,323), (23561,283), (7491,306), (7464,346), (4885,275), (38040,379), (7345,382), (3320,311), (20197,327), (7319,70), (38073,47), (7305,302), (699,295), (25654,512)] (by decide +kernel)
private theorem r38075 : OptReplay.Span certDb 38075 38076 :=
  OptReplay.advanceRup certDb 38075 [(38063,299), (4399,331), (572,355), (7324,334), (38074,338), (424,379), (653,275), (4853,347), (649,323), (7345,382), (38070,303), (3320,311), (7305,46), (20197,327), (38073,71), (7319,512)] (by decide +kernel)
private theorem r38076 : OptReplay.Span certDb 38076 38077 :=
  OptReplay.advanceRup certDb 38076 [(32530,95), (32510,63), (20165,118), (7300,70), (6553,512)] (by decide +kernel)
private theorem r38077 : OptReplay.Span certDb 38077 38078 :=
  OptReplay.advanceRup certDb 38077 [(32530,95), (1167,87), (6553,119), (7330,512)] (by decide +kernel)
private theorem r38078 : OptReplay.Span certDb 38078 38079 :=
  OptReplay.advanceRup certDb 38078 [(699,295), (510,367), (7330,86), (37516,275), (7286,278), (3837,375), (34773,327), (7342,370), (7319,322), (3977,512)] (by decide +kernel)
private theorem r38079 : OptReplay.Span certDb 38079 38080 :=
  OptReplay.advanceRup certDb 38079 [(38063,299), (572,355), (25125,267), (38072,127), (38075,78), (32530,95), (22561,39), (38076,47), (7305,302), (695,311), (38077,71), (7300,62), (7153,23), (38078,118), (37002,87), (29161,103), (18449,31), (38068,282), (32161,379), (23561,338), (34970,322), (649,512)] (by decide +kernel)
private theorem r38080 : OptReplay.Span certDb 38080 38081 :=
  OptReplay.advanceRup certDb 38080 [(649,339), (20473,512)] (by decide +kernel)
private theorem r38081 : OptReplay.Span certDb 38081 38082 :=
  OptReplay.advanceRup certDb 38081 [(38063,299), (4399,331), (25125,267), (23561,283), (7491,306), (7464,346), (7291,286), (4885,275), (38040,379), (7286,278), (7345,382), (3342,512)] (by decide +kernel)
private theorem r38082 : OptReplay.Span certDb 38082 38083 :=
  OptReplay.advanceRup certDb 38082 [(424,379), (653,275), (4853,347), (7345,382), (7286,278), (7333,350), (3292,311), (23290,334), (3287,512)] (by decide +kernel)
private theorem r38083 : OptReplay.Span certDb 38083 38084 :=
  OptReplay.advanceRup certDb 38083 [(32530,95), (38063,299), (22561,39), (38076,47), (7300,62), (7305,302), (7153,23), (38082,339), (38081,30), (29335,7), (18449,102), (37792,512)] (by decide +kernel)
private theorem r38084 : OptReplay.Span certDb 38084 38085 :=
  OptReplay.advanceRup certDb 38084 [(3229,383), (25388,263), (13940,512)] (by decide +kernel)
private theorem r38085 : OptReplay.Span certDb 38085 38086 :=
  OptReplay.advanceRup certDb 38085 [(7305,302), (13940,262), (16607,366), (4789,351), (23632,512)] (by decide +kernel)
private theorem r38086 : OptReplay.Span certDb 38086 38087 :=
  OptReplay.advanceRup certDb 38086 [(38063,299), (7305,302), (38080,323), (7319,326), (4399,331), (572,355), (25125,267), (23561,283), (7491,306), (7464,346), (7291,286), (4885,275), (708,315), (31812,371), (38040,379), (7342,374), (38084,279), (38085,382), (3225,311), (391,263), (37938,343), (16542,512)] (by decide +kernel)
private theorem r38087 : OptReplay.Span certDb 38087 38088 :=
  OptReplay.advanceRup certDb 38087 [(32530,95), (38080,323), (38063,299), (7319,326), (38083,126), (31849,7), (34743,111), (6316,63), (30317,31), (36317,103), (35793,87), (7300,38), (24346,47), (1090,119), (7305,302), (38086,338), (424,379), (4390,315), (4853,347), (23562,371), (7333,350), (7342,374), (3745,367), (377,383), (16607,512)] (by decide +kernel)
private theorem r38088 : OptReplay.Span certDb 38088 38089 :=
  OptReplay.advanceRup certDb 38088 [(38063,299), (7305,302), (424,379), (4390,315), (4853,347), (23562,371), (7333,350), (7342,374), (3745,367), (377,383), (16607,512)] (by decide +kernel)
private theorem r38089 : OptReplay.Span certDb 38089 38090 :=
  OptReplay.advanceRup certDb 38089 [(38063,299), (4399,331), (572,355), (25125,267), (32530,95), (38087,70), (37347,111), (22137,7), (6553,119), (1128,103), (38077,126), (35075,31), (24346,47), (6316,63), (7305,302), (38088,339), (23561,283), (7491,306), (7464,346), (7291,286), (4885,275), (31812,371), (7342,374), (38084,279), (7286,22), (24109,38), (7210,512)] (by decide +kernel)
private theorem r38090 : OptReplay.Span certDb 38090 38091 :=
  OptReplay.advanceRup certDb 38090 [(34743,111), (35075,31), (5100,263), (3323,383), (5099,279), (13940,102), (7286,22), (6910,39), (6262,95), (27855,512)] (by decide +kernel)
private theorem r38091 : OptReplay.Span certDb 38091 38092 :=
  OptReplay.advanceRup certDb 38091 [(34743,111), (35075,31), (7291,286), (586,351), (38090,303), (7305,46), (34730,54), (6228,119), (37707,95), (38052,278), (7342,374), (3830,512)] (by decide +kernel)
private theorem r38092 : OptReplay.Span certDb 38092 38093 :=
  OptReplay.advanceRup certDb 38092 [(7273,102), (7291,286), (38062,71), (37331,327), (7319,512)] (by decide +kernel)
private theorem r38093 : OptReplay.Span certDb 38093 38094 :=
  OptReplay.advanceRup certDb 38093 [(37331,327), (34952,86), (3216,375), (30073,512)] (by decide +kernel)
private theorem r38094 : OptReplay.Span certDb 38094 38095 :=
  OptReplay.advanceRup certDb 38094 [(7319,70), (6891,103), (31019,87), (13985,366), (3260,263), (26669,375), (22181,351), (13992,512)] (by decide +kernel)
private theorem r38095 : OptReplay.Span certDb 38095 38096 :=
  OptReplay.advanceRup certDb 38095 [(33951,55), (23486,7), (38093,287), (38094,326), (37459,294), (36025,375), (589,351), (7342,118), (37875,62), (6565,512)] (by decide +kernel)
private theorem r38096 : OptReplay.Span certDb 38096 38097 :=
  OptReplay.advanceRup certDb 38096 [(7491,306), (23486,7), (7305,46), (38092,30), (38095,279), (1224,23), (7286,512)] (by decide +kernel)
private theorem r38097 : OptReplay.Span certDb 38097 38098 :=
  OptReplay.advanceRup certDb 38097 [(38089,79), (38080,323), (38063,299), (4399,331), (572,355), (25125,267), (23561,283), (7491,306), (7464,346), (4885,275), (708,315), (31812,371), (38040,379), (38091,127), (7345,382), (38096,302), (3323,287), (36576,278), (3287,351), (3215,375), (7291,30), (5079,327), (13992,86), (30073,512)] (by decide +kernel)
private theorem r38098 : OptReplay.Span certDb 38098 38099 :=
  OptReplay.advanceRup certDb 38098 [(36576,278), (3287,351), (5079,327), (7333,94), (7319,70), (37707,55), (25130,512)] (by decide +kernel)
private theorem r38099 : OptReplay.Span certDb 38099 38100 :=
  OptReplay.advanceRup certDb 38099 [(7319,70), (6891,103), (6996,95), (13985,366), (7333,350), (3255,311), (16956,512)] (by decide +kernel)
private theorem r38100 : OptReplay.Span certDb 38100 38101 :=
  OptReplay.advanceRup certDb 38100 [(38099,326), (37459,294), (36025,375), (589,351), (7342,118), (7333,94), (25141,512)] (by decide +kernel)
private theorem r38101 : OptReplay.Span certDb 38101 38102 :=
  OptReplay.advanceRup certDb 38101 [(38098,303), (7305,46), (38100,279), (7286,22), (19516,375), (37900,94), (7342,118), (25141,512)] (by decide +kernel)
private theorem r38102 : OptReplay.Span certDb 38102 38103 :=
  OptReplay.advanceRup certDb 38102 [(7305,46), (7497,366), (6228,119), (23498,375), (7342,512)] (by decide +kernel)
private theorem r38103 : OptReplay.Span certDb 38103 38104 :=
  OptReplay.advanceRup certDb 38103 [(34730,54), (6228,119), (38054,350), (7342,374), (23497,512)] (by decide +kernel)
private theorem r38104 : OptReplay.Span certDb 38104 38105 :=
  OptReplay.advanceRup certDb 38104 [(38067,58), (6776,107), (6405,123), (6945,67), (6921,91), (6954,3), (1208,27), (1182,19), (1181,43), (38064,75), (1141,35), (1095,115), (572,355), (4399,331), (38063,299), (38079,319), (38080,323), (38089,79), (7324,334), (23486,7), (38097,338), (424,379), (653,275), (4390,315), (4853,347), (23562,371), (38101,383), (7345,126), (34743,111), (38102,302), (27535,367), (20443,295), (38103,47), (16607,62), (35024,95), (6324,39), (19062,23), (7333,350), (7286,278), (23497,375), (5079,327), (7342,118), (13985,102), (1046,512)] (by decide +kernel)
private theorem r38105 : OptReplay.Span certDb 38105 38106 :=
  OptReplay.advanceRup certDb 38105 [(5072,327), (27535,367), (38070,346), (7319,70), (4381,275), (4343,355), (34439,87), (7286,22), (38073,47), (7308,54), (26623,512)] (by decide +kernel)
private theorem r38106 : OptReplay.Span certDb 38106 38107 :=
  OptReplay.advanceRup certDb 38106 [(34743,111), (35075,31), (32353,338), (7324,334), (4765,351), (663,311), (27535,367), (5101,279), (5100,287), (7475,318), (5072,327), (38105,322), (26652,102), (606,347), (6262,95), (7333,512)] (by decide +kernel)
private theorem r38107 : OptReplay.Span certDb 38107 38108 :=
  OptReplay.advanceRup certDb 38107 [(663,311), (5101,279), (5100,287), (38070,319), (7475,512)] (by decide +kernel)
private theorem r38108 : OptReplay.Span certDb 38108 38109 :=
  OptReplay.advanceRup certDb 38108 [(37707,55), (34738,512)] (by decide +kernel)
private theorem r38109 : OptReplay.Span certDb 38109 38110 :=
  OptReplay.advanceRup certDb 38109 [(38108,95), (34743,111), (35075,31), (391,383), (38106,330), (528,299), (4373,347), (7333,350), (4779,319), (4789,287), (3803,375), (7291,282), (674,267), (25700,338), (32364,315), (3511,379), (37958,275), (3967,371), (7342,118), (1090,39), (1048,87), (6228,47), (19068,23), (37031,63), (7286,278), (16607,366), (4256,512)] (by decide +kernel)
private theorem r38110 : OptReplay.Span certDb 38110 38111 :=
  OptReplay.advanceRup certDb 38110 [(527,323), (528,299), (3299,383), (19512,375), (25261,287), (7342,370), (7291,282), (24654,267), (28383,379), (3967,339), (24075,512)] (by decide +kernel)
private theorem r38111 : OptReplay.Span certDb 38111 38112 :=
  OptReplay.advanceRup certDb 38111 [(7286,274), (476,371), (4384,339), (7342,374), (13944,326), (27882,512)] (by decide +kernel)
private theorem r38112 : OptReplay.Span certDb 38112 38113 :=
  OptReplay.advanceRup certDb 38112 [(38108,95), (34743,111), (35075,31), (528,299), (24265,307), (7305,46), (6228,119), (1056,87), (37900,23), (38111,278), (4781,319), (38110,512)] (by decide +kernel)
private theorem r38113 : OptReplay.Span certDb 38113 38114 :=
  OptReplay.advanceRup certDb 38113 [(38108,95), (6228,119), (37900,23), (7342,370), (7286,274), (476,512)] (by decide +kernel)
private theorem r38114 : OptReplay.Span certDb 38114 38115 :=
  OptReplay.advanceRup certDb 38114 [(34743,111), (35075,31), (38113,47), (7305,298), (7308,54), (37880,275), (23802,371), (34122,39), (7286,22), (7342,118), (19068,512)] (by decide +kernel)
private theorem r38115 : OptReplay.Span certDb 38115 38116 :=
  OptReplay.advanceRup certDb 38115 [(7305,298), (7308,54), (37880,275), (4387,323), (4349,355), (7286,22), (7319,70), (26623,512)] (by decide +kernel)
private theorem r38116 : OptReplay.Span certDb 38116 38117 :=
  OptReplay.advanceRup certDb 38116 [(38109,303), (38108,95), (34743,111), (35075,31), (23486,7), (7333,350), (38112,331), (32353,338), (7324,334), (4766,295), (4767,279), (3288,383), (586,287), (37466,327), (7291,282), (28372,87), (38114,374), (3742,367), (38115,46), (33558,103), (37900,23), (13985,354), (7286,274), (28940,512)] (by decide +kernel)
private theorem r38117 : OptReplay.Span certDb 38117 38118 :=
  OptReplay.advanceRup certDb 38117 [(34743,111), (35075,31), (38108,95), (38109,303), (38116,346), (4381,275), (4373,331), (36320,338), (480,371), (4369,299), (4343,355), (7324,334), (7305,46), (6228,119), (33558,103), (37900,23), (7342,374), (7286,278), (37465,327), (26668,367), (13985,512)] (by decide +kernel)
private theorem r38118 : OptReplay.Span certDb 38118 38119 :=
  OptReplay.advanceRup certDb 38118 [(682,327), (3806,351), (3235,383), (7345,378), (38040,307), (3508,347), (31785,323), (7333,94), (7319,70), (6996,512)] (by decide +kernel)
private theorem r38119 : OptReplay.Span certDb 38119 38120 :=
  OptReplay.advanceRup certDb 38119 [(37707,55), (33503,31), (7003,63), (7288,512)] (by decide +kernel)
private theorem r38120 : OptReplay.Span certDb 38120 38121 :=
  OptReplay.advanceRup certDb 38120 [(635,343), (682,327), (7333,350), (4767,335), (3299,383), (7324,330), (7345,378), (527,323), (3511,339), (7319,70), (28383,371), (16629,86), (6891,103), (31019,512)] (by decide +kernel)
private theorem r38121 : OptReplay.Span certDb 38121 38122 :=
  OptReplay.advanceRup certDb 38121 [(3508,379), (4381,275), (4373,331), (36320,338), (480,371), (4343,355), (7345,382), (7324,334), (7342,118), (3288,351), (24506,367), (6515,103), (13985,512)] (by decide +kernel)
private theorem r38122 : OptReplay.Span certDb 38122 38123 :=
  OptReplay.advanceRup certDb 38122 [(25388,287), (682,327), (38118,375), (38121,347), (38120,94), (25141,119), (33503,31), (6996,71), (7342,370), (7291,282), (7319,322), (20473,338), (23801,512)] (by decide +kernel)
private theorem r38123 : OptReplay.Span certDb 38123 38124 :=
  OptReplay.advanceRup certDb 38123 [(23486,7), (37707,55), (26750,111), (33503,31), (35363,63), (23556,23), (7288,512)] (by decide +kernel)
private theorem r38124 : OptReplay.Span certDb 38124 38125 :=
  OptReplay.advanceRup certDb 38124 [(527,331), (20473,338), (4387,299), (25211,347), (7324,334), (7305,302), (7333,350), (4765,512)] (by decide +kernel)
private theorem r38125 : OptReplay.Span certDb 38125 38126 :=
  OptReplay.advanceRup certDb 38125 [(38123,95), (23486,7), (7273,102), (7291,282), (38124,323), (7319,70), (37347,111), (34982,63), (7309,512)] (by decide +kernel)
private theorem r38126 : OptReplay.Span certDb 38126 38127 :=
  OptReplay.advanceRup certDb 38126 [(23486,7), (682,327), (25388,287), (38122,47), (38123,95), (38125,30), (33951,55), (7308,86), (37949,103), (22384,119), (35775,63), (19408,71), (7319,322), (26652,366), (527,331), (4232,335), (7324,512)] (by decide +kernel)
private theorem r38127 : OptReplay.Span certDb 38127 38128 :=
  OptReplay.advanceRup certDb 38127 [(38123,95), (23486,7), (1224,23), (33951,55), (7286,274), (7308,86), (476,371), (4381,347), (37949,103), (22384,119), (7342,374), (7333,350), (3803,303), (34504,322), (7305,298), (20473,338), (4387,512)] (by decide +kernel)
private theorem r38128 : OptReplay.Span certDb 38128 38129 :=
  OptReplay.advanceRup certDb 38128 [(32352,314), (416,379), (31825,512)] (by decide +kernel)
private theorem r38129 : OptReplay.Span certDb 38129 38130 :=
  OptReplay.advanceRup certDb 38129 [(586,287), (37466,327), (38125,512)] (by decide +kernel)
private theorem r38130 : OptReplay.Span certDb 38130 38131 :=
  OptReplay.advanceRup certDb 38130 [(3508,379), (4369,299), (7345,382), (7305,302), (391,512)] (by decide +kernel)
private theorem r38131 : OptReplay.Span certDb 38131 38132 :=
  OptReplay.advanceRup certDb 38131 [(38123,95), (38130,347), (7333,350), (38129,335), (7324,330), (528,299), (3511,379), (7305,302), (7345,382), (391,512)] (by decide +kernel)
private theorem r38132 : OptReplay.Span certDb 38132 38133 :=
  OptReplay.advanceRup certDb 38132 [(38123,95), (38127,31), (38131,339), (32353,330), (528,299), (4373,347), (25700,283), (7305,302), (7333,350), (7291,286), (4789,512)] (by decide +kernel)
private theorem r38133 : OptReplay.Span certDb 38133 38134 :=
  OptReplay.advanceRup certDb 38133 [(33951,55), (34504,87), (7330,118), (13944,326), (6515,103), (681,295), (31869,375), (13967,512)] (by decide +kernel)
private theorem r38134 : OptReplay.Span certDb 38134 38135 :=
  OptReplay.advanceRup certDb 38134 [(37900,23), (7286,274), (4381,347), (476,371), (4420,307), (20473,323), (7512,378), (20058,283), (28434,355), (38133,31), (7273,102), (7291,286), (6515,119), (3805,375), (7342,512)] (by decide +kernel)
private theorem r38135 : OptReplay.Span certDb 38135 38136 :=
  OptReplay.advanceRup certDb 38135 [(23486,7), (37900,23), (7286,274), (535,267), (4381,347), (7333,350), (38134,338), (4384,331), (7324,334), (27777,379), (3288,383), (7345,512)] (by decide +kernel)
private theorem r38136 : OptReplay.Span certDb 38136 38137 :=
  OptReplay.advanceRup certDb 38136 [(3288,335), (377,375), (7324,330), (7342,370), (3967,512)] (by decide +kernel)
private theorem r38137 : OptReplay.Span certDb 38137 38138 :=
  OptReplay.advanceRup certDb 38137 [(38136,383), (7345,378), (38040,307), (414,371), (31785,323), (7342,374), (7319,326), (31869,512)] (by decide +kernel)
private theorem r38138 : OptReplay.Span certDb 38138 38139 :=
  OptReplay.advanceRup certDb 38138 [(38137,339), (20473,323), (7451,274), (13944,326), (476,371), (31869,375), (7342,512)] (by decide +kernel)
private theorem r38139 : OptReplay.Span certDb 38139 38140 :=
  OptReplay.advanceRup certDb 38139 [(7319,326), (681,295), (38044,314), (416,379), (4383,331), (33400,371), (7345,382), (7324,334), (7342,374), (391,303), (392,287), (3322,311), (35072,512)] (by decide +kernel)
private theorem r38140 : OptReplay.Span certDb 38140 38141 :=
  OptReplay.advanceRup certDb 38140 [(7493,430), (469,309), (19953,365), (31671,333), (7499,438), (25536,316), (20433,349), (34666,325), (7517,478), (7505,454), (2707,512)] (by decide +kernel)
private theorem r38141 : OptReplay.Span certDb 38141 38142 :=
  OptReplay.advanceRup certDb 38141 [(7493,430), (25730,399), (25725,390), (2707,455), (7465,268), (7505,324), (26039,512)] (by decide +kernel)
private theorem r38142 : OptReplay.Span certDb 38142 38143 :=
  OptReplay.advanceRup certDb 38142 [(7519,356), (7493,430), (38141,439), (7499,308), (7556,502), (3412,381), (4610,261), (1815,391), (2,511), (14091,512)] (by decide +kernel)
private theorem r38143 : OptReplay.Span certDb 38143 38144 :=
  OptReplay.advanceRup certDb 38143 [(7519,356), (7493,430), (38142,317), (25536,364), (515,325), (7505,454), (2707,439), (7499,308), (642,277), (561,293), (31818,349), (7485,512)] (by decide +kernel)
private theorem r38144 : OptReplay.Span certDb 38144 38145 :=
  OptReplay.advanceRup certDb 38144 [(26805,277), (25536,364), (31818,512)] (by decide +kernel)
private theorem r38145 : OptReplay.Span certDb 38145 38146 :=
  OptReplay.advanceRup certDb 38145 [(7519,356), (38140,373), (7493,430), (38143,479), (7517,348), (595,325), (402,381), (4567,293), (7505,454), (14111,502), (38144,316), (4796,261), (602,285), (25676,309), (7477,414), (7499,438), (1390,511), (3185,399), (37745,495), (20448,391), (14091,512)] (by decide +kernel)
private theorem r38146 : OptReplay.Span certDb 38146 38147 :=
  OptReplay.advanceRup certDb 38146 [(38144,316), (4827,512)] (by decide +kernel)
private theorem r38147 : OptReplay.Span certDb 38147 38148 :=
  OptReplay.advanceRup certDb 38147 [(7519,356), (7493,430), (38145,422), (347,399), (339,439), (7465,268), (7499,308), (562,285), (7477,414), (38146,349), (7517,478), (18229,470), (23842,512)] (by decide +kernel)
private theorem r38148 : OptReplay.Span certDb 38148 38149 :=
  OptReplay.advanceRup certDb 38148 [(21834,463), (27623,455), (9,511), (7569,494), (20203,422), (2204,415), (24322,391), (7537,512)] (by decide +kernel)
private theorem r38149 : OptReplay.Span certDb 38149 38150 :=
  OptReplay.advanceRup certDb 38149 [(347,399), (339,439), (319,447), (7465,268), (7499,308), (14105,316), (23860,512)] (by decide +kernel)
private theorem r38150 : OptReplay.Span certDb 38150 38151 :=
  OptReplay.advanceRup certDb 38150 [(20203,495), (38148,479), (23579,407), (7519,356), (7499,308), (7556,502), (562,285), (1825,447), (7477,414), (14105,316), (18204,260), (4610,512)] (by decide +kernel)
private theorem r38151 : OptReplay.Span certDb 38151 38152 :=
  OptReplay.advanceRup certDb 38151 [(7493,430), (7519,356), (38147,341), (7513,470), (38148,479), (7517,348), (23579,407), (26805,277), (23523,381), (38149,423), (20203,495), (38150,438), (25730,399), (26214,455), (27888,512)] (by decide +kernel)
private theorem r38152 : OptReplay.Span certDb 38152 38153 :=
  OptReplay.advanceRup certDb 38152 [(25730,399), (21776,512)] (by decide +kernel)
private theorem r38153 : OptReplay.Span certDb 38153 38154 :=
  OptReplay.advanceRup certDb 38153 [(24991,495), (38152,439), (7499,308), (562,285), (557,333), (7477,414), (25719,398), (19954,512)] (by decide +kernel)
private theorem r38154 : OptReplay.Span certDb 38154 38155 :=
  OptReplay.advanceRup certDb 38154 [(25723,349), (7517,478), (2696,407), (25339,512)] (by decide +kernel)
private theorem r38155 : OptReplay.Span certDb 38155 38156 :=
  OptReplay.advanceRup certDb 38155 [(7493,430), (24991,495), (38154,399), (7465,268), (25724,391), (23645,511), (25719,415), (25718,261), (7477,284), (14091,380), (722,277), (25675,349), (25656,324), (31913,373), (3463,293), (7517,478), (14111,502), (76,512)] (by decide +kernel)
private theorem r38156 : OptReplay.Span certDb 38156 38157 :=
  OptReplay.advanceRup certDb 38156 [(255,407), (34776,512)] (by decide +kernel)
private theorem r38157 : OptReplay.Span certDb 38157 38158 :=
  OptReplay.advanceRup certDb 38157 [(7493,430), (24991,495), (38156,439), (7499,308), (38154,399), (38155,422), (25719,415), (319,447), (32318,407), (7549,512)] (by decide +kernel)
private theorem r38158 : OptReplay.Span certDb 38158 38159 :=
  OptReplay.advanceRup certDb 38158 [(25727,356), (38144,316), (4827,512)] (by decide +kernel)
private theorem r38159 : OptReplay.Span certDb 38159 38160 :=
  OptReplay.advanceRup certDb 38159 [(2204,495), (1782,503), (7544,512)] (by decide +kernel)
private theorem r38160 : OptReplay.Span certDb 38160 38161 :=
  OptReplay.advanceRup certDb 38160 [(38159,415), (7477,284), (7549,446), (34622,325), (210,455), (7505,512)] (by decide +kernel)
private theorem r38161 : OptReplay.Span certDb 38161 38162 :=
  OptReplay.advanceRup certDb 38161 [(469,373), (34622,325), (562,357), (22820,512)] (by decide +kernel)
private theorem r38162 : OptReplay.Span certDb 38162 38163 :=
  OptReplay.advanceRup certDb 38162 [(7493,430), (25728,399), (7465,268), (38157,471), (7499,308), (469,373), (28355,333), (38158,349), (7517,478), (38160,406), (38161,285), (7477,414), (7,511), (178,391), (1782,503), (2513,455), (18229,423), (37935,261), (7505,324), (14111,292), (14091,380), (3377,365), (561,357), (18830,512)] (by decide +kernel)
private theorem r38163 : OptReplay.Span certDb 38163 38164 :=
  OptReplay.advanceRup certDb 38163 [(7493,430), (38151,486), (38157,471), (7513,340), (25728,399), (7465,268), (38162,438), (171,463), (2523,391), (176,415), (7545,478), (7477,284), (1346,511), (3449,381), (748,261), (14091,512)] (by decide +kernel)
private theorem r38164 : OptReplay.Span certDb 38164 38165 :=
  OptReplay.advanceRup certDb 38164 [(641,309), (7499,438), (25123,316), (523,365), (25726,356), (25720,495), (18279,373), (4602,325), (22910,285), (5265,277), (31953,349), (7505,454), (7477,414), (7517,478), (210,447), (27626,502), (2707,431), (7565,510), (2,512)] (by decide +kernel)
private theorem r38165 : OptReplay.Span certDb 38165 38166 :=
  OptReplay.advanceRup certDb 38165 [(1319,511), (37989,391), (2688,471), (27834,455), (7536,406), (37814,512)] (by decide +kernel)
private theorem r38166 : OptReplay.Span certDb 38166 38167 :=
  OptReplay.advanceRup certDb 38166 [(641,309), (7499,438), (38164,269), (7465,398), (25729,357), (7519,486), (176,415), (7477,284), (38165,479), (7517,348), (20247,293), (25245,364), (24998,512)] (by decide +kernel)
private theorem r38167 : OptReplay.Span certDb 38167 38168 :=
  OptReplay.advanceRup certDb 38167 [(562,285), (7477,414), (3472,381), (4619,261), (4820,325), (14091,510), (18204,494), (7505,454), (1304,512)] (by decide +kernel)
private theorem r38168 : OptReplay.Span certDb 38168 38169 :=
  OptReplay.advanceRup certDb 38168 [(701,317), (25723,487), (7519,356), (31273,391), (562,285), (7477,414), (38167,277), (27575,364), (28569,495), (397,381), (4276,261), (18204,512)] (by decide +kernel)
private theorem r38169 : OptReplay.Span certDb 38169 38170 :=
  OptReplay.advanceRup certDb 38169 [(7499,308), (523,365), (732,261), (38166,341), (7513,470), (76,503), (27623,455), (9,511), (22499,391), (16957,422), (7505,324), (14091,380), (28726,447), (21733,494), (3410,357), (20381,406), (18683,463), (18818,512)] (by decide +kernel)
private theorem r38170 : OptReplay.Span certDb 38170 38171 :=
  OptReplay.advanceRup certDb 38170 [(523,365), (7499,308), (3952,373), (38169,479), (7517,348), (4837,277), (31953,512)] (by decide +kernel)
private theorem r38171 : OptReplay.Span certDb 38171 38172 :=
  OptReplay.advanceRup certDb 38171 [(1401,501), (1263,498), (31439,492), (34305,477), (23334,512)] (by decide +kernel)
private theorem r38172 : OptReplay.Span certDb 38172 38173 :=
  OptReplay.advanceRup certDb 38172 [(35932,501), (1436,493), (38001,512)] (by decide +kernel)
private theorem r38173 : OptReplay.Span certDb 38173 38174 :=
  OptReplay.advanceRup certDb 38173 [(27,477), (38045,512)] (by decide +kernel)
private theorem r38174 : OptReplay.Span certDb 38174 38175 :=
  OptReplay.advanceRup certDb 38174 [(38166,341), (7513,470), (7465,268), (38170,438), (255,407), (21776,494), (25720,357), (7519,486), (25724,391), (24311,512)] (by decide +kernel)
private theorem r38175 : OptReplay.Span certDb 38175 38176 :=
  OptReplay.advanceRup certDb 38175 [(404,381), (2868,455), (25191,511), (7505,324), (14091,260), (21938,372), (3907,512)] (by decide +kernel)
private theorem r38176 : OptReplay.Span certDb 38176 38177 :=
  OptReplay.advanceRup certDb 38176 [(79,503), (255,407), (37992,391), (24513,495), (2688,479), (21736,423), (7517,348), (23603,415), (7477,284), (602,317), (38175,447), (14105,276), (3914,373), (31901,293), (14111,512)] (by decide +kernel)
private theorem r38177 : OptReplay.Span certDb 38177 38178 :=
  OptReplay.advanceRup certDb 38177 [(38163,300), (38166,341), (7513,470), (38174,398), (38176,439), (7499,308), (38168,349), (7517,478), (215,415), (27623,455), (9,511), (22499,391), (7477,284), (7505,324), (722,277), (3471,381), (34792,261), (14091,512)] (by decide +kernel)
private theorem r38178 : OptReplay.Span certDb 38178 38179 :=
  OptReplay.advanceRup certDb 38178 [(641,341), (668,333), (3471,381), (7514,372), (14091,260), (19953,365), (32131,324), (3943,512)] (by decide +kernel)
private theorem r38179 : OptReplay.Span certDb 38179 38180 :=
  OptReplay.advanceRup certDb 38179 [(9,511), (701,317), (38178,285), (7477,414), (213,447), (14105,406), (22425,486), (2497,512)] (by decide +kernel)
private theorem r38180 : OptReplay.Span certDb 38180 38181 :=
  OptReplay.advanceRup certDb 38180 [(641,341), (38179,276), (472,373), (3472,381), (7514,512)] (by decide +kernel)
private theorem r38181 : OptReplay.Span certDb 38181 38182 :=
  OptReplay.advanceRup certDb 38181 [(701,317), (3472,381), (37467,365), (26313,261), (14091,512)] (by decide +kernel)
private theorem r38182 : OptReplay.Span certDb 38182 38183 :=
  OptReplay.advanceRup certDb 38182 [(701,317), (732,269), (19927,333), (7465,398), (215,415), (24341,423), (7477,284), (4835,293), (34792,325), (14111,372), (19005,512)] (by decide +kernel)
private theorem r38183 : OptReplay.Span certDb 38183 38184 :=
  OptReplay.advanceRup certDb 38183 [(7499,308), (641,341), (76,503), (9,511), (22499,391), (38180,348), (38181,277), (38182,261), (14091,380), (7455,324), (395,373), (4821,269), (21490,512)] (by decide +kernel)
private theorem r38184 : OptReplay.Span certDb 38184 38185 :=
  OptReplay.advanceRup certDb 38184 [(395,373), (399,365), (31953,512)] (by decide +kernel)
private theorem r38185 : OptReplay.Span certDb 38185 38186 :=
  OptReplay.advanceRup certDb 38185 [(641,341), (28723,333), (31953,364), (523,269), (31954,325), (7465,398), (7455,260), (4276,357), (4340,285), (7519,486), (20247,293), (7477,414), (19954,431), (23718,423), (23634,503), (14111,512)] (by decide +kernel)
private theorem r38186 : OptReplay.Span certDb 38186 38187 :=
  OptReplay.advanceRup certDb 38186 [(701,317), (38185,372), (19953,365), (3905,325), (27493,512)] (by decide +kernel)
private theorem r38187 : OptReplay.Span certDb 38187 38188 :=
  OptReplay.advanceRup certDb 38187 [(38186,276), (4837,269), (3472,381), (722,285), (27584,356), (7465,398), (7477,414), (4619,261), (365,391), (18204,494), (14091,510), (25622,422), (31276,512)] (by decide +kernel)
private theorem r38188 : OptReplay.Span certDb 38188 38189 :=
  OptReplay.advanceRup certDb 38188 [(7499,308), (641,341), (7513,470), (38183,479), (7517,348), (38187,512)] (by decide +kernel)
private theorem r38189 : OptReplay.Span certDb 38189 38190 :=
  OptReplay.advanceRup certDb 38189 [(26805,357), (4837,269), (722,285), (7519,486), (7465,398), (7477,414), (23699,512)] (by decide +kernel)
private theorem r38190 : OptReplay.Span certDb 38190 38191 :=
  OptReplay.advanceRup certDb 38190 [(347,423), (2874,455), (7557,446), (23841,415), (1825,503), (7477,284), (4835,293), (31921,373), (14111,512)] (by decide +kernel)
private theorem r38191 : OptReplay.Span certDb 38191 38192 :=
  OptReplay.advanceRup certDb 38191 [(38189,277), (23579,407), (38190,399), (7465,268), (24344,293), (4827,317), (24273,373), (14105,446), (319,423), (1825,503), (14111,512)] (by decide +kernel)
private theorem r38192 : OptReplay.Span certDb 38192 38193 :=
  OptReplay.advanceRup certDb 38192 [(38191,478), (76,503), (38148,486), (26746,495), (34649,406), (24464,415), (2696,399), (7477,284), (7465,268), (25675,260), (748,512)] (by decide +kernel)
private theorem r38193 : OptReplay.Span certDb 38193 38194 :=
  OptReplay.advanceRup certDb 38193 [(78,503), (215,415), (14111,292), (7477,284), (4835,512)] (by decide +kernel)
private theorem r38194 : OptReplay.Span certDb 38194 38195 :=
  OptReplay.advanceRup certDb 38194 [(38192,471), (7513,340), (642,277), (469,373), (38158,269), (7466,364), (7465,398), (349,391), (347,423), (38193,479), (24443,407), (7536,454), (2512,487), (7519,356), (38144,316), (4267,512)] (by decide +kernel)
private theorem r38195 : OptReplay.Span certDb 38195 38196 :=
  OptReplay.advanceRup certDb 38195 [(7517,478), (7499,308), (7465,398), (347,423), (78,503), (215,415), (25339,406), (2717,447), (7556,486), (7477,284), (2696,471), (1337,511), (722,277), (703,317), (7513,340), (7501,318), (469,373), (20197,383), (7466,364), (14111,292), (16839,380), (3387,512)] (by decide +kernel)
private theorem r38196 : OptReplay.Span certDb 38196 38197 :=
  OptReplay.advanceRup certDb 38196 [(215,415), (25339,406), (7477,284), (2696,471), (38161,341), (7513,512)] (by decide +kernel)
private theorem r38197 : OptReplay.Span certDb 38197 38198 :=
  OptReplay.advanceRup certDb 38197 [(7517,478), (7493,430), (7499,308), (76,503), (9,511), (22499,391), (38148,486), (38153,357), (26746,495), (2473,423), (25718,261), (22820,324), (26729,463), (25719,415), (14091,380), (16959,293), (7477,284), (3360,373), (14111,512)] (by decide +kernel)
private theorem r38198 : OptReplay.Span certDb 38198 38199 :=
  OptReplay.advanceRup certDb 38198 [(38161,285), (642,277), (32231,365), (561,357), (18830,512)] (by decide +kernel)
private theorem r38199 : OptReplay.Span certDb 38199 38200 :=
  OptReplay.advanceRup certDb 38199 [(7499,308), (38188,301), (7493,430), (38194,349), (7517,478), (38195,268), (38196,399), (38197,471), (7513,340), (642,277), (469,373), (38161,285), (7477,414), (22496,391), (18229,423), (213,447), (38198,293), (14111,502), (2,511), (1782,487), (7519,356), (22425,407), (14105,316), (3412,381), (4610,261), (14091,512)] (by decide +kernel)
private theorem r38200 : OptReplay.Span certDb 38200 38201 :=
  OptReplay.advanceRup certDb 38200 [(7465,398), (215,415), (2688,471), (2723,431), (38165,487), (7477,284), (7513,340), (7493,300), (7519,356), (25157,317), (27573,512)] (by decide +kernel)
private theorem r38201 : OptReplay.Span certDb 38201 38202 :=
  OptReplay.advanceRup certDb 38201 [(215,415), (2688,471), (2723,431), (7477,284), (7513,340), (7493,300), (37727,317), (25123,512)] (by decide +kernel)
private theorem r38202 : OptReplay.Span certDb 38202 38203 :=
  OptReplay.advanceRup certDb 38202 [(25123,316), (37727,512)] (by decide +kernel)
private theorem r38203 : OptReplay.Span certDb 38203 38204 :=
  OptReplay.advanceRup certDb 38203 [(748,261), (746,277), (38201,399), (7513,470), (7455,324), (27623,455), (9,511), (255,407), (2682,447), (24293,487), (7537,390), (14105,316), (26039,512)] (by decide +kernel)
private theorem r38204 : OptReplay.Span certDb 38204 38205 :=
  OptReplay.advanceRup certDb 38204 [(748,261), (746,277), (3449,381), (38202,301), (7493,430), (339,423), (1346,511), (14091,390), (2523,487), (1815,503), (24359,494), (7519,356), (20306,316), (3885,373), (4613,293), (14111,512)] (by decide +kernel)
private theorem r38205 : OptReplay.Span certDb 38205 38206 :=
  OptReplay.advanceRup certDb 38205 [(38204,341), (7513,470), (38203,414), (23603,422), (23840,512)] (by decide +kernel)
private theorem r38206 : OptReplay.Span certDb 38206 38207 :=
  OptReplay.advanceRup certDb 38206 [(23603,422), (23840,512)] (by decide +kernel)
private theorem r38207 : OptReplay.Span certDb 38207 38208 :=
  OptReplay.advanceRup certDb 38207 [(208,463), (730,293), (732,261), (405,381), (32150,373), (14111,502), (2,511), (14091,390), (1815,431), (22915,512)] (by decide +kernel)
private theorem r38208 : OptReplay.Span certDb 38208 38209 :=
  OptReplay.advanceRup certDb 38208 [(38205,285), (7477,414), (176,487), (7519,356), (38206,471), (7513,340), (18229,423), (38207,301), (7493,430), (2707,455), (25725,390), (21935,512)] (by decide +kernel)
private theorem r38209 : OptReplay.Span certDb 38209 38210 :=
  OptReplay.advanceRup certDb 38209 [(7517,478), (38200,268), (38208,512)] (by decide +kernel)
private theorem r38210 : OptReplay.Span certDb 38210 38211 :=
  OptReplay.advanceRup certDb 38210 [(38208,269), (7465,398), (215,415), (2688,471), (2723,431), (38165,487), (7477,284), (7513,340), (7493,300), (7519,356), (595,325), (25245,364), (17627,276), (4297,512)] (by decide +kernel)
private theorem r38211 : OptReplay.Span certDb 38211 38212 :=
  OptReplay.advanceRup certDb 38211 [(602,317), (25245,364), (4806,261), (19953,373), (4297,277), (24546,292), (32223,357), (28569,495), (7519,486), (20247,301), (7493,430), (27888,454), (2512,512)] (by decide +kernel)
private theorem r38212 : OptReplay.Span certDb 38212 38213 :=
  OptReplay.advanceRup certDb 38212 [(7493,430), (7494,308), (38194,512)] (by decide +kernel)
private theorem r38213 : OptReplay.Span certDb 38213 38214 :=
  OptReplay.advanceRup certDb 38213 [(24513,495), (27888,454), (2874,512)] (by decide +kernel)
private theorem r38214 : OptReplay.Span certDb 38214 38215 :=
  OptReplay.advanceRup certDb 38214 [(255,407), (79,503), (602,317), (2868,447), (28572,365), (14105,276), (24332,293), (3914,373), (14111,512)] (by decide +kernel)
private theorem r38215 : OptReplay.Span certDb 38215 38216 :=
  OptReplay.advanceRup certDb 38215 [(7465,398), (38209,348), (38210,479), (24189,333), (404,381), (38211,341), (7513,470), (79,503), (37992,391), (24513,495), (21736,423), (38212,300), (38214,455), (7557,446), (25191,511), (14091,260), (747,277), (4340,365), (22098,357), (7466,372), (7506,324), (3907,512)] (by decide +kernel)
private theorem r38216 : OptReplay.Span certDb 38216 38217 :=
  OptReplay.advanceRup certDb 38216 [(38209,348), (7465,398), (38215,285), (7477,414), (3185,431), (7493,300), (31360,510), (1287,503), (23715,423), (23603,471), (7513,340), (595,325), (24333,293), (23513,373), (14111,512)] (by decide +kernel)
private theorem r38217 : OptReplay.Span certDb 38217 38218 :=
  OptReplay.advanceRup certDb 38217 [(402,381), (25727,356), (18598,316), (31958,365), (34595,373), (4796,261), (602,285), (4827,309), (4795,277), (18476,301), (7477,414), (7493,430), (25730,399), (317,447), (339,423), (1390,511), (7557,454), (14091,390), (2227,495), (20448,512)] (by decide +kernel)
private theorem r38218 : OptReplay.Span certDb 38218 38219 :=
  OptReplay.advanceRup certDb 38218 [(176,487), (37986,391), (23603,422), (7519,356), (339,431), (21739,494), (25118,317), (7493,300), (1306,511), (20374,276), (732,261), (3433,381), (14091,512)] (by decide +kernel)
private theorem r38219 : OptReplay.Span certDb 38219 38220 :=
  OptReplay.advanceRup certDb 38219 [(38209,348), (38210,479), (38216,268), (38217,341), (7513,470), (38218,415), (7477,284), (24189,333), (746,277), (748,261), (38212,300), (7455,324), (4821,512)] (by decide +kernel)
private theorem r38220 : OptReplay.Span certDb 38220 38221 :=
  OptReplay.advanceRup certDb 38220 [(38199,438), (38219,512)] (by decide +kernel)
private theorem r38221 : OptReplay.Span certDb 38221 38222 :=
  OptReplay.advanceRup certDb 38221 [(38177,326), (38220,512)] (by decide +kernel)
private theorem r38222 : OptReplay.Span certDb 38222 38223 :=
  OptReplay.advanceRup certDb 38222 [(5079,279), (5072,319), (7475,512)] (by decide +kernel)
private theorem r38223 : OptReplay.Span certDb 38223 38224 :=
  OptReplay.advanceRup certDb 38223 [(26555,95), (22137,71), (29335,31), (7333,346), (7319,322), (7291,282), (25211,512)] (by decide +kernel)
private theorem r38224 : OptReplay.Span certDb 38224 38225 :=
  OptReplay.advanceRup certDb 38224 [(527,331), (20473,338), (38128,282), (606,347), (31771,307), (7333,94), (31785,379), (38108,127), (7345,512)] (by decide +kernel)
private theorem r38225 : OptReplay.Span certDb 38225 38226 :=
  OptReplay.advanceRup certDb 38225 [(7469,334), (38221,302), (27535,367), (38222,327), (38223,7), (7267,262), (391,383), (5101,279), (38224,323), (7319,70), (38107,346), (3508,379), (4381,275), (4373,331), (22486,355), (7345,126), (7286,22), (38108,95), (7210,39), (31786,54), (26623,512)] (by decide +kernel)
private theorem r38226 : OptReplay.Span certDb 38226 38227 :=
  OptReplay.advanceRup certDb 38226 [(33559,382), (25941,512)] (by decide +kernel)
private theorem r38227 : OptReplay.Span certDb 38227 38228 :=
  OptReplay.advanceRup certDb 38227 [(7457,294), (7267,6), (589,327), (23486,78), (22137,71), (25741,39), (7319,322), (38076,47), (20473,338), (4387,299), (7305,512)] (by decide +kernel)
private theorem r38228 : OptReplay.Span certDb 38228 38229 :=
  OptReplay.advanceRup certDb 38228 [(7319,322), (20473,338), (4387,299), (24629,275), (7305,46), (7286,22), (1216,39), (37900,94), (24538,7), (6983,87), (38076,79), (25141,119), (38108,127), (38138,512)] (by decide +kernel)
private theorem r38229 : OptReplay.Span certDb 38229 38230 :=
  OptReplay.advanceRup certDb 38229 [(20473,338), (4387,299), (24629,275), (7305,46), (7286,22), (7207,512)] (by decide +kernel)
private theorem r38230 : OptReplay.Span certDb 38230 38231 :=
  OptReplay.advanceRup certDb 38230 [(1216,39), (6996,95), (38076,79), (38135,126), (38117,512)] (by decide +kernel)
private theorem r38231 : OptReplay.Span certDb 38231 38232 :=
  OptReplay.advanceRup certDb 38231 [(38108,95), (528,331), (417,379), (4369,347), (35317,275), (4349,355), (7286,22), (7210,39), (31786,54), (26623,512)] (by decide +kernel)
private theorem r38232 : OptReplay.Span certDb 38232 38233 :=
  OptReplay.advanceRup certDb 38232 [(38225,350), (38226,303), (7496,334), (16956,367), (38227,262), (34498,327), (4767,279), (3288,383), (38228,70), (38230,47), (7305,298), (417,379), (723,307), (7345,126), (38231,339), (30136,512)] (by decide +kernel)
private theorem r38233 : OptReplay.Span certDb 38233 38234 :=
  OptReplay.advanceRup certDb 38233 [(586,351), (392,383), (25388,279), (4231,367), (38224,323), (7319,70), (38230,47), (7305,298), (417,379), (528,331), (7345,126), (32353,338), (38231,512)] (by decide +kernel)
private theorem r38234 : OptReplay.Span certDb 38234 38235 :=
  OptReplay.advanceRup certDb 38234 [(586,351), (38233,263), (7267,6), (26555,95), (22137,71), (7333,346), (7319,322), (606,339), (20473,512)] (by decide +kernel)
private theorem r38235 : OptReplay.Span certDb 38235 38236 :=
  OptReplay.advanceRup certDb 38235 [(7496,334), (38234,326), (5083,279), (36312,263), (5073,319), (27375,512)] (by decide +kernel)
private theorem r38236 : OptReplay.Span certDb 38236 38237 :=
  OptReplay.advanceRup certDb 38236 [(586,351), (3323,383), (7333,346), (7345,378), (3508,512)] (by decide +kernel)
private theorem r38237 : OptReplay.Span certDb 38237 38238 :=
  OptReplay.advanceRup certDb 38237 [(3508,379), (4381,275), (7345,382), (7286,278), (3342,512)] (by decide +kernel)
private theorem r38238 : OptReplay.Span certDb 38238 38239 :=
  OptReplay.advanceRup certDb 38238 [(7267,6), (25129,55), (23486,78), (17282,118), (26555,95), (22137,71), (37514,87), (25741,39), (31849,127), (29335,31), (24538,23), (25742,111), (29161,103), (38076,47), (38236,335), (38237,347), (7333,350), (23621,295), (33723,383), (4211,367), (588,319), (36223,374), (35836,278), (3804,512)] (by decide +kernel)
private theorem r38239 : OptReplay.Span certDb 38239 38240 :=
  OptReplay.advanceRup certDb 38239 [(4381,275), (4373,331), (612,315), (7286,22), (7324,78), (27789,512)] (by decide +kernel)
private theorem r38240 : OptReplay.Span certDb 38240 38241 :=
  OptReplay.advanceRup certDb 38240 [(38238,262), (682,279), (681,295), (35988,383), (34506,351), (36312,335), (38224,323), (38239,347), (7333,94), (37707,55), (32530,79), (38108,127), (25130,71), (38123,46), (7345,378), (7003,63), (416,315), (13969,512)] (by decide +kernel)
private theorem r38241 : OptReplay.Span certDb 38241 38242 :=
  OptReplay.advanceRup certDb 38241 [(38240,327), (23539,263), (32072,375), (7458,278), (7486,294), (5319,512)] (by decide +kernel)
private theorem r38242 : OptReplay.Span certDb 38242 38243 :=
  OptReplay.advanceRup certDb 38242 [(38232,286), (38235,302), (38241,512)] (by decide +kernel)
private theorem r38243 : OptReplay.Span certDb 38243 38244 :=
  OptReplay.advanceRup certDb 38243 [(24342,263), (4751,351), (7267,6), (26555,95), (31849,127), (24538,23), (7333,346), (38237,512)] (by decide +kernel)
private theorem r38244 : OptReplay.Span certDb 38244 38245 :=
  OptReplay.advanceRup certDb 38244 [(7267,6), (38227,351), (23486,78), (26555,95), (25741,39), (7333,346), (38076,47), (614,267), (3508,379), (4381,275), (7305,298), (32421,282), (31841,355), (36320,338), (4387,323), (28470,512)] (by decide +kernel)
private theorem r38245 : OptReplay.Span certDb 38245 38246 :=
  OptReplay.advanceRup certDb 38245 [(38243,303), (38244,262), (392,383), (25388,279), (631,327), (34919,351), (38224,323), (7319,70), (22137,7), (38230,47), (7305,298), (528,331), (723,307), (38051,55), (32353,338), (25130,95), (4369,347), (7333,512)] (by decide +kernel)
private theorem r38246 : OptReplay.Span certDb 38246 38247 :=
  OptReplay.advanceRup certDb 38246 [(38245,287), (38244,262), (36020,383), (635,279), (631,327), (34919,351), (38224,323), (7475,318), (7469,334), (7319,70), (4214,367), (38230,47), (7305,298), (417,379), (528,331), (7345,126), (32353,338), (38231,512)] (by decide +kernel)
private theorem r38247 : OptReplay.Span certDb 38247 38248 :=
  OptReplay.advanceRup certDb 38247 [(38242,342), (38245,287), (38246,302), (38226,351), (37937,335), (7469,512)] (by decide +kernel)
private theorem r38248 : OptReplay.Span certDb 38248 38249 :=
  OptReplay.advanceRup certDb 38248 [(526,355), (25211,347), (31771,307), (7333,350), (31785,379), (7345,382), (377,375), (3295,295), (13967,512)] (by decide +kernel)
private theorem r38249 : OptReplay.Span certDb 38249 38250 :=
  OptReplay.advanceRup certDb 38249 [(25129,55), (23486,78), (17282,118), (26555,95), (22137,71), (37514,87), (31849,127), (29335,31), (29161,103), (7291,282), (38248,323), (7319,326), (36699,383), (36715,278), (24430,295), (17624,375), (7345,378), (38040,307), (418,355), (37788,512)] (by decide +kernel)
private theorem r38250 : OptReplay.Span certDb 38250 38251 :=
  OptReplay.advanceRup certDb 38250 [(38117,127), (38126,512)] (by decide +kernel)
private theorem r38251 : OptReplay.Span certDb 38251 38252 :=
  OptReplay.advanceRup certDb 38251 [(18292,31), (7299,38), (7288,22), (7210,512)] (by decide +kernel)
private theorem r38252 : OptReplay.Span certDb 38252 38253 :=
  OptReplay.advanceRup certDb 38252 [(7319,70), (37347,111), (6553,119), (1128,103), (38077,126), (6316,63), (7342,370), (24346,47), (476,275), (33400,315), (28383,379), (38041,299), (16607,512)] (by decide +kernel)
private theorem r38253 : OptReplay.Span certDb 38253 38254 :=
  OptReplay.advanceRup certDb 38253 [(38249,7), (7267,262), (391,383), (31047,367), (24431,327), (3787,375), (4536,335), (4552,319), (31993,278), (38250,78), (32530,95), (38252,322), (20473,338), (4387,299), (31984,267), (23137,371), (23496,379), (7342,118), (7345,126), (1090,39), (6553,71), (6316,63), (7300,512)] (by decide +kernel)
private theorem r38254 : OptReplay.Span certDb 38254 38255 :=
  OptReplay.advanceRup certDb 38254 [(38244,262), (38246,343), (554,295), (383,383), (24431,327), (7496,334), (28689,367), (31846,351), (4539,279), (38224,323), (7319,70), (38230,47), (7305,298), (417,379), (723,307), (30136,338), (7345,126), (38231,512)] (by decide +kernel)
private theorem r38255 : OptReplay.Span certDb 38255 38256 :=
  OptReplay.advanceRup certDb 38255 [(38253,286), (382,383), (555,263), (7267,6), (23486,78), (17282,118), (22137,71), (37514,87), (31849,127), (29335,31), (24538,23), (29161,103), (7345,378), (38040,307), (35852,275), (31785,323), (7286,278), (7319,326), (4547,512)] (by decide +kernel)
private theorem r38256 : OptReplay.Span certDb 38256 38257 :=
  OptReplay.advanceRup certDb 38256 [(38247,358), (38254,302), (38255,512)] (by decide +kernel)
private theorem r38257 : OptReplay.Span certDb 38257 38258 :=
  OptReplay.advanceRup certDb 38257 [(4562,287), (38249,512)] (by decide +kernel)
private theorem r38258 : OptReplay.Span certDb 38258 38259 :=
  OptReplay.advanceRup certDb 38258 [(1095,115), (1141,35), (38064,75), (1181,43), (1182,19), (38067,58), (1208,27), (6954,3), (6921,91), (6945,67), (6405,123), (6776,107), (34488,508), (34536,445), (28415,429), (1242,426), (27415,467), (35842,459), (1248,460), (38171,437), (38172,413), (38173,469), (7548,404), (36358,397), (37933,389), (7532,420), (28425,501), (1263,498), (31439,492), (34305,477), (31448,453), (36392,485), (38104,259), (38256,270), (729,263), (665,335), (512,367), (7267,6), (25129,55), (23486,78), (17282,118), (22137,71), (37514,87), (25741,39), (31849,127), (29335,31), (24538,23), (25742,111), (29161,103), (38076,47), (38257,359), (7507,326), (38056,279), (33856,295), (34364,374), (7286,274), (34120,319), (34663,383), (23567,343), (35823,512)] (by decide +kernel)
private theorem r38259 : OptReplay.Span certDb 38259 38260 :=
  OptReplay.advanceRup certDb 38259 [(23486,78), (26555,95), (25741,39), (24538,23), (38076,47), (7305,298), (528,331), (723,307), (30136,338), (38128,282), (4369,347), (5036,275), (7333,350), (7286,278), (38059,512)] (by decide +kernel)
private theorem r38260 : OptReplay.Span certDb 38260 38261 :=
  OptReplay.advanceRup certDb 38260 [(755,279), (454,351), (32522,367), (34968,327), (3224,383), (38224,323), (7319,70), (38230,47), (7305,298), (417,379), (723,307), (30136,338), (7345,126), (38231,512)] (by decide +kernel)
private theorem r38261 : OptReplay.Span certDb 38261 38262 :=
  OptReplay.advanceRup certDb 38261 [(38104,259), (1181,43), (38067,58), (6921,91), (6954,3), (1141,35), (38064,75), (1095,115), (34488,508), (6945,67), (6776,107), (1182,19), (1208,27), (34536,445), (28415,429), (1242,426), (27415,467), (35842,459), (1248,460), (38171,437), (38172,413), (7548,404), (36358,397), (38173,469), (37933,389), (7532,420), (28425,501), (1263,498), (31439,492), (36392,485), (31448,453), (34305,477), (6405,123), (38256,270), (38258,303), (38259,7), (7267,262), (755,279), (739,295), (35099,318), (38260,375), (18949,358), (22428,335), (383,383), (24431,327), (4517,351), (38224,323), (38239,347), (7319,70), (7333,94), (37707,55), (25130,512)] (by decide +kernel)
private theorem r38262 : OptReplay.Span certDb 38262 38263 :=
  OptReplay.advanceRup certDb 38262 [(38229,323), (38239,347), (7333,94), (37707,55), (25130,512)] (by decide +kernel)
private theorem r38263 : OptReplay.Span certDb 38263 38264 :=
  OptReplay.advanceRup certDb 38263 [(38239,347), (7333,94), (32530,79), (25141,119), (33503,31), (38108,127), (38123,46), (37963,338), (38119,22), (38139,512)] (by decide +kernel)
private theorem r38264 : OptReplay.Span certDb 38264 38265 :=
  OptReplay.advanceRup certDb 38264 [(38263,322), (527,331), (20473,338), (606,347), (7324,78), (7333,94), (32530,512)] (by decide +kernel)
private theorem r38265 : OptReplay.Span certDb 38265 38266 :=
  OptReplay.advanceRup certDb 38265 [(7487,326), (32509,367), (34707,287), (38262,71), (38264,512)] (by decide +kernel)
private theorem r38266 : OptReplay.Span certDb 38266 38267 :=
  OptReplay.advanceRup certDb 38266 [(755,279), (739,295), (34704,319), (28024,335), (36509,375), (38265,350), (32420,327), (38228,70), (38229,323), (38230,47), (7305,298), (528,331), (532,315), (723,307), (30136,338), (28504,371), (7324,78), (7342,118), (6553,512)] (by decide +kernel)
private theorem r38267 : OptReplay.Span certDb 38267 38268 :=
  OptReplay.advanceRup certDb 38267 [(7267,6), (25129,55), (23486,78), (17282,118), (26555,95), (37514,87), (25741,39), (31849,127), (29335,31), (29161,103), (38076,47), (7305,298), (417,379), (723,307), (30136,338), (7345,382), (4369,347), (4349,355), (37339,287), (7333,350), (16554,358), (3264,512)] (by decide +kernel)
private theorem r38268 : OptReplay.Span certDb 38268 38269 :=
  OptReplay.advanceRup certDb 38268 [(32530,95), (1090,39), (6553,71), (7300,62), (7319,326), (6316,127), (33942,375), (34634,383), (7345,512)] (by decide +kernel)
private theorem r38269 : OptReplay.Span certDb 38269 38270 :=
  OptReplay.advanceRup certDb 38269 [(417,379), (4369,347), (30139,282), (4387,323), (35317,275), (23802,371), (38268,119), (7342,374), (27624,279), (27882,327), (377,383), (7286,22), (38228,70), (7345,126), (7210,39), (24109,512)] (by decide +kernel)
private theorem r38270 : OptReplay.Span certDb 38270 38271 :=
  OptReplay.advanceRup certDb 38270 [(38269,299), (7305,46), (1216,39), (38076,512)] (by decide +kernel)
private theorem r38271 : OptReplay.Span certDb 38271 38272 :=
  OptReplay.advanceRup certDb 38271 [(38266,271), (38270,79), (38117,127), (38250,279), (38132,46), (38230,71), (38135,94), (38137,118), (25141,512)] (by decide +kernel)
private theorem r38272 : OptReplay.Span certDb 38272 38273 :=
  OptReplay.advanceRup certDb 38272 [(38271,339), (32353,330), (528,299), (7305,46), (1216,39), (38076,79), (23486,7), (38117,127), (38250,279), (38135,94), (38230,71), (25141,119), (38119,22), (38138,86), (6983,512)] (by decide +kernel)
private theorem r38273 : OptReplay.Span certDb 38273 38274 :=
  OptReplay.advanceRup certDb 38273 [(20473,323), (32353,330), (7451,274), (528,299), (4373,347), (533,315), (7305,46), (7333,94), (38044,23), (38119,512)] (by decide +kernel)
private theorem r38274 : OptReplay.Span certDb 38274 38275 :=
  OptReplay.advanceRup certDb 38274 [(1216,39), (38076,79), (38117,127), (38250,279), (38135,94), (38230,71), (25141,119), (38119,22), (38139,322), (527,331), (38224,382), (7324,334), (3322,512)] (by decide +kernel)
private theorem r38275 : OptReplay.Span certDb 38275 38276 :=
  OptReplay.advanceRup certDb 38275 [(38272,351), (27463,295), (38273,338), (38274,47), (7305,298), (4369,347), (7333,94), (32530,79), (38123,512)] (by decide +kernel)
private theorem r38276 : OptReplay.Span certDb 38276 38277 :=
  OptReplay.advanceRup certDb 38276 [(38267,262), (38275,512)] (by decide +kernel)
private theorem r38277 : OptReplay.Span certDb 38277 38278 :=
  OptReplay.advanceRup certDb 38277 [(32530,79), (38123,512)] (by decide +kernel)
private theorem r38278 : OptReplay.Span certDb 38278 38279 :=
  OptReplay.advanceRup certDb 38278 [(38077,71), (7345,378), (7319,322), (38040,307), (31785,512)] (by decide +kernel)
private theorem r38279 : OptReplay.Span certDb 38279 38280 :=
  OptReplay.advanceRup certDb 38279 [(526,355), (4387,299), (23137,371), (29858,307), (13967,54), (7342,118), (23457,512)] (by decide +kernel)
private theorem r38280 : OptReplay.Span certDb 38280 38281 :=
  OptReplay.advanceRup certDb 38280 [(38278,126), (6316,63), (36317,103), (38279,323), (7319,70), (6553,119), (7342,370), (38251,54), (476,275), (7156,23), (7286,512)] (by decide +kernel)
private theorem r38281 : OptReplay.Span certDb 38281 38282 :=
  OptReplay.advanceRup certDb 38281 [(31984,267), (38280,79), (38117,127), (7324,330), (7345,378), (3511,512)] (by decide +kernel)
private theorem r38282 : OptReplay.Span certDb 38282 38283 :=
  OptReplay.advanceRup certDb 38282 [(719,295), (663,335), (391,383), (729,271), (5291,279), (3843,375), (5289,287), (33780,327), (7468,366), (38281,339), (20473,323), (32353,330), (7319,70), (25700,283), (22137,7), (32813,87), (13944,512)] (by decide +kernel)
private theorem r38283 : OptReplay.Span certDb 38283 38284 :=
  OptReplay.advanceRup certDb 38283 [(632,343), (663,335), (7286,274), (4381,347), (7333,350), (4783,287), (3292,383), (32317,512)] (by decide +kernel)
private theorem r38284 : OptReplay.Span certDb 38284 38285 :=
  OptReplay.advanceRup certDb 38284 [(38276,302), (38282,263), (7267,6), (23486,78), (26555,95), (31849,127), (24538,23), (38283,278), (720,287), (3337,383), (33780,327), (38278,512)] (by decide +kernel)
private theorem r38285 : OptReplay.Span certDb 38285 38286 :=
  OptReplay.advanceRup certDb 38285 [(38067,58), (6776,107), (6405,123), (6945,67), (6921,91), (6954,3), (1208,27), (1182,19), (1181,43), (38064,75), (1141,35), (1095,115), (38104,259), (38261,310), (38284,512)] (by decide +kernel)
private theorem r38286 : OptReplay.Span certDb 38286 38287 :=
  OptReplay.advanceRup certDb 38286 [(36206,118), (1195,71), (34843,39), (24108,127), (37872,47), (26753,78), (24439,31), (7300,62), (7305,298), (7291,282), (723,307), (733,267), (30136,338), (4369,347), (37879,350), (13956,334), (587,512)] (by decide +kernel)
private theorem r38287 : OptReplay.Span certDb 38287 38288 :=
  OptReplay.advanceRup certDb 38287 [(38286,23), (7286,274), (535,267), (4381,347), (7333,350), (13956,334), (587,512)] (by decide +kernel)
private theorem r38288 : OptReplay.Span certDb 38288 38289 :=
  OptReplay.advanceRup certDb 38288 [(4381,347), (417,379), (35317,512)] (by decide +kernel)
private theorem r38289 : OptReplay.Span certDb 38289 38290 :=
  OptReplay.advanceRup certDb 38289 [(17709,359), (7507,366), (32388,295), (27532,271), (7457,512)] (by decide +kernel)
private theorem r38290 : OptReplay.Span certDb 38290 38291 :=
  OptReplay.advanceRup certDb 38290 [(20473,323), (7451,512)] (by decide +kernel)
private theorem r38291 : OptReplay.Span certDb 38291 38292 :=
  OptReplay.advanceRup certDb 38291 [(1217,7), (1216,15), (37878,23), (1151,71), (7281,110), (7272,86), (6711,512)] (by decide +kernel)
private theorem r38292 : OptReplay.Span certDb 38292 38293 :=
  OptReplay.advanceRup certDb 38292 [(20165,79), (36206,7), (7282,30), (37796,111), (7281,22), (34277,71), (23557,63), (7300,512)] (by decide +kernel)
private theorem r38293 : OptReplay.Span certDb 38293 38294 :=
  OptReplay.advanceRup certDb 38293 [(392,383), (555,359), (593,351), (739,295), (18949,319), (36220,327), (7487,512)] (by decide +kernel)
private theorem r38294 : OptReplay.Span certDb 38294 38295 :=
  OptReplay.advanceRup certDb 38294 [(23555,55), (37699,103), (13967,512)] (by decide +kernel)
private theorem r38295 : OptReplay.Span certDb 38295 38296 :=
  OptReplay.advanceRup certDb 38295 [(33499,335), (512,367), (5288,311), (4562,359), (7507,326), (34364,512)] (by decide +kernel)
private theorem r38296 : OptReplay.Span certDb 38296 38297 :=
  OptReplay.advanceRup certDb 38296 [(1245,442), (35340,418), (234,475), (37931,512)] (by decide +kernel)
private theorem r38297 : OptReplay.Span certDb 38297 38298 :=
  OptReplay.advanceRup certDb 38297 [(27415,467), (38296,444), (35351,499), (27344,451), (1263,500), (36663,512)] (by decide +kernel)
private theorem r38298 : OptReplay.Span certDb 38298 38299 :=
  OptReplay.advanceRup certDb 38298 [(37457,469), (3166,405), (31974,403), (1233,512)] (by decide +kernel)
private theorem r38299 : OptReplay.Span certDb 38299 38300 :=
  OptReplay.advanceRup certDb 38299 [(23487,11), (20412,90), (6785,43), (23543,75), (35862,123), (19885,35), (18505,27), (36817,115), (6775,83), (6779,59), (6790,19), (38297,427), (1242,428), (28342,509), (1236,410), (27317,451), (32586,395), (7306,50), (38298,445), (36665,501), (352,397), (37333,512)] (by decide +kernel)
private theorem r38300 : OptReplay.Span certDb 38300 38301 :=
  OptReplay.advanceRup certDb 38300 [(6785,43), (35862,123), (19885,35), (18505,27), (36817,115), (6775,83), (6779,59), (6790,19), (23487,11), (20412,90), (23543,75), (38297,427), (1242,428), (27317,451), (1236,410), (32586,395), (28342,509), (21380,418), (38299,389), (7534,484), (18265,482), (20086,444), (18275,512)] (by decide +kernel)
private theorem r38301 : OptReplay.Span certDb 38301 38302 :=
  OptReplay.advanceRup certDb 38301 [(323,437), (325,421), (35351,499), (326,405), (2574,485), (7554,500), (1233,402), (36663,466), (25708,474), (37733,512)] (by decide +kernel)
private theorem r38302 : OptReplay.Span certDb 38302 38303 :=
  OptReplay.advanceRup certDb 38302 [(36817,115), (18505,27), (19885,35), (35862,123), (23487,11), (6785,43), (6775,83), (6779,59), (6790,19), (20412,90), (23543,75), (7306,50), (38297,427), (27317,451), (1242,428), (38300,412), (38301,445), (1245,442), (36665,501), (36667,512)] (by decide +kernel)
private theorem r38303 : OptReplay.Span certDb 38303 38304 :=
  OptReplay.advanceRup certDb 38303 [(5021,299), (568,355), (3582,379), (23563,315), (19551,363), (7492,512)] (by decide +kernel)
private theorem r38304 : OptReplay.Span certDb 38304 38305 :=
  OptReplay.advanceRup certDb 38304 [(1152,63), (37983,512)] (by decide +kernel)
private theorem r38305 : OptReplay.Span certDb 38305 38306 :=
  OptReplay.advanceRup certDb 38305 [(3849,279), (3829,335), (7286,22), (7324,78), (37959,512)] (by decide +kernel)
private theorem r38306 : OptReplay.Span certDb 38306 38307 :=
  OptReplay.advanceRup certDb 38306 [(646,331), (7464,346), (26905,362), (4343,512)] (by decide +kernel)
private theorem r38307 : OptReplay.Span certDb 38307 38308 :=
  OptReplay.advanceRup certDb 38307 [(24257,19), (26329,421), (26327,512)] (by decide +kernel)
private theorem r38308 : OptReplay.Span certDb 38308 38309 :=
  OptReplay.advanceRup certDb 38308 [(255,407), (7473,276), (79,503), (24513,495), (7521,364), (21736,423), (18909,293), (462,373), (14111,512)] (by decide +kernel)
private theorem r38309 : OptReplay.Span certDb 38309 38310 :=
  OptReplay.advanceRup certDb 38309 [(7513,470), (255,407), (7473,276), (38308,399), (7465,268), (21776,494), (4837,309), (27577,333), (19916,301), (7494,512)] (by decide +kernel)
private theorem r38310 : OptReplay.Span certDb 38310 38311 :=
  OptReplay.advanceRup certDb 38310 [(318,447), (2723,431), (136,495), (37814,454), (7565,510), (1344,512)] (by decide +kernel)
private theorem r38311 : OptReplay.Span certDb 38311 38312 :=
  OptReplay.advanceRup certDb 38311 [(38310,399), (1346,431), (1344,455), (28631,487), (7519,356), (22100,391), (24270,423), (7535,512)] (by decide +kernel)
private theorem r38312 : OptReplay.Span certDb 38312 38313 :=
  OptReplay.advanceRup certDb 38312 [(746,285), (23585,365), (18830,356), (4625,512)] (by decide +kernel)
private theorem r38313 : OptReplay.Span certDb 38313 38314 :=
  OptReplay.advanceRup certDb 38313 [(472,373), (642,341), (7517,478), (22500,357), (7514,380), (7519,486), (3389,365), (26746,495), (7521,512)] (by decide +kernel)
private theorem r38314 : OptReplay.Span certDb 38314 38315 :=
  OptReplay.advanceRup certDb 38314 [(9,511), (2696,399), (2684,447), (7525,380), (7465,268), (7501,316), (22413,495), (398,365), (7521,512)] (by decide +kernel)
private theorem r38315 : OptReplay.Span certDb 38315 38316 :=
  OptReplay.advanceRup certDb 38315 [(396,373), (3439,325), (32000,293), (18688,423), (7483,512)] (by decide +kernel)
private theorem r38316 : OptReplay.Span certDb 38316 38317 :=
  OptReplay.advanceRup certDb 38316 [(7473,406), (7517,478), (38314,471), (7513,340), (7521,494), (134,447), (7501,316), (38315,381), (7525,510), (38311,439), (31880,462), (18681,512)] (by decide +kernel)
private theorem r38317 : OptReplay.Span certDb 38317 38318 :=
  OptReplay.advanceRup certDb 38317 [(398,381), (4328,293), (24996,285), (7525,510), (7456,356), (38311,439), (4267,309), (7499,512)] (by decide +kernel)
private theorem r38318 : OptReplay.Span certDb 38318 38319 :=
  OptReplay.advanceRup certDb 38318 [(7473,406), (7517,478), (38314,471), (7513,340), (38316,364), (17194,261), (38317,317), (7501,446), (318,439), (2700,463), (24296,503), (7499,308), (38198,293), (7485,324), (23659,399), (37458,512)] (by decide +kernel)
private theorem r38319 : OptReplay.Span certDb 38319 38320 :=
  OptReplay.advanceRup certDb 38319 [(7473,406), (7517,478), (38318,269), (7465,398), (38310,439), (136,495), (209,463), (24341,423), (7499,308), (18745,365), (7521,512)] (by decide +kernel)
private theorem r38320 : OptReplay.Span certDb 38320 38321 :=
  OptReplay.advanceRup certDb 38320 [(7473,406), (136,399), (72,503), (134,447), (7465,268), (22995,293), (7501,316), (7483,422), (4832,261), (25990,301), (28064,512)] (by decide +kernel)
private theorem r38321 : OptReplay.Span certDb 38321 38322 :=
  OptReplay.advanceRup certDb 38321 [(31958,357), (7519,486), (25727,341), (7513,470), (37939,293), (32318,423), (7483,512)] (by decide +kernel)
private theorem r38322 : OptReplay.Span certDb 38322 38323 :=
  OptReplay.advanceRup certDb 38322 [(7465,398), (7483,292), (18909,439), (22822,308), (18745,462), (18674,512)] (by decide +kernel)
private theorem r38323 : OptReplay.Span certDb 38323 38324 :=
  OptReplay.advanceRup certDb 38323 [(7473,406), (38319,348), (38320,495), (7521,364), (38321,269), (7465,398), (38322,422), (3112,455), (37814,439), (7499,308), (18674,463), (37719,512)] (by decide +kernel)
private theorem r38324 : OptReplay.Span certDb 38324 38325 :=
  OptReplay.advanceRup certDb 38324 [(25167,317), (3374,381), (4297,285), (4296,293), (7501,446), (7525,510), (23585,341), (7483,422), (31066,398), (31276,471), (7513,512)] (by decide +kernel)
private theorem r38325 : OptReplay.Span certDb 38325 38326 :=
  OptReplay.advanceRup certDb 38325 [(2237,447), (2232,455), (7501,316), (23526,439), (18300,300), (7499,308), (701,512)] (by decide +kernel)
private theorem r38326 : OptReplay.Span certDb 38326 38327 :=
  OptReplay.advanceRup certDb 38326 [(38325,399), (7465,268), (4837,309), (3433,381), (7499,438), (7525,510), (1306,512)] (by decide +kernel)
private theorem r38327 : OptReplay.Span certDb 38327 38328 :=
  OptReplay.advanceRup certDb 38327 [(38324,365), (7521,494), (38326,423), (7483,292), (31901,285), (23514,309), (24333,341), (7499,438), (38309,512)] (by decide +kernel)
private theorem r38328 : OptReplay.Span certDb 38328 38329 :=
  OptReplay.advanceRup certDb 38328 [(7521,494), (31864,390), (37941,471), (7513,340), (38312,269), (7465,398), (18874,357), (18883,512)] (by decide +kernel)
private theorem r38329 : OptReplay.Span certDb 38329 38330 :=
  OptReplay.advanceRup certDb 38329 [(642,341), (38313,471), (7513,512)] (by decide +kernel)
private theorem r38330 : OptReplay.Span certDb 38330 38331 :=
  OptReplay.advanceRup certDb 38330 [(7521,494), (31864,390), (38328,293), (7483,422), (24341,399), (2701,463), (3190,415), (37945,512)] (by decide +kernel)
private theorem r38331 : OptReplay.Span certDb 38331 38332 :=
  OptReplay.advanceRup certDb 38331 [(38323,276), (38327,349), (7517,478), (38329,309), (7499,438), (38330,364), (25167,317), (520,325), (26346,357), (7501,446), (7485,292), (37714,462), (2698,512)] (by decide +kernel)
private theorem r38332 : OptReplay.Span certDb 38332 38333 :=
  OptReplay.advanceRup certDb 38332 [(7548,436), (36866,388), (37476,512)] (by decide +kernel)
private theorem r38333 : OptReplay.Span certDb 38333 38334 :=
  OptReplay.advanceRup certDb 38333 [(1242,426), (27415,467), (28387,499), (7572,500), (27344,451), (26248,437), (26250,403), (21381,512)] (by decide +kernel)
private theorem r38334 : OptReplay.Span certDb 38334 38335 :=
  OptReplay.advanceRup certDb 38334 [(1242,426), (24257,19), (35898,477), (1254,474), (38333,508), (24358,493), (33,413), (1236,410), (2808,419), (1239,420), (1466,485), (34711,453), (1410,501), (23601,404), (7568,460), (36965,436), (324,512)] (by decide +kernel)
private theorem r38335 : OptReplay.Span certDb 38335 38336 :=
  OptReplay.advanceRup certDb 38335 [(136,407), (2202,447), (22560,471), (23906,512)] (by decide +kernel)
private theorem r38336 : OptReplay.Span certDb 38336 38337 :=
  OptReplay.advanceRup certDb 38336 [(18683,463), (31197,471), (1756,503), (25082,390), (7564,430), (37909,512)] (by decide +kernel)
private theorem r38337 : OptReplay.Span certDb 38337 38338 :=
  OptReplay.advanceRup certDb 38337 [(12272,33), (12265,57), (12254,65), (22891,89), (7295,512)] (by decide +kernel)
private theorem r38338 : OptReplay.Span certDb 38338 38339 :=
  OptReplay.advanceRup certDb 38338 [(12144,65), (31741,73), (11337,105), (11756,97), (7318,512)] (by decide +kernel)
private theorem r38339 : OptReplay.Span certDb 38339 38340 :=
  OptReplay.advanceRup certDb 38339 [(31172,328), (3638,369), (35985,305), (34674,361), (23674,313), (36302,512)] (by decide +kernel)
private theorem r38340 : OptReplay.Span certDb 38340 38341 :=
  OptReplay.advanceRup certDb 38340 [(26552,257), (3648,361), (36302,312), (5059,289), (26341,512)] (by decide +kernel)
private theorem r38341 : OptReplay.Span certDb 38341 38342 :=
  OptReplay.advanceRup certDb 38341 [(7470,400), (19323,329), (26702,480), (7508,456), (34896,512)] (by decide +kernel)
private theorem r38342 : OptReplay.Span certDb 38342 38343 :=
  OptReplay.advanceRup certDb 38342 [(11585,105), (12363,65), (12326,73), (11959,97), (7318,512)] (by decide +kernel)
private theorem r38343 : OptReplay.Span certDb 38343 38344 :=
  OptReplay.advanceRup certDb 38343 [(24189,333), (4297,365), (4823,325), (7506,512)] (by decide +kernel)
private theorem r38344 : OptReplay.Span certDb 38344 38345 :=
  OptReplay.advanceRup certDb 38344 [(22824,97), (22893,105), (12241,65), (7318,512)] (by decide +kernel)
private theorem r38345 : OptReplay.Span certDb 38345 38346 :=
  OptReplay.advanceRup certDb 38345 [(12205,73), (38344,512)] (by decide +kernel)
private theorem r38346 : OptReplay.Span certDb 38346 38347 :=
  OptReplay.advanceRup certDb 38346 [(2061,489), (34897,481), (2108,457), (2112,449), (7566,512)] (by decide +kernel)
private theorem r38347 : OptReplay.Span certDb 38347 38348 :=
  OptReplay.advanceRup certDb 38347 [(12228,65), (31228,105), (12192,73), (11826,97), (7318,512)] (by decide +kernel)
private theorem r38348 : OptReplay.Span certDb 38348 38349 :=
  OptReplay.advanceRup certDb 38348 [(1496,509), (36194,512)] (by decide +kernel)
private theorem r38349 : OptReplay.Span certDb 38349 38350 :=
  OptReplay.advanceRup certDb 38349 [(515,325), (24650,285), (463,269), (26866,301), (462,277), (27530,293), (7454,260), (18308,349), (4270,317), (7485,512)] (by decide +kernel)
private theorem r38350 : OptReplay.Span certDb 38350 38351 :=
  OptReplay.advanceRup certDb 38350 [(1882,493), (25337,512)] (by decide +kernel)
private theorem r38351 : OptReplay.Span certDb 38351 38352 :=
  OptReplay.advanceRup certDb 38351 [(1184,3), (34084,499), (21384,418), (234,475), (19933,459), (1254,90), (1157,67), (24489,107), (8900,512)] (by decide +kernel)
private theorem r38352 : OptReplay.Span certDb 38352 38353 :=
  OptReplay.advanceRup certDb 38352 [(7514,340), (7466,276), (27138,285), (37971,512)] (by decide +kernel)
private theorem r38353 : OptReplay.Span certDb 38353 38354 :=
  OptReplay.advanceRup certDb 38353 [(34439,30), (33537,512)] (by decide +kernel)
private theorem r38354 : OptReplay.Span certDb 38354 38355 :=
  OptReplay.advanceRup certDb 38354 [(38277,46), (1216,512)] (by decide +kernel)
private theorem r38355 : OptReplay.Span certDb 38355 38356 :=
  OptReplay.advanceRup certDb 38355 [(35793,62), (1050,512)] (by decide +kernel)
private theorem r38356 : OptReplay.Span certDb 38356 38357 :=
  OptReplay.advanceRup certDb 38356 [(37983,62), (1201,512)] (by decide +kernel)
private theorem r38357 : OptReplay.Span certDb 38357 38358 :=
  OptReplay.advanceRup certDb 38357 [(35847,82), (28439,512)] (by decide +kernel)
private theorem r38358 : OptReplay.Span certDb 38358 38359 :=
  OptReplay.advanceRup certDb 38358 [(25186,426), (35353,512)] (by decide +kernel)
private theorem r38359 : OptReplay.Span certDb 38359 38360 :=
  OptReplay.advanceRup certDb 38359 [(21381,450), (27378,512)] (by decide +kernel)
private theorem r38360 : OptReplay.Span certDb 38360 38361 :=
  OptReplay.advanceRup certDb 38360 [(37931,474), (234,512)] (by decide +kernel)
private theorem r38361 : OptReplay.Span certDb 38361 38362 :=
  OptReplay.advanceRup certDb 38361 [(37934,500), (20,512)] (by decide +kernel)
private theorem r38362 : OptReplay.Span certDb 38362 38363 :=
  OptReplay.advanceRup certDb 38362 [(22389,458), (36778,512)] (by decide +kernel)
private theorem r38363 : OptReplay.Span certDb 38363 38364 :=
  OptReplay.advanceRup certDb 38363 [(22749,451), (32586,512)] (by decide +kernel)
private theorem r38364 : OptReplay.Span certDb 38364 38365 :=
  OptReplay.advanceRup certDb 38364 [(1881,421), (87,397), (1873,389), (24325,512)] (by decide +kernel)
private theorem r38365 : OptReplay.Span certDb 38365 38366 :=
  OptReplay.advanceRup certDb 38365 [(7555,476), (27,509), (35205,429), (7563,512)] (by decide +kernel)
private theorem r38366 : OptReplay.Span certDb 38366 38367 :=
  OptReplay.advanceRup certDb 38366 [(38365,420), (26175,508), (24488,485), (37305,461), (7568,512)] (by decide +kernel)
private theorem r38367 : OptReplay.Span certDb 38367 38368 :=
  OptReplay.advanceRup certDb 38367 [(395,373), (3472,277), (31953,512)] (by decide +kernel)
private theorem r38368 : OptReplay.Span certDb 38368 38369 :=
  OptReplay.advanceRup certDb 38368 [(23514,293), (7495,316), (31998,277), (4809,333), (4827,269), (24355,356), (18308,373), (7466,512)] (by decide +kernel)
private theorem r38369 : OptReplay.Span certDb 38369 38370 :=
  OptReplay.advanceRup certDb 38369 [(701,317), (31953,372), (3905,325), (27493,512)] (by decide +kernel)
private theorem r38370 : OptReplay.Span certDb 38370 38371 :=
  OptReplay.advanceRup certDb 38370 [(37208,383), (23656,512)] (by decide +kernel)
private theorem r38371 : OptReplay.Span certDb 38371 38372 :=
  OptReplay.advanceRup certDb 38371 [(472,373), (722,285), (24512,332), (37971,380), (32061,512)] (by decide +kernel)
private theorem r38372 : OptReplay.Span certDb 38372 38373 :=
  OptReplay.advanceRup certDb 38372 [(38371,277), (7467,332), (3455,317), (3381,365), (3457,261), (7485,324), (7466,372), (7454,300), (32362,512)] (by decide +kernel)
private theorem r38373 : OptReplay.Span certDb 38373 38374 :=
  OptReplay.advanceRup certDb 38373 [(38372,284), (25656,324), (3360,373), (21487,512)] (by decide +kernel)
private theorem r38374 : OptReplay.Span certDb 38374 38375 :=
  OptReplay.advanceRup certDb 38374 [(373,405), (368,413), (1912,501), (2583,437), (37493,445), (7548,512)] (by decide +kernel)
private theorem r38375 : OptReplay.Span certDb 38375 38376 :=
  OptReplay.advanceRup certDb 38375 [(25082,447), (2169,423), (26598,399), (7535,512)] (by decide +kernel)
private theorem r38376 : OptReplay.Span certDb 38376 38377 :=
  OptReplay.advanceRup certDb 38376 [(1319,399), (1318,423), (7535,512)] (by decide +kernel)
private theorem r38377 : OptReplay.Span certDb 38377 38378 :=
  OptReplay.advanceRup certDb 38377 [(22399,507), (22438,459), (26432,490), (1248,74), (22470,512)] (by decide +kernel)
private theorem r38378 : OptReplay.Span certDb 38378 38379 :=
  OptReplay.advanceRup certDb 38378 [(1233,18), (7572,476), (7563,492), (1236,410), (38363,395), (38377,443), (1245,58), (22952,35), (31660,123), (1239,418), (31996,42), (35779,83), (32697,75), (21322,459), (1248,512)] (by decide +kernel)
private theorem r38379 : OptReplay.Span certDb 38379 38380 :=
  OptReplay.advanceRup certDb 38379 [(1233,18), (38378,26), (1211,59), (1245,442), (22438,459), (31654,114), (1248,74), (22444,512)] (by decide +kernel)
private theorem r38380 : OptReplay.Span certDb 38380 38381 :=
  OptReplay.advanceRup certDb 38380 [(156,491), (22438,459), (22462,75), (1248,512)] (by decide +kernel)
private theorem r38381 : OptReplay.Span certDb 38381 38382 :=
  OptReplay.advanceRup certDb 38381 [(1178,43), (22441,427), (1242,512)] (by decide +kernel)
private theorem r38382 : OptReplay.Span certDb 38382 38383 :=
  OptReplay.advanceRup certDb 38382 [(37934,500), (1424,512)] (by decide +kernel)
private theorem r38383 : OptReplay.Span certDb 38383 38384 :=
  OptReplay.advanceRup certDb 38383 [(4326,365), (732,301), (7495,512)] (by decide +kernel)
private theorem r38384 : OptReplay.Span certDb 38384 38385 :=
  OptReplay.advanceRup certDb 38384 [(22409,475), (31330,91), (1254,512)] (by decide +kernel)
private theorem r38385 : OptReplay.Span certDb 38385 38386 :=
  OptReplay.advanceRup certDb 38385 [(27373,115), (23492,451), (19967,467), (32717,444), (1254,474), (2016,499), (34818,411), (2361,491), (1236,26), (1260,106), (18505,99), (35061,51), (32731,42), (1126,11), (37849,18), (7297,34), (24643,512)] (by decide +kernel)
private theorem r38386 : OptReplay.Span certDb 38386 38387 :=
  OptReplay.advanceRup certDb 38386 [(19967,467), (38385,90), (22411,42), (27665,35), (18162,426), (1239,418), (38362,507), (25963,512)] (by decide +kernel)
private theorem r38387 : OptReplay.Span certDb 38387 38388 :=
  OptReplay.advanceRup certDb 38387 [(1047,95), (23800,79), (24374,512)] (by decide +kernel)
private theorem r38388 : OptReplay.Span certDb 38388 38389 :=
  OptReplay.advanceRup certDb 38388 [(20431,322), (23704,512)] (by decide +kernel)
private theorem r38389 : OptReplay.Span certDb 38389 38390 :=
  OptReplay.advanceRup certDb 38389 [(24264,346), (23039,512)] (by decide +kernel)
private theorem r38390 : OptReplay.Span certDb 38390 38391 :=
  OptReplay.advanceRup certDb 38390 [(38389,363), (13950,274), (651,339), (35825,379), (31147,512)] (by decide +kernel)
private theorem r38391 : OptReplay.Span certDb 38391 38392 :=
  OptReplay.advanceRup certDb 38391 [(38390,258), (37827,275), (23813,347), (13950,362), (24264,512)] (by decide +kernel)
private theorem r38392 : OptReplay.Span certDb 38392 38393 :=
  OptReplay.advanceRup certDb 38392 [(651,339), (3597,299), (13981,512)] (by decide +kernel)
private theorem r38393 : OptReplay.Span certDb 38393 38394 :=
  OptReplay.advanceRup certDb 38393 [(6482,111), (37002,79), (32167,512)] (by decide +kernel)
private theorem r38394 : OptReplay.Span certDb 38394 38395 :=
  OptReplay.advanceRup certDb 38394 [(673,299), (3573,339), (23408,512)] (by decide +kernel)
private theorem r38395 : OptReplay.Span certDb 38395 38396 :=
  OptReplay.advanceRup certDb 38395 [(33606,31), (34606,62), (6489,512)] (by decide +kernel)
private theorem r38396 : OptReplay.Span certDb 38396 38397 :=
  OptReplay.advanceRup certDb 38396 [(6935,83), (23911,91), (23571,43), (1251,466), (1242,426), (27415,512)] (by decide +kernel)
private theorem r38397 : OptReplay.Span certDb 38397 38398 :=
  OptReplay.advanceRup certDb 38397 [(38076,38), (1216,512)] (by decide +kernel)
private theorem r38398 : OptReplay.Span certDb 38398 38399 :=
  OptReplay.advanceRup certDb 38398 [(5271,315), (7315,62), (25125,291), (1128,71), (34756,346), (7319,322), (23811,512)] (by decide +kernel)
private theorem r38399 : OptReplay.Span certDb 38399 38400 :=
  OptReplay.advanceRup certDb 38399 [(29655,363), (28555,512)] (by decide +kernel)
private theorem r38400 : OptReplay.Span certDb 38400 38401 :=
  OptReplay.advanceRup certDb 38400 [(7279,106), (34482,90), (35819,83), (1118,67), (38302,3), (7269,512)] (by decide +kernel)
private theorem r38401 : OptReplay.Span certDb 38401 38402 :=
  OptReplay.advanceRup certDb 38401 [(38400,114), (22672,42), (31304,58), (34528,512)] (by decide +kernel)
private theorem r38402 : OptReplay.Span certDb 38402 38403 :=
  OptReplay.advanceRup certDb 38402 [(31660,123), (37898,512)] (by decide +kernel)
private theorem r38403 : OptReplay.Span certDb 38403 38404 :=
  OptReplay.advanceRup certDb 38403 [(37906,91), (38402,59), (23542,27), (38067,51), (7287,512)] (by decide +kernel)
private theorem r38404 : OptReplay.Span certDb 38404 38405 :=
  OptReplay.advanceRup certDb 38404 [(38403,18), (6968,35), (24608,90), (7032,512)] (by decide +kernel)
private theorem r38405 : OptReplay.Span certDb 38405 38406 :=
  OptReplay.advanceRup certDb 38405 [(20104,461), (22347,43), (1242,426), (27415,467), (1251,82), (28439,67), (37780,3), (38404,99), (1257,482), (34984,123), (28486,451), (7270,26), (21381,402), (1192,75), (24604,459), (1248,512)] (by decide +kernel)
private theorem r38406 : OptReplay.Span certDb 38406 38407 :=
  OptReplay.advanceRup certDb 38406 [(29321,291), (478,371), (13971,512)] (by decide +kernel)
private theorem r38407 : OptReplay.Span certDb 38407 38408 :=
  OptReplay.advanceRup certDb 38407 [(674,283), (535,275), (36521,315), (7472,512)] (by decide +kernel)
private theorem r38408 : OptReplay.Span certDb 38408 38409 :=
  OptReplay.advanceRup certDb 38408 [(38304,39), (26555,15), (6755,31), (23547,103), (37117,87), (6714,79), (7336,354), (37031,119), (38406,512)] (by decide +kernel)
private theorem r38409 : OptReplay.Span certDb 38409 38410 :=
  OptReplay.advanceRup certDb 38409 [(5308,291), (34760,512)] (by decide +kernel)
private theorem r38410 : OptReplay.Span certDb 38410 38411 :=
  OptReplay.advanceRup certDb 38410 [(1066,123), (7329,90), (6803,35), (32391,19), (18275,512)] (by decide +kernel)
private theorem r38411 : OptReplay.Span certDb 38411 38412 :=
  OptReplay.advanceRup certDb 38411 [(1124,59), (23655,19), (24447,91), (6830,67), (17156,512)] (by decide +kernel)
private theorem r38412 : OptReplay.Span certDb 38412 38413 :=
  OptReplay.advanceRup certDb 38412 [(1257,482), (7297,50), (38410,82), (1181,512)] (by decide +kernel)
private theorem r38413 : OptReplay.Span certDb 38413 38414 :=
  OptReplay.advanceRup certDb 38413 [(27950,509), (7534,388), (3115,453), (260,469), (25396,493), (321,437), (325,421), (1126,11), (1124,59), (38411,35), (1239,418), (38412,98), (19510,90), (38400,18), (32116,51), (37853,512)] (by decide +kernel)
private theorem r38414 : OptReplay.Span certDb 38414 38415 :=
  OptReplay.advanceRup certDb 38414 [(27950,509), (7534,388), (25396,493), (321,437), (325,421), (18505,27), (35862,123), (38302,3), (19885,35), (1236,410), (26204,10), (1239,418), (26203,91), (6782,51), (1254,474), (31634,443), (25088,402), (2809,512)] (by decide +kernel)
private theorem r38415 : OptReplay.Span certDb 38415 38416 :=
  OptReplay.advanceRup certDb 38415 [(35076,123), (26203,91), (38357,67), (35069,512)] (by decide +kernel)
private theorem r38416 : OptReplay.Span certDb 38416 38417 :=
  OptReplay.advanceRup certDb 38416 [(7543,460), (27950,509), (260,469), (26202,405), (7534,388), (3115,453), (37843,106), (321,437), (325,421), (7554,500), (22665,115), (38413,43), (38414,99), (7297,50), (38415,11), (7268,2), (37808,67), (1239,418), (34406,59), (7298,90), (35076,123), (1257,482), (25396,493), (37848,491), (32032,82), (36520,512)] (by decide +kernel)
private theorem r38417 : OptReplay.Span certDb 38417 38418 :=
  OptReplay.advanceRup certDb 38417 [(7543,460), (27950,509), (260,469), (26202,405), (7534,388), (3115,453), (37843,106), (321,437), (325,421), (7554,500), (22665,115), (38413,43), (38414,99), (7297,50), (38415,11), (7268,2), (37808,67), (1239,418), (34406,59), (7298,90), (1257,482), (102,499), (38416,403), (1233,18), (21383,410), (32203,475), (24046,512)] (by decide +kernel)
private theorem r38418 : OptReplay.Span certDb 38418 38419 :=
  OptReplay.advanceRup certDb 38418 [(27950,509), (7543,460), (260,469), (26202,405), (7534,388), (3115,453), (37843,106), (321,437), (325,421), (7554,500), (22665,115), (38413,43), (38414,99), (1257,482), (25396,493), (1239,418), (7297,50), (102,499), (38415,11), (7268,2), (37808,67), (34406,59), (7298,90), (38417,442), (21285,411), (2342,491), (2607,459), (38360,427), (2617,403), (234,475), (25977,512)] (by decide +kernel)
private theorem r38419 : OptReplay.Span certDb 38419 38420 :=
  OptReplay.advanceRup certDb 38419 [(477,363), (7305,46), (7492,314), (6997,71), (4052,323), (7319,512)] (by decide +kernel)
private theorem r38420 : OptReplay.Span certDb 38420 38421 :=
  OptReplay.advanceRup certDb 38420 [(76,503), (20204,495), (24444,407), (215,399), (7544,512)] (by decide +kernel)
private theorem r38421 : OptReplay.Span certDb 38421 38422 :=
  OptReplay.advanceRup certDb 38421 [(258,469), (21492,508), (3025,405), (7548,444), (36570,512)] (by decide +kernel)
private theorem r38422 : OptReplay.Span certDb 38422 38423 :=
  OptReplay.advanceRup certDb 38422 [(7345,126), (25619,323), (23352,339), (7319,70), (7328,86), (38353,512)] (by decide +kernel)
private theorem r38423 : OptReplay.Span certDb 38423 38424 :=
  OptReplay.advanceRup certDb 38423 [(24261,95), (35947,512)] (by decide +kernel)
private theorem r38424 : OptReplay.Span certDb 38424 38425 :=
  OptReplay.advanceRup certDb 38424 [(37816,35), (32039,58), (1211,19), (27854,99), (32778,75), (7269,2), (7320,106), (6840,512)] (by decide +kernel)
private theorem r38425 : OptReplay.Span certDb 38425 38426 :=
  OptReplay.advanceRup certDb 38425 [(36817,99), (6601,3), (7270,512)] (by decide +kernel)
private theorem r38426 : OptReplay.Span certDb 38426 38427 :=
  OptReplay.advanceRup certDb 38426 [(31447,115), (35316,91), (7329,512)] (by decide +kernel)
private theorem r38427 : OptReplay.Span certDb 38427 38428 :=
  OptReplay.advanceRup certDb 38427 [(709,315), (724,275), (723,299), (23561,259), (5308,267), (25702,512)] (by decide +kernel)
private theorem r38428 : OptReplay.Span certDb 38428 38429 :=
  OptReplay.advanceRup certDb 38428 [(31447,115), (6847,107), (1214,51), (35316,91), (38426,122), (32642,99), (24249,11), (19719,67), (1074,59), (37819,512)] (by decide +kernel)
private theorem r38429 : OptReplay.Span certDb 38429 38430 :=
  OptReplay.advanceRup certDb 38429 [(7315,62), (13973,94), (37117,512)] (by decide +kernel)
private theorem r38430 : OptReplay.Span certDb 38430 38431 :=
  OptReplay.advanceRup certDb 38430 [(1,503), (1337,399), (7523,372), (7465,268), (463,512)] (by decide +kernel)
private theorem r38431 : OptReplay.Span certDb 38431 38432 :=
  OptReplay.advanceRup certDb 38431 [(399,301), (31999,373), (7493,430), (7523,502), (20063,478), (2704,391), (31943,512)] (by decide +kernel)
private theorem r38432 : OptReplay.Span certDb 38432 38433 :=
  OptReplay.advanceRup certDb 38432 [(20063,478), (2704,512)] (by decide +kernel)
private theorem r38433 : OptReplay.Span certDb 38433 38434 :=
  OptReplay.advanceRup certDb 38433 [(2319,437), (19952,421), (7554,512)] (by decide +kernel)
private theorem r38434 : OptReplay.Span certDb 38434 38435 :=
  OptReplay.advanceRup certDb 38434 [(171,439), (170,455), (4,511), (18683,479), (7573,470), (2487,423), (2207,447), (7557,512)] (by decide +kernel)
private theorem r38435 : OptReplay.Span certDb 38435 38436 :=
  OptReplay.advanceRup certDb 38435 [(1245,442), (31654,114), (31661,421), (7572,476), (31447,35), (31510,107), (1105,11), (37862,91), (1239,418), (24607,99), (7298,66), (37868,51), (37860,122), (31182,26), (6456,512)] (by decide +kernel)
private theorem r38436 : OptReplay.Span certDb 38436 38437 :=
  OptReplay.advanceRup certDb 38436 [(31661,421), (7572,476), (1245,442), (31654,114), (38435,19), (1233,402), (20397,99), (1257,482), (2617,419), (2608,459), (1239,34), (1248,74), (6590,107), (23235,512)] (by decide +kernel)
private theorem r38437 : OptReplay.Span certDb 38437 38438 :=
  OptReplay.advanceRup certDb 38437 [(7572,476), (31660,123), (31661,421), (27811,91), (36858,115), (22526,459), (1263,498), (36014,27), (31654,443), (7329,82), (1248,74), (100,491), (28106,10), (17892,512)] (by decide +kernel)
private theorem r38438 : OptReplay.Span certDb 38438 38439 :=
  OptReplay.advanceRup certDb 38438 [(1263,498), (31654,443), (100,491), (35353,427), (102,483), (34512,467), (31590,512)] (by decide +kernel)
private theorem r38439 : OptReplay.Span certDb 38439 38440 :=
  OptReplay.advanceRup certDb 38439 [(31660,123), (31661,421), (38437,35), (1239,418), (38438,114), (36427,506), (21868,467), (22389,458), (32782,42), (23970,10), (22347,512)] (by decide +kernel)
private theorem r38440 : OptReplay.Span certDb 38440 38441 :=
  OptReplay.advanceRup certDb 38440 [(35385,429), (36408,405), (2328,397), (2313,453), (38436,58), (31660,123), (38439,403), (1233,18), (35779,83), (1211,27), (26222,42), (21322,459), (32697,75), (1248,512)] (by decide +kernel)
private theorem r38441 : OptReplay.Span certDb 38441 38442 :=
  OptReplay.advanceRup certDb 38441 [(3856,365), (31921,300), (31956,277), (31928,512)] (by decide +kernel)
private theorem r38442 : OptReplay.Span certDb 38442 38443 :=
  OptReplay.advanceRup certDb 38442 [(31956,277), (23515,365), (31928,512)] (by decide +kernel)
private theorem r38443 : OptReplay.Span certDb 38443 38444 :=
  OptReplay.advanceRup certDb 38443 [(1245,58), (31660,123), (35779,83), (32032,512)] (by decide +kernel)
private theorem r38444 : OptReplay.Span certDb 38444 38445 :=
  OptReplay.advanceRup certDb 38444 [(22438,459), (31654,114), (22389,507), (22965,35), (32613,419), (1239,512)] (by decide +kernel)
private theorem r38445 : OptReplay.Span certDb 38445 38446 :=
  OptReplay.advanceRup certDb 38445 [(31661,421), (1239,418), (37862,91), (36427,59), (7298,512)] (by decide +kernel)
private theorem r38446 : OptReplay.Span certDb 38446 38447 :=
  OptReplay.advanceRup certDb 38446 [(1248,74), (22389,507), (31661,421), (1239,418), (23249,67), (38445,115), (1263,498), (100,491), (34564,512)] (by decide +kernel)
private theorem r38447 : OptReplay.Span certDb 38447 38448 :=
  OptReplay.advanceRup certDb 38447 [(24511,429), (31661,421), (38444,443), (38443,444), (35216,492), (36430,461), (22389,507), (1248,74), (38446,34), (31447,115), (22956,59), (1263,498), (38396,99), (100,491), (111,395), (1257,482), (34564,419), (7561,426), (28486,451), (28547,411), (23127,82), (1236,26), (18021,43), (6430,123), (6824,107), (7307,512)] (by decide +kernel)
private theorem r38448 : OptReplay.Span certDb 38448 38449 :=
  OptReplay.advanceRup certDb 38448 [(24511,429), (31661,421), (38444,443), (38443,444), (36430,461), (221,453), (38447,458), (19967,467), (23492,451), (32678,395), (1251,82), (1101,115), (1263,498), (100,491), (25628,483), (2047,411), (1257,98), (19582,59), (1236,26), (32487,512)] (by decide +kernel)
private theorem r38449 : OptReplay.Span certDb 38449 38450 :=
  OptReplay.advanceRup certDb 38449 [(24511,429), (38448,508), (38361,389), (37901,445), (34305,493), (22432,436), (23190,35), (7533,452), (24320,421), (35217,499), (1239,418), (38444,443), (1263,114), (1245,58), (1101,83), (1211,27), (26675,107), (23356,74), (23778,91), (32697,43), (34463,512)] (by decide +kernel)
private theorem r38450 : OptReplay.Span certDb 38450 38451 :=
  OptReplay.advanceRup certDb 38450 [(24511,429), (20469,485), (38361,389), (37901,445), (34305,493), (22432,436), (23190,35), (29,413), (38449,403), (7533,452), (24320,421), (35217,499), (25889,461), (1239,418), (1263,114), (38359,466), (27415,427), (1242,42), (25957,59), (32744,75), (1245,442), (1248,458), (22438,512)] (by decide +kernel)
private theorem r38451 : OptReplay.Span certDb 38451 38452 :=
  OptReplay.advanceRup certDb 38451 [(24511,429), (38450,509), (7563,492), (31661,421), (1101,83), (31447,35), (1251,466), (1239,418), (21868,507), (27415,427), (36427,59), (1242,42), (1245,442), (32744,75), (2034,499), (2927,459), (32613,403), (234,475), (1248,460), (18058,512)] (by decide +kernel)
private theorem r38452 : OptReplay.Span certDb 38452 38453 :=
  OptReplay.advanceRup certDb 38452 [(24121,398), (31276,512)] (by decide +kernel)
private theorem r38453 : OptReplay.Span certDb 38453 38454 :=
  OptReplay.advanceRup certDb 38453 [(38349,365), (4603,325), (32131,512)] (by decide +kernel)
private theorem r38454 : OptReplay.Span certDb 38454 38455 :=
  OptReplay.advanceRup certDb 38454 [(32561,295), (4248,303), (18937,512)] (by decide +kernel)
private theorem r38455 : OptReplay.Span certDb 38455 38456 :=
  OptReplay.advanceRup certDb 38455 [(472,277), (562,285), (27354,381), (34777,512)] (by decide +kernel)
private theorem r38456 : OptReplay.Span certDb 38456 38457 :=
  OptReplay.advanceRup certDb 38456 [(3952,269), (472,277), (471,293), (701,317), (26866,365), (38369,349), (7485,324), (7467,332), (32362,512)] (by decide +kernel)
private theorem r38457 : OptReplay.Span certDb 38457 38458 :=
  OptReplay.advanceRup certDb 38457 [(641,341), (3471,381), (7514,348), (31953,364), (25675,260), (4340,512)] (by decide +kernel)
private theorem r38458 : OptReplay.Span certDb 38458 38459 :=
  OptReplay.advanceRup certDb 38458 [(664,335), (696,295), (32566,512)] (by decide +kernel)
private theorem r38459 : OptReplay.Span certDb 38459 38460 :=
  OptReplay.advanceRup certDb 38459 [(32563,327), (25330,512)] (by decide +kernel)
private theorem r38460 : OptReplay.Span certDb 38460 38461 :=
  OptReplay.advanceRup certDb 38460 [(34544,350), (4748,512)] (by decide +kernel)
private theorem r38461 : OptReplay.Span certDb 38461 38462 :=
  OptReplay.advanceRup certDb 38461 [(20247,356), (4296,277), (24442,308), (561,512)] (by decide +kernel)
private theorem r38462 : OptReplay.Span certDb 38462 38463 :=
  OptReplay.advanceRup certDb 38462 [(641,309), (23585,277), (7474,512)] (by decide +kernel)
private theorem r38463 : OptReplay.Span certDb 38463 38464 :=
  OptReplay.advanceRup certDb 38463 [(31388,430), (3099,512)] (by decide +kernel)
private theorem r38464 : OptReplay.Span certDb 38464 38465 :=
  OptReplay.advanceRup certDb 38464 [(260,429), (36869,421), (7532,512)] (by decide +kernel)
private theorem r38465 : OptReplay.Span certDb 38465 38466 :=
  OptReplay.advanceRup certDb 38465 [(3153,399), (8,487), (31780,495), (31400,512)] (by decide +kernel)
private theorem r38466 : OptReplay.Span certDb 38466 38467 :=
  OptReplay.advanceRup certDb 38466 [(382,359), (23198,271), (38458,311), (35079,512)] (by decide +kernel)
private theorem r38467 : OptReplay.Span certDb 38467 38468 :=
  OptReplay.advanceRup certDb 38467 [(1132,103), (1201,63), (38356,7), (7336,354), (7315,314), (7267,258), (4637,347), (7333,94), (38039,127), (33582,30), (28591,86), (6974,512)] (by decide +kernel)
private theorem r38468 : OptReplay.Span certDb 38468 38469 :=
  OptReplay.advanceRup certDb 38468 [(24540,275), (23814,339), (7286,22), (7328,86), (36784,512)] (by decide +kernel)
private theorem r38469 : OptReplay.Span certDb 38469 38470 :=
  OptReplay.advanceRup certDb 38469 [(25633,91), (6600,43), (16922,512)] (by decide +kernel)
private theorem r38470 : OptReplay.Span certDb 38470 38471 :=
  OptReplay.advanceRup certDb 38470 [(36698,122), (6384,512)] (by decide +kernel)
private theorem r38471 : OptReplay.Span certDb 38471 38472 :=
  OptReplay.advanceRup certDb 38471 [(37808,67), (1220,43), (7320,106), (38470,512)] (by decide +kernel)
private theorem r38472 : OptReplay.Span certDb 38472 38473 :=
  OptReplay.advanceRup certDb 38472 [(38466,319), (3343,303), (33714,295), (35099,512)] (by decide +kernel)
private theorem r38473 : OptReplay.Span certDb 38473 38474 :=
  OptReplay.advanceRup certDb 38473 [(35059,453), (22433,413), (24593,493), (35908,421), (7548,444), (7542,500), (25138,388), (31284,512)] (by decide +kernel)
private theorem r38474 : OptReplay.Span certDb 38474 38475 :=
  OptReplay.advanceRup certDb 38474 [(2701,423), (28048,512)] (by decide +kernel)
private theorem r38475 : OptReplay.Span certDb 38475 38476 :=
  OptReplay.advanceRup certDb 38475 [(703,285), (5129,261), (557,357), (3455,381), (7456,512)] (by decide +kernel)
private theorem r38476 : OptReplay.Span certDb 38476 38477 :=
  OptReplay.advanceRup certDb 38476 [(38474,439), (18683,495), (2731,423), (2704,431), (20261,511), (7565,512)] (by decide +kernel)
private theorem r38477 : OptReplay.Span certDb 38477 38478 :=
  OptReplay.advanceRup certDb 38477 [(7469,286), (3336,303), (3311,343), (34679,512)] (by decide +kernel)
private theorem r38478 : OptReplay.Span certDb 38478 38479 :=
  OptReplay.advanceRup certDb 38478 [(18947,453), (27576,413), (7534,388), (7568,492), (2921,469), (26043,512)] (by decide +kernel)
private theorem r38479 : OptReplay.Span certDb 38479 38480 :=
  OptReplay.advanceRup certDb 38479 [(2,511), (76,471), (18229,415), (34699,391), (75,487), (7537,512)] (by decide +kernel)
private theorem r38480 : OptReplay.Span certDb 38480 38481 :=
  OptReplay.advanceRup certDb 38480 [(632,311), (18295,279), (34628,375), (37938,287), (34972,319), (7475,512)] (by decide +kernel)
private theorem r38481 : OptReplay.Span certDb 38481 38482 :=
  OptReplay.advanceRup certDb 38481 [(1251,466), (27415,427), (19967,459), (27317,451), (1242,42), (1248,74), (37733,475), (1120,107), (1189,51), (7279,114), (32485,91), (20106,498), (38402,59), (22942,443), (23967,123), (32032,512)] (by decide +kernel)
private theorem r38482 : OptReplay.Span certDb 38482 38483 :=
  OptReplay.advanceRup certDb 38482 [(26022,115), (22460,443), (1263,498), (7279,106), (27853,490), (100,512)] (by decide +kernel)
private theorem r38483 : OptReplay.Span certDb 38483 38484 :=
  OptReplay.advanceRup certDb 38483 [(1183,43), (23612,34), (7122,59), (7307,106), (36669,512)] (by decide +kernel)
private theorem r38484 : OptReplay.Span certDb 38484 38485 :=
  OptReplay.advanceRup certDb 38484 [(34721,103), (1059,31), (13940,512)] (by decide +kernel)
private theorem r38485 : OptReplay.Span certDb 38485 38486 :=
  OptReplay.advanceRup certDb 38485 [(26022,75), (23437,59), (25633,35), (21945,27), (36966,512)] (by decide +kernel)
private theorem r38486 : OptReplay.Span certDb 38486 38487 :=
  OptReplay.advanceRup certDb 38486 [(26022,75), (22492,98), (23669,107), (31686,67), (6621,27), (7339,110), (7319,70), (7291,30), (6718,95), (34916,512)] (by decide +kernel)
private theorem r38487 : OptReplay.Span certDb 38487 38488 :=
  OptReplay.advanceRup certDb 38487 [(34831,39), (6755,63), (32787,118), (37863,512)] (by decide +kernel)
private theorem r38488 : OptReplay.Span certDb 38488 38489 :=
  OptReplay.advanceRup certDb 38488 [(37863,119), (7288,22), (7299,102), (36206,94), (1175,87), (23809,47), (6884,79), (7308,512)] (by decide +kernel)
private theorem r38489 : OptReplay.Span certDb 38489 38490 :=
  OptReplay.advanceRup certDb 38489 [(28708,323), (3568,275), (25298,339), (27314,512)] (by decide +kernel)
private theorem r38490 : OptReplay.Span certDb 38490 38491 :=
  OptReplay.advanceRup certDb 38490 [(37780,11), (35792,123), (34678,75), (38483,27), (7280,512)] (by decide +kernel)
private theorem r38491 : OptReplay.Span certDb 38491 38492 :=
  OptReplay.advanceRup certDb 38491 [(6830,43), (31686,59), (6828,51), (28449,11), (19885,99), (38490,3), (23544,461), (34535,501), (1248,458), (1263,498), (33983,493), (17183,428), (26760,426), (35216,484), (36507,389), (23828,469), (17168,396), (25291,512)] (by decide +kernel)
private theorem r38492 : OptReplay.Span certDb 38492 38493 :=
  OptReplay.advanceRup certDb 38492 [(1254,474), (321,437), (32,509), (25396,493), (24365,405), (17159,460), (7572,500), (1233,402), (17155,459), (1904,485), (18022,410), (21742,512)] (by decide +kernel)
private theorem r38493 : OptReplay.Span certDb 38493 38494 :=
  OptReplay.advanceRup certDb 38493 [(1254,474), (19885,99), (38492,429), (1242,426), (17174,460), (37573,459), (27415,467), (24640,493), (21394,436), (324,405), (180,485), (1233,402), (36430,500), (25905,453), (37346,395), (1409,509), (1957,397), (33428,421), (33979,499), (37846,491), (16462,512)] (by decide +kernel)
private theorem r38494 : OptReplay.Span certDb 38494 38495 :=
  OptReplay.advanceRup certDb 38494 [(258,453), (24905,388), (1942,512)] (by decide +kernel)
private theorem r38495 : OptReplay.Span certDb 38495 38496 :=
  OptReplay.advanceRup certDb 38495 [(174,487), (211,423), (1815,503), (2707,439), (7556,512)] (by decide +kernel)
private theorem r38496 : OptReplay.Span certDb 38496 38497 :=
  OptReplay.advanceRup certDb 38496 [(26337,381), (28599,357), (37481,512)] (by decide +kernel)
private theorem r38497 : OptReplay.Span certDb 38497 38498 :=
  OptReplay.advanceRup certDb 38497 [(222,421), (143,493), (36060,501), (22266,437), (7554,512)] (by decide +kernel)
private theorem r38498 : OptReplay.Span certDb 38498 38499 :=
  OptReplay.advanceRup certDb 38498 [(37988,316), (31292,512)] (by decide +kernel)
private theorem r38499 : OptReplay.Span certDb 38499 38500 :=
  OptReplay.advanceRup certDb 38499 [(4582,357), (27073,373), (642,309), (7484,512)] (by decide +kernel)
private theorem r38500 : OptReplay.Span certDb 38500 38501 :=
  OptReplay.advanceRup certDb 38500 [(24321,495), (26792,512)] (by decide +kernel)
private theorem r38501 : OptReplay.Span certDb 38501 38502 :=
  OptReplay.advanceRup certDb 38501 [(218,461), (222,421), (221,445), (36330,469), (38361,509), (183,485), (306,405), (25139,429), (7563,492), (7562,436), (32579,501), (21712,397), (27527,413), (38379,402), (25121,11), (38380,443), (1245,58), (31660,123), (38437,35), (32032,82), (1239,418), (23629,43), (31996,512)] (by decide +kernel)
private theorem r38502 : OptReplay.Span certDb 38502 38503 :=
  OptReplay.advanceRup certDb 38502 [(35997,106), (6586,512)] (by decide +kernel)
private theorem r38503 : OptReplay.Span certDb 38503 38504 :=
  OptReplay.advanceRup certDb 38503 [(38501,389), (25671,493), (218,461), (221,445), (7562,436), (19786,485), (35214,508), (22266,405), (23576,501), (34774,413), (38450,19), (35217,499), (1233,402), (1263,114), (38380,443), (1245,58), (36858,35), (1239,418), (38502,83), (1251,466), (27415,427), (2604,483), (1242,42), (1257,98), (34528,512)] (by decide +kernel)
private theorem r38504 : OptReplay.Span certDb 38504 38505 :=
  OptReplay.advanceRup certDb 38504 [(22673,403), (22672,42), (1233,18), (32744,512)] (by decide +kernel)
private theorem r38505 : OptReplay.Span certDb 38505 38506 :=
  OptReplay.advanceRup certDb 38505 [(17194,348), (25727,512)] (by decide +kernel)
private theorem r38506 : OptReplay.Span certDb 38506 38507 :=
  OptReplay.advanceRup certDb 38506 [(5271,315), (25125,291), (569,323), (23813,347), (7482,512)] (by decide +kernel)
private theorem r38507 : OptReplay.Span certDb 38507 38508 :=
  OptReplay.advanceRup certDb 38507 [(1046,127), (18587,14), (13952,78), (29161,86), (37002,512)] (by decide +kernel)
private theorem r38508 : OptReplay.Span certDb 38508 38509 :=
  OptReplay.advanceRup certDb 38508 [(38490,18), (1184,512)] (by decide +kernel)
private theorem r38509 : OptReplay.Span certDb 38509 38510 :=
  OptReplay.advanceRup certDb 38509 [(6500,31), (24062,22), (6531,47), (6884,79), (26753,512)] (by decide +kernel)
private theorem r38510 : OptReplay.Span certDb 38510 38511 :=
  OptReplay.advanceRup certDb 38510 [(4314,293), (21496,284), (24998,512)] (by decide +kernel)
private theorem r38511 : OptReplay.Span certDb 38511 38512 :=
  OptReplay.advanceRup certDb 38511 [(24991,495), (23699,399), (25719,512)] (by decide +kernel)
private theorem r38512 : OptReplay.Span certDb 38512 38513 :=
  OptReplay.advanceRup certDb 38512 [(174,455), (178,415), (37831,446), (31266,430), (2718,512)] (by decide +kernel)
private theorem r38513 : OptReplay.Span certDb 38513 38514 :=
  OptReplay.advanceRup certDb 38513 [(38476,446), (2700,512)] (by decide +kernel)
private theorem r38514 : OptReplay.Span certDb 38514 38515 :=
  OptReplay.advanceRup certDb 38514 [(32223,276), (4297,512)] (by decide +kernel)
private theorem r38515 : OptReplay.Span certDb 38515 38516 :=
  OptReplay.advanceRup certDb 38515 [(23237,457), (115,481), (37376,449), (7566,512)] (by decide +kernel)
private theorem r38516 : OptReplay.Span certDb 38516 38517 :=
  OptReplay.advanceRup certDb 38516 [(22557,441), (21858,425), (23194,401), (7559,504), (35703,512)] (by decide +kernel)
private theorem r38517 : OptReplay.Span certDb 38517 38518 :=
  OptReplay.advanceRup certDb 38517 [(22557,441), (280,401), (21711,512)] (by decide +kernel)
private theorem r38518 : OptReplay.Span certDb 38518 38519 :=
  OptReplay.advanceRup certDb 38518 [(26795,41), (23414,105), (7304,56), (19054,97), (12101,1), (12098,25), (7266,512)] (by decide +kernel)
private theorem r38519 : OptReplay.Span certDb 38519 38520 :=
  OptReplay.advanceRup certDb 38519 [(565,355), (527,363), (31839,314), (5148,283), (21388,506), (5136,299), (38362,427), (7488,512)] (by decide +kernel)
private theorem r38520 : OptReplay.Span certDb 38520 38521 :=
  OptReplay.advanceRup certDb 38520 [(7492,314), (32632,371), (7522,498), (25628,483), (2045,403), (21390,290), (7470,274), (26703,512)] (by decide +kernel)
private theorem r38521 : OptReplay.Span certDb 38521 38522 :=
  OptReplay.advanceRup certDb 38521 [(25132,421), (25396,429), (2253,485), (24323,388), (24597,469), (38405,500), (23834,461), (31284,512)] (by decide +kernel)
private theorem r38522 : OptReplay.Span certDb 38522 38523 :=
  OptReplay.advanceRup certDb 38522 [(1254,476), (7280,10), (21564,3), (38521,493), (1260,106), (35067,115), (35847,82), (35850,19), (35071,123), (38415,51), (1126,43), (1263,500), (34535,512)] (by decide +kernel)
private theorem r38523 : OptReplay.Span certDb 38523 38524 :=
  OptReplay.advanceRup certDb 38523 [(37861,461), (23644,501), (1263,114), (23669,59), (33491,428), (36966,83), (25834,484), (23828,469), (1251,512)] (by decide +kernel)
private theorem r38524 : OptReplay.Span certDb 38524 38525 :=
  OptReplay.advanceRup certDb 38524 [(4938,343), (699,303), (13977,512)] (by decide +kernel)
private theorem r38525 : OptReplay.Span certDb 38525 38526 :=
  OptReplay.advanceRup certDb 38525 [(24513,471), (25622,422), (28718,512)] (by decide +kernel)
private theorem r38526 : OptReplay.Span certDb 38526 38527 :=
  OptReplay.advanceRup certDb 38526 [(1072,123), (1181,51), (1178,75), (25944,115), (38508,3), (7297,34), (7270,26), (24641,19), (33407,106), (34942,11), (1233,402), (1124,59), (17154,459), (37846,491), (37351,451), (34814,411), (8880,512)] (by decide +kernel)
private theorem r38527 : OptReplay.Span certDb 38527 38528 :=
  OptReplay.advanceRup certDb 38527 [(25944,115), (1181,51), (1072,123), (38526,98), (26565,19), (34780,27), (19706,67), (38400,10), (25432,512)] (by decide +kernel)
private theorem r38528 : OptReplay.Span certDb 38528 38529 :=
  OptReplay.advanceRup certDb 38528 [(1904,429), (1242,426), (38362,507), (38508,3), (19,509), (89,421), (27836,35), (7268,10), (1239,418), (24608,19), (28439,67), (34005,443), (24226,122), (29176,26), (7298,58), (1075,512)] (by decide +kernel)
private theorem r38529 : OptReplay.Span certDb 38529 38530 :=
  OptReplay.advanceRup certDb 38529 [(35840,123), (1192,75), (35843,106), (6846,51), (18158,512)] (by decide +kernel)
private theorem r38530 : OptReplay.Span certDb 38530 38531 :=
  OptReplay.advanceRup certDb 38530 [(1242,426), (38362,507), (1251,82), (38508,3), (37351,451), (34818,411), (21382,482), (1236,26), (38529,11), (23392,122), (23043,443), (7268,34), (17742,419), (6430,75), (27873,107), (32707,512)] (by decide +kernel)
private theorem r38531 : OptReplay.Span certDb 38531 38532 :=
  OptReplay.advanceRup certDb 38531 [(1251,82), (1906,405), (19,509), (1904,429), (89,421), (1902,453), (38527,43), (1242,426), (38528,99), (38530,403), (21381,450), (38359,419), (26811,443), (37179,459), (1233,18), (2362,491), (27852,58), (1239,34), (22407,512)] (by decide +kernel)
private theorem r38532 : OptReplay.Span certDb 38532 38533 :=
  OptReplay.advanceRup certDb 38532 [(1251,82), (37905,75), (35791,123), (38485,115), (1906,405), (19,509), (1904,429), (89,421), (1902,453), (22411,459), (26201,106), (33979,499), (21394,50), (26203,11), (36517,402), (33435,482), (1182,19), (36519,490), (24454,35), (18257,26), (21945,512)] (by decide +kernel)
private theorem r38533 : OptReplay.Span certDb 38533 38534 :=
  OptReplay.advanceRup certDb 38533 [(29655,299), (4399,331), (23562,314), (7491,338), (4390,512)] (by decide +kernel)
private theorem r38534 : OptReplay.Span certDb 38534 38535 :=
  OptReplay.advanceRup certDb 38534 [(1047,95), (6325,39), (13973,512)] (by decide +kernel)
private theorem r38535 : OptReplay.Span certDb 38535 38536 :=
  OptReplay.advanceRup certDb 38535 [(502,265), (34719,297), (7360,136), (37503,281), (1040,153), (7377,512)] (by decide +kernel)
private theorem r38536 : OptReplay.Span certDb 38536 38537 :=
  OptReplay.advanceRup certDb 38536 [(628,311), (7459,262), (7486,294), (4942,512)] (by decide +kernel)
private theorem r38537 : OptReplay.Span certDb 38537 38538 :=
  OptReplay.advanceRup certDb 38537 [(6092,217), (6139,209), (5769,241), (812,249), (7421,512)] (by decide +kernel)
private theorem r38538 : OptReplay.Span certDb 38538 38539 :=
  OptReplay.advanceRup certDb 38538 [(37787,279), (3308,319), (14031,512)] (by decide +kernel)
private theorem r38539 : OptReplay.Span certDb 38539 38540 :=
  OptReplay.advanceRup certDb 38539 [(699,319), (3341,287), (719,311), (3295,351), (7475,278), (23292,512)] (by decide +kernel)
private theorem r38540 : OptReplay.Span certDb 38540 38541 :=
  OptReplay.advanceRup certDb 38540 [(38538,343), (38539,303), (7496,310), (3338,287), (696,319), (32333,279), (14031,512)] (by decide +kernel)
private theorem r38541 : OptReplay.Span certDb 38541 38542 :=
  OptReplay.advanceRup certDb 38541 [(392,287), (3339,311), (36020,343), (3297,351), (32301,278), (23292,512)] (by decide +kernel)
private theorem r38542 : OptReplay.Span certDb 38542 38543 :=
  OptReplay.advanceRup certDb 38542 [(6096,169), (947,137), (6097,161), (7348,512)] (by decide +kernel)
private theorem r38543 : OptReplay.Span certDb 38543 38544 :=
  OptReplay.advanceRup certDb 38543 [(33742,207), (35636,183), (16704,174), (7420,214), (5782,512)] (by decide +kernel)
private theorem r38544 : OptReplay.Span certDb 38544 38545 :=
  OptReplay.advanceRup certDb 38544 [(827,245), (866,205), (33008,212), (1264,118), (1249,78), (5836,149), (1047,127), (1148,31), (22562,39), (1234,22), (7273,6), (32668,62), (7006,512)] (by decide +kernel)
private theorem r38545 : OptReplay.Span certDb 38545 38546 :=
  OptReplay.advanceRup certDb 38545 [(1147,71), (32948,245), (1264,118), (6473,111), (34904,196), (960,213), (5440,253), (7424,512)] (by decide +kernel)
private theorem r38546 : OptReplay.Span certDb 38546 38547 :=
  OptReplay.advanceRup certDb 38546 [(23559,63), (1081,55), (6500,31), (1246,188), (33431,512)] (by decide +kernel)
private theorem r38547 : OptReplay.Span certDb 38547 38548 :=
  OptReplay.advanceRup certDb 38547 [(1106,111), (36429,39), (6856,63), (1148,31), (32668,119), (1246,188), (1264,244), (35307,512)] (by decide +kernel)
private theorem r38548 : OptReplay.Span certDb 38548 38549 :=
  OptReplay.advanceRup certDb 38548 [(38547,95), (1106,111), (1128,71), (7300,38), (1246,188), (26727,119), (35307,245), (1264,512)] (by decide +kernel)
private theorem r38549 : OptReplay.Span certDb 38549 38550 :=
  OptReplay.advanceRup certDb 38549 [(1249,204), (929,157), (33956,148), (5665,245), (898,181), (5980,189), (1264,118), (1246,62), (35284,31), (37031,86), (8886,54), (23600,512)] (by decide +kernel)
private theorem r38550 : OptReplay.Span certDb 38550 38551 :=
  OptReplay.advanceRup certDb 38550 [(37514,7), (37950,127), (20453,31), (7273,512)] (by decide +kernel)
private theorem r38551 : OptReplay.Span certDb 38551 38552 :=
  OptReplay.advanceRup certDb 38551 [(18056,461), (37905,75), (1248,512)] (by decide +kernel)
private theorem r38552 : OptReplay.Span certDb 38552 38553 :=
  OptReplay.advanceRup certDb 38552 [(7476,410), (14096,394), (38363,512)] (by decide +kernel)
private theorem r38553 : OptReplay.Span certDb 38553 38554 :=
  OptReplay.advanceRup certDb 38553 [(36561,296), (23444,512)] (by decide +kernel)
private theorem r38554 : OptReplay.Span certDb 38554 38555 :=
  OptReplay.advanceRup certDb 38554 [(37247,239), (7414,198), (7367,142), (6043,512)] (by decide +kernel)
private theorem r38555 : OptReplay.Span certDb 38555 38556 :=
  OptReplay.advanceRup certDb 38555 [(887,145), (946,217), (5919,193), (5506,249), (36502,512)] (by decide +kernel)
private theorem r38556 : OptReplay.Span certDb 38556 38557 :=
  OptReplay.advanceRup certDb 38556 [(947,217), (35210,512)] (by decide +kernel)
private theorem r38557 : OptReplay.Span certDb 38557 38558 :=
  OptReplay.advanceRup certDb 38557 [(800,249), (5923,129), (7350,512)] (by decide +kernel)
private theorem r38558 : OptReplay.Span certDb 38558 38559 :=
  OptReplay.advanceRup certDb 38558 [(36048,207), (35636,183), (765,255), (862,191), (17611,167), (7425,222), (7375,158), (7388,230), (5779,512)] (by decide +kernel)
private theorem r38559 : OptReplay.Span certDb 38559 38560 :=
  OptReplay.advanceRup certDb 38559 [(977,207), (1022,167), (864,239), (925,223), (1034,151), (7389,198), (5952,231), (35429,247), (7425,254), (7388,182), (5394,512)] (by decide +kernel)
private theorem r38560 : OptReplay.Span certDb 38560 38561 :=
  OptReplay.advanceRup certDb 38560 [(773,255), (6045,223), (5630,247), (7425,512)] (by decide +kernel)
private theorem r38561 : OptReplay.Span certDb 38561 38562 :=
  OptReplay.advanceRup certDb 38561 [(977,207), (864,239), (6043,199), (7414,230), (820,247), (38560,191), (38559,159), (1022,167), (832,245), (926,205), (1264,118), (37402,38), (1249,78), (37391,512)] (by decide +kernel)
private theorem r38562 : OptReplay.Span certDb 38562 38563 :=
  OptReplay.advanceRup certDb 38562 [(37950,127), (38560,191), (1024,135), (1022,167), (37002,119), (1168,55), (1169,47), (1145,95), (1167,71), (38550,63), (1255,222), (6043,199), (820,247), (7357,150), (1264,244), (33922,229), (33139,181), (8895,512)] (by decide +kernel)
private theorem r38563 : OptReplay.Span certDb 38563 38564 :=
  OptReplay.advanceRup certDb 38563 [(37950,127), (37117,95), (35773,245), (1255,222), (37954,7), (820,247), (7273,30), (1264,118), (6538,71), (6480,111), (30312,512)] (by decide +kernel)
private theorem r38564 : OptReplay.Span certDb 38564 38565 :=
  OptReplay.advanceRup certDb 38564 [(959,173), (37950,127), (38563,63), (1246,188), (6117,165), (5455,253), (5861,237), (1240,38), (8889,46), (1261,110), (34627,7), (35810,23), (1216,15), (6728,71), (23493,55), (6711,95), (6481,119), (33127,512)] (by decide +kernel)
private theorem r38565 : OptReplay.Span certDb 38565 38566 :=
  OptReplay.advanceRup certDb 38565 [(6117,165), (6118,157), (5861,237), (1240,38), (1237,30), (1261,110), (34823,512)] (by decide +kernel)
private theorem r38566 : OptReplay.Span certDb 38566 38567 :=
  OptReplay.advanceRup certDb 38566 [(977,207), (1022,167), (864,239), (1249,204), (38564,87), (957,197), (958,181), (38565,189), (1246,62), (7387,164), (35773,245), (5969,229), (1258,230), (5597,247), (1264,118), (8895,54), (37031,30), (34111,512)] (by decide +kernel)
private theorem r38567 : OptReplay.Span certDb 38567 38568 :=
  OptReplay.advanceRup certDb 38567 [(38566,78), (977,207), (1022,167), (864,239), (957,197), (958,181), (38565,189), (7387,164), (5969,229), (5684,245), (1258,230), (5597,247), (1264,118), (8895,54), (6489,111), (6526,95), (37399,512)] (by decide +kernel)
private theorem r38568 : OptReplay.Span certDb 38568 38569 :=
  OptReplay.advanceRup certDb 38568 [(1088,39), (6526,95), (37415,512)] (by decide +kernel)
private theorem r38569 : OptReplay.Span certDb 38569 38570 :=
  OptReplay.advanceRup certDb 38569 [(864,239), (38560,191), (38559,159), (38568,55), (38566,78), (38562,87), (38567,205), (977,207), (1024,135), (1022,167), (1255,222), (6043,199), (820,247), (7414,230), (7357,150), (37391,39), (37402,244), (37403,111), (34460,236), (836,149), (33076,156), (37395,15), (33626,512)] (by decide +kernel)
private theorem r38570 : OptReplay.Span certDb 38570 38571 :=
  OptReplay.advanceRup certDb 38570 [(38560,191), (38559,159), (38566,78), (38562,87), (38567,205), (977,207), (1022,167), (864,239), (38568,55), (38569,94), (1148,31), (1047,127), (1152,39), (6714,111), (7273,6), (1261,236), (6531,47), (17620,245), (17595,246), (37402,223), (826,151), (5597,231), (35425,512)] (by decide +kernel)
private theorem r38571 : OptReplay.Span certDb 38571 38572 :=
  OptReplay.advanceRup certDb 38571 [(7299,38), (34310,7), (1193,71), (1152,95), (21520,15), (20453,31), (37018,111), (1255,222), (1237,156), (1261,236), (820,247), (37396,512)] (by decide +kernel)
private theorem r38572 : OptReplay.Span certDb 38572 38573 :=
  OptReplay.advanceRup certDb 38572 [(38571,54), (24962,6), (24178,15), (20405,71), (23623,127), (25993,110), (37018,512)] (by decide +kernel)
private theorem r38573 : OptReplay.Span certDb 38573 38574 :=
  OptReplay.advanceRup certDb 38573 [(38560,191), (38559,159), (38566,78), (38562,87), (38567,205), (977,207), (1022,167), (864,239), (38570,119), (38572,512)] (by decide +kernel)
private theorem r38574 : OptReplay.Span certDb 38574 38575 :=
  OptReplay.advanceRup certDb 38574 [(38560,191), (38559,159), (38566,78), (38562,87), (977,207), (1022,167), (864,239), (38573,165), (1240,38), (1152,95), (21520,15), (37437,22), (1255,222), (34843,7), (1114,111), (820,247), (20453,31), (25086,119), (1261,236), (1264,244), (1237,156), (33626,512)] (by decide +kernel)
private theorem r38575 : OptReplay.Span certDb 38575 38576 :=
  OptReplay.advanceRup certDb 38575 [(5643,245), (1264,246), (820,223), (826,151), (35426,512)] (by decide +kernel)
private theorem r38576 : OptReplay.Span certDb 38576 38577 :=
  OptReplay.advanceRup certDb 38576 [(1108,71), (1246,188), (1022,167), (864,239), (1240,38), (37437,22), (6716,95), (6739,31), (1255,222), (1237,156), (6043,199), (6123,197), (16480,512)] (by decide +kernel)
private theorem r38577 : OptReplay.Span certDb 38577 38578 :=
  OptReplay.advanceRup certDb 38577 [(864,239), (1022,167), (1246,188), (38565,205), (977,207), (38575,237), (1261,110), (38576,164), (34053,157), (1237,30), (33450,38), (34823,512)] (by decide +kernel)
private theorem r38578 : OptReplay.Span certDb 38578 38579 :=
  OptReplay.advanceRup certDb 38578 [(23457,55), (1045,127), (1108,71), (37863,7), (6473,95), (36589,39), (32408,512)] (by decide +kernel)
private theorem r38579 : OptReplay.Span certDb 38579 38580 :=
  OptReplay.advanceRup certDb 38579 [(32668,30), (37402,223), (1148,95), (1255,512)] (by decide +kernel)
private theorem r38580 : OptReplay.Span certDb 38580 38581 :=
  OptReplay.advanceRup certDb 38580 [(38560,191), (38559,159), (977,207), (1022,167), (864,239), (38566,78), (38562,87), (38574,63), (1246,188), (38565,205), (38577,118), (38578,111), (1261,236), (5643,245), (5866,181), (38579,38), (37983,7), (1090,15), (36589,126), (37957,31), (1047,95), (1237,156), (5839,229), (34057,165), (7386,512)] (by decide +kernel)
private theorem r38581 : OptReplay.Span certDb 38581 38582 :=
  OptReplay.advanceRup certDb 38581 [(1246,188), (977,207), (1022,167), (34619,95), (22384,15), (6539,71), (1255,222), (8882,140), (6043,199), (35934,165), (16480,512)] (by decide +kernel)
private theorem r38582 : OptReplay.Span certDb 38582 38583 :=
  OptReplay.advanceRup certDb 38582 [(37950,127), (37347,15), (6727,55), (6728,47), (33728,512)] (by decide +kernel)
private theorem r38583 : OptReplay.Span certDb 38583 38584 :=
  OptReplay.advanceRup certDb 38583 [(38560,191), (38559,159), (38580,213), (1252,86), (864,239), (977,207), (38562,79), (1249,204), (1246,188), (37318,197), (38581,119), (37950,127), (34627,7), (7273,30), (35810,23), (1024,135), (1022,167), (1255,222), (37968,110), (6043,199), (820,247), (7357,150), (1264,244), (38582,71), (16480,164), (33139,181), (5979,229), (35945,14), (8895,54), (33951,512)] (by decide +kernel)
private theorem r38584 : OptReplay.Span certDb 38584 38585 :=
  OptReplay.advanceRup certDb 38584 [(864,239), (38560,191), (977,207), (38580,213), (1252,86), (38562,79), (1249,204), (1246,188), (37318,197), (37950,127), (38559,159), (1022,167), (34627,7), (35810,23), (7273,30), (38581,119), (38583,94), (26679,15), (24611,71), (38291,47), (6974,55), (33418,181), (32882,149), (1234,150), (826,247), (32885,229), (8895,512)] (by decide +kernel)
private theorem r38585 : OptReplay.Span certDb 38585 38586 :=
  OptReplay.advanceRup certDb 38585 [(977,207), (38580,213), (1252,86), (38562,79), (1249,204), (38560,191), (38559,159), (1022,167), (864,239), (1246,188), (38584,39), (1240,164), (5979,229), (6174,157), (5869,237), (1258,230), (1237,30), (1261,110), (5597,247), (20164,95), (29251,55), (37405,512)] (by decide +kernel)
private theorem r38586 : OptReplay.Span certDb 38586 38587 :=
  OptReplay.advanceRup certDb 38586 [(38560,191), (38559,159), (977,207), (864,239), (38580,213), (1252,86), (37950,127), (38562,79), (1249,204), (38585,62), (37117,95), (1255,222), (37954,7), (820,247), (7273,30), (18449,15), (24880,23), (36743,237), (1261,110), (6480,119), (1264,244), (35774,512)] (by decide +kernel)
private theorem r38587 : OptReplay.Span certDb 38587 38588 :=
  OptReplay.advanceRup certDb 38587 [(37699,39), (6480,119), (1240,164), (1264,244), (5697,512)] (by decide +kernel)
private theorem r38588 : OptReplay.Span certDb 38588 38589 :=
  OptReplay.advanceRup certDb 38588 [(38587,111), (1261,236), (5647,245), (1264,118), (1046,127), (35587,47), (17617,512)] (by decide +kernel)
private theorem r38589 : OptReplay.Span certDb 38589 38590 :=
  OptReplay.advanceRup certDb 38589 [(20463,7), (37949,31), (37117,95), (1237,156), (1255,222), (35947,14), (820,247), (38588,205), (1249,78), (1106,111), (6878,39), (1169,47), (6316,127), (1261,236), (1240,164), (37402,244), (17620,512)] (by decide +kernel)
private theorem r38590 : OptReplay.Span certDb 38590 38591 :=
  OptReplay.advanceRup certDb 38590 [(31853,15), (23547,111), (1261,236), (6856,95), (28600,47), (28826,118), (33626,245), (34101,126), (1046,512)] (by decide +kernel)
private theorem r38591 : OptReplay.Span certDb 38591 38592 :=
  OptReplay.advanceRup certDb 38591 [(31853,15), (1237,156), (38590,79), (1249,204), (37031,119), (35773,245), (982,141), (1264,246), (8883,150), (826,512)] (by decide +kernel)
private theorem r38592 : OptReplay.Span certDb 38592 38593 :=
  OptReplay.advanceRup certDb 38592 [(34982,71), (38589,87), (31853,15), (1252,212), (38591,30), (1135,7), (32550,95), (32408,38), (24309,512)] (by decide +kernel)
private theorem r38593 : OptReplay.Span certDb 38593 38594 :=
  OptReplay.advanceRup certDb 38593 [(38560,191), (864,239), (1022,167), (977,207), (38559,159), (38586,102), (38592,63), (1246,188), (1252,212), (38565,205), (1249,78), (38577,118), (1046,127), (35286,31), (36589,39), (32668,512)] (by decide +kernel)
private theorem r38594 : OptReplay.Span certDb 38594 38595 :=
  OptReplay.advanceRup certDb 38594 [(38560,191), (38559,159), (977,207), (1022,167), (864,239), (38586,102), (38592,63), (1246,188), (38593,86), (20463,7), (37949,31), (24483,79), (28791,55), (1237,156), (32667,119), (1249,204), (34253,39), (6174,165), (1240,512)] (by decide +kernel)
private theorem r38595 : OptReplay.Span certDb 38595 38596 :=
  OptReplay.advanceRup certDb 38595 [(37795,111), (1052,127), (34845,47), (7309,512)] (by decide +kernel)
private theorem r38596 : OptReplay.Span certDb 38596 38597 :=
  OptReplay.advanceRup certDb 38596 [(36784,23), (32130,15), (37969,119), (7281,512)] (by decide +kernel)
private theorem r38597 : OptReplay.Span certDb 38597 38598 :=
  OptReplay.advanceRup certDb 38597 [(33923,46), (5658,229), (5678,181), (23493,55), (8895,512)] (by decide +kernel)
private theorem r38598 : OptReplay.Span certDb 38598 38599 :=
  OptReplay.advanceRup certDb 38598 [(38560,191), (38559,159), (38594,220), (1246,188), (934,157), (1237,30), (1022,167), (933,165), (1240,38), (38595,103), (34831,7), (787,253), (977,207), (864,239), (36612,230), (5952,199), (5597,247), (7389,222), (38561,213), (1252,86), (38596,110), (38597,245), (34390,205), (1264,118), (1249,78), (37002,512)] (by decide +kernel)
private theorem r38599 : OptReplay.Span certDb 38599 38600 :=
  OptReplay.advanceRup certDb 38599 [(38594,220), (38560,191), (38559,159), (1022,167), (864,239), (1246,188), (934,157), (933,165), (1237,30), (1240,38), (34831,7), (38598,126), (37475,87), (36319,111), (1252,212), (1261,236), (5849,512)] (by decide +kernel)
private theorem r38600 : OptReplay.Span certDb 38600 38601 :=
  OptReplay.advanceRup certDb 38600 [(32550,95), (34111,55), (1193,71), (7233,7), (7232,15), (23558,47), (20453,79), (24309,103), (1249,204), (7321,110), (34525,127), (35810,23), (7308,86), (930,141), (6480,119), (35774,245), (33728,246), (8883,150), (826,512)] (by decide +kernel)
private theorem r38601 : OptReplay.Span certDb 38601 38602 :=
  OptReplay.advanceRup certDb 38601 [(32550,95), (28772,71), (32462,512)] (by decide +kernel)
private theorem r38602 : OptReplay.Span certDb 38602 38603 :=
  OptReplay.advanceRup certDb 38602 [(23558,70), (7197,512)] (by decide +kernel)
private theorem r38603 : OptReplay.Span certDb 38603 38604 :=
  OptReplay.advanceRup certDb 38603 [(32550,95), (38600,39), (1240,164), (38601,111), (1261,236), (5853,205), (1249,78), (20453,6), (38602,47), (37514,87), (29335,15), (33702,512)] (by decide +kernel)
private theorem r38604 : OptReplay.Span certDb 38604 38605 :=
  OptReplay.advanceRup certDb 38604 [(38560,191), (38559,159), (864,239), (1022,167), (977,207), (38594,220), (38599,62), (38603,31), (1237,156), (1252,212), (38561,223), (38591,103), (5962,229), (7389,198), (1258,230), (5952,512)] (by decide +kernel)
private theorem r38605 : OptReplay.Span certDb 38605 38606 :=
  OptReplay.advanceRup certDb 38605 [(864,239), (1022,167), (977,207), (38560,191), (38559,159), (38594,220), (38599,62), (38603,31), (1237,156), (929,205), (788,253), (1249,78), (38604,86), (38550,102), (37117,95), (1169,47), (34844,39), (35947,14), (1240,164), (6316,127), (6073,173), (8889,512)] (by decide +kernel)
private theorem r38606 : OptReplay.Span certDb 38606 38607 :=
  OptReplay.advanceRup certDb 38606 [(36480,253), (5859,149), (5857,173), (1234,150), (8889,190), (35704,230), (5629,247), (5954,159), (1264,244), (1237,156), (5640,512)] (by decide +kernel)
private theorem r38607 : OptReplay.Span certDb 38607 38608 :=
  OptReplay.advanceRup certDb 38607 [(38550,102), (37117,95), (6867,23), (37002,119), (1169,47), (1168,55), (34844,39), (35947,14), (1106,111), (36480,253), (6316,127), (1261,236), (38606,165), (1240,166), (1002,191), (17517,172), (19362,205), (35310,245), (5850,213), (5858,157), (873,189), (1264,246), (37041,228), (5633,151), (5841,181), (8886,512)] (by decide +kernel)
private theorem r38608 : OptReplay.Span certDb 38608 38609 :=
  OptReplay.advanceRup certDb 38608 [(36330,469), (222,421), (38503,428), (27933,484), (1463,512)] (by decide +kernel)
private theorem r38609 : OptReplay.Span certDb 38609 38610 :=
  OptReplay.advanceRup certDb 38609 [(34305,509), (143,453), (27298,461), (36815,484), (36408,428), (25673,421), (1248,458), (2273,413), (2266,437), (38047,512)] (by decide +kernel)
private theorem r38610 : OptReplay.Span certDb 38610 38611 :=
  OptReplay.advanceRup certDb 38610 [(37475,87), (1052,31), (6878,63), (1128,71), (1106,111), (1046,119), (6261,95), (1246,188), (22849,236), (1264,244), (1255,220), (5638,512)] (by decide +kernel)
private theorem r38611 : OptReplay.Span certDb 38611 38612 :=
  OptReplay.advanceRup certDb 38611 [(26022,75), (21306,461), (6586,107), (31686,67), (1248,458), (1260,490), (37350,474), (31772,512)] (by decide +kernel)
private theorem r38612 : OptReplay.Span certDb 38612 38613 :=
  OptReplay.advanceRup certDb 38612 [(21714,217), (5923,233), (21598,193), (23959,201), (7410,224), (5524,249), (36857,512)] (by decide +kernel)
private theorem r38613 : OptReplay.Span certDb 38613 38614 :=
  OptReplay.advanceRup certDb 38613 [(24148,312), (23878,512)] (by decide +kernel)
private theorem r38614 : OptReplay.Span certDb 38614 38615 :=
  OptReplay.advanceRup certDb 38614 [(4095,345), (4108,265), (14028,512)] (by decide +kernel)
private theorem r38615 : OptReplay.Span certDb 38615 38616 :=
  OptReplay.advanceRup certDb 38615 [(499,305), (7420,336), (14053,328), (31915,512)] (by decide +kernel)
private theorem r38616 : OptReplay.Span certDb 38616 38617 :=
  OptReplay.advanceRup certDb 38616 [(1033,161), (1030,169), (7416,200), (14053,208), (37416,240), (21791,512)] (by decide +kernel)
private theorem r38617 : OptReplay.Span certDb 38617 38618 :=
  OptReplay.advanceRup certDb 38617 [(25700,331), (724,307), (7491,512)] (by decide +kernel)
private theorem r38618 : OptReplay.Span certDb 38618 38619 :=
  OptReplay.advanceRup certDb 38618 [(7451,322), (33550,378), (3613,267), (37925,331), (30253,307), (13977,512)] (by decide +kernel)
private theorem r38619 : OptReplay.Span certDb 38619 38620 :=
  OptReplay.advanceRup certDb 38619 [(690,323), (5307,307), (5165,331), (29655,363), (7504,512)] (by decide +kernel)
private theorem r38620 : OptReplay.Span certDb 38620 38621 :=
  OptReplay.advanceRup certDb 38620 [(38619,259), (417,379), (476,371), (7452,282), (22781,512)] (by decide +kernel)
private theorem r38621 : OptReplay.Span certDb 38621 38622 :=
  OptReplay.advanceRup certDb 38621 [(1172,47), (35410,94), (6974,512)] (by decide +kernel)
private theorem r38622 : OptReplay.Span certDb 38622 38623 :=
  OptReplay.advanceRup certDb 38622 [(7324,74), (1138,27), (6928,83), (6917,91), (27424,43), (13977,512)] (by decide +kernel)
private theorem r38623 : OptReplay.Span certDb 38623 38624 :=
  OptReplay.advanceRup certDb 38623 [(37475,127), (1132,103), (33285,30), (31750,110), (1172,47), (35410,94), (6974,512)] (by decide +kernel)
private theorem r38624 : OptReplay.Span certDb 38624 38625 :=
  OptReplay.advanceRup certDb 38624 [(37475,127), (34627,7), (7273,30), (38623,55), (36429,221), (1145,79), (34619,119), (37117,63), (26679,15), (24611,71), (32874,512)] (by decide +kernel)
private theorem r38625 : OptReplay.Span certDb 38625 38626 :=
  OptReplay.advanceRup certDb 38625 [(34496,54), (38356,512)] (by decide +kernel)
private theorem r38626 : OptReplay.Span certDb 38626 38627 :=
  OptReplay.advanceRup certDb 38626 [(1246,188), (38623,55), (37475,127), (835,213), (5404,253), (1004,173), (34999,46), (37313,15), (38291,95), (6728,71), (33115,512)] (by decide +kernel)
private theorem r38627 : OptReplay.Span certDb 38627 38628 :=
  OptReplay.advanceRup certDb 38627 [(1264,244), (38623,55), (37475,127), (1246,188), (38597,221), (38626,181), (8895,228), (32872,46), (1216,15), (38291,95), (6728,71), (33127,213), (33115,512)] (by decide +kernel)
private theorem r38628 : OptReplay.Span certDb 38628 38629 :=
  OptReplay.advanceRup certDb 38628 [(1264,244), (5668,189), (778,253), (36976,156), (16464,140), (36917,512)] (by decide +kernel)
private theorem r38629 : OptReplay.Span certDb 38629 38630 :=
  OptReplay.advanceRup certDb 38629 [(23487,11), (1068,123), (19685,90), (38400,114), (6917,75), (32117,512)] (by decide +kernel)
private theorem r38630 : OptReplay.Span certDb 38630 38631 :=
  OptReplay.advanceRup certDb 38630 [(6790,107), (6943,75), (6959,59), (1184,83), (7339,362), (7324,330), (7315,314), (7328,338), (4383,512)] (by decide +kernel)
private theorem r38631 : OptReplay.Span certDb 38631 38632 :=
  OptReplay.advanceRup certDb 38631 [(38625,7), (37475,87), (36984,119), (7272,70), (33442,62), (1193,512)] (by decide +kernel)
private theorem r38632 : OptReplay.Span certDb 38632 38633 :=
  OptReplay.advanceRup certDb 38632 [(36817,115), (1126,11), (38400,512)] (by decide +kernel)
private theorem r38633 : OptReplay.Span certDb 38633 38634 :=
  OptReplay.advanceRup certDb 38633 [(24480,379), (569,323), (25152,371), (13939,274), (32265,339), (23648,307), (7512,346), (32180,512)] (by decide +kernel)
private theorem r38634 : OptReplay.Span certDb 38634 38635 :=
  OptReplay.advanceRup certDb 38634 [(34823,86), (37699,103), (38621,55), (34831,7), (36319,127), (24347,47), (21520,63), (22384,119), (33321,512)] (by decide +kernel)
private theorem r38635 : OptReplay.Span certDb 38635 38636 :=
  OptReplay.advanceRup certDb 38635 [(38625,7), (38631,127), (7273,512)] (by decide +kernel)
private theorem r38636 : OptReplay.Span certDb 38636 38637 :=
  OptReplay.advanceRup certDb 38636 [(7328,338), (650,307), (647,331), (13977,512)] (by decide +kernel)
private theorem r38637 : OptReplay.Span certDb 38637 38638 :=
  OptReplay.advanceRup certDb 38637 [(7324,330), (565,323), (525,363), (13987,512)] (by decide +kernel)
private theorem r38638 : OptReplay.Span certDb 38638 38639 :=
  OptReplay.advanceRup certDb 38638 [(525,331), (29403,259), (13977,82), (7267,2), (34678,512)] (by decide +kernel)
private theorem r38639 : OptReplay.Span certDb 38639 38640 :=
  OptReplay.advanceRup certDb 38639 [(23648,307), (17734,347), (567,283), (4642,339), (3998,371), (7512,378), (3555,267), (3549,315), (13954,118), (16584,62), (6480,512)] (by decide +kernel)
private theorem r38640 : OptReplay.Span certDb 38640 38641 :=
  OptReplay.advanceRup certDb 38640 [(23648,307), (1120,107), (1189,51), (37808,67), (7193,19), (7192,27), (38639,331), (7491,338), (4350,363), (24629,323), (16619,512)] (by decide +kernel)
private theorem r38641 : OptReplay.Span certDb 38641 38642 :=
  OptReplay.advanceRup certDb 38641 [(7267,258), (38633,512)] (by decide +kernel)
private theorem r38642 : OptReplay.Span certDb 38642 38643 :=
  OptReplay.advanceRup certDb 38642 [(7300,94), (33494,119), (20164,87), (1264,244), (1252,212), (5689,512)] (by decide +kernel)
private theorem r38643 : OptReplay.Span certDb 38643 38644 :=
  OptReplay.advanceRup certDb 38643 [(34277,118), (32167,7), (1048,127), (30098,55), (37949,103), (6538,63), (22384,15), (36745,220), (1246,188), (35945,212), (5849,512)] (by decide +kernel)
private theorem r38644 : OptReplay.Span certDb 38644 38645 :=
  OptReplay.advanceRup certDb 38644 [(4350,363), (4642,331), (572,259), (4852,347), (24119,379), (32531,299), (26703,315), (7492,512)] (by decide +kernel)
private theorem r38645 : OptReplay.Span certDb 38645 38646 :=
  OptReplay.advanceRup certDb 38645 [(1167,79), (38643,512)] (by decide +kernel)
private theorem r38646 : OptReplay.Span certDb 38646 38647 :=
  OptReplay.advanceRup certDb 38646 [(34720,103), (38003,55), (7199,63), (17622,189), (1246,512)] (by decide +kernel)
private theorem r38647 : OptReplay.Span certDb 38647 38648 :=
  OptReplay.advanceRup certDb 38647 [(7270,26), (7307,106), (6824,512)] (by decide +kernel)
private theorem r38648 : OptReplay.Span certDb 38648 38649 :=
  OptReplay.advanceRup certDb 38648 [(33606,55), (37792,103), (20453,63), (17622,189), (1246,512)] (by decide +kernel)
private theorem r38649 : OptReplay.Span certDb 38649 38650 :=
  OptReplay.advanceRup certDb 38649 [(30312,87), (33494,62), (32550,95), (23558,47), (32408,6), (33702,14), (29335,512)] (by decide +kernel)
private theorem r38650 : OptReplay.Span certDb 38650 38651 :=
  OptReplay.advanceRup certDb 38650 [(829,141), (832,221), (5641,205), (5643,189), (1246,62), (7366,156), (34111,55), (23558,47), (17629,102), (17620,126), (1052,512)] (by decide +kernel)
private theorem r38651 : OptReplay.Span certDb 38651 38652 :=
  OptReplay.advanceRup certDb 38651 [(38650,213), (5646,205), (5655,173), (837,181), (7396,512)] (by decide +kernel)
private theorem r38652 : OptReplay.Span certDb 38652 38653 :=
  OptReplay.advanceRup certDb 38652 [(1240,164), (38651,245), (1264,118), (33494,62), (38649,110), (34111,55), (23991,46), (23558,512)] (by decide +kernel)
private theorem r38653 : OptReplay.Span certDb 38653 38654 :=
  OptReplay.advanceRup certDb 38653 [(31447,115), (6847,107), (32642,99), (33397,26), (34860,512)] (by decide +kernel)
private theorem r38654 : OptReplay.Span certDb 38654 38655 :=
  OptReplay.advanceRup certDb 38654 [(38302,107), (1068,123), (24143,59), (7307,512)] (by decide +kernel)
private theorem r38655 : OptReplay.Span certDb 38655 38656 :=
  OptReplay.advanceRup certDb 38655 [(38629,43), (38654,512)] (by decide +kernel)
private theorem r38656 : OptReplay.Span certDb 38656 38657 :=
  OptReplay.advanceRup certDb 38656 [(29321,307), (32531,299), (31010,512)] (by decide +kernel)
private theorem r38657 : OptReplay.Span certDb 38657 38658 :=
  OptReplay.advanceRup certDb 38657 [(18505,107), (34780,43), (37271,512)] (by decide +kernel)
private theorem r38658 : OptReplay.Span certDb 38658 38659 :=
  OptReplay.advanceRup certDb 38658 [(1096,115), (6957,59), (28466,512)] (by decide +kernel)
private theorem r38659 : OptReplay.Span certDb 38659 38660 :=
  OptReplay.advanceRup certDb 38659 [(21564,11), (1228,19), (35800,123), (38483,512)] (by decide +kernel)
private theorem r38660 : OptReplay.Span certDb 38660 38661 :=
  OptReplay.advanceRup certDb 38660 [(21564,11), (1228,19), (35800,123), (23681,82), (38483,512)] (by decide +kernel)
private theorem r38661 : OptReplay.Span certDb 38661 38662 :=
  OptReplay.advanceRup certDb 38661 [(19068,119), (19062,63), (32457,512)] (by decide +kernel)
private theorem r38662 : OptReplay.Span certDb 38662 38663 :=
  OptReplay.advanceRup certDb 38662 [(7273,126), (37950,87), (32408,94), (7272,22), (19061,512)] (by decide +kernel)
private theorem r38663 : OptReplay.Span certDb 38663 38664 :=
  OptReplay.advanceRup certDb 38663 [(7336,354), (525,363), (565,323), (13987,512)] (by decide +kernel)
private theorem r38664 : OptReplay.Span certDb 38664 38665 :=
  OptReplay.advanceRup certDb 38664 [(38663,98), (18505,27), (7291,282), (20121,512)] (by decide +kernel)
private theorem r38665 : OptReplay.Span certDb 38665 38666 :=
  OptReplay.advanceRup certDb 38665 [(568,323), (13939,274), (7328,338), (38644,512)] (by decide +kernel)
private theorem r38666 : OptReplay.Span certDb 38666 38667 :=
  OptReplay.advanceRup certDb 38666 [(18505,27), (38302,3), (418,379), (38665,82), (35819,91), (6774,19), (7286,274), (38632,43), (37880,299), (32405,362), (38287,512)] (by decide +kernel)
private theorem r38667 : OptReplay.Span certDb 38667 38668 :=
  OptReplay.advanceRup certDb 38667 [(7286,274), (38632,43), (37880,299), (7305,512)] (by decide +kernel)
private theorem r38668 : OptReplay.Span certDb 38668 38669 :=
  OptReplay.advanceRup certDb 38668 [(1123,67), (26675,59), (6844,51), (6805,91), (6851,3), (38653,43), (31447,115), (23655,461), (7306,82), (1248,458), (36662,123), (35849,443), (34949,451), (35848,444), (34363,501), (37857,477), (1263,498), (1254,474), (25628,483), (34958,512)] (by decide +kernel)
private theorem r38669 : OptReplay.Span certDb 38669 38670 :=
  OptReplay.advanceRup certDb 38669 [(7305,298), (13938,266), (20394,307), (535,363), (23548,323), (13987,512)] (by decide +kernel)
private theorem r38670 : OptReplay.Span certDb 38670 38671 :=
  OptReplay.advanceRup certDb 38670 [(31072,259), (3597,379), (21378,384), (25081,512)] (by decide +kernel)
private theorem r38671 : OptReplay.Span certDb 38671 38672 :=
  OptReplay.advanceRup certDb 38671 [(17593,371), (20394,307), (21379,432), (38670,323), (13987,362), (29403,259), (417,379), (21378,384), (25081,512)] (by decide +kernel)
private theorem r38672 : OptReplay.Span certDb 38672 38673 :=
  OptReplay.advanceRup certDb 38672 [(38671,299), (23648,307), (7491,338), (4350,363), (24629,323), (13987,512)] (by decide +kernel)
private theorem r38673 : OptReplay.Span certDb 38673 38674 :=
  OptReplay.advanceRup certDb 38673 [(25298,347), (3582,267), (13956,512)] (by decide +kernel)
private theorem r38674 : OptReplay.Span certDb 38674 38675 :=
  OptReplay.advanceRup certDb 38674 [(535,267), (7291,282), (13956,346), (4382,512)] (by decide +kernel)
private theorem r38675 : OptReplay.Span certDb 38675 38676 :=
  OptReplay.advanceRup certDb 38675 [(7286,18), (7339,362), (1101,115), (7032,11), (13967,354), (475,371), (4363,267), (16570,512)] (by decide +kernel)
private theorem r38676 : OptReplay.Span certDb 38676 38677 :=
  OptReplay.advanceRup certDb 38676 [(38302,3), (19885,35), (6774,83), (13939,322), (7296,290), (7328,338), (606,347), (38303,267), (13956,512)] (by decide +kernel)
private theorem r38677 : OptReplay.Span certDb 38677 38678 :=
  OptReplay.advanceRup certDb 38677 [(19885,35), (36817,115), (7296,290), (38666,355), (13967,306), (3608,379), (35788,512)] (by decide +kernel)
private theorem r38678 : OptReplay.Span certDb 38678 38679 :=
  OptReplay.advanceRup certDb 38678 [(38677,99), (7336,354), (13987,322), (571,307), (568,291), (31769,370), (7296,34), (4001,275), (38668,19), (7286,512)] (by decide +kernel)
private theorem r38679 : OptReplay.Span certDb 38679 38680 :=
  OptReplay.advanceRup certDb 38679 [(13959,58), (23548,267), (1124,43), (17722,512)] (by decide +kernel)
private theorem r38680 : OptReplay.Span certDb 38680 38681 :=
  OptReplay.advanceRup certDb 38680 [(38662,6), (24374,78), (38397,15), (36206,118), (37852,55), (38678,283), (7291,26), (18505,99), (7336,354), (13987,322), (568,291), (7296,34), (38668,19), (38471,3), (7286,274), (38679,306), (20394,299), (23648,512)] (by decide +kernel)
private theorem r38681 : OptReplay.Span certDb 38681 38682 :=
  OptReplay.advanceRup certDb 38681 [(475,371), (24374,78), (38397,15), (38668,19), (38471,3), (7286,274), (535,267), (38674,26), (4350,339), (38672,458), (28434,379), (7512,346), (4381,291), (17722,42), (1124,59), (1066,123), (36723,512)] (by decide +kernel)
private theorem r38682 : OptReplay.Span certDb 38682 38683 :=
  OptReplay.advanceRup certDb 38682 [(38662,6), (24374,78), (38397,15), (38664,331), (7336,354), (38681,35), (7296,290), (572,259), (4363,267), (32353,338), (4343,347), (4350,275), (13956,26), (7286,18), (1123,67), (26675,59), (6806,91), (7298,512)] (by decide +kernel)
private theorem r38683 : OptReplay.Span certDb 38683 38684 :=
  OptReplay.advanceRup certDb 38683 [(38662,6), (24374,78), (38397,15), (38680,362), (38682,98), (18505,27), (38674,275), (7286,18), (38676,512)] (by decide +kernel)
private theorem r38684 : OptReplay.Span certDb 38684 38685 :=
  OptReplay.advanceRup certDb 38684 [(1047,127), (23559,78), (6526,55), (6714,111), (17595,237), (1261,512)] (by decide +kernel)
private theorem r38685 : OptReplay.Span certDb 38685 38686 :=
  OptReplay.advanceRup certDb 38685 [(37117,63), (37196,244), (1246,188), (5701,512)] (by decide +kernel)
private theorem r38686 : OptReplay.Span certDb 38686 38687 :=
  OptReplay.advanceRup certDb 38686 [(33436,42), (38653,512)] (by decide +kernel)
private theorem r38687 : OptReplay.Span certDb 38687 38688 :=
  OptReplay.advanceRup certDb 38687 [(34023,425), (27355,506), (7488,426), (38362,512)] (by decide +kernel)
private theorem r38688 : OptReplay.Span certDb 38688 38689 :=
  OptReplay.advanceRup certDb 38688 [(27415,467), (38362,507), (25963,419), (1251,468), (23233,491), (1239,420), (21325,499), (27326,501), (23507,389), (37582,413), (36869,512)] (by decide +kernel)
private theorem r38689 : OptReplay.Span certDb 38689 38690 :=
  OptReplay.advanceRup certDb 38689 [(1684,505), (22420,512)] (by decide +kernel)
private theorem r38690 : OptReplay.Span certDb 38690 38691 :=
  OptReplay.advanceRup certDb 38690 [(38471,98), (38655,512)] (by decide +kernel)
private theorem r38691 : OptReplay.Span certDb 38691 38692 :=
  OptReplay.advanceRup certDb 38691 [(4044,371), (37882,512)] (by decide +kernel)
private theorem r38692 : OptReplay.Span certDb 38692 38693 :=
  OptReplay.advanceRup certDb 38692 [(589,295), (37466,278), (37459,512)] (by decide +kernel)
private theorem r38693 : OptReplay.Span certDb 38693 38694 :=
  OptReplay.advanceRup certDb 38693 [(25076,275), (3584,379), (5017,315), (38303,291), (32068,512)] (by decide +kernel)
private theorem r38694 : OptReplay.Span certDb 38694 38695 :=
  OptReplay.advanceRup certDb 38694 [(35810,78), (7140,512)] (by decide +kernel)
private theorem r38695 : OptReplay.Span certDb 38695 38696 :=
  OptReplay.advanceRup certDb 38695 [(32326,442), (25327,512)] (by decide +kernel)
private theorem r38696 : OptReplay.Span certDb 38696 38697 :=
  OptReplay.advanceRup certDb 38696 [(1227,27), (1105,115), (25387,51), (25150,59), (24257,90), (25778,75), (7297,98), (25313,499), (25308,418), (38695,512)] (by decide +kernel)
private theorem r38697 : OptReplay.Span certDb 38697 38698 :=
  OptReplay.advanceRup certDb 38697 [(733,291), (673,331), (7504,322), (7481,370), (5021,339), (4052,315), (7328,342), (7315,318), (4220,512)] (by decide +kernel)
private theorem r38698 : OptReplay.Span certDb 38698 38699 :=
  OptReplay.advanceRup certDb 38698 [(1193,63), (37967,31), (7210,23), (1090,119), (33443,512)] (by decide +kernel)
private theorem r38699 : OptReplay.Span certDb 38699 38700 :=
  OptReplay.advanceRup certDb 38699 [(37347,111), (38698,512)] (by decide +kernel)
private theorem r38700 : OptReplay.Span certDb 38700 38701 :=
  OptReplay.advanceRup certDb 38700 [(38699,15), (1193,63), (1212,55), (38694,23), (7288,30), (7281,110), (28945,86), (6728,512)] (by decide +kernel)
private theorem r38701 : OptReplay.Span certDb 38701 38702 :=
  OptReplay.advanceRup certDb 38701 [(20045,371), (23106,283), (5038,275), (30139,363), (13950,512)] (by decide +kernel)
private theorem r38702 : OptReplay.Span certDb 38702 38703 :=
  OptReplay.advanceRup certDb 38702 [(3272,359), (3320,311), (7486,512)] (by decide +kernel)
private theorem r38703 : OptReplay.Span certDb 38703 38704 :=
  OptReplay.advanceRup certDb 38703 [(38466,287), (25949,351), (38702,335), (7469,512)] (by decide +kernel)
private theorem r38704 : OptReplay.Span certDb 38704 38705 :=
  OptReplay.advanceRup certDb 38704 [(33524,457), (34023,425), (32053,409), (36565,441), (32254,505), (23590,489), (7559,512)] (by decide +kernel)
private theorem r38705 : OptReplay.Span certDb 38705 38706 :=
  OptReplay.advanceRup certDb 38705 [(31122,337), (3626,273), (7448,512)] (by decide +kernel)
private theorem r38706 : OptReplay.Span certDb 38706 38707 :=
  OptReplay.advanceRup certDb 38706 [(25645,402), (2622,512)] (by decide +kernel)
private theorem r38707 : OptReplay.Span certDb 38707 38708 :=
  OptReplay.advanceRup certDb 38707 [(32529,286), (23290,279), (3251,367), (7468,512)] (by decide +kernel)
private theorem r38708 : OptReplay.Span certDb 38708 38709 :=
  OptReplay.advanceRup certDb 38708 [(34401,295), (26810,512)] (by decide +kernel)
private theorem r38709 : OptReplay.Span certDb 38709 38710 :=
  OptReplay.advanceRup certDb 38709 [(38707,310), (38708,512)] (by decide +kernel)
private theorem r38710 : OptReplay.Span certDb 38710 38711 :=
  OptReplay.advanceRup certDb 38710 [(34982,103), (37511,7), (6553,15), (20453,31), (25086,23), (7273,126), (37965,512)] (by decide +kernel)
private theorem r38711 : OptReplay.Span certDb 38711 38712 :=
  OptReplay.advanceRup certDb 38711 [(34957,451), (1182,19), (38400,99), (1181,43), (18260,445), (31299,411), (1245,442), (1236,412), (34374,491), (23491,499), (38360,427), (3058,395), (1263,500), (19539,493), (1909,405), (1910,397), (16462,512)] (by decide +kernel)
private theorem r38712 : OptReplay.Span certDb 38712 38713 :=
  OptReplay.advanceRup certDb 38712 [(1182,19), (38415,11), (38400,99), (1181,43), (1177,75), (38711,485), (1257,482), (2607,443), (2599,467), (148,491), (2609,427), (24205,506), (102,499), (1245,444), (38359,402), (1242,428), (16942,509), (1263,500), (38523,477), (32696,493), (21832,469), (37725,405), (1959,397), (37849,512)] (by decide +kernel)
private theorem r38713 : OptReplay.Span certDb 38713 38714 :=
  OptReplay.advanceRup certDb 38713 [(102,499), (1263,500), (7561,426), (23705,402), (37931,474), (2808,411), (2624,395), (32696,493), (1236,412), (326,405), (290,397), (16462,512)] (by decide +kernel)
private theorem r38714 : OptReplay.Span certDb 38714 38715 :=
  OptReplay.advanceRup certDb 38714 [(22389,507), (38360,427), (32613,403), (25320,411), (38551,512)] (by decide +kernel)
private theorem r38715 : OptReplay.Span certDb 38715 38716 :=
  OptReplay.advanceRup certDb 38715 [(1248,460), (22389,507), (7280,90), (20127,491), (102,499), (38714,443), (1245,444), (38713,512)] (by decide +kernel)
private theorem r38716 : OptReplay.Span certDb 38716 38717 :=
  OptReplay.advanceRup certDb 38716 [(1181,43), (38415,11), (35076,123), (26204,2), (7124,35), (1100,115), (28106,59), (1177,75), (7280,90), (1182,19), (38400,99), (34957,451), (38712,459), (22389,507), (38715,483), (7567,490), (1257,484), (21382,410), (28426,427), (23230,466), (33475,395), (18261,445), (1242,428), (31259,499), (17127,512)] (by decide +kernel)
private theorem r38717 : OptReplay.Span certDb 38717 38718 :=
  OptReplay.advanceRup certDb 38717 [(35789,123), (1184,3), (6774,99), (7270,512)] (by decide +kernel)
private theorem r38718 : OptReplay.Span certDb 38718 38719 :=
  OptReplay.advanceRup certDb 38718 [(21382,410), (38363,395), (38717,19), (35789,123), (28106,59), (38400,99), (7287,50), (7270,2), (1257,484), (1177,75), (1181,43), (38716,419), (7124,35), (21384,498), (1239,420), (31259,444), (18268,512)] (by decide +kernel)
private theorem r38719 : OptReplay.Span certDb 38719 38720 :=
  OptReplay.advanceRup certDb 38719 [(28439,67), (22115,3), (1126,43), (1121,75), (38415,51), (24489,91), (6837,35), (35898,477), (26236,469), (1254,474), (38334,428), (24402,403), (37725,405), (1233,512)] (by decide +kernel)
private theorem r38720 : OptReplay.Span certDb 38720 38721 :=
  OptReplay.advanceRup certDb 38720 [(1233,404), (324,437), (326,413), (8885,512)] (by decide +kernel)
private theorem r38721 : OptReplay.Span certDb 38721 38722 :=
  OptReplay.advanceRup certDb 38721 [(34084,443), (38720,402), (100,491), (2057,419), (1260,492), (27328,501), (23575,512)] (by decide +kernel)
private theorem r38722 : OptReplay.Span certDb 38722 38723 :=
  OptReplay.advanceRup certDb 38722 [(1263,500), (34538,91), (21541,429), (1242,512)] (by decide +kernel)
private theorem r38723 : OptReplay.Span certDb 38723 38724 :=
  OptReplay.advanceRup certDb 38723 [(28439,67), (22389,507), (21382,410), (1248,460), (38721,499), (27344,451), (1263,500), (21384,418), (7567,490), (28426,427), (38722,42), (25432,512)] (by decide +kernel)
private theorem r38724 : OptReplay.Span certDb 38724 38725 :=
  OptReplay.advanceRup certDb 38724 [(1263,500), (31686,67), (37210,91), (1191,43), (34536,509), (33435,428), (34477,477), (37725,405), (25396,493), (325,421), (1254,474), (31286,512)] (by decide +kernel)
private theorem r38725 : OptReplay.Span certDb 38725 38726 :=
  OptReplay.advanceRup certDb 38725 [(35081,427), (31772,491), (28428,512)] (by decide +kernel)
private theorem r38726 : OptReplay.Span certDb 38726 38727 :=
  OptReplay.advanceRup certDb 38726 [(7287,58), (31814,3), (31686,67), (1254,476), (37898,460), (34535,42), (25432,512)] (by decide +kernel)
private theorem r38727 : OptReplay.Span certDb 38727 38728 :=
  OptReplay.advanceRup certDb 38727 [(7287,58), (31814,3), (7270,98), (21384,418), (1263,500), (38724,75), (38723,458), (38725,475), (38726,90), (32532,43), (34538,512)] (by decide +kernel)
private theorem r38728 : OptReplay.Span certDb 38728 38729 :=
  OptReplay.advanceRup certDb 38728 [(21384,418), (1263,500), (7287,58), (31814,3), (38727,106), (1121,75), (24489,91), (38719,411), (38726,474), (21382,506), (38725,459), (22389,512)] (by decide +kernel)
private theorem r38729 : OptReplay.Span certDb 38729 38730 :=
  OptReplay.advanceRup certDb 38729 [(21384,418), (7287,58), (31686,67), (38728,122), (35791,91), (35789,107), (34984,98), (35790,75), (31506,477), (38723,458), (1254,474), (38725,512)] (by decide +kernel)
private theorem r38730 : OptReplay.Span certDb 38730 38731 :=
  OptReplay.advanceRup certDb 38730 [(7279,106), (28106,122), (35789,512)] (by decide +kernel)
private theorem r38731 : OptReplay.Span certDb 38731 38732 :=
  OptReplay.advanceRup certDb 38731 [(7287,58), (38730,10), (38729,482), (1263,500), (31814,3), (31686,67), (35789,123), (1126,43), (1121,75), (24489,91), (6837,35), (7270,98), (34535,477), (20127,491), (27808,469), (38334,428), (321,437), (32,509), (36527,418), (1904,485), (1959,397), (37770,460), (25282,388), (38414,412), (23829,512)] (by decide +kernel)
private theorem r38732 : OptReplay.Span certDb 38732 38733 :=
  OptReplay.advanceRup certDb 38732 [(2598,411), (2336,491), (1236,412), (1260,492), (1882,512)] (by decide +kernel)
private theorem r38733 : OptReplay.Span certDb 38733 38734 :=
  OptReplay.advanceRup certDb 38733 [(38732,419), (27328,493), (1260,490), (31772,459), (34745,411), (1248,460), (1236,412), (3013,453), (38172,509), (23069,469), (326,405), (37536,512)] (by decide +kernel)
private theorem r38734 : OptReplay.Span certDb 38734 38735 :=
  OptReplay.advanceRup certDb 38734 [(7287,58), (31814,3), (7270,98), (38731,107), (38730,10), (38729,482), (1263,500), (38733,475), (38726,90), (32532,43), (34538,512)] (by decide +kernel)
private theorem r38735 : OptReplay.Span certDb 38735 38736 :=
  OptReplay.advanceRup certDb 38735 [(7287,58), (38730,10), (38734,74), (1191,43), (37210,91), (31814,3), (7270,98), (38731,107), (1263,500), (31686,67), (37898,460), (34477,429), (35907,413), (31258,437), (22329,493), (17183,459), (21303,512)] (by decide +kernel)
private theorem r38736 : OptReplay.Span certDb 38736 38737 :=
  OptReplay.advanceRup certDb 38736 [(38731,107), (7287,58), (38730,10), (38729,482), (1263,500), (31814,3), (7270,98), (38734,74), (37210,91), (1191,43), (6938,35), (34536,509), (38735,477), (1254,474), (38732,419), (27328,493), (1239,420), (1260,490), (31663,443), (1961,405), (22497,413), (34711,453), (36843,389), (24190,437), (25190,426), (21518,512)] (by decide +kernel)
private theorem r38737 : OptReplay.Span certDb 38737 38738 :=
  OptReplay.advanceRup certDb 38737 [(7287,58), (38730,10), (31686,67), (38729,482), (38731,107), (38736,122), (6440,35), (35791,91), (35790,75), (1074,43), (37620,443), (37569,512)] (by decide +kernel)
private theorem r38738 : OptReplay.Span certDb 38738 38739 :=
  OptReplay.advanceRup certDb 38738 [(38737,498), (34084,443), (38720,402), (100,491), (7287,58), (38730,10), (31686,67), (1260,492), (25396,429), (24358,509), (17892,75), (36408,405), (38521,477), (7320,98), (22505,459), (38723,482), (1248,460), (32696,501), (37456,389), (31587,512)] (by decide +kernel)
private theorem r38739 : OptReplay.Span certDb 38739 38740 :=
  OptReplay.advanceRup certDb 38739 [(7287,58), (31686,67), (31814,3), (38730,10), (38737,498), (34084,443), (38720,402), (100,491), (38738,106), (35789,123), (1126,43), (1121,75), (24489,91), (6837,35), (7270,98), (35898,477), (27808,469), (1254,474), (38334,428), (38358,419), (36527,512)] (by decide +kernel)
private theorem r38740 : OptReplay.Span certDb 38740 38741 :=
  OptReplay.advanceRup certDb 38740 [(34084,443), (25255,395), (38739,50), (1181,43), (1177,75), (35789,123), (38415,11), (38716,419), (26204,2), (28597,507), (7124,35), (38718,482), (20127,491), (1239,420), (28486,451), (25628,459), (28547,411), (325,429), (1248,460), (1236,412), (8888,508), (38172,512)] (by decide +kernel)
private theorem r38741 : OptReplay.Span certDb 38741 38742 :=
  OptReplay.advanceRup certDb 38741 [(38739,50), (1181,43), (1177,75), (7279,10), (22115,3), (28439,67), (25395,35), (7320,98), (38067,58), (6923,91), (34488,508), (34536,512)] (by decide +kernel)
private theorem r38742 : OptReplay.Span certDb 38742 38743 :=
  OptReplay.advanceRup certDb 38742 [(38739,50), (1181,43), (38741,106), (35789,123), (38415,11), (38716,419), (38740,499), (26204,2), (1263,500), (7124,35), (27328,493), (1239,420), (22497,413), (34711,453), (89,485), (1961,405), (1410,509), (36843,389), (7534,512)] (by decide +kernel)
private theorem r38743 : OptReplay.Span certDb 38743 38744 :=
  OptReplay.advanceRup certDb 38743 [(38717,107), (1182,51), (1184,3), (33436,74), (7268,34), (37905,91), (6935,99), (7270,122), (33954,59), (37985,512)] (by decide +kernel)
private theorem r38744 : OptReplay.Span certDb 38744 38745 :=
  OptReplay.advanceRup certDb 38744 [(27328,493), (1239,420), (22497,413), (34711,453), (89,485), (1961,405), (36843,389), (7534,512)] (by decide +kernel)
private theorem r38745 : OptReplay.Span certDb 38745 38746 :=
  OptReplay.advanceRup certDb 38745 [(34711,453), (89,485), (1961,405), (36843,389), (7534,512)] (by decide +kernel)
private theorem r38746 : OptReplay.Span certDb 38746 38747 :=
  OptReplay.advanceRup certDb 38746 [(17709,359), (25333,335), (7507,512)] (by decide +kernel)
private theorem r38747 : OptReplay.Span certDb 38747 38748 :=
  OptReplay.advanceRup certDb 38747 [(36624,368), (4157,305), (34676,512)] (by decide +kernel)
private theorem r38748 : OptReplay.Span certDb 38748 38749 :=
  OptReplay.advanceRup certDb 38748 [(29419,321), (540,361), (18297,377), (7490,512)] (by decide +kernel)
private theorem r38749 : OptReplay.Span certDb 38749 38750 :=
  OptReplay.advanceRup certDb 38749 [(25684,339), (369,409), (125,497), (21868,507), (690,275), (25399,379), (7524,376), (26546,306), (32449,345), (446,281), (37926,299), (24063,371), (36074,491), (7476,410), (7522,498), (23119,512)] (by decide +kernel)
private theorem r38750 : OptReplay.Span certDb 38750 38751 :=
  OptReplay.advanceRup certDb 38750 [(27415,427), (21868,507), (25399,274), (3597,299), (29858,307), (7450,290), (21379,304), (19429,376), (35985,512)] (by decide +kernel)
private theorem r38751 : OptReplay.Span certDb 38751 38752 :=
  OptReplay.advanceRup certDb 38751 [(21868,507), (38749,259), (38750,379), (7452,354), (26546,306), (24878,512)] (by decide +kernel)
private theorem r38752 : OptReplay.Span certDb 38752 38753 :=
  OptReplay.advanceRup certDb 38752 [(21868,507), (36624,321), (7524,376), (26546,306), (32449,345), (31740,313), (35985,305), (446,281), (31771,363), (25618,339), (7480,288), (36074,491), (36526,361), (7520,512)] (by decide +kernel)
private theorem r38753 : OptReplay.Span certDb 38753 38754 :=
  OptReplay.advanceRup certDb 38753 [(19967,459), (2604,419), (22942,499), (7508,330), (7478,290), (7522,370), (4043,512)] (by decide +kernel)
private theorem r38754 : OptReplay.Span certDb 38754 38755 :=
  OptReplay.advanceRup certDb 38754 [(426,315), (14087,338), (423,299), (24629,275), (33460,512)] (by decide +kernel)
private theorem r38755 : OptReplay.Span certDb 38755 38756 :=
  OptReplay.advanceRup certDb 38755 [(38754,258), (34781,512)] (by decide +kernel)
private theorem r38756 : OptReplay.Span certDb 38756 38757 :=
  OptReplay.advanceRup certDb 38756 [(125,497), (7570,472), (25615,417), (369,409), (7528,480), (36926,457), (27415,427), (27317,451), (21868,507), (36624,321), (38752,378), (23496,363), (30236,307), (426,315), (21379,304), (35985,377), (14116,296), (737,289), (661,337), (24055,329), (5315,273), (7511,344), (4925,313), (7500,442), (38753,403), (38755,512)] (by decide +kernel)
private theorem r38757 : OptReplay.Span certDb 38757 38758 :=
  OptReplay.advanceRup certDb 38757 [(369,409), (7528,480), (36926,457), (125,497), (27415,427), (27317,451), (21868,507), (36624,321), (38756,283), (38751,296), (661,337), (21890,281), (445,377), (7511,344), (7476,410), (7524,378), (32516,329), (38363,395), (28547,499), (27944,459), (25399,274), (7522,370), (7508,330), (4044,512)] (by decide +kernel)
private theorem r38758 : OptReplay.Span certDb 38758 38759 :=
  OptReplay.advanceRup certDb 38758 [(25684,339), (25399,274), (690,259), (3597,299), (29858,307), (7450,290), (7491,330), (3487,371), (36525,315), (7522,498), (7500,442), (20426,512)] (by decide +kernel)
private theorem r38759 : OptReplay.Span certDb 38759 38760 :=
  OptReplay.advanceRup certDb 38759 [(27415,427), (21868,507), (23674,329), (31740,377), (30442,344), (14116,296), (4925,512)] (by decide +kernel)
private theorem r38760 : OptReplay.Span certDb 38760 38761 :=
  OptReplay.advanceRup certDb 38760 [(28708,306), (27421,418), (38363,395), (27415,427), (27317,451), (477,363), (36068,299), (23137,339), (3481,331), (3489,259), (3490,315), (23703,283), (21378,256), (36624,321), (38759,313), (7500,442), (332,403), (27289,475), (2927,459), (36640,265), (14087,272), (14096,344), (7508,328), (4915,512)] (by decide +kernel)
private theorem r38761 : OptReplay.Span certDb 38761 38762 :=
  OptReplay.advanceRup certDb 38761 [(28708,306), (7500,314), (24206,363), (5271,259), (32336,331), (708,291), (709,283), (3574,339), (21378,256), (36640,265), (14096,344), (7508,328), (36766,304), (23142,512)] (by decide +kernel)
private theorem r38762 : OptReplay.Span certDb 38762 38763 :=
  OptReplay.advanceRup certDb 38762 [(27415,427), (21868,507), (14116,376), (7520,360), (35985,305), (446,281), (34674,512)] (by decide +kernel)
private theorem r38763 : OptReplay.Span certDb 38763 38764 :=
  OptReplay.advanceRup certDb 38763 [(36624,321), (27312,322), (27415,427), (27317,451), (7500,442), (20426,482), (34672,411), (22942,403), (99,491), (38762,362), (3515,339), (3521,259), (31771,283), (14087,272), (7476,280), (753,512)] (by decide +kernel)
private theorem r38764 : OptReplay.Span certDb 38764 38765 :=
  OptReplay.advanceRup certDb 38764 [(25186,475), (27317,451), (99,483), (100,403), (20426,443), (25127,395), (38761,512)] (by decide +kernel)
private theorem r38765 : OptReplay.Span certDb 38765 38766 :=
  OptReplay.advanceRup certDb 38765 [(27415,427), (27317,451), (3149,449), (36624,321), (7502,322), (23674,313), (24052,297), (31834,337), (2977,465), (1752,505), (125,497), (7570,472), (25615,417), (34740,433), (3179,441), (21868,507), (168,489), (358,385), (38757,266), (99,491), (38762,314), (36767,290), (568,355), (23563,512)] (by decide +kernel)
private theorem r38766 : OptReplay.Span certDb 38766 38767 :=
  OptReplay.advanceRup certDb 38766 [(27415,427), (20426,443), (7500,314), (27317,451), (19984,459), (7567,490), (25127,395), (25186,475), (21868,507), (34796,344), (4052,371), (32449,377), (38764,379), (7524,512)] (by decide +kernel)
private theorem r38767 : OptReplay.Span certDb 38767 38768 :=
  OptReplay.advanceRup certDb 38767 [(610,347), (26546,306), (35788,291), (707,299), (4051,371), (26815,259), (7450,512)] (by decide +kernel)
private theorem r38768 : OptReplay.Span certDb 38768 38769 :=
  OptReplay.advanceRup certDb 38768 [(23674,313), (24052,297), (38748,265), (27415,427), (27317,451), (3149,449), (36624,321), (7502,322), (2977,465), (1752,505), (125,497), (7570,472), (25615,417), (358,385), (369,409), (7528,480), (27480,457), (3179,441), (21868,507), (168,489), (38765,483), (20426,443), (7500,314), (38766,267), (38767,378), (426,283), (38758,512)] (by decide +kernel)
private theorem r38769 : OptReplay.Span certDb 38769 38770 :=
  OptReplay.advanceRup certDb 38769 [(27415,427), (27317,451), (3149,449), (36624,321), (7502,322), (23674,313), (24052,297), (34740,433), (1752,505), (3179,441), (369,409), (2977,465), (168,489), (358,385), (38768,362), (24206,315), (7500,442), (20426,482), (38757,266), (19551,378), (27313,306), (38763,512)] (by decide +kernel)
private theorem r38770 : OptReplay.Span certDb 38770 38771 :=
  OptReplay.advanceRup certDb 38770 [(477,267), (476,275), (3963,347), (23496,379), (28651,307), (26546,512)] (by decide +kernel)
private theorem r38771 : OptReplay.Span certDb 38771 38772 :=
  OptReplay.advanceRup certDb 38771 [(21868,507), (125,497), (7522,370), (38770,363), (7524,376), (26546,306), (38767,315), (32449,345), (25618,339), (7500,442), (14128,474), (27289,512)] (by decide +kernel)
private theorem r38772 : OptReplay.Span certDb 38772 38773 :=
  OptReplay.advanceRup certDb 38772 [(21868,507), (1752,505), (358,385), (369,409), (7528,480), (27415,427), (27317,451), (3149,449), (36624,321), (7502,322), (125,497), (7522,370), (38770,363), (34740,433), (3179,441), (2977,465), (168,489), (38757,483), (21382,410), (38771,378), (38758,282), (30236,307), (426,315), (21379,304), (14116,376), (35985,512)] (by decide +kernel)
private theorem r38773 : OptReplay.Span certDb 38773 38774 :=
  OptReplay.advanceRup certDb 38773 [(1752,505), (358,385), (369,409), (7528,480), (125,497), (27480,457), (3149,449), (34740,433), (3179,441), (2977,465), (27415,427), (27317,451), (21868,507), (168,489), (36624,321), (23674,313), (24052,297), (7502,322), (38769,499), (7522,370), (38770,363), (38772,266), (4052,315), (14116,376), (35985,305), (446,281), (21379,306), (25619,378), (23703,283), (38760,411), (7476,512)] (by decide +kernel)
private theorem r38774 : OptReplay.Span certDb 38774 38775 :=
  OptReplay.advanceRup certDb 38774 [(3489,379), (37926,299), (24063,512)] (by decide +kernel)
private theorem r38775 : OptReplay.Span certDb 38775 38776 :=
  OptReplay.advanceRup certDb 38775 [(22634,501), (33436,42), (7280,90), (1248,460), (33397,98), (37129,67), (23575,445), (8897,512)] (by decide +kernel)
private theorem r38776 : OptReplay.Span certDb 38776 38777 :=
  OptReplay.advanceRup certDb 38776 [(31447,35), (27222,91), (23249,67), (7298,512)] (by decide +kernel)
private theorem r38777 : OptReplay.Span certDb 38777 38778 :=
  OptReplay.advanceRup certDb 38777 [(21927,453), (25248,11), (25247,27), (31447,35), (1239,420), (38776,75), (7280,90), (1248,460), (18060,107), (1260,492), (38775,512)] (by decide +kernel)
private theorem r38778 : OptReplay.Span certDb 38778 38779 :=
  OptReplay.advanceRup certDb 38778 [(862,191), (22848,189), (1246,512)] (by decide +kernel)
private theorem r38779 : OptReplay.Span certDb 38779 38780 :=
  OptReplay.advanceRup certDb 38779 [(922,167), (923,159), (33310,247), (1237,156), (1264,244), (17629,512)] (by decide +kernel)
private theorem r38780 : OptReplay.Span certDb 38780 38781 :=
  OptReplay.advanceRup certDb 38780 [(37182,191), (38778,175), (1246,188), (1243,172), (873,237), (22858,512)] (by decide +kernel)
private theorem r38781 : OptReplay.Span certDb 38781 38782 :=
  OptReplay.advanceRup certDb 38781 [(22849,236), (38780,223), (864,143), (858,207), (33675,229), (7368,158), (1258,230), (5790,512)] (by decide +kernel)
private theorem r38782 : OptReplay.Span certDb 38782 38783 :=
  OptReplay.advanceRup certDb 38782 [(846,209), (5708,185), (7419,212), (7404,188), (5849,512)] (by decide +kernel)
private theorem r38783 : OptReplay.Span certDb 38783 38784 :=
  OptReplay.advanceRup certDb 38783 [(36053,150), (814,512)] (by decide +kernel)
private theorem r38784 : OptReplay.Span certDb 38784 38785 :=
  OptReplay.advanceRup certDb 38784 [(858,207), (5564,223), (5578,167), (38783,512)] (by decide +kernel)
private theorem r38785 : OptReplay.Span certDb 38785 38786 :=
  OptReplay.advanceRup certDb 38785 [(38784,247), (862,191), (35636,183), (5795,215), (37247,230), (38558,150), (23535,135), (35817,512)] (by decide +kernel)
private theorem r38786 : OptReplay.Span certDb 38786 38787 :=
  OptReplay.advanceRup certDb 38786 [(3307,343), (698,279), (7328,86), (7286,22), (36784,512)] (by decide +kernel)
private theorem r38787 : OptReplay.Span certDb 38787 38788 :=
  OptReplay.advanceRup certDb 38787 [(7487,326), (23292,334), (37459,512)] (by decide +kernel)
private theorem r38788 : OptReplay.Span certDb 38788 38789 :=
  OptReplay.advanceRup certDb 38788 [(38787,350), (384,343), (34920,263), (7328,86), (13939,22), (36784,512)] (by decide +kernel)
private theorem r38789 : OptReplay.Span certDb 38789 38790 :=
  OptReplay.advanceRup certDb 38789 [(3309,343), (20122,359), (3223,375), (7486,512)] (by decide +kernel)
private theorem r38790 : OptReplay.Span certDb 38790 38791 :=
  OptReplay.advanceRup certDb 38790 [(38397,15), (6556,119), (13954,512)] (by decide +kernel)
private theorem r38791 : OptReplay.Span certDb 38791 38792 :=
  OptReplay.advanceRup certDb 38791 [(34439,30), (38353,127), (19408,62), (7198,512)] (by decide +kernel)
private theorem r38792 : OptReplay.Span certDb 38792 38793 :=
  OptReplay.advanceRup certDb 38792 [(27371,335), (7286,22), (7324,78), (35813,512)] (by decide +kernel)
private theorem r38793 : OptReplay.Span certDb 38793 38794 :=
  OptReplay.advanceRup certDb 38793 [(7286,22), (28359,512)] (by decide +kernel)
private theorem r38794 : OptReplay.Span certDb 38794 38795 :=
  OptReplay.advanceRup certDb 38794 [(36784,39), (24111,512)] (by decide +kernel)
private theorem r38795 : OptReplay.Span certDb 38795 38796 :=
  OptReplay.advanceRup certDb 38795 [(7296,294), (24109,79), (4521,335), (7324,512)] (by decide +kernel)
private theorem r38796 : OptReplay.Span certDb 38796 38797 :=
  OptReplay.advanceRup certDb 38796 [(1255,220), (5638,189), (5636,205), (829,141), (827,229), (5637,197), (5640,157), (1258,230), (8898,166), (34891,512)] (by decide +kernel)
private theorem r38797 : OptReplay.Span certDb 38797 38798 :=
  OptReplay.advanceRup certDb 38797 [(761,255), (818,215), (7399,190), (1252,212), (5582,231), (5829,229), (1258,512)] (by decide +kernel)
private theorem r38798 : OptReplay.Span certDb 38798 38799 :=
  OptReplay.advanceRup certDb 38798 [(22847,175), (38797,247), (1264,244), (5638,189), (5640,157), (1246,190), (1237,158), (923,512)] (by decide +kernel)
private theorem r38799 : OptReplay.Span certDb 38799 38800 :=
  OptReplay.advanceRup certDb 38799 [(923,159), (5607,151), (5582,231), (1237,156), (1258,228), (33020,512)] (by decide +kernel)
private theorem r38800 : OptReplay.Span certDb 38800 38801 :=
  OptReplay.advanceRup certDb 38800 [(31853,86), (7324,78), (6883,23), (6878,39), (6316,127), (37002,119), (7286,278), (7296,294), (7345,382), (23663,287), (21497,359), (32333,311), (13971,512)] (by decide +kernel)
private theorem r38801 : OptReplay.Span certDb 38801 38802 :=
  OptReplay.advanceRup certDb 38801 [(1017,183), (1034,143), (1035,135), (7401,176), (7360,136), (7347,128), (851,161), (848,217), (5769,193), (38612,185), (7383,512)] (by decide +kernel)
private theorem r38802 : OptReplay.Span certDb 38802 38803 :=
  OptReplay.advanceRup certDb 38802 [(38788,318), (38789,512)] (by decide +kernel)
private theorem r38803 : OptReplay.Span certDb 38803 38804 :=
  OptReplay.advanceRup certDb 38803 [(37475,127), (36784,23), (7345,382), (7286,278), (13939,262), (3340,512)] (by decide +kernel)
private theorem r38804 : OptReplay.Span certDb 38804 38805 :=
  OptReplay.advanceRup certDb 38804 [(27225,7), (24309,512)] (by decide +kernel)
private theorem r38805 : OptReplay.Span certDb 38805 38806 :=
  OptReplay.advanceRup certDb 38805 [(822,215), (814,239), (1252,212), (1261,236), (832,221), (829,141), (827,229), (35935,231), (1258,512)] (by decide +kernel)
private theorem r38806 : OptReplay.Span certDb 38806 38807 :=
  OptReplay.advanceRup certDb 38806 [(865,143), (35636,183), (23535,135), (5792,167), (7356,174), (863,191), (35810,78), (35817,512)] (by decide +kernel)
private theorem r38807 : OptReplay.Span certDb 38807 38808 :=
  OptReplay.advanceRup certDb 38807 [(34843,23), (1217,47), (7286,278), (37082,512)] (by decide +kernel)
private theorem r38808 : OptReplay.Span certDb 38808 38809 :=
  OptReplay.advanceRup certDb 38808 [(37117,87), (19402,512)] (by decide +kernel)
private theorem r38809 : OptReplay.Span certDb 38809 38810 :=
  OptReplay.advanceRup certDb 38809 [(4521,335), (3270,383), (7324,78), (7345,126), (6316,512)] (by decide +kernel)
private theorem r38810 : OptReplay.Span certDb 38810 38811 :=
  OptReplay.advanceRup certDb 38810 [(260,429), (38348,445), (38173,509), (32768,512)] (by decide +kernel)
private theorem r38811 : OptReplay.Span certDb 38811 38812 :=
  OptReplay.advanceRup certDb 38811 [(5606,247), (32457,207), (923,159), (1264,244), (1237,156), (33626,512)] (by decide +kernel)
private theorem r38812 : OptReplay.Span certDb 38812 38813 :=
  OptReplay.advanceRup certDb 38812 [(7286,278), (382,287), (3279,319), (3281,311), (16585,512)] (by decide +kernel)
private theorem r38813 : OptReplay.Span certDb 38813 38814 :=
  OptReplay.advanceRup certDb 38813 [(3320,311), (25949,351), (3301,343), (13952,270), (28382,278), (25252,512)] (by decide +kernel)
private theorem r38814 : OptReplay.Span certDb 38814 38815 :=
  OptReplay.advanceRup certDb 38814 [(7296,294), (38795,23), (4530,279), (7286,512)] (by decide +kernel)
private theorem r38815 : OptReplay.Span certDb 38815 38816 :=
  OptReplay.advanceRup certDb 38815 [(36327,157), (830,181), (5667,149), (5666,189), (7374,512)] (by decide +kernel)
private theorem r38816 : OptReplay.Span certDb 38816 38817 :=
  OptReplay.advanceRup certDb 38816 [(867,197), (33359,188), (19227,151), (5830,221), (873,173), (19228,190), (1255,222), (1243,174), (5606,512)] (by decide +kernel)
private theorem r38817 : OptReplay.Span certDb 38817 38818 :=
  OptReplay.advanceRup certDb 38817 [(922,167), (920,199), (7388,182), (7414,206), (6036,512)] (by decide +kernel)
private theorem r38818 : OptReplay.Span certDb 38818 38819 :=
  OptReplay.advanceRup certDb 38818 [(23595,344), (4904,337), (624,313), (7420,342), (7405,318), (4221,512)] (by decide +kernel)
private theorem r38819 : OptReplay.Span certDb 38819 38820 :=
  OptReplay.advanceRup certDb 38819 [(582,257), (37521,377), (626,265), (36585,305), (28622,296), (7461,368), (30931,320), (4095,512)] (by decide +kernel)
private theorem r38820 : OptReplay.Span certDb 38820 38821 :=
  OptReplay.advanceRup certDb 38820 [(844,225), (5760,201), (14073,512)] (by decide +kernel)
private theorem r38821 : OptReplay.Span certDb 38821 38822 :=
  OptReplay.advanceRup certDb 38821 [(35744,23), (35229,87), (1234,148), (1252,212), (35763,512)] (by decide +kernel)
private theorem r38822 : OptReplay.Span certDb 38822 38823 :=
  OptReplay.advanceRup certDb 38822 [(35763,213), (1252,86), (37002,79), (34619,95), (1249,204), (1255,220), (5854,237), (6062,189), (1261,110), (1246,62), (6480,512)] (by decide +kernel)
private theorem r38823 : OptReplay.Span certDb 38823 38824 :=
  OptReplay.advanceRup certDb 38823 [(38821,47), (38822,149), (1234,22), (1087,87), (26753,78), (1079,111), (1252,212), (1261,236), (35426,189), (35424,63), (1246,512)] (by decide +kernel)
private theorem r38824 : OptReplay.Span certDb 38824 38825 :=
  OptReplay.advanceRup certDb 38824 [(827,229), (38575,189), (5641,205), (1258,102), (1246,62), (1249,78), (6856,512)] (by decide +kernel)
private theorem r38825 : OptReplay.Span certDb 38825 38826 :=
  OptReplay.advanceRup certDb 38825 [(35429,247), (7367,142), (1264,244), (832,221), (1255,94), (38824,237), (1261,110), (1114,63), (6716,79), (1246,188), (35745,512)] (by decide +kernel)
private theorem r38826 : OptReplay.Span certDb 38826 38827 :=
  OptReplay.advanceRup certDb 38826 [(35636,183), (7388,246), (7398,174), (38784,512)] (by decide +kernel)
private theorem r38827 : OptReplay.Span certDb 38827 38828 :=
  OptReplay.advanceRup certDb 38827 [(38826,239), (35429,247), (38825,213), (1264,244), (1252,86), (36784,39), (35813,79), (35467,111), (1240,164), (1249,204), (1261,236), (5646,512)] (by decide +kernel)
private theorem r38828 : OptReplay.Span certDb 38828 38829 :=
  OptReplay.advanceRup certDb 38828 [(1252,86), (7367,142), (1264,244), (38605,175), (7398,182), (35309,167), (38827,23), (1234,148), (828,237), (1261,110), (35414,63), (1246,188), (35449,38), (35419,512)] (by decide +kernel)
private theorem r38829 : OptReplay.Span certDb 38829 38830 :=
  OptReplay.advanceRup certDb 38829 [(35413,63), (1246,188), (35419,39), (34311,15), (33488,31), (38423,103), (34439,71), (33431,54), (1258,228), (32819,205), (1168,79), (1249,512)] (by decide +kernel)
private theorem r38830 : OptReplay.Span certDb 38830 38831 :=
  OptReplay.advanceRup certDb 38830 [(38829,111), (1261,236), (7281,14), (35421,62), (38791,71), (25334,7), (37117,95), (35428,78), (1255,220), (32492,31), (38607,512)] (by decide +kernel)
private theorem r38831 : OptReplay.Span certDb 38831 38832 :=
  OptReplay.advanceRup certDb 38831 [(38830,22), (35813,79), (35467,111), (36034,95), (1249,204), (1261,236), (1255,220), (5854,512)] (by decide +kernel)
private theorem r38832 : OptReplay.Span certDb 38832 38833 :=
  OptReplay.advanceRup certDb 38832 [(1252,86), (38828,246), (35429,166), (35309,183), (7398,174), (7375,158), (38831,149), (1234,22), (35813,79), (35467,111), (38794,127), (35088,62), (36034,95), (1249,204), (36042,220), (1261,236), (23557,47), (19362,512)] (by decide +kernel)
private theorem r38833 : OptReplay.Span certDb 38833 38834 :=
  OptReplay.advanceRup certDb 38833 [(909,225), (5554,153), (14012,512)] (by decide +kernel)
private theorem r38834 : OptReplay.Span certDb 38834 38835 :=
  OptReplay.advanceRup certDb 38834 [(21893,368), (29502,512)] (by decide +kernel)
private theorem r38835 : OptReplay.Span certDb 38835 38836 :=
  OptReplay.advanceRup certDb 38835 [(582,257), (37521,377), (715,313), (7490,296), (7480,320), (4723,512)] (by decide +kernel)
private theorem r38836 : OptReplay.Span certDb 38836 38837 :=
  OptReplay.advanceRup certDb 38836 [(33274,158), (8600,512)] (by decide +kernel)
private theorem r38837 : OptReplay.Span certDb 38837 38838 :=
  OptReplay.advanceRup certDb 38837 [(18956,335), (21481,359), (7459,382), (23502,303), (38289,512)] (by decide +kernel)
private theorem r38838 : OptReplay.Span certDb 38838 38839 :=
  OptReplay.advanceRup certDb 38838 [(36863,453), (7555,512)] (by decide +kernel)
private theorem r38839 : OptReplay.Span certDb 38839 38840 :=
  OptReplay.advanceRup certDb 38839 [(7397,188), (7396,204), (5963,512)] (by decide +kernel)
private theorem r38840 : OptReplay.Span certDb 38840 38841 :=
  OptReplay.advanceRup certDb 38840 [(22898,401), (7527,448), (25636,473), (1659,505), (7570,512)] (by decide +kernel)
private theorem r38841 : OptReplay.Span certDb 38841 38842 :=
  OptReplay.advanceRup certDb 38841 [(22898,401), (7400,432), (32086,449), (1662,505), (34794,472), (7527,384), (27310,497), (32157,417), (14045,512)] (by decide +kernel)
private theorem r38842 : OptReplay.Span certDb 38842 38843 :=
  OptReplay.advanceRup certDb 38842 [(997,145), (882,233), (21598,137), (7361,512)] (by decide +kernel)
private theorem r38843 : OptReplay.Span certDb 38843 38844 :=
  OptReplay.advanceRup certDb 38843 [(38360,427), (234,475), (21382,482), (2342,491), (25974,512)] (by decide +kernel)
private theorem r38844 : OptReplay.Span certDb 38844 38845 :=
  OptReplay.advanceRup certDb 38844 [(715,281), (34693,361), (716,273), (714,289), (7462,328), (7447,296), (7461,368), (33575,321), (21885,512)] (by decide +kernel)
private theorem r38845 : OptReplay.Span certDb 38845 38846 :=
  OptReplay.advanceRup certDb 38845 [(25701,352), (27844,512)] (by decide +kernel)
private theorem r38846 : OptReplay.Span certDb 38846 38847 :=
  OptReplay.advanceRup certDb 38846 [(7518,354), (22888,337), (571,283), (38506,267), (38306,339), (7510,512)] (by decide +kernel)
private theorem r38847 : OptReplay.Span certDb 38847 38848 :=
  OptReplay.advanceRup certDb 38847 [(31122,377), (25638,328), (31829,512)] (by decide +kernel)
private theorem r38848 : OptReplay.Span certDb 38848 38849 :=
  OptReplay.advanceRup certDb 38848 [(22399,507), (7524,378), (25638,328), (31791,275), (30660,273), (7470,512)] (by decide +kernel)
private theorem r38849 : OptReplay.Span certDb 38849 38850 :=
  OptReplay.advanceRup certDb 38849 [(22399,507), (7524,378), (25638,328), (24480,355), (31791,275), (7518,352), (7470,272), (32640,345), (27376,369), (7511,512)] (by decide +kernel)
private theorem r38850 : OptReplay.Span certDb 38850 38851 :=
  OptReplay.advanceRup certDb 38850 [(34723,425), (56,497), (7488,298), (7522,370), (4062,512)] (by decide +kernel)
private theorem r38851 : OptReplay.Span certDb 38851 38852 :=
  OptReplay.advanceRup certDb 38851 [(35701,505), (281,465), (14128,512)] (by decide +kernel)
private theorem r38852 : OptReplay.Span certDb 38852 38853 :=
  OptReplay.advanceRup certDb 38852 [(32254,505), (34004,512)] (by decide +kernel)
private theorem r38853 : OptReplay.Span certDb 38853 38854 :=
  OptReplay.advanceRup certDb 38853 [(27380,401), (371,409), (7516,472), (36696,441), (2842,449), (31043,505), (7546,432), (14128,464), (34298,488), (31805,512)] (by decide +kernel)
private theorem r38854 : OptReplay.Span certDb 38854 38855 :=
  OptReplay.advanceRup certDb 38854 [(1949,461), (26569,75), (1248,512)] (by decide +kernel)
private theorem r38855 : OptReplay.Span certDb 38855 38856 :=
  OptReplay.advanceRup certDb 38855 [(21380,394), (231,459), (25190,491), (28597,507), (37976,466), (27416,442), (38363,411), (1124,43), (1242,428), (38854,501), (23355,114), (36138,27), (36137,413), (1236,512)] (by decide +kernel)
private theorem r38856 : OptReplay.Span certDb 38856 38857 :=
  OptReplay.advanceRup certDb 38856 [(23688,279), (35487,512)] (by decide +kernel)
private theorem r38857 : OptReplay.Span certDb 38857 38858 :=
  OptReplay.advanceRup certDb 38857 [(806,217), (802,225), (7427,350), (7431,358), (38856,512)] (by decide +kernel)
private theorem r38858 : OptReplay.Span certDb 38858 38859 :=
  OptReplay.advanceRup certDb 38858 [(786,213), (36480,118), (36449,237), (1252,86), (6480,111), (1261,512)] (by decide +kernel)
private theorem r38859 : OptReplay.Span certDb 38859 38860 :=
  OptReplay.advanceRup certDb 38859 [(792,189), (794,133), (5476,181), (5477,173), (5472,197), (7396,204), (7354,148), (37122,512)] (by decide +kernel)
private theorem r38860 : OptReplay.Span certDb 38860 38861 :=
  OptReplay.advanceRup certDb 38860 [(23658,107), (1096,99), (32747,43), (7307,512)] (by decide +kernel)
private theorem r38861 : OptReplay.Span certDb 38861 38862 :=
  OptReplay.advanceRup certDb 38861 [(38860,115), (7329,82), (38508,3), (25113,99), (7270,512)] (by decide +kernel)
private theorem r38862 : OptReplay.Span certDb 38862 38863 :=
  OptReplay.advanceRup certDb 38862 [(4927,273), (4925,297), (7470,274), (7488,298), (3597,512)] (by decide +kernel)
private theorem r38863 : OptReplay.Span certDb 38863 38864 :=
  OptReplay.advanceRup certDb 38863 [(369,401), (1723,465), (7527,512)] (by decide +kernel)
private theorem r38864 : OptReplay.Span certDb 38864 38865 :=
  OptReplay.advanceRup certDb 38864 [(38363,395), (624,281), (25226,377), (37976,466), (7488,296), (28552,490), (4925,257), (4924,265), (7449,352), (32640,329), (4096,369), (7508,458), (22773,512)] (by decide +kernel)
private theorem r38865 : OptReplay.Span certDb 38865 38866 :=
  OptReplay.advanceRup certDb 38865 [(424,339), (427,299), (25226,377), (624,281), (25212,289), (3561,347), (690,275), (37735,306), (3521,363), (37922,331), (17188,291), (7478,418), (34957,451), (38864,426), (37931,474), (2808,512)] (by decide +kernel)
private theorem r38866 : OptReplay.Span certDb 38866 38867 :=
  OptReplay.advanceRup certDb 38866 [(25226,377), (624,281), (25212,289), (621,321), (34781,283), (7476,410), (38865,323), (7502,450), (27317,426), (34957,419), (7478,290), (35878,307), (3501,371), (21379,304), (32179,347), (25230,336), (4696,353), (22888,512)] (by decide +kernel)
private theorem r38867 : OptReplay.Span certDb 38867 38868 :=
  OptReplay.advanceRup certDb 38867 [(22749,395), (27317,426), (34957,419), (14086,298), (7478,290), (733,267), (23668,274), (711,315), (37880,283), (34858,330), (4066,371), (3557,347), (25230,512)] (by decide +kernel)
private theorem r38868 : OptReplay.Span certDb 38868 38869 :=
  OptReplay.advanceRup certDb 38868 [(7502,322), (27415,467), (25965,339), (21404,274), (3597,299), (3560,347), (14127,370), (486,307), (4044,331), (7491,512)] (by decide +kernel)
private theorem r38869 : OptReplay.Span certDb 38869 38870 :=
  OptReplay.advanceRup certDb 38869 [(25226,377), (624,281), (25212,289), (621,321), (28493,385), (7527,464), (1721,417), (1712,457), (24844,433), (34723,425), (38863,409), (27318,497), (25231,489), (31043,473), (38866,259), (21378,256), (24790,265), (4927,273), (4925,297), (36802,337), (38867,451), (7502,322), (38868,427), (37976,466), (7488,298), (38862,402), (3597,275), (37925,331), (19967,459), (23668,291), (31126,418), (7508,328), (2604,483), (23674,368), (4122,305), (33571,370), (21379,306), (3494,512)] (by decide +kernel)
private theorem r38870 : OptReplay.Span certDb 38870 38871 :=
  OptReplay.advanceRup certDb 38870 [(621,321), (7502,322), (21378,256), (24790,265), (4927,273), (4925,297), (36802,337), (7488,298), (423,339), (3597,275), (21404,512)] (by decide +kernel)
private theorem r38871 : OptReplay.Span certDb 38871 38872 :=
  OptReplay.advanceRup certDb 38871 [(28493,385), (7527,464), (34723,425), (38863,409), (25231,489), (31043,473), (621,321), (38869,506), (21868,467), (23485,451), (22389,458), (22399,402), (38362,427), (7502,322), (38870,258), (427,299), (34781,283), (3561,347), (3521,363), (7488,296), (25229,491), (543,361), (7520,512)] (by decide +kernel)
private theorem r38872 : OptReplay.Span certDb 38872 38873 :=
  OptReplay.advanceRup certDb 38872 [(34781,283), (22399,402), (22389,458), (3561,347), (3521,363), (25229,491), (7520,512)] (by decide +kernel)
private theorem r38873 : OptReplay.Span certDb 38873 38874 :=
  OptReplay.advanceRup certDb 38873 [(38362,427), (23485,451), (21868,467), (427,299), (7488,296), (543,361), (443,377), (38872,323), (7502,320), (34562,257), (26477,305), (4721,353), (21379,306), (7449,280), (31791,275), (5050,337), (21387,512)] (by decide +kernel)
private theorem r38874 : OptReplay.Span certDb 38874 38875 :=
  OptReplay.advanceRup certDb 38874 [(31446,395), (28597,418), (22399,402), (22389,458), (23137,371), (34917,291), (34798,474), (21390,482), (23706,512)] (by decide +kernel)
private theorem r38875 : OptReplay.Span certDb 38875 38876 :=
  OptReplay.advanceRup certDb 38875 [(543,361), (28493,385), (21378,256), (738,265), (5283,273), (7461,368), (4109,353), (34562,321), (21890,281), (18545,305), (661,337), (4925,345), (23485,451), (7502,322), (28597,418), (22399,402), (22389,458), (21868,467), (38863,409), (27318,497), (25231,489), (31043,473), (7527,464), (24844,433), (1712,457), (1721,417), (21379,306), (18457,299), (29858,266), (38874,339), (21404,274), (3560,347), (724,283), (35802,363), (25229,491), (7520,512)] (by decide +kernel)
private theorem r38876 : OptReplay.Span certDb 38876 38877 :=
  OptReplay.advanceRup certDb 38876 [(23485,451), (28493,385), (21378,256), (34562,321), (7502,322), (21868,467), (31043,473), (543,361), (4925,345), (5283,273), (738,265), (661,337), (7461,368), (4109,353), (38875,400), (1724,465), (1694,481), (7510,338), (3537,355), (606,347), (7518,482), (7516,474), (32168,512)] (by decide +kernel)
private theorem r38877 : OptReplay.Span certDb 38877 38878 :=
  OptReplay.advanceRup certDb 38877 [(38362,427), (28597,418), (22399,402), (22389,458), (21868,467), (1724,465), (1752,425), (7488,298), (423,339), (417,363), (7510,336), (5061,281), (4473,361), (23661,345), (7520,490), (31772,475), (23825,411), (7516,346), (7476,282), (32198,512)] (by decide +kernel)
private theorem r38878 : OptReplay.Span certDb 38878 38879 :=
  OptReplay.advanceRup certDb 38878 [(662,273), (5061,281), (4473,361), (18457,307), (21379,304), (19542,353), (22888,512)] (by decide +kernel)
private theorem r38879 : OptReplay.Span certDb 38879 38880 :=
  OptReplay.advanceRup certDb 38879 [(38362,427), (28597,418), (22399,402), (23485,451), (21868,467), (28493,385), (38863,409), (27318,497), (25231,489), (31043,473), (21378,256), (34562,321), (7502,322), (38876,297), (38877,401), (7527,464), (38871,345), (34723,425), (24844,433), (1712,457), (1721,417), (7488,298), (423,339), (3597,275), (37925,331), (417,363), (23668,291), (38878,337), (21404,272), (14115,306), (716,305), (544,361), (4732,353), (3494,371), (7520,490), (21390,482), (2350,512)] (by decide +kernel)
private theorem r38880 : OptReplay.Span certDb 38880 38881 :=
  OptReplay.advanceRup certDb 38880 [(34736,432), (34740,512)] (by decide +kernel)
private theorem r38881 : OptReplay.Span certDb 38881 38882 :=
  OptReplay.advanceRup certDb 38881 [(38880,425), (28493,385), (38863,409), (25231,489), (31043,473), (21868,467), (23485,451), (38362,427), (38879,258), (427,299), (424,339), (7488,296), (543,361), (443,377), (38872,323), (7502,320), (34562,257), (4721,353), (7449,280), (5050,337), (7510,464), (1724,401), (24844,433), (38873,512)] (by decide +kernel)
private theorem r38882 : OptReplay.Span certDb 38882 38883 :=
  OptReplay.advanceRup certDb 38882 [(443,377), (7511,368), (4109,353), (25701,265), (17288,289), (7449,280), (38844,305), (23901,320), (5169,329), (21379,306), (37338,331), (35372,371), (35878,291), (7508,458), (20028,512)] (by decide +kernel)
private theorem r38883 : OptReplay.Span certDb 38883 38884 :=
  OptReplay.advanceRup certDb 38883 [(34781,283), (443,377), (7511,368), (4109,353), (38882,256), (34562,321), (21890,281), (5283,273), (7502,322), (7476,410), (18545,305), (3561,347), (690,275), (37735,306), (3489,371), (38363,395), (17188,291), (7470,402), (21390,482), (32628,512)] (by decide +kernel)
private theorem r38884 : OptReplay.Span certDb 38884 38885 :=
  OptReplay.advanceRup certDb 38884 [(38883,336), (659,305), (5058,273), (656,329), (21379,306), (31791,275), (37338,331), (7470,402), (7508,458), (19967,512)] (by decide +kernel)
private theorem r38885 : OptReplay.Span certDb 38885 38886 :=
  OptReplay.advanceRup certDb 38885 [(38881,507), (37976,466), (27317,451), (28493,385), (38863,409), (27318,497), (7527,464), (38871,345), (1712,457), (1721,417), (38884,512)] (by decide +kernel)
private theorem r38886 : OptReplay.Span certDb 38886 38887 :=
  OptReplay.advanceRup certDb 38886 [(27317,451), (443,377), (543,361), (38881,507), (28493,385), (38863,409), (25231,489), (31043,473), (24480,355), (38885,400), (1694,481), (21421,256), (34562,321), (4925,345), (5283,273), (738,265), (7502,322), (7461,368), (3561,347), (3521,363), (4109,353), (7516,474), (7520,490), (7518,482), (25190,512)] (by decide +kernel)
private theorem r38887 : OptReplay.Span certDb 38887 38888 :=
  OptReplay.advanceRup certDb 38887 [(25190,491), (2591,411), (7520,362), (7476,282), (31771,512)] (by decide +kernel)
private theorem r38888 : OptReplay.Span certDb 38888 38889 :=
  OptReplay.advanceRup certDb 38888 [(27317,451), (38887,475), (7516,346), (25298,339), (32596,283), (14087,402), (7476,410), (28559,512)] (by decide +kernel)
private theorem r38889 : OptReplay.Span certDb 38889 38890 :=
  OptReplay.advanceRup certDb 38889 [(29858,266), (37976,466), (27317,451), (1724,465), (1694,481), (38888,483), (21382,410), (7518,354), (38363,395), (27421,418), (17732,347), (3537,339), (28552,490), (7516,474), (14087,402), (2366,512)] (by decide +kernel)
private theorem r38890 : OptReplay.Span certDb 38890 38891 :=
  OptReplay.advanceRup certDb 38890 [(5238,291), (486,371), (21390,512)] (by decide +kernel)
private theorem r38891 : OptReplay.Span certDb 38891 38892 :=
  OptReplay.advanceRup certDb 38891 [(38890,275), (7470,402), (37733,475), (7516,346), (413,371), (31822,291), (21390,512)] (by decide +kernel)
private theorem r38892 : OptReplay.Span certDb 38892 38893 :=
  OptReplay.advanceRup certDb 38892 [(38881,507), (37976,466), (27317,451), (543,361), (28493,385), (38863,409), (27318,497), (25231,489), (31043,473), (38886,259), (21378,256), (34562,321), (4925,345), (21890,281), (5283,273), (738,265), (7502,322), (7461,368), (4109,353), (18545,305), (21379,306), (29858,266), (38889,401), (7527,464), (1712,457), (1721,417), (38891,482), (38887,475), (7516,346), (607,331), (32596,283), (38552,512)] (by decide +kernel)
private theorem r38893 : OptReplay.Span certDb 38893 38894 :=
  OptReplay.advanceRup certDb 38893 [(28493,385), (24844,465), (19406,441), (34933,512)] (by decide +kernel)
private theorem r38894 : OptReplay.Span certDb 38894 38895 :=
  OptReplay.advanceRup certDb 38894 [(38893,433), (38881,507), (28493,385), (38863,409), (443,377), (7527,400), (1694,481), (21421,256), (34562,321), (21890,281), (543,361), (5283,273), (738,265), (7461,368), (18545,305), (21379,306), (4109,353), (4925,345), (25231,489), (31043,473), (27317,451), (37976,466), (38892,298), (38886,259), (7502,322), (3597,275), (37925,331), (30253,266), (23638,355), (38888,483), (7518,512)] (by decide +kernel)
private theorem r38895 : OptReplay.Span certDb 38895 38896 :=
  OptReplay.advanceRup certDb 38895 [(443,377), (38881,507), (28493,385), (38863,409), (27318,497), (31043,473), (7527,400), (1694,481), (21421,256), (661,337), (38894,426), (27415,467), (7510,338), (19547,512)] (by decide +kernel)
private theorem r38896 : OptReplay.Span certDb 38896 38897 :=
  OptReplay.advanceRup certDb 38896 [(38867,451), (38868,512)] (by decide +kernel)
private theorem r38897 : OptReplay.Span certDb 38897 38898 :=
  OptReplay.advanceRup certDb 38897 [(443,377), (543,361), (34562,321), (21890,281), (737,289), (5283,273), (738,265), (661,337), (7461,368), (18545,305), (21379,306), (38896,258), (34781,283), (37338,331), (35878,291), (7476,410), (38552,474), (7478,418), (2808,512)] (by decide +kernel)
private theorem r38898 : OptReplay.Span certDb 38898 38899 :=
  OptReplay.advanceRup certDb 38898 [(27415,467), (443,377), (543,361), (7511,368), (37184,363), (4109,353), (17288,289), (7520,490), (25701,265), (28426,419), (38844,305), (7478,290), (21379,306), (35878,512)] (by decide +kernel)
private theorem r38899 : OptReplay.Span certDb 38899 38900 :=
  OptReplay.advanceRup certDb 38899 [(543,361), (27415,467), (38897,257), (21378,258), (38898,336), (659,305), (5058,273), (656,329), (21379,306), (24377,368), (37338,331), (35878,291), (18171,289), (7508,458), (7478,418), (18475,475), (32182,512)] (by decide +kernel)
private theorem r38900 : OptReplay.Span certDb 38900 38901 :=
  OptReplay.advanceRup certDb 38900 [(38881,507), (38893,433), (38880,425), (28493,385), (38863,409), (27318,497), (25231,489), (31043,473), (543,361), (38895,464), (1724,401), (1712,457), (1721,417), (38871,345), (38899,427), (27317,451), (38892,298), (38886,259), (21378,256), (34562,321), (21890,281), (737,289), (5283,273), (738,265), (7502,322), (7461,368), (3597,275), (18545,305), (23668,291), (21379,306), (7478,418), (18457,512)] (by decide +kernel)
private theorem r38901 : OptReplay.Span certDb 38901 38902 :=
  OptReplay.advanceRup certDb 38901 [(23668,291), (427,259), (3494,371), (30253,266), (4883,347), (7516,474), (37733,403), (103,499), (34747,459), (2590,483), (7470,272), (7522,368), (7508,328), (34251,512)] (by decide +kernel)
private theorem r38902 : OptReplay.Span certDb 38902 38903 :=
  OptReplay.advanceRup certDb 38902 [(3597,275), (21379,304), (29086,355), (716,273), (24283,347), (7470,402), (7516,474), (37733,512)] (by decide +kernel)
private theorem r38903 : OptReplay.Span certDb 38903 38904 :=
  OptReplay.advanceRup certDb 38903 [(27317,451), (37976,466), (7488,298), (423,339), (427,259), (21378,256), (34562,321), (7502,322), (3597,275), (37925,331), (23668,291), (38902,306), (3494,371), (23638,355), (38901,419), (22781,283), (7478,288), (27421,411), (5285,281), (7476,512)] (by decide +kernel)
private theorem r38904 : OptReplay.Span certDb 38904 38905 :=
  OptReplay.advanceRup certDb 38904 [(427,259), (671,331), (3494,371), (723,291), (30253,266), (7478,288), (4883,347), (3729,377), (5285,281), (14127,336), (38043,512)] (by decide +kernel)
private theorem r38905 : OptReplay.Span certDb 38905 38906 :=
  OptReplay.advanceRup certDb 38905 [(19547,339), (21390,482), (14127,346), (28486,451), (3560,275), (21404,512)] (by decide +kernel)
private theorem r38906 : OptReplay.Span certDb 38906 38907 :=
  OptReplay.advanceRup certDb 38906 [(486,275), (23113,283), (477,363), (7470,402), (7476,410), (7520,490), (2393,512)] (by decide +kernel)
private theorem r38907 : OptReplay.Span certDb 38907 38908 :=
  OptReplay.advanceRup certDb 38907 [(34562,321), (27415,467), (714,305), (3729,377), (5285,281), (5287,273), (27377,353), (36526,361), (38043,337), (38906,371), (14127,346), (38905,290), (31822,512)] (by decide +kernel)
private theorem r38908 : OptReplay.Span certDb 38908 38909 :=
  OptReplay.advanceRup certDb 38908 [(34562,321), (7476,410), (19392,491), (38363,395), (7520,360), (14086,264), (4473,337), (31813,512)] (by decide +kernel)
private theorem r38909 : OptReplay.Span certDb 38909 38910 :=
  OptReplay.advanceRup certDb 38909 [(27415,467), (38904,299), (30253,266), (26663,322), (38907,289), (7478,290), (5237,283), (3487,371), (38040,363), (31822,347), (7516,474), (38908,280), (444,377), (5061,337), (14127,512)] (by decide +kernel)
private theorem r38910 : OptReplay.Span certDb 38910 38911 :=
  OptReplay.advanceRup certDb 38910 [(34562,321), (35372,371), (35878,291), (7478,288), (714,305), (3729,377), (5285,281), (27377,353), (21390,482), (38043,337), (28486,451), (14127,346), (7502,322), (3561,512)] (by decide +kernel)
private theorem r38911 : OptReplay.Span certDb 38911 38912 :=
  OptReplay.advanceRup certDb 38911 [(27415,467), (38910,259), (38904,299), (27312,322), (38907,512)] (by decide +kernel)
private theorem r38912 : OptReplay.Span certDb 38912 38913 :=
  OptReplay.advanceRup certDb 38912 [(27415,467), (38910,259), (38904,299), (34562,321), (714,305), (5285,281), (36526,361), (38911,267), (29858,323), (7450,290), (7502,450), (34937,499), (27344,512)] (by decide +kernel)
private theorem r38913 : OptReplay.Span certDb 38913 38914 :=
  OptReplay.advanceRup certDb 38913 [(34562,321), (27415,467), (38904,299), (38910,259), (38909,330), (672,283), (38912,289), (7478,290), (38040,363), (31822,347), (32338,274), (7516,474), (5238,323), (38908,280), (7502,450), (444,377), (754,265), (5061,337), (38867,512)] (by decide +kernel)
private theorem r38914 : OptReplay.Span certDb 38914 38915 :=
  OptReplay.advanceRup certDb 38914 [(5237,283), (31812,371), (38040,363), (7476,280), (7522,368), (7520,360), (582,353), (34667,328), (38613,512)] (by decide +kernel)
private theorem r38915 : OptReplay.Span certDb 38915 38916 :=
  OptReplay.advanceRup certDb 38915 [(34562,321), (7502,322), (444,377), (715,305), (753,273), (5061,337), (582,353), (19547,339), (38905,370), (21404,274), (486,512)] (by decide +kernel)
private theorem r38916 : OptReplay.Span certDb 38916 38917 :=
  OptReplay.advanceRup certDb 38916 [(34562,321), (7502,322), (27415,467), (38915,281), (7476,282), (672,331), (31771,363), (7508,328), (7520,360), (36390,265), (434,377), (4473,337), (544,273), (38896,288), (23617,512)] (by decide +kernel)
private theorem r38917 : OptReplay.Span certDb 38917 38918 :=
  OptReplay.advanceRup certDb 38917 [(34562,321), (38903,426), (27415,467), (38913,418), (34957,451), (25963,459), (28426,491), (35353,499), (38359,402), (3211,411), (7502,322), (38914,291), (38916,258), (34781,283), (37338,331), (3521,363), (7476,280), (7508,328), (7520,360), (715,305), (36564,512)] (by decide +kernel)
private theorem r38918 : OptReplay.Span certDb 38918 38919 :=
  OptReplay.advanceRup certDb 38918 [(38903,426), (34562,321), (38917,307), (21379,304), (35985,377), (715,281), (714,289), (716,273), (34693,361), (19542,353), (5280,265), (22888,337), (38896,258), (34781,283), (38053,363), (32179,347), (7476,410), (7520,490), (7516,474), (2365,512)] (by decide +kernel)
private theorem r38919 : OptReplay.Span certDb 38919 38920 :=
  OptReplay.advanceRup certDb 38919 [(34781,283), (21379,304), (38053,363), (32179,347), (715,281), (34693,361), (7520,490), (7516,474), (7476,410), (2365,512)] (by decide +kernel)
private theorem r38920 : OptReplay.Span certDb 38920 38921 :=
  OptReplay.advanceRup certDb 38920 [(28426,419), (2348,483), (2393,403), (7478,288), (33984,273), (7470,512)] (by decide +kernel)
private theorem r38921 : OptReplay.Span certDb 38921 38922 :=
  OptReplay.advanceRup certDb 38921 [(7470,402), (3061,459), (3211,419), (7508,328), (7478,288), (33575,321), (31926,337), (7448,512)] (by decide +kernel)
private theorem r38922 : OptReplay.Span certDb 38922 38923 :=
  OptReplay.advanceRup certDb 38922 [(27415,467), (38920,491), (38921,272), (544,361), (692,321), (7520,362), (37184,336), (3521,323), (5059,289), (7502,450), (7478,418), (34957,512)] (by decide +kernel)
private theorem r38923 : OptReplay.Span certDb 38923 38924 :=
  OptReplay.advanceRup certDb 38923 [(544,361), (692,321), (23595,353), (37259,329), (7503,512)] (by decide +kernel)
private theorem r38924 : OptReplay.Span certDb 38924 38925 :=
  OptReplay.advanceRup certDb 38924 [(7448,336), (37259,329), (24377,368), (34667,352), (32183,264), (4163,512)] (by decide +kernel)
private theorem r38925 : OptReplay.Span certDb 38925 38926 :=
  OptReplay.advanceRup certDb 38925 [(38900,297), (38881,507), (38893,433), (38880,425), (28493,385), (38863,409), (27318,497), (25231,489), (31043,473), (1724,401), (1712,457), (1721,417), (38871,345), (38903,426), (38918,257), (21378,258), (34781,283), (38919,306), (31791,275), (37338,331), (35372,371), (35878,291), (38922,411), (7476,280), (715,305), (38923,273), (38924,320), (33575,329), (5050,337), (7489,512)] (by decide +kernel)
private theorem r38926 : OptReplay.Span certDb 38926 38927 :=
  OptReplay.advanceRup certDb 38926 [(7510,338), (19547,512)] (by decide +kernel)
private theorem r38927 : OptReplay.Span certDb 38927 38928 :=
  OptReplay.advanceRup certDb 38927 [(444,377), (715,305), (21421,256), (21379,306), (5061,337), (38926,466), (27415,427), (7488,298), (417,363), (707,315), (14116,512)] (by decide +kernel)
private theorem r38928 : OptReplay.Span certDb 38928 38929 :=
  OptReplay.advanceRup certDb 38928 [(610,347), (32436,512)] (by decide +kernel)
private theorem r38929 : OptReplay.Span certDb 38929 38930 :=
  OptReplay.advanceRup certDb 38929 [(34562,321), (27317,451), (37976,466), (7488,298), (7502,322), (423,339), (427,259), (417,363), (3597,275), (38928,315), (14116,376), (38759,368), (434,361), (34914,353), (35985,305), (3638,273), (7520,490), (21379,306), (14087,402), (23638,355), (2340,483), (7518,512)] (by decide +kernel)
private theorem r38930 : OptReplay.Span certDb 38930 38931 :=
  OptReplay.advanceRup certDb 38930 [(27415,467), (434,361), (25226,345), (26552,337), (35985,305), (7510,338), (21379,306), (424,259), (25298,347), (34917,291), (29295,283), (25297,266), (7516,474), (7476,410), (3515,363), (2365,491), (7520,512)] (by decide +kernel)
private theorem r38931 : OptReplay.Span certDb 38931 38932 :=
  OptReplay.advanceRup certDb 38931 [(424,259), (25298,347), (34917,291), (29295,283), (7516,474), (7476,410), (2365,512)] (by decide +kernel)
private theorem r38932 : OptReplay.Span certDb 38932 38933 :=
  OptReplay.advanceRup certDb 38932 [(28426,419), (38043,289), (19392,291), (2365,411), (2362,451), (27828,499), (7476,282), (7502,322), (418,355), (30236,266), (23703,371), (7522,368), (21409,352), (4103,512)] (by decide +kernel)
private theorem r38933 : OptReplay.Span certDb 38933 38934 :=
  OptReplay.advanceRup certDb 38933 [(4473,361), (23661,345), (38931,339), (27415,467), (23233,459), (34562,321), (38932,475), (7571,498), (7516,346), (99,483), (38388,355), (24283,299), (7518,352), (21391,328), (4103,369), (23674,512)] (by decide +kernel)
private theorem r38934 : OptReplay.Span certDb 38934 38935 :=
  OptReplay.advanceRup certDb 38934 [(37446,328), (23305,368), (497,512)] (by decide +kernel)
private theorem r38935 : OptReplay.Span certDb 38935 38936 :=
  OptReplay.advanceRup certDb 38935 [(38388,355), (3507,323), (7518,482), (7502,450), (28486,512)] (by decide +kernel)
private theorem r38936 : OptReplay.Span certDb 38936 38937 :=
  OptReplay.advanceRup certDb 38936 [(38040,291), (417,299), (38043,289), (4103,353), (36609,265), (38935,347), (23631,259), (28379,266), (24264,355), (34760,283), (7518,482), (7476,410), (2620,419), (38363,395), (14086,512)] (by decide +kernel)
private theorem r38937 : OptReplay.Span certDb 38937 38938 :=
  OptReplay.advanceRup certDb 38937 [(35802,275), (7516,474), (28651,371), (28379,266), (7522,498), (22750,458), (2015,512)] (by decide +kernel)
private theorem r38938 : OptReplay.Span certDb 38938 38939 :=
  OptReplay.advanceRup certDb 38938 [(38927,281), (34562,321), (38929,426), (27415,467), (38930,377), (38926,336), (4473,361), (23661,345), (38043,289), (38934,305), (21379,306), (38933,491), (7520,362), (416,315), (417,299), (38936,369), (23674,329), (7479,352), (38937,346), (25298,339), (3507,323), (20057,512)] (by decide +kernel)
private theorem r38939 : OptReplay.Span certDb 38939 38940 :=
  OptReplay.advanceRup certDb 38939 [(27415,467), (7510,336), (37913,329), (2015,459), (1998,483), (21391,304), (38846,352), (3676,512)] (by decide +kernel)
private theorem r38940 : OptReplay.Span certDb 38940 38941 :=
  OptReplay.advanceRup certDb 38940 [(38893,433), (38880,425), (28493,385), (38863,409), (27318,497), (25231,489), (31043,473), (38881,507), (38900,297), (38925,465), (7527,400), (1694,481), (1741,441), (38927,281), (38938,257), (21378,258), (21421,376), (427,299), (34781,283), (424,339), (25226,345), (7488,426), (7476,410), (27415,467), (38919,306), (7510,336), (35372,371), (37913,329), (31122,369), (7522,498), (7462,264), (35353,419), (3728,289), (38939,475), (7516,346), (3561,323), (35064,267), (14108,314), (24281,512)] (by decide +kernel)
private theorem r38941 : OptReplay.Span certDb 38941 38942 :=
  OptReplay.advanceRup certDb 38941 [(22888,352), (3676,512)] (by decide +kernel)
private theorem r38942 : OptReplay.Span certDb 38942 38943 :=
  OptReplay.advanceRup certDb 38942 [(36527,429), (23222,18), (6916,91), (19885,107), (38396,468), (23190,509), (1254,476), (1260,492), (24597,512)] (by decide +kernel)
private theorem r38943 : OptReplay.Span certDb 38943 38944 :=
  OptReplay.advanceRup certDb 38943 [(20453,79), (18449,15), (7324,334), (7278,270), (587,512)] (by decide +kernel)
private theorem r38944 : OptReplay.Span certDb 38944 38945 :=
  OptReplay.advanceRup certDb 38944 [(32530,95), (33606,55), (20453,63), (32492,70), (38077,126), (6553,119), (38251,512)] (by decide +kernel)
private theorem r38945 : OptReplay.Span certDb 38945 38946 :=
  OptReplay.advanceRup certDb 38945 [(1128,71), (37792,31), (7319,326), (7291,286), (37334,343), (7328,86), (35947,94), (1145,512)] (by decide +kernel)
private theorem r38946 : OptReplay.Span certDb 38946 38947 :=
  OptReplay.advanceRup certDb 38946 [(36811,213), (931,221), (5438,253), (38815,245), (7424,512)] (by decide +kernel)
private theorem r38947 : OptReplay.Span certDb 38947 38948 :=
  OptReplay.advanceRup certDb 38947 [(665,303), (507,367), (7497,512)] (by decide +kernel)
private theorem r38948 : OptReplay.Span certDb 38948 38949 :=
  OptReplay.advanceRup certDb 38948 [(1145,95), (35813,23), (1168,55), (33537,31), (24260,512)] (by decide +kernel)
private theorem r38949 : OptReplay.Span certDb 38949 38950 :=
  OptReplay.advanceRup certDb 38949 [(7280,90), (1163,59), (25633,115), (26583,99), (35791,123), (25331,19), (7270,2), (38690,512)] (by decide +kernel)
private theorem r38950 : OptReplay.Span certDb 38950 38951 :=
  OptReplay.advanceRup certDb 38950 [(28597,507), (1260,492), (34305,509), (37534,413), (1236,410), (27421,467), (7571,498), (34084,443), (22474,428), (35385,437), (24503,501), (35384,461), (36403,512)] (by decide +kernel)
private theorem r38951 : OptReplay.Span certDb 38951 38952 :=
  OptReplay.advanceRup certDb 38951 [(38949,10), (1165,91), (1254,476), (6440,123), (37780,3), (7270,98), (26565,19), (1141,51), (7287,58), (1096,115), (38742,445), (23571,43), (19885,107), (28439,67), (28597,507), (38950,490), (37270,459), (1248,460), (34340,501), (35907,413), (25407,485), (31569,429), (1263,498), (21303,492), (35063,404), (35182,389), (25424,421), (25653,512)] (by decide +kernel)
private theorem r38952 : OptReplay.Span certDb 38952 38953 :=
  OptReplay.advanceRup certDb 38952 [(38949,10), (6440,123), (37780,3), (7270,98), (1165,91), (26565,19), (1141,51), (7287,58), (1096,115), (38742,445), (23571,43), (19885,107), (28439,67), (38951,418), (34957,451), (37931,427), (1242,428), (21565,461), (1248,458), (34960,499), (24244,500), (34492,491), (34490,512)] (by decide +kernel)
private theorem r38953 : OptReplay.Span certDb 38953 38954 :=
  OptReplay.advanceRup certDb 38953 [(37703,451), (7270,98), (26565,19), (7287,58), (234,443), (38358,499), (1263,500), (34492,491), (21554,428), (34490,426), (21565,461), (38362,507), (25963,459), (1248,512)] (by decide +kernel)
private theorem r38954 : OptReplay.Span certDb 38954 38955 :=
  OptReplay.advanceRup certDb 38954 [(358,385), (125,401), (27311,512)] (by decide +kernel)
private theorem r38955 : OptReplay.Span certDb 38955 38956 :=
  OptReplay.advanceRup certDb 38955 [(27344,451), (21381,402), (28597,507), (37976,426), (3061,459), (7571,474), (34808,477), (34818,461), (1248,74), (21384,482), (87,397), (32654,437), (7543,412), (34836,421), (1888,389), (24325,469), (27863,83), (1251,512)] (by decide +kernel)
private theorem r38956 : OptReplay.Span certDb 38956 38957 :=
  OptReplay.advanceRup certDb 38956 [(7555,452), (34462,429), (26104,509), (27527,512)] (by decide +kernel)
private theorem r38957 : OptReplay.Span certDb 38957 38958 :=
  OptReplay.advanceRup certDb 38957 [(532,299), (22782,512)] (by decide +kernel)
private theorem r38958 : OptReplay.Span certDb 38958 38959 :=
  OptReplay.advanceRup certDb 38958 [(35076,123), (27405,27), (38415,11), (38061,99), (7270,512)] (by decide +kernel)
private theorem r38959 : OptReplay.Span certDb 38959 38960 :=
  OptReplay.advanceRup certDb 38959 [(7270,122), (7297,114), (26333,512)] (by decide +kernel)
private theorem r38960 : OptReplay.Span certDb 38960 38961 :=
  OptReplay.advanceRup certDb 38960 [(34481,361), (27489,257), (7520,488), (21387,400), (22894,512)] (by decide +kernel)
private theorem r38961 : OptReplay.Span certDb 38961 38962 :=
  OptReplay.advanceRup certDb 38961 [(7502,320), (38960,377), (7524,504), (31806,392), (38893,433), (1724,401), (21379,304), (21387,256), (25755,265), (27315,512)] (by decide +kernel)
private theorem r38962 : OptReplay.Span certDb 38962 38963 :=
  OptReplay.advanceRup certDb 38962 [(7476,280), (38961,448), (33470,392), (277,401), (2432,489), (7520,360), (25627,377), (7524,504), (1676,481), (21388,256), (754,265), (14095,368), (38613,329), (4091,297), (4167,305), (7489,512)] (by decide +kernel)
private theorem r38963 : OptReplay.Span certDb 38963 38964 :=
  OptReplay.advanceRup certDb 38963 [(38955,493), (26569,107), (1260,512)] (by decide +kernel)
private theorem r38964 : OptReplay.Span certDb 38964 38965 :=
  OptReplay.advanceRup certDb 38964 [(1260,106), (1065,123), (6819,35), (1239,420), (24819,508), (31436,405), (35350,445), (20273,512)] (by decide +kernel)
private theorem r38965 : OptReplay.Span certDb 38965 38966 :=
  OptReplay.advanceRup certDb 38965 [(7520,360), (24167,264), (35131,512)] (by decide +kernel)
private theorem r38966 : OptReplay.Span certDb 38966 38967 :=
  OptReplay.advanceRup certDb 38966 [(754,281), (491,369), (25752,305), (34674,512)] (by decide +kernel)
private theorem r38967 : OptReplay.Span certDb 38967 38968 :=
  OptReplay.advanceRup certDb 38967 [(512,303), (593,287), (22181,512)] (by decide +kernel)
private theorem r38968 : OptReplay.Span certDb 38968 38969 :=
  OptReplay.advanceRup certDb 38968 [(34743,127), (34739,512)] (by decide +kernel)
private theorem r38969 : OptReplay.Span certDb 38969 38970 :=
  OptReplay.advanceRup certDb 38969 [(31812,307), (38533,512)] (by decide +kernel)
private theorem r38970 : OptReplay.Span certDb 38970 38971 :=
  OptReplay.advanceRup certDb 38970 [(6915,91), (6399,123), (38064,51), (7333,350), (7345,382), (7312,310), (3294,512)] (by decide +kernel)
private theorem r38971 : OptReplay.Span certDb 38971 38972 :=
  OptReplay.advanceRup certDb 38971 [(507,271), (27535,303), (7278,10), (31036,91), (6942,99), (7333,350), (7336,358), (586,287), (4512,263), (22181,512)] (by decide +kernel)
private theorem r38972 : OptReplay.Span certDb 38972 38973 :=
  OptReplay.advanceRup certDb 38972 [(32388,326), (32517,512)] (by decide +kernel)
private theorem r38973 : OptReplay.Span certDb 38973 38974 :=
  OptReplay.advanceRup certDb 38973 [(6556,23), (4242,319), (4222,343), (7315,62), (19460,359), (1057,127), (38710,71), (7336,98), (25113,83), (6943,3), (13939,262), (3261,383), (32509,350), (32420,327), (7345,122), (7319,66), (6404,512)] (by decide +kernel)
private theorem r38974 : OptReplay.Span certDb 38974 38975 :=
  OptReplay.advanceRup certDb 38974 [(512,303), (38973,311), (7312,50), (7496,342), (7037,91), (34710,263), (7333,350), (38967,512)] (by decide +kernel)
private theorem r38975 : OptReplay.Span certDb 38975 38976 :=
  OptReplay.advanceRup certDb 38975 [(38971,335), (38974,271), (7278,10), (7178,67), (31036,91), (6942,99), (25387,51), (7333,350), (7336,358), (7312,310), (4516,319), (504,327), (7315,62), (7319,70), (38710,512)] (by decide +kernel)
private theorem r38976 : OptReplay.Span certDb 38976 38977 :=
  OptReplay.advanceRup certDb 38976 [(743,279), (3254,311), (38472,512)] (by decide +kernel)
private theorem r38977 : OptReplay.Span certDb 38977 38978 :=
  OptReplay.advanceRup certDb 38977 [(6556,23), (36984,39), (20166,512)] (by decide +kernel)
private theorem r38978 : OptReplay.Span certDb 38978 38979 :=
  OptReplay.advanceRup certDb 38978 [(507,335), (7333,90), (24506,263), (37136,359), (38976,287), (32381,295), (7336,98), (13956,26), (13967,114), (6618,67), (20120,512)] (by decide +kernel)
private theorem r38979 : OptReplay.Span certDb 38979 38980 :=
  OptReplay.advanceRup certDb 38979 [(24506,263), (37136,359), (38978,34), (7336,98), (38686,106), (19885,512)] (by decide +kernel)
private theorem r38980 : OptReplay.Span certDb 38980 38981 :=
  OptReplay.advanceRup certDb 38980 [(507,335), (32515,358), (4185,287), (4184,295), (13956,26), (13967,114), (20120,512)] (by decide +kernel)
private theorem r38981 : OptReplay.Span certDb 38981 38982 :=
  OptReplay.advanceRup certDb 38981 [(36984,22), (23788,512)] (by decide +kernel)
private theorem r38982 : OptReplay.Span certDb 38982 38983 :=
  OptReplay.advanceRup certDb 38982 [(31072,370), (20051,512)] (by decide +kernel)
private theorem r38983 : OptReplay.Span certDb 38983 38984 :=
  OptReplay.advanceRup certDb 38983 [(6806,107), (7047,67), (7064,35), (1260,492), (20120,115), (1239,420), (23355,500), (27328,445), (1878,453), (21917,512)] (by decide +kernel)
private theorem r38984 : OptReplay.Span certDb 38984 38985 :=
  OptReplay.advanceRup certDb 38984 [(38686,106), (6805,512)] (by decide +kernel)
private theorem r38985 : OptReplay.Span certDb 38985 38986 :=
  OptReplay.advanceRup certDb 38985 [(37983,39), (37511,71), (6285,95), (7300,512)] (by decide +kernel)
private theorem r38986 : OptReplay.Span certDb 38986 38987 :=
  OptReplay.advanceRup certDb 38986 [(5637,245), (867,229), (5855,173), (1264,246), (1258,230), (1243,174), (5586,512)] (by decide +kernel)
private theorem r38987 : OptReplay.Span certDb 38987 38988 :=
  OptReplay.advanceRup certDb 38987 [(1255,222), (7426,216), (922,167), (943,161), (7381,512)] (by decide +kernel)
private theorem r38988 : OptReplay.Span certDb 38988 38989 :=
  OptReplay.advanceRup certDb 38988 [(38780,239), (38779,237), (1261,512)] (by decide +kernel)
private theorem r38989 : OptReplay.Span certDb 38989 38990 :=
  OptReplay.advanceRup certDb 38989 [(19248,231), (5830,229), (1258,512)] (by decide +kernel)
private theorem r38990 : OptReplay.Span certDb 38990 38991 :=
  OptReplay.advanceRup certDb 38990 [(931,197), (934,157), (1237,158), (38989,237), (1261,238), (8901,230), (32980,247), (33228,245), (1264,512)] (by decide +kernel)
private theorem r38991 : OptReplay.Span certDb 38991 38992 :=
  OptReplay.advanceRup certDb 38991 [(37869,461), (1248,512)] (by decide +kernel)
private theorem r38992 : OptReplay.Span certDb 38992 38993 :=
  OptReplay.advanceRup certDb 38992 [(1254,476), (23675,99), (1242,426), (17182,444), (27415,467), (38362,507), (23624,405), (7571,498), (1233,402), (2045,459), (38991,512)] (by decide +kernel)
private theorem r38993 : OptReplay.Span certDb 38993 38994 :=
  OptReplay.advanceRup certDb 38993 [(1248,460), (34340,501), (34368,442), (260,469), (31654,512)] (by decide +kernel)
private theorem r38994 : OptReplay.Span certDb 38994 38995 :=
  OptReplay.advanceRup certDb 38994 [(26533,501), (35769,444), (20104,512)] (by decide +kernel)
private theorem r38995 : OptReplay.Span certDb 38995 38996 :=
  OptReplay.advanceRup certDb 38995 [(38994,461), (1263,498), (35769,444), (24511,404), (34960,419), (23509,403), (24647,491), (18197,512)] (by decide +kernel)
private theorem r38996 : OptReplay.Span certDb 38996 38997 :=
  OptReplay.advanceRup certDb 38996 [(7298,34), (23675,99), (7320,106), (6380,51), (26333,115), (38668,19), (38660,3), (7269,82), (1072,43), (6440,11), (1254,476), (38992,428), (38993,458), (38994,461), (38995,500), (23644,445), (1245,442), (17164,427), (34084,499), (36722,450), (27317,512)] (by decide +kernel)
private theorem r38997 : OptReplay.Span certDb 38997 38998 :=
  OptReplay.advanceRup certDb 38997 [(38993,458), (38994,461), (26809,443), (38995,500), (1245,444), (23644,512)] (by decide +kernel)
private theorem r38998 : OptReplay.Span certDb 38998 38999 :=
  OptReplay.advanceRup certDb 38998 [(1248,458), (23644,501), (2015,499), (1263,512)] (by decide +kernel)
private theorem r38999 : OptReplay.Span certDb 38999 39000 :=
  OptReplay.advanceRup certDb 38999 [(7298,34), (7320,106), (38668,19), (38997,429), (1242,426), (17182,444), (23624,405), (224,413), (38998,460), (20104,500), (34340,458), (24441,397), (22660,419), (27328,493), (17154,512)] (by decide +kernel)
private theorem r39000 : OptReplay.Span certDb 39000 39001 :=
  OptReplay.advanceRup certDb 39000 [(38362,507), (26809,443), (25963,419), (2015,499), (37820,512)] (by decide +kernel)
private theorem r39001 : OptReplay.Span certDb 39001 39002 :=
  OptReplay.advanceRup certDb 39001 [(27415,467), (232,451), (34250,491), (26811,402), (23043,396), (7567,482), (1957,437), (1901,485), (24614,512)] (by decide +kernel)
private theorem r39002 : OptReplay.Span certDb 39002 39003 :=
  OptReplay.advanceRup certDb 39002 [(1242,426), (39000,459), (38362,507), (27415,467), (39001,443), (37821,418), (2808,411), (38359,402), (28426,491), (21382,482), (8880,396), (1957,437), (1412,509), (32734,512)] (by decide +kernel)
private theorem r39003 : OptReplay.Span certDb 39003 39004 :=
  OptReplay.advanceRup certDb 39003 [(1242,426), (39000,459), (39002,445), (34370,498), (28628,512)] (by decide +kernel)
private theorem r39004 : OptReplay.Span certDb 39004 39005 :=
  OptReplay.advanceRup certDb 39004 [(39003,501), (1263,498), (34368,442), (34084,512)] (by decide +kernel)
private theorem r39005 : OptReplay.Span certDb 39005 39006 :=
  OptReplay.advanceRup certDb 39005 [(23675,99), (7298,34), (7320,106), (38668,19), (38660,3), (7269,82), (6440,11), (1072,43), (26333,115), (6380,51), (38996,474), (38999,477), (1242,426), (39004,461), (1248,458), (26809,443), (31772,491), (2015,499), (1245,444), (1263,500), (32731,508), (37765,396), (1412,512)] (by decide +kernel)
private theorem r39006 : OptReplay.Span certDb 39006 39007 :=
  OptReplay.advanceRup certDb 39006 [(1248,458), (37179,402), (26809,443), (2016,499), (1245,444), (1263,500), (33999,418), (22659,512)] (by decide +kernel)
private theorem r39007 : OptReplay.Span certDb 39007 39008 :=
  OptReplay.advanceRup certDb 39007 [(7298,34), (23675,99), (7320,106), (38668,19), (38660,3), (7269,82), (6440,11), (1072,43), (26333,115), (6380,51), (38996,474), (38999,477), (39005,428), (39006,460), (28038,509), (260,469), (37379,437), (36433,397), (7572,500), (23043,443), (26194,493), (1245,444), (17156,452), (25282,388), (3115,512)] (by decide +kernel)
private theorem r39008 : OptReplay.Span certDb 39008 39009 :=
  OptReplay.advanceRup certDb 39008 [(7336,358), (4559,263), (3281,383), (13940,512)] (by decide +kernel)
private theorem r39009 : OptReplay.Span certDb 39009 39010 :=
  OptReplay.advanceRup certDb 39009 [(7460,264), (14098,328), (31223,512)] (by decide +kernel)
private theorem r39010 : OptReplay.Span certDb 39010 39011 :=
  OptReplay.advanceRup certDb 39010 [(7476,408), (1723,465), (1753,417), (1667,489), (7510,336), (7520,360), (497,369), (34693,344), (32055,264), (29560,512)] (by decide +kernel)
private theorem r39011 : OptReplay.Span certDb 39011 39012 :=
  OptReplay.advanceRup certDb 39011 [(715,313), (7524,504), (5052,321), (5065,257), (31798,409), (22360,417), (21388,480), (14110,472), (1674,512)] (by decide +kernel)
private theorem r39012 : OptReplay.Span certDb 39012 39013 :=
  OptReplay.advanceRup certDb 39012 [(7524,504), (39010,280), (715,313), (39011,337), (7510,464), (25755,265), (1654,489), (31800,320), (7520,360), (27315,257), (26478,512)] (by decide +kernel)
private theorem r39013 : OptReplay.Span certDb 39013 39014 :=
  OptReplay.advanceRup certDb 39013 [(715,313), (5052,321), (7480,512)] (by decide +kernel)
private theorem r39014 : OptReplay.Span certDb 39014 39015 :=
  OptReplay.advanceRup certDb 39014 [(2427,425), (31211,505), (14118,512)] (by decide +kernel)
private theorem r39015 : OptReplay.Span certDb 39015 39016 :=
  OptReplay.advanceRup certDb 39015 [(36555,361), (39014,473), (39009,392), (1667,505), (168,425), (14118,512)] (by decide +kernel)
private theorem r39016 : OptReplay.Span certDb 39016 39017 :=
  OptReplay.advanceRup certDb 39016 [(1246,188), (934,157), (1237,158), (931,197), (7288,22), (7300,38), (36784,87), (22849,175), (29578,223), (29542,199), (1243,172), (7389,166), (1004,181), (33253,151), (8886,512)] (by decide +kernel)
private theorem r39017 : OptReplay.Span certDb 39017 39018 :=
  OptReplay.advanceRup certDb 39017 [(782,253), (871,197), (874,149), (7442,248), (7408,192), (7369,144), (5533,512)] (by decide +kernel)
private theorem r39018 : OptReplay.Span certDb 39018 39019 :=
  OptReplay.advanceRup certDb 39018 [(5850,213), (32454,215), (1252,512)] (by decide +kernel)
private theorem r39019 : OptReplay.Span certDb 39019 39020 :=
  OptReplay.advanceRup certDb 39019 [(950,207), (5616,247), (6112,159), (1264,244), (1237,156), (33626,512)] (by decide +kernel)
private theorem r39020 : OptReplay.Span certDb 39020 39021 :=
  OptReplay.advanceRup certDb 39020 [(1255,222), (37191,215), (37182,239), (923,159), (1252,212), (1261,236), (38811,175), (1243,172), (875,141), (5644,245), (8882,206), (8883,150), (6038,512)] (by decide +kernel)
private theorem r39021 : OptReplay.Span certDb 39021 39022 :=
  OptReplay.advanceRup certDb 39021 [(37182,239), (5606,175), (1261,236), (1243,172), (39018,512)] (by decide +kernel)
private theorem r39022 : OptReplay.Span certDb 39022 39023 :=
  OptReplay.advanceRup certDb 39022 [(927,197), (39018,173), (5849,189), (1243,174), (8898,166), (1002,512)] (by decide +kernel)
private theorem r39023 : OptReplay.Span certDb 39023 39024 :=
  OptReplay.advanceRup certDb 39023 [(927,197), (832,245), (926,205), (1264,246), (39021,223), (39022,237), (1261,238), (7413,228), (22859,512)] (by decide +kernel)
private theorem r39024 : OptReplay.Span certDb 39024 39025 :=
  OptReplay.advanceRup certDb 39024 [(35384,500), (26194,512)] (by decide +kernel)
private theorem r39025 : OptReplay.Span certDb 39025 39026 :=
  OptReplay.advanceRup certDb 39025 [(7443,376), (14076,344), (30923,512)] (by decide +kernel)
private theorem r39026 : OptReplay.Span certDb 39026 39027 :=
  OptReplay.advanceRup certDb 39026 [(657,337), (3725,297), (7489,512)] (by decide +kernel)
private theorem r39027 : OptReplay.Span certDb 39027 39028 :=
  OptReplay.advanceRup certDb 39027 [(3244,343), (512,303), (14053,512)] (by decide +kernel)
private theorem r39028 : OptReplay.Span certDb 39028 39029 :=
  OptReplay.advanceRup certDb 39028 [(851,161), (5749,217), (1010,185), (7383,512)] (by decide +kernel)
private theorem r39029 : OptReplay.Span certDb 39029 39030 :=
  OptReplay.advanceRup certDb 39029 [(852,145), (849,209), (7349,128), (851,161), (848,217), (38612,185), (7383,512)] (by decide +kernel)
private theorem r39030 : OptReplay.Span certDb 39030 39031 :=
  OptReplay.advanceRup certDb 39030 [(1873,501), (7554,484), (37492,512)] (by decide +kernel)
private theorem r39031 : OptReplay.Span certDb 39031 39032 :=
  OptReplay.advanceRup certDb 39031 [(2333,405), (1887,501), (305,453), (36844,461), (36852,512)] (by decide +kernel)
private theorem r39032 : OptReplay.Span certDb 39032 39033 :=
  OptReplay.advanceRup certDb 39032 [(66,505), (27448,408), (24159,512)] (by decide +kernel)
private theorem r39033 : OptReplay.Span certDb 39033 39034 :=
  OptReplay.advanceRup certDb 39033 [(24206,315), (31771,283), (7500,442), (7476,410), (332,512)] (by decide +kernel)
private theorem r39034 : OptReplay.Span certDb 39034 39035 :=
  OptReplay.advanceRup certDb 39034 [(87,501), (34250,466), (23824,35), (27415,427), (1239,418), (25311,499), (2927,459), (22831,512)] (by decide +kernel)
private theorem r39035 : OptReplay.Span certDb 39035 39036 :=
  OptReplay.advanceRup certDb 39035 [(3169,445), (36510,460), (37932,512)] (by decide +kernel)
private theorem r39036 : OptReplay.Span certDb 39036 39037 :=
  OptReplay.advanceRup certDb 39036 [(1969,501), (3166,445), (7554,484), (18629,461), (37494,512)] (by decide +kernel)
private theorem r39037 : OptReplay.Span certDb 39037 39038 :=
  OptReplay.advanceRup certDb 39037 [(628,311), (4938,295), (4940,279), (37824,359), (7486,512)] (by decide +kernel)
private theorem r39038 : OptReplay.Span certDb 39038 39039 :=
  OptReplay.advanceRup certDb 39038 [(156,443), (100,499), (7500,314), (27344,451), (7522,370), (7502,322), (4051,512)] (by decide +kernel)
private theorem r39039 : OptReplay.Span certDb 39039 39040 :=
  OptReplay.advanceRup certDb 39039 [(4736,353), (5315,297), (7431,358), (7391,302), (3273,512)] (by decide +kernel)
private theorem r39040 : OptReplay.Span certDb 39040 39041 :=
  OptReplay.advanceRup certDb 39040 [(7391,302), (3283,271), (37323,256), (7360,264), (25752,512)] (by decide +kernel)
private theorem r39041 : OptReplay.Span certDb 39041 39042 :=
  OptReplay.advanceRup certDb 39041 [(844,225), (795,233), (5480,201), (7410,512)] (by decide +kernel)
private theorem r39042 : OptReplay.Span certDb 39042 39043 :=
  OptReplay.advanceRup certDb 39042 [(7391,302), (555,287), (24342,343), (4536,335), (4557,311), (4192,367), (4552,319), (16704,336), (14065,376), (438,345), (37913,313), (14028,264), (31098,512)] (by decide +kernel)
private theorem r39043 : OptReplay.Span certDb 39043 39044 :=
  OptReplay.advanceRup certDb 39043 [(24206,315), (31771,283), (39033,403), (7315,58), (7291,26), (1233,18), (1211,512)] (by decide +kernel)
private theorem r39044 : OptReplay.Span certDb 39044 39045 :=
  OptReplay.advanceRup certDb 39044 [(31834,337), (25347,265), (33426,512)] (by decide +kernel)
private theorem r39045 : OptReplay.Span certDb 39045 39046 :=
  OptReplay.advanceRup certDb 39045 [(25388,279), (38293,271), (7468,366), (23632,350), (36223,512)] (by decide +kernel)
private theorem r39046 : OptReplay.Span certDb 39046 39047 :=
  OptReplay.advanceRup certDb 39046 [(39038,491), (7520,362), (39033,323), (7502,450), (22749,395), (27344,498), (7460,266), (22942,443), (4412,315), (7500,512)] (by decide +kernel)
private theorem r39047 : OptReplay.Span certDb 39047 39048 :=
  OptReplay.advanceRup certDb 39047 [(25230,427), (27317,512)] (by decide +kernel)
private theorem r39048 : OptReplay.Span certDb 39048 39049 :=
  OptReplay.advanceRup certDb 39048 [(3684,273), (26532,512)] (by decide +kernel)
private theorem r39049 : OptReplay.Span certDb 39049 39050 :=
  OptReplay.advanceRup certDb 39049 [(5724,233), (5490,249), (1012,185), (7393,512)] (by decide +kernel)
private theorem r39050 : OptReplay.Span certDb 39050 39051 :=
  OptReplay.advanceRup certDb 39050 [(25612,257), (26532,512)] (by decide +kernel)
private theorem r39051 : OptReplay.Span certDb 39051 39052 :=
  OptReplay.advanceRup certDb 39051 [(7511,336), (7427,350), (30660,273), (3294,279), (7370,512)] (by decide +kernel)
private theorem r39052 : OptReplay.Span certDb 39052 39053 :=
  OptReplay.advanceRup certDb 39052 [(34515,295), (37131,66), (7296,34), (1139,512)] (by decide +kernel)
private theorem r39053 : OptReplay.Span certDb 39053 39054 :=
  OptReplay.advanceRup certDb 39053 [(1068,3), (1067,27), (39052,335), (7324,74), (6401,11), (6399,59), (6389,91), (23222,18), (32611,43), (6404,67), (23143,327), (7319,512)] (by decide +kernel)
private theorem r39054 : OptReplay.Span certDb 39054 39055 :=
  OptReplay.advanceRup certDb 39054 [(7324,74), (21497,295), (1138,27), (7296,34), (1096,115), (6938,59), (26583,91), (38861,512)] (by decide +kernel)
private theorem r39055 : OptReplay.Span certDb 39055 39056 :=
  OptReplay.advanceRup certDb 39055 [(672,331), (4868,323), (4884,291), (32199,258), (30236,379), (39053,123), (7345,382), (39054,334), (28691,342), (3267,512)] (by decide +kernel)
private theorem r39056 : OptReplay.Span certDb 39056 39057 :=
  OptReplay.advanceRup certDb 39056 [(29666,287), (507,367), (28691,342), (34515,295), (7291,26), (3267,383), (18505,107), (1067,123), (1138,75), (37271,42), (7339,362), (7345,378), (38658,35), (3508,291), (7296,512)] (by decide +kernel)
private theorem r39057 : OptReplay.Span certDb 39057 39058 :=
  OptReplay.advanceRup certDb 39057 [(7345,378), (24174,331), (7324,74), (1138,27), (7291,286), (4562,303), (36740,318), (4553,295), (7296,34), (1096,115), (6938,59), (26583,91), (38861,512)] (by decide +kernel)
private theorem r39058 : OptReplay.Span certDb 39058 39059 :=
  OptReplay.advanceRup certDb 39058 [(382,287), (21497,295), (7291,26), (7296,34), (18505,107), (1138,75), (37271,42), (38658,512)] (by decide +kernel)
private theorem r39059 : OptReplay.Span certDb 39059 39060 :=
  OptReplay.advanceRup certDb 39059 [(39056,335), (39058,383), (39057,122), (1068,3), (1067,27), (1061,115), (35862,107), (7291,286), (553,311), (4562,303), (555,263), (7496,342), (36740,318), (33501,327), (4185,367), (4553,295), (7339,362), (7296,34), (6406,59), (1139,67), (28466,43), (7319,322), (13938,266), (4377,512)] (by decide +kernel)
private theorem r39060 : OptReplay.Span certDb 39060 39061 :=
  OptReplay.advanceRup certDb 39060 [(39056,335), (39059,290), (4885,275), (614,267), (29321,355), (31822,379), (31812,371), (7463,362), (7452,258), (4399,331), (4853,339), (7324,74), (1138,27), (7291,286), (382,383), (553,311), (4562,303), (593,351), (7345,122), (7496,342), (1061,115), (6389,91), (3775,375), (13992,512)] (by decide +kernel)
private theorem r39061 : OptReplay.Span certDb 39061 39062 :=
  OptReplay.advanceRup certDb 39061 [(39060,282), (4884,291), (32199,258), (39055,266), (751,512)] (by decide +kernel)
private theorem r39062 : OptReplay.Span certDb 39062 39063 :=
  OptReplay.advanceRup certDb 39062 [(751,259), (32482,512)] (by decide +kernel)
private theorem r39063 : OptReplay.Span certDb 39063 39064 :=
  OptReplay.advanceRup certDb 39063 [(1068,3), (6399,59), (7267,262), (7315,318), (34704,512)] (by decide +kernel)
private theorem r39064 : OptReplay.Span certDb 39064 39065 :=
  OptReplay.advanceRup certDb 39064 [(38064,51), (1138,27), (7315,318), (7287,18), (34704,263), (6943,3), (7267,512)] (by decide +kernel)
private theorem r39065 : OptReplay.Span certDb 39065 39066 :=
  OptReplay.advanceRup certDb 39065 [(4369,363), (5036,275), (480,371), (7463,512)] (by decide +kernel)
private theorem r39066 : OptReplay.Span certDb 39066 39067 :=
  OptReplay.advanceRup certDb 39066 [(38064,51), (7312,310), (39063,123), (39064,58), (7345,382), (6938,35), (6915,91), (7296,294), (3293,351), (3310,343), (457,375), (34677,512)] (by decide +kernel)
private theorem r39067 : OptReplay.Span certDb 39067 39068 :=
  OptReplay.advanceRup certDb 39067 [(38657,27), (7280,10), (38508,3), (28439,67), (7267,262), (22428,374), (32220,383), (755,279), (28024,318), (34968,327), (7345,122), (13944,18), (35831,512)] (by decide +kernel)
private theorem r39068 : OptReplay.Span certDb 39068 39069 :=
  OptReplay.advanceRup certDb 39068 [(39067,90), (35791,123), (34976,3), (7345,382), (7267,262), (32220,512)] (by decide +kernel)
private theorem r39069 : OptReplay.Span certDb 39069 39070 :=
  OptReplay.advanceRup certDb 39069 [(39062,267), (613,315), (7450,298), (32199,307), (32198,379), (32200,331), (39065,339), (39066,75), (7324,334), (33499,287), (39068,83), (7328,342), (23657,319), (628,311), (4945,279), (7475,512)] (by decide +kernel)
private theorem r39070 : OptReplay.Span certDb 39070 39071 :=
  OptReplay.advanceRup certDb 39070 [(33499,287), (23657,319), (628,311), (4945,279), (7475,512)] (by decide +kernel)
private theorem r39071 : OptReplay.Span certDb 39071 39072 :=
  OptReplay.advanceRup certDb 39071 [(507,367), (587,351), (665,303), (7315,58), (7497,382), (31686,67), (7319,326), (5085,279), (35986,310), (36025,375), (5093,295), (7296,34), (1096,115), (1163,91), (13992,512)] (by decide +kernel)
private theorem r39072 : OptReplay.Span certDb 39072 39073 :=
  OptReplay.advanceRup certDb 39072 [(39070,343), (7328,82), (39071,318), (5092,279), (5074,327), (7319,66), (25333,311), (1139,35), (28382,295), (7296,512)] (by decide +kernel)
private theorem r39073 : OptReplay.Span certDb 39073 39074 :=
  OptReplay.advanceRup certDb 39073 [(25113,58), (34682,35), (1178,43), (6928,3), (6399,123), (7296,294), (7345,382), (739,263), (38539,303), (13938,512)] (by decide +kernel)
private theorem r39074 : OptReplay.Span certDb 39074 39075 :=
  OptReplay.advanceRup certDb 39074 [(613,315), (39062,267), (39069,258), (573,355), (32161,379), (4888,299), (4855,339), (4025,371), (7492,362), (7481,306), (4401,331), (31771,323), (39072,335), (7324,74), (39073,83), (7328,342), (23657,319), (7315,58), (6399,123), (6938,35), (7345,382), (7296,294), (37208,512)] (by decide +kernel)
private theorem r39075 : OptReplay.Span certDb 39075 39076 :=
  OptReplay.advanceRup certDb 39075 [(34516,343), (38539,303), (13977,512)] (by decide +kernel)
private theorem r39076 : OptReplay.Span certDb 39076 39077 :=
  OptReplay.advanceRup certDb 39076 [(27854,43), (39075,295), (13969,350), (25941,303), (34911,343), (13977,512)] (by decide +kernel)
private theorem r39077 : OptReplay.Span certDb 39077 39078 :=
  OptReplay.advanceRup certDb 39077 [(739,295), (3300,351), (13969,512)] (by decide +kernel)
private theorem r39078 : OptReplay.Span certDb 39078 39079 :=
  OptReplay.advanceRup certDb 39078 [(38064,51), (7312,310), (39063,123), (39064,58), (7345,382), (6938,35), (6939,19), (6915,91), (39077,263), (7267,2), (37808,67), (6928,83), (7319,326), (39076,334), (5085,279), (37466,351), (5093,295), (13969,512)] (by decide +kernel)
private theorem r39079 : OptReplay.Span certDb 39079 39080 :=
  OptReplay.advanceRup certDb 39079 [(32220,263), (7267,2), (22431,310), (38302,107), (3320,319), (33382,59), (7315,512)] (by decide +kernel)
private theorem r39080 : OptReplay.Span certDb 39080 39081 :=
  OptReplay.advanceRup certDb 39080 [(587,351), (39079,383), (38947,318), (7345,122), (5074,327), (7319,66), (1139,35), (6390,91), (13969,512)] (by decide +kernel)
private theorem r39081 : OptReplay.Span certDb 39081 39082 :=
  OptReplay.advanceRup certDb 39081 [(39080,294), (5093,311), (739,263), (33856,327), (7267,2), (7319,66), (37808,512)] (by decide +kernel)
private theorem r39082 : OptReplay.Span certDb 39082 39083 :=
  OptReplay.advanceRup certDb 39082 [(39078,75), (7324,334), (39081,512)] (by decide +kernel)
private theorem r39083 : OptReplay.Span certDb 39083 39084 :=
  OptReplay.advanceRup certDb 39083 [(613,315), (39074,290), (20188,338), (4884,307), (23637,259), (25211,323), (25298,379), (36791,362), (4373,331), (39082,512)] (by decide +kernel)
private theorem r39084 : OptReplay.Span certDb 39084 39085 :=
  OptReplay.advanceRup certDb 39084 [(23352,267), (38306,512)] (by decide +kernel)
private theorem r39085 : OptReplay.Span certDb 39085 39086 :=
  OptReplay.advanceRup certDb 39085 [(39083,283), (7452,354), (39082,306), (29321,291), (39084,339), (24176,267), (39072,335), (7324,74), (39073,83), (7328,342), (23657,319), (7315,58), (6399,123), (6938,35), (7345,382), (7296,294), (37208,512)] (by decide +kernel)
private theorem r39086 : OptReplay.Span certDb 39086 39087 :=
  OptReplay.advanceRup certDb 39086 [(739,263), (7267,2), (37808,67), (38302,107), (7319,326), (7339,366), (5211,287), (32517,512)] (by decide +kernel)
private theorem r39087 : OptReplay.Span certDb 39087 39088 :=
  OptReplay.advanceRup certDb 39087 [(39083,283), (7452,354), (39085,330), (26677,307), (32252,267), (525,363), (17734,298), (7472,274), (647,339), (23804,291), (39072,335), (39066,75), (39086,295), (7296,34), (19885,107), (1139,67), (34980,91), (38686,19), (23571,43), (7339,366), (7319,326), (38655,3), (32375,263), (38967,351), (25824,512)] (by decide +kernel)
private theorem r39088 : OptReplay.Span certDb 39088 39089 :=
  OptReplay.advanceRup certDb 39088 [(39083,283), (7452,354), (39087,322), (565,331), (606,339), (23566,267), (568,291), (24878,307), (39066,75), (7324,334), (39068,83), (39070,343), (7328,512)] (by decide +kernel)
private theorem r39089 : OptReplay.Span certDb 39089 39090 :=
  OptReplay.advanceRup certDb 39089 [(33499,287), (507,367), (7291,26), (7339,106), (18505,512)] (by decide +kernel)
private theorem r39090 : OptReplay.Span certDb 39090 39091 :=
  OptReplay.advanceRup certDb 39090 [(612,291), (32311,331), (610,323), (7452,354), (22774,274), (22839,307), (533,363), (4879,267), (39089,335), (7324,74), (39073,83), (39086,295), (1138,27), (38064,51), (7328,342), (7291,286), (7312,310), (38460,512)] (by decide +kernel)
private theorem r39091 : OptReplay.Span certDb 39091 39092 :=
  OptReplay.advanceRup certDb 39091 [(39083,283), (7452,354), (39088,314), (610,323), (612,291), (32311,331), (39090,338), (4844,299), (4343,363), (7450,266), (39089,335), (4876,307), (7324,74), (39086,295), (1138,27), (38064,51), (7296,34), (7291,286), (7312,310), (19885,107), (25330,326), (38454,367), (7339,512)] (by decide +kernel)
private theorem r39092 : OptReplay.Span certDb 39092 39093 :=
  OptReplay.advanceRup certDb 39092 [(19885,107), (1096,115), (34980,91), (7339,366), (13992,374), (32522,512)] (by decide +kernel)
private theorem r39093 : OptReplay.Span certDb 39093 39094 :=
  OptReplay.advanceRup certDb 39093 [(593,351), (743,279), (39092,35), (7296,294), (739,263), (24362,342), (33714,383), (5211,327), (33500,303), (7345,122), (7319,66), (1068,3), (6390,91), (13938,42), (1067,27), (19706,512)] (by decide +kernel)
private theorem r39094 : OptReplay.Span certDb 39094 39095 :=
  OptReplay.advanceRup certDb 39094 [(4637,355), (24282,267), (612,291), (610,323), (7504,330), (36522,370), (480,339), (39093,287), (7291,26), (18505,107), (1067,123), (1138,75), (38657,83), (7339,366), (7345,382), (7328,342), (3246,512)] (by decide +kernel)
private theorem r39095 : OptReplay.Span certDb 39095 39096 :=
  OptReplay.advanceRup certDb 39095 [(743,279), (38472,310), (3311,512)] (by decide +kernel)
private theorem r39096 : OptReplay.Span certDb 39096 39097 :=
  OptReplay.advanceRup certDb 39096 [(7324,74), (1138,27), (39073,83), (7291,286), (7328,342), (593,351), (23567,375), (39095,383), (7345,122), (1061,115), (6389,91), (13992,512)] (by decide +kernel)
private theorem r39097 : OptReplay.Span certDb 39097 39098 :=
  OptReplay.advanceRup certDb 39097 [(39096,334), (33499,287), (39070,343), (7291,26), (7328,82), (1138,75), (38657,512)] (by decide +kernel)
private theorem r39098 : OptReplay.Span certDb 39098 39099 :=
  OptReplay.advanceRup certDb 39098 [(612,291), (4637,355), (24282,267), (39094,362), (4390,339), (4372,331), (39097,512)] (by decide +kernel)
private theorem r39099 : OptReplay.Span certDb 39099 39100 :=
  OptReplay.advanceRup certDb 39099 [(18505,107), (1067,123), (1138,75), (37271,42), (38657,83), (7345,382), (38658,35), (7328,342), (37208,295), (7296,512)] (by decide +kernel)
private theorem r39100 : OptReplay.Span certDb 39100 39101 :=
  OptReplay.advanceRup certDb 39100 [(23567,375), (39095,383), (7345,122), (36220,327), (6402,67), (7319,512)] (by decide +kernel)
private theorem r39101 : OptReplay.Span certDb 39101 39102 :=
  OptReplay.advanceRup certDb 39101 [(39099,27), (7291,286), (23198,319), (7315,58), (743,279), (39097,330), (607,323), (4866,275), (39072,335), (39100,343), (33653,295), (7328,82), (27365,263), (7296,34), (39073,75), (31686,67), (38949,10), (19885,107), (38686,19), (23487,3), (16542,512)] (by decide +kernel)
private theorem r39102 : OptReplay.Span certDb 39102 39103 :=
  OptReplay.advanceRup certDb 39102 [(39099,27), (7291,286), (23198,319), (7315,58), (39101,266), (33499,335), (4875,323), (17704,362), (30087,306), (39100,343), (22751,331), (33653,295), (7324,74), (7296,34), (6938,512)] (by decide +kernel)
private theorem r39103 : OptReplay.Span certDb 39103 39104 :=
  OptReplay.advanceRup certDb 39103 [(593,351), (33499,335), (23198,319), (7324,74), (7315,58), (6938,35), (6915,91), (39100,343), (13969,294), (33653,512)] (by decide +kernel)
private theorem r39104 : OptReplay.Span certDb 39104 39105 :=
  OptReplay.advanceRup certDb 39104 [(39102,290), (23637,306), (35788,362), (38080,323), (37923,331), (39103,287), (7291,26), (1138,75), (38657,83), (7324,334), (7328,342), (39070,512)] (by decide +kernel)
private theorem r39105 : OptReplay.Span certDb 39105 39106 :=
  OptReplay.advanceRup certDb 39105 [(39104,338), (606,323), (4853,291), (480,371), (24082,331), (39103,287), (7291,26), (18505,107), (1138,75), (37271,42), (7324,334), (38658,35), (39070,343), (7296,294), (5093,311), (28382,278), (33856,327), (5092,319), (7319,66), (7315,58), (6947,512)] (by decide +kernel)
private theorem r39106 : OptReplay.Span certDb 39106 39107 :=
  OptReplay.advanceRup certDb 39106 [(39083,283), (39091,258), (39098,315), (39105,512)] (by decide +kernel)
private theorem r39107 : OptReplay.Span certDb 39107 39108 :=
  OptReplay.advanceRup certDb 39107 [(1138,75), (38657,83), (7324,334), (7328,342), (39070,512)] (by decide +kernel)
private theorem r39108 : OptReplay.Span certDb 39108 39109 :=
  OptReplay.advanceRup certDb 39108 [(25298,339), (32179,306), (3558,331), (3570,267), (3561,323), (31822,291), (39107,27), (7291,286), (33499,335), (743,279), (23198,319), (7324,74), (7315,58), (6938,35), (6915,91), (7296,294), (739,263), (24362,342), (5211,327), (33500,303), (7319,66), (37808,3), (19706,43), (13938,512)] (by decide +kernel)
private theorem r39109 : OptReplay.Span certDb 39109 39110 :=
  OptReplay.advanceRup certDb 39109 [(743,279), (23567,375), (39095,383), (38293,263), (36220,327), (7267,2), (37808,67), (6959,19), (13944,512)] (by decide +kernel)
private theorem r39110 : OptReplay.Span certDb 39110 39111 :=
  OptReplay.advanceRup certDb 39110 [(39109,343), (33653,295), (7328,82), (27365,263), (7267,2), (6922,91), (38508,512)] (by decide +kernel)
private theorem r39111 : OptReplay.Span certDb 39111 39112 :=
  OptReplay.advanceRup certDb 39111 [(23198,319), (7315,58), (39110,512)] (by decide +kernel)
private theorem r39112 : OptReplay.Span certDb 39112 39113 :=
  OptReplay.advanceRup certDb 39112 [(25298,339), (39108,259), (39111,287), (7291,26), (18505,107), (1138,75), (39107,330), (38657,83), (607,323), (24174,290), (4373,363), (7328,342), (39089,335), (39086,295), (7339,366), (34710,263), (4222,311), (31248,512)] (by decide +kernel)
private theorem r39113 : OptReplay.Span certDb 39113 39114 :=
  OptReplay.advanceRup certDb 39113 [(39083,283), (39106,378), (25298,339), (39112,314), (610,323), (612,291), (20117,275), (24281,266), (27314,512)] (by decide +kernel)
private theorem r39114 : OptReplay.Span certDb 39114 39115 :=
  OptReplay.advanceRup certDb 39114 [(19460,318), (504,327), (4186,263), (7319,66), (7267,2), (37808,512)] (by decide +kernel)
private theorem r39115 : OptReplay.Span certDb 39115 39116 :=
  OptReplay.advanceRup certDb 39115 [(39059,290), (612,315), (23637,259), (32210,339), (36320,274), (4381,363), (36572,323), (39114,367), (7339,106), (1118,67), (38302,3), (7319,326), (7267,262), (24431,512)] (by decide +kernel)
private theorem r39116 : OptReplay.Span certDb 39116 39117 :=
  OptReplay.advanceRup certDb 39116 [(383,383), (554,295), (24431,327), (729,303), (7345,122), (36740,318), (7319,66), (4517,351), (1139,35), (6390,91), (13969,512)] (by decide +kernel)
private theorem r39117 : OptReplay.Span certDb 39117 39118 :=
  OptReplay.advanceRup certDb 39117 [(613,315), (20188,338), (23637,259), (25298,379), (36791,362), (39114,367), (4373,331), (39116,263), (7267,2), (37808,67), (23487,11), (1068,123), (38302,107), (7319,326), (7345,382), (36699,310), (36668,303), (547,335), (23766,319), (3269,343), (38622,115), (38630,19), (7279,512)] (by decide +kernel)
private theorem r39118 : OptReplay.Span certDb 39118 39119 :=
  OptReplay.advanceRup certDb 39118 [(613,315), (27423,371), (39117,291), (7481,354), (573,259), (418,379), (31841,274), (39114,367), (39116,263), (4382,363), (7339,106), (7267,2), (38302,512)] (by decide +kernel)
private theorem r39119 : OptReplay.Span certDb 39119 39120 :=
  OptReplay.advanceRup certDb 39119 [(39113,358), (39061,307), (39115,282), (613,315), (39118,322), (607,331), (4872,275), (606,339), (25211,291), (7491,298), (4871,259), (32198,379), (31841,355), (39066,75), (22781,370), (7324,334), (3963,363), (587,351), (34515,295), (39092,35), (7296,512)] (by decide +kernel)
private theorem r39120 : OptReplay.Span certDb 39120 39121 :=
  OptReplay.advanceRup certDb 39120 [(587,351), (34515,295), (39092,35), (7296,512)] (by decide +kernel)
private theorem r39121 : OptReplay.Span certDb 39121 39122 :=
  OptReplay.advanceRup certDb 39121 [(19885,107), (1139,67), (38686,19), (39092,350), (38655,3), (34505,512)] (by decide +kernel)
private theorem r39122 : OptReplay.Span certDb 39122 39123 :=
  OptReplay.advanceRup certDb 39122 [(39066,75), (39120,335), (39121,35), (7296,294), (21497,383), (554,263), (7345,122), (7267,2), (1068,512)] (by decide +kernel)
private theorem r39123 : OptReplay.Span certDb 39123 39124 :=
  OptReplay.advanceRup certDb 39123 [(552,311), (34515,335), (7312,50), (7324,74), (38064,512)] (by decide +kernel)
private theorem r39124 : OptReplay.Span certDb 39124 39125 :=
  OptReplay.advanceRup certDb 39124 [(39122,338), (645,331), (39123,295), (7296,34), (19885,107), (1141,51), (7339,366), (7312,310), (19460,318), (4183,512)] (by decide +kernel)
private theorem r39125 : OptReplay.Span certDb 39125 39126 :=
  OptReplay.advanceRup certDb 39125 [(19885,107), (39092,350), (7339,366), (4174,512)] (by decide +kernel)
private theorem r39126 : OptReplay.Span certDb 39126 39127 :=
  OptReplay.advanceRup certDb 39126 [(39124,306), (672,331), (29295,339), (25619,267), (39120,335), (7324,74), (39073,83), (7328,342), (39125,35), (7296,294), (554,263), (21497,383), (7267,2), (7345,122), (1068,512)] (by decide +kernel)
private theorem r39127 : OptReplay.Span certDb 39127 39128 :=
  OptReplay.advanceRup certDb 39127 [(39126,362), (31771,307), (23116,298), (527,331), (4387,339), (39123,295), (39066,75), (7296,34), (7324,334), (19885,107), (1096,115), (34980,91), (3779,375), (587,351), (13992,512)] (by decide +kernel)
private theorem r39128 : OptReplay.Span certDb 39128 39129 :=
  OptReplay.advanceRup certDb 39128 [(39127,258), (38774,307), (5148,331), (649,339), (3977,363), (39123,295), (39120,335), (7296,34), (7324,74), (1141,51), (39092,350), (6938,59), (7312,310), (4516,319), (7315,512)] (by decide +kernel)
private theorem r39129 : OptReplay.Span certDb 39129 39130 :=
  OptReplay.advanceRup certDb 39129 [(32090,370), (39128,512)] (by decide +kernel)
private theorem r39130 : OptReplay.Span certDb 39130 39131 :=
  OptReplay.advanceRup certDb 39130 [(38064,51), (7312,310), (450,375), (39064,58), (39063,123), (6915,91), (7345,382), (3264,351), (3269,343), (34677,512)] (by decide +kernel)
private theorem r39131 : OptReplay.Span certDb 39131 39132 :=
  OptReplay.advanceRup certDb 39131 [(5237,307), (5242,275), (25203,331), (39123,295), (23562,259), (23801,339), (32353,363), (39130,75), (7324,334), (507,367), (28685,383), (7339,106), (7345,122), (35862,512)] (by decide +kernel)
private theorem r39132 : OptReplay.Span certDb 39132 39133 :=
  OptReplay.advanceRup certDb 39132 [(3779,375), (28685,383), (22428,263), (7345,122), (7267,2), (1068,512)] (by decide +kernel)
private theorem r39133 : OptReplay.Span certDb 39133 39134 :=
  OptReplay.advanceRup certDb 39133 [(39129,290), (5237,307), (5242,275), (25203,331), (39123,295), (39131,371), (31072,259), (39132,335), (7324,74), (38064,51), (7312,310), (4556,303), (39064,58), (39063,123), (6939,19), (7345,382), (383,263), (3269,343), (7267,2), (23487,11), (38302,107), (38622,115), (7279,512)] (by decide +kernel)
private theorem r39134 : OptReplay.Span certDb 39134 39135 :=
  OptReplay.advanceRup certDb 39134 [(25707,267), (34929,290), (31785,363), (5242,275), (7463,512)] (by decide +kernel)
private theorem r39135 : OptReplay.Span certDb 39135 39136 :=
  OptReplay.advanceRup certDb 39135 [(3283,303), (383,263), (35437,367), (7267,2), (7339,106), (38302,512)] (by decide +kernel)
private theorem r39136 : OptReplay.Span certDb 39136 39137 :=
  OptReplay.advanceRup certDb 39136 [(1068,123), (38302,107), (6943,19), (38629,43), (7339,366), (13979,302), (512,512)] (by decide +kernel)
private theorem r39137 : OptReplay.Span certDb 39137 39138 :=
  OptReplay.advanceRup certDb 39137 [(554,295), (729,303), (7296,34), (36740,318), (19885,107), (4186,367), (7339,512)] (by decide +kernel)
private theorem r39138 : OptReplay.Span certDb 39138 39139 :=
  OptReplay.advanceRup certDb 39138 [(672,331), (5237,291), (31771,363), (39135,383), (39137,263), (7267,2), (38302,107), (39136,75), (7339,366), (7324,334), (507,512)] (by decide +kernel)
private theorem r39139 : OptReplay.Span certDb 39139 39140 :=
  OptReplay.advanceRup certDb 39139 [(39133,378), (34781,259), (39138,307), (31785,363), (39134,370), (39135,383), (3502,275), (23445,291), (3481,331), (39137,263), (39123,295), (7267,2), (7296,34), (38302,107), (39136,75), (38690,18), (38686,512)] (by decide +kernel)
private theorem r39140 : OptReplay.Span certDb 39140 39141 :=
  OptReplay.advanceRup certDb 39140 [(38302,107), (39136,75), (7339,366), (38655,18), (19460,318), (4183,311), (6963,51), (7312,512)] (by decide +kernel)
private theorem r39141 : OptReplay.Span certDb 39141 39142 :=
  OptReplay.advanceRup certDb 39141 [(7472,274), (690,259), (23548,267), (7464,330), (527,363), (39135,383), (39140,3), (7267,262), (555,287), (729,303), (7291,26), (36740,318), (18505,107), (4186,367), (7339,512)] (by decide +kernel)
private theorem r39142 : OptReplay.Span certDb 39142 39143 :=
  OptReplay.advanceRup certDb 39142 [(555,287), (729,303), (7291,26), (36740,318), (18505,107), (4186,367), (7339,512)] (by decide +kernel)
private theorem r39143 : OptReplay.Span certDb 39143 39144 :=
  OptReplay.advanceRup certDb 39143 [(39135,383), (39142,263), (7267,2), (38302,107), (39136,75), (7339,366), (38655,18), (19460,318), (1228,27), (4185,287), (7291,512)] (by decide +kernel)
private theorem r39144 : OptReplay.Span certDb 39144 39145 :=
  OptReplay.advanceRup certDb 39144 [(39089,335), (39143,258), (17188,291), (31839,331), (39058,383), (7324,74), (1138,27), (7291,286), (4562,303), (36740,318), (4185,367), (4553,295), (7339,106), (7296,34), (19885,512)] (by decide +kernel)
private theorem r39145 : OptReplay.Span certDb 39145 39146 :=
  OptReplay.advanceRup certDb 39145 [(18505,27), (38302,3), (7291,286), (7267,262), (555,512)] (by decide +kernel)
private theorem r39146 : OptReplay.Span certDb 39146 39147 :=
  OptReplay.advanceRup certDb 39146 [(553,311), (4562,303), (555,263), (29666,335), (743,279), (7496,342), (7267,2), (7324,74), (33501,327), (37808,67), (6943,19), (13944,512)] (by decide +kernel)
private theorem r39147 : OptReplay.Span certDb 39147 39148 :=
  OptReplay.advanceRup certDb 39147 [(39139,283), (39141,306), (39144,362), (527,331), (7464,266), (4411,259), (19551,378), (3515,339), (38040,291), (39145,107), (39146,287), (7291,26), (1138,75), (37271,42), (7324,334), (38658,35), (34515,295), (7296,512)] (by decide +kernel)
private theorem r39148 : OptReplay.Span certDb 39148 39149 :=
  OptReplay.advanceRup certDb 39148 [(535,275), (7451,338), (32573,331), (3515,379), (23352,307), (39123,295), (39116,263), (39132,335), (7267,2), (7324,74), (1068,123), (38064,51), (6917,91), (6928,83), (7345,382), (7312,310), (19685,43), (33607,512)] (by decide +kernel)
private theorem r39149 : OptReplay.Span certDb 39149 39150 :=
  OptReplay.advanceRup certDb 39149 [(39116,263), (7267,2), (37808,67), (1068,123), (6917,91), (6928,83), (7319,326), (7345,382), (7329,114), (24430,295), (38856,351), (1096,35), (13969,512)] (by decide +kernel)
private theorem r39150 : OptReplay.Span certDb 39150 39151 :=
  OptReplay.advanceRup certDb 39150 [(4556,303), (39123,295), (13969,350), (34911,343), (13977,512)] (by decide +kernel)
private theorem r39151 : OptReplay.Span certDb 39151 39152 :=
  OptReplay.advanceRup certDb 39151 [(39114,367), (1138,27), (38064,51), (7291,282), (39149,378), (35710,307), (7312,310), (39064,58), (23553,263), (6938,35), (6939,19), (6915,91), (7267,2), (38629,43), (38508,83), (39150,330), (20058,338), (3583,275), (23673,512)] (by decide +kernel)
private theorem r39152 : OptReplay.Span certDb 39152 39153 :=
  OptReplay.advanceRup certDb 39152 [(37808,67), (38302,107), (33382,59), (38655,18), (7319,326), (7315,318), (6963,51), (23766,383), (7312,310), (24432,512)] (by decide +kernel)
private theorem r39153 : OptReplay.Span certDb 39153 39154 :=
  OptReplay.advanceRup certDb 39153 [(39114,367), (39152,3), (7267,262), (383,383), (554,295), (24431,327), (729,303), (23553,311), (7497,318), (7319,66), (7312,50), (4517,351), (1139,35), (6918,91), (13969,512)] (by decide +kernel)
private theorem r39154 : OptReplay.Span certDb 39154 39155 :=
  OptReplay.advanceRup certDb 39154 [(7482,290), (39153,306), (24265,331), (38040,379), (7324,334), (34515,295), (39132,512)] (by decide +kernel)
private theorem r39155 : OptReplay.Span certDb 39155 39156 :=
  OptReplay.advanceRup certDb 39155 [(7482,290), (39148,267), (39154,74), (38064,51), (39149,378), (39151,286), (28379,307), (553,311), (7312,512)] (by decide +kernel)
private theorem r39156 : OptReplay.Span certDb 39156 39157 :=
  OptReplay.advanceRup certDb 39156 [(7497,318), (7345,122), (24432,327), (4516,351), (6389,91), (7319,66), (13969,34), (1139,512)] (by decide +kernel)
private theorem r39157 : OptReplay.Span certDb 39157 39158 :=
  OptReplay.advanceRup certDb 39157 [(39156,382), (3264,351), (3277,319), (7315,58), (6938,35), (6915,91), (13969,512)] (by decide +kernel)
private theorem r39158 : OptReplay.Span certDb 39158 39159 :=
  OptReplay.advanceRup certDb 39158 [(39116,263), (38064,51), (7312,310), (4556,303), (21481,367), (39157,512)] (by decide +kernel)
private theorem r39159 : OptReplay.Span certDb 39159 39160 :=
  OptReplay.advanceRup certDb 39159 [(7482,290), (39155,258), (17188,307), (23631,379), (4399,331), (39123,295), (39158,75), (7324,334), (547,327), (587,351), (28685,383), (7319,66), (7345,122), (1139,35), (6390,91), (13969,512)] (by decide +kernel)
private theorem r39160 : OptReplay.Span certDb 39160 39161 :=
  OptReplay.advanceRup certDb 39160 [(35788,307), (7492,298), (39153,258), (652,339), (31215,512)] (by decide +kernel)
private theorem r39161 : OptReplay.Span certDb 39161 39162 :=
  OptReplay.advanceRup certDb 39161 [(593,287), (38967,367), (7291,26), (7339,106), (18505,512)] (by decide +kernel)
private theorem r39162 : OptReplay.Span certDb 39162 39163 :=
  OptReplay.advanceRup certDb 39162 [(19885,107), (1139,67), (7339,366), (7319,326), (504,512)] (by decide +kernel)
private theorem r39163 : OptReplay.Span certDb 39163 39164 :=
  OptReplay.advanceRup certDb 39163 [(383,383), (39142,512)] (by decide +kernel)
private theorem r39164 : OptReplay.Span certDb 39164 39165 :=
  OptReplay.advanceRup certDb 39164 [(19460,318), (504,327), (4185,287), (7319,66), (7291,26), (6919,512)] (by decide +kernel)
private theorem r39165 : OptReplay.Span certDb 39165 39166 :=
  OptReplay.advanceRup certDb 39165 [(26828,283), (39089,335), (25983,71), (39164,367), (7339,106), (1118,67), (18505,27), (35819,83), (6768,59), (7319,326), (20390,342), (23421,512)] (by decide +kernel)
private theorem r39166 : OptReplay.Span certDb 39166 39167 :=
  OptReplay.advanceRup certDb 39166 [(1081,55), (25983,71), (39160,378), (39162,35), (39153,258), (26828,283), (31847,274), (39163,263), (39161,351), (39165,91), (13969,294), (552,311), (35436,367), (35709,287), (7312,50), (7339,106), (7291,26), (27405,512)] (by decide +kernel)
private theorem r39167 : OptReplay.Span certDb 39167 39168 :=
  OptReplay.advanceRup certDb 39167 [(25983,71), (1081,55), (39160,378), (39166,306), (35878,259), (3608,283), (39143,512)] (by decide +kernel)
private theorem r39168 : OptReplay.Span certDb 39168 39169 :=
  OptReplay.advanceRup certDb 39168 [(1138,27), (39114,367), (39135,383), (7339,106), (39136,3), (35862,123), (1121,11), (1120,43), (26204,512)] (by decide +kernel)
private theorem r39169 : OptReplay.Span certDb 39169 39170 :=
  OptReplay.advanceRup certDb 39169 [(25141,15), (34619,87), (1081,55), (35111,111), (38509,7), (6500,31), (25084,63), (25983,71), (24854,22), (37137,39), (1047,127), (7309,46), (6556,79), (39119,347), (39147,323), (7482,290), (39159,363), (39167,74), (1138,27), (38064,51), (39168,258), (17188,307), (7312,310), (553,287), (23562,371), (7291,282), (32155,512)] (by decide +kernel)
private theorem r39170 : OptReplay.Span certDb 39170 39171 :=
  OptReplay.advanceRup certDb 39170 [(1138,27), (38064,51), (7291,286), (7312,310), (553,512)] (by decide +kernel)
private theorem r39171 : OptReplay.Span certDb 39171 39172 :=
  OptReplay.advanceRup certDb 39171 [(7291,286), (37126,383), (553,311), (4562,303), (7345,122), (7312,50), (7496,342), (1061,115), (6391,91), (3775,375), (13992,512)] (by decide +kernel)
private theorem r39172 : OptReplay.Span certDb 39172 39173 :=
  OptReplay.advanceRup certDb 39172 [(572,355), (39169,314), (708,307), (6500,31), (38509,7), (24854,22), (37137,39), (1047,127), (35111,111), (25141,15), (25084,63), (7309,46), (25983,71), (1081,55), (34619,87), (39162,35), (7504,330), (36522,370), (23803,339), (3501,379), (23561,283), (39089,335), (39163,263), (39161,351), (39170,75), (39171,26), (18505,107), (1067,123), (38657,83), (7339,366), (7345,382), (20390,342), (3246,512)] (by decide +kernel)
private theorem r39173 : OptReplay.Span certDb 39173 39174 :=
  OptReplay.advanceRup certDb 39173 [(39169,314), (25141,15), (34619,87), (1081,55), (35111,111), (38509,7), (6500,31), (25084,63), (25983,71), (24854,22), (37137,39), (1047,127), (7309,46), (6556,79), (39119,347), (25125,267), (39172,362), (4390,339), (533,275), (38969,371), (23914,512)] (by decide +kernel)
private theorem r39174 : OptReplay.Span certDb 39174 39175 :=
  OptReplay.advanceRup certDb 39174 [(532,299), (533,275), (416,379), (22674,267), (23914,370), (31838,307), (39099,27), (38957,283), (7491,330), (7291,286), (553,311), (593,351), (29666,335), (7312,50), (39171,34), (1141,512)] (by decide +kernel)
private theorem r39175 : OptReplay.Span certDb 39175 39176 :=
  OptReplay.advanceRup certDb 39175 [(39162,35), (7296,294), (24430,327), (35436,367), (7319,66), (7339,106), (1118,512)] (by decide +kernel)
private theorem r39176 : OptReplay.Span certDb 39176 39177 :=
  OptReplay.advanceRup certDb 39176 [(39169,314), (25141,15), (34619,87), (1081,55), (35111,111), (38509,7), (6500,31), (25084,63), (25983,71), (24854,22), (37137,39), (1047,127), (7309,46), (6556,79), (39119,347), (39173,291), (39175,362), (4390,339), (39174,512)] (by decide +kernel)
private theorem r39177 : OptReplay.Span certDb 39177 39178 :=
  OptReplay.advanceRup certDb 39177 [(39175,362), (532,299), (416,379), (7450,266), (34760,283), (4412,307), (477,371), (38407,331), (39170,75), (39123,295), (7324,334), (39132,512)] (by decide +kernel)
private theorem r39178 : OptReplay.Span certDb 39178 39179 :=
  OptReplay.advanceRup certDb 39178 [(416,379), (36521,331), (39123,295), (39132,335), (7324,74), (38064,51), (7312,310), (23553,263), (7267,2), (1068,123), (6917,91), (6928,83), (7345,382), (19685,43), (33607,512)] (by decide +kernel)
private theorem r39179 : OptReplay.Span certDb 39179 39180 :=
  OptReplay.advanceRup certDb 39179 [(39169,314), (6500,31), (38509,7), (24854,22), (1047,127), (35111,111), (25141,15), (25084,63), (7309,46), (6556,79), (37137,39), (25983,71), (1081,55), (39176,259), (39114,367), (39177,290), (708,307), (33400,371), (39178,363), (39135,383), (7339,106), (35862,123), (39145,282), (7345,378), (426,512)] (by decide +kernel)
private theorem r39180 : OptReplay.Span certDb 39180 39181 :=
  OptReplay.advanceRup certDb 39180 [(708,307), (568,355), (711,299), (7491,338), (23563,267), (5017,283), (25684,512)] (by decide +kernel)
private theorem r39181 : OptReplay.Span certDb 39181 39182 :=
  OptReplay.advanceRup certDb 39181 [(24206,363), (36525,331), (39135,383), (39180,291), (39137,263), (7267,2), (37808,67), (1068,123), (38302,107), (7345,378), (7339,366), (426,283), (3574,339), (504,327), (35436,295), (512,303), (19459,279), (39146,287), (7296,34), (13944,18), (7291,26), (6967,512)] (by decide +kernel)
private theorem r39182 : OptReplay.Span certDb 39182 39183 :=
  OptReplay.advanceRup certDb 39182 [(7491,306), (7464,266), (5271,512)] (by decide +kernel)
private theorem r39183 : OptReplay.Span certDb 39183 39184 :=
  OptReplay.advanceRup certDb 39183 [(5231,299), (649,339), (24206,363), (39089,335), (39163,263), (39161,351), (39182,330), (3586,379), (37922,307), (39099,27), (39092,35), (39171,512)] (by decide +kernel)
private theorem r39184 : OptReplay.Span certDb 39184 39185 :=
  OptReplay.advanceRup certDb 39184 [(5231,299), (24206,363), (39183,282), (751,267), (32162,307), (23912,371), (31769,512)] (by decide +kernel)
private theorem r39185 : OptReplay.Span certDb 39185 39186 :=
  OptReplay.advanceRup certDb 39185 [(39184,290), (39180,330), (31219,512)] (by decide +kernel)
private theorem r39186 : OptReplay.Span certDb 39186 39187 :=
  OptReplay.advanceRup certDb 39186 [(25141,15), (34619,87), (1081,55), (35111,111), (38509,7), (6500,31), (25084,63), (25983,71), (24854,22), (37137,39), (1047,127), (7309,46), (6556,79), (39119,347), (39169,314), (39179,322), (39181,258), (39185,512)] (by decide +kernel)
private theorem r39187 : OptReplay.Span certDb 39187 39188 :=
  OptReplay.advanceRup certDb 39187 [(39180,330), (31219,512)] (by decide +kernel)
private theorem r39188 : OptReplay.Span certDb 39188 39189 :=
  OptReplay.advanceRup certDb 39188 [(21313,299), (573,355), (751,267), (32162,307), (7504,362), (7491,338), (4390,512)] (by decide +kernel)
private theorem r39189 : OptReplay.Span certDb 39189 39190 :=
  OptReplay.advanceRup certDb 39189 [(19885,107), (1139,67), (1141,51), (34980,91), (23571,43), (7339,366), (7319,326), (7312,310), (38454,287), (7291,26), (1138,75), (37271,512)] (by decide +kernel)
private theorem r39190 : OptReplay.Span certDb 39190 39191 :=
  OptReplay.advanceRup certDb 39190 [(3251,383), (23538,512)] (by decide +kernel)
private theorem r39191 : OptReplay.Span certDb 39191 39192 :=
  OptReplay.advanceRup certDb 39191 [(762,255), (5617,191), (5611,207), (7358,158), (1246,188), (1249,204), (33261,236), (33029,245), (34610,512)] (by decide +kernel)
private theorem r39192 : OptReplay.Span certDb 39192 39193 :=
  OptReplay.advanceRup certDb 39192 [(6500,31), (38509,7), (24854,22), (1047,127), (35111,111), (25141,15), (25084,63), (7309,46), (6556,79), (25983,71), (1081,55), (34619,87), (7356,166), (35309,183), (39191,215), (1252,212), (7398,206), (7357,150), (5625,159), (5632,191), (35462,512)] (by decide +kernel)
private theorem r39193 : OptReplay.Span certDb 39193 39194 :=
  OptReplay.advanceRup certDb 39193 [(6500,31), (38509,7), (24854,22), (39192,174), (38784,239), (7414,206), (950,215), (5624,151), (7357,512)] (by decide +kernel)
private theorem r39194 : OptReplay.Span certDb 39194 39195 :=
  OptReplay.advanceRup certDb 39194 [(1240,166), (19354,512)] (by decide +kernel)
private theorem r39195 : OptReplay.Span certDb 39195 39196 :=
  OptReplay.advanceRup certDb 39195 [(1005,189), (5875,197), (1246,190), (8898,166), (1002,512)] (by decide +kernel)
private theorem r39196 : OptReplay.Span certDb 39196 39197 :=
  OptReplay.advanceRup certDb 39196 [(35309,183), (35431,215), (5620,207), (7398,512)] (by decide +kernel)
private theorem r39197 : OptReplay.Span certDb 39197 39198 :=
  OptReplay.advanceRup certDb 39197 [(825,143), (817,231), (35810,39), (19068,127), (25097,71), (1087,87), (37031,63), (7300,94), (1079,111), (7321,102), (1089,55), (1261,236), (39196,199), (39193,134), (7414,206), (5635,159), (5611,215), (1237,156), (1252,212), (35365,253), (8877,132), (964,173), (35370,512)] (by decide +kernel)
private theorem r39198 : OptReplay.Span certDb 39198 39199 :=
  OptReplay.advanceRup certDb 39198 [(25097,71), (1087,87), (37031,63), (35810,39), (7300,94), (1079,111), (7321,102), (35309,183), (817,231), (825,143), (39197,238), (814,151), (5575,191), (5573,199), (7375,158), (39193,134), (5579,512)] (by decide +kernel)
private theorem r39199 : OptReplay.Span certDb 39199 39200 :=
  OptReplay.advanceRup certDb 39199 [(35309,183), (5819,207), (7398,214), (8601,191), (6050,223), (35261,512)] (by decide +kernel)
private theorem r39200 : OptReplay.Span certDb 39200 39201 :=
  OptReplay.advanceRup certDb 39200 [(1239,418), (7329,114), (27415,467), (38360,443), (34244,512)] (by decide +kernel)
private theorem r39201 : OptReplay.Span certDb 39201 39202 :=
  OptReplay.advanceRup certDb 39201 [(7554,500), (1239,418), (34406,512)] (by decide +kernel)
private theorem r39202 : OptReplay.Span certDb 39202 39203 :=
  OptReplay.advanceRup certDb 39202 [(27844,297), (575,329), (499,289), (36493,257), (4159,265), (7447,512)] (by decide +kernel)
private theorem r39203 : OptReplay.Span certDb 39203 39204 :=
  OptReplay.advanceRup certDb 39203 [(38064,75), (6963,19), (38655,512)] (by decide +kernel)
private theorem r39204 : OptReplay.Span certDb 39204 39205 :=
  OptReplay.advanceRup certDb 39204 [(392,287), (28024,335), (14028,512)] (by decide +kernel)
private theorem r39205 : OptReplay.Span certDb 39205 39206 :=
  OptReplay.advanceRup certDb 39205 [(87,493), (18481,421), (1953,445), (25932,485), (7548,412), (27621,477), (290,461), (31434,509), (2910,469), (7563,428), (37759,512)] (by decide +kernel)
private theorem r39206 : OptReplay.Span certDb 39206 39207 :=
  OptReplay.advanceRup certDb 39206 [(87,493), (89,485), (31451,461), (7568,512)] (by decide +kernel)
private theorem r39207 : OptReplay.Span certDb 39207 39208 :=
  OptReplay.advanceRup certDb 39207 [(98,405), (93,469), (1967,389), (7533,512)] (by decide +kernel)
private theorem r39208 : OptReplay.Span certDb 39208 39209 :=
  OptReplay.advanceRup certDb 39208 [(6165,205), (36353,512)] (by decide +kernel)
private theorem r39209 : OptReplay.Span certDb 39209 39210 :=
  OptReplay.advanceRup certDb 39209 [(2109,497), (35702,505), (24416,512)] (by decide +kernel)
private theorem r39210 : OptReplay.Span certDb 39210 39211 :=
  OptReplay.advanceRup certDb 39210 [(1013,185), (997,193), (22864,161), (7383,512)] (by decide +kernel)
private theorem r39211 : OptReplay.Span certDb 39211 39212 :=
  OptReplay.advanceRup certDb 39211 [(1009,189), (788,221), (5465,213), (5473,197), (7387,164), (38859,512)] (by decide +kernel)
private theorem r39212 : OptReplay.Span certDb 39212 39213 :=
  OptReplay.advanceRup certDb 39212 [(38172,413), (21,501), (38173,444), (38464,396), (36869,421), (1494,437), (1461,485), (7554,512)] (by decide +kernel)
private theorem r39213 : OptReplay.Span certDb 39213 39214 :=
  OptReplay.advanceRup certDb 39213 [(31434,413), (28004,429), (1461,461), (20469,477), (7562,436), (38838,444), (1465,512)] (by decide +kernel)
private theorem r39214 : OptReplay.Span certDb 39214 39215 :=
  OptReplay.advanceRup certDb 39214 [(7346,384), (13993,392), (28493,448), (2842,512)] (by decide +kernel)
private theorem r39215 : OptReplay.Span certDb 39215 39216 :=
  OptReplay.advanceRup certDb 39215 [(971,169), (6142,185), (36878,233), (7393,512)] (by decide +kernel)
private theorem r39216 : OptReplay.Span certDb 39216 39217 :=
  OptReplay.advanceRup certDb 39216 [(38612,185), (1030,169), (7393,512)] (by decide +kernel)
private theorem r39217 : OptReplay.Span certDb 39217 39218 :=
  OptReplay.advanceRup certDb 39217 [(39216,137), (7361,240), (844,225), (5741,201), (7410,192), (5744,512)] (by decide +kernel)
private theorem r39218 : OptReplay.Span certDb 39218 39219 :=
  OptReplay.advanceRup certDb 39218 [(7558,424), (34736,512)] (by decide +kernel)
private theorem r39219 : OptReplay.Span certDb 39219 39220 :=
  OptReplay.advanceRup certDb 39219 [(19,501), (36904,421), (39213,512)] (by decide +kernel)
private theorem r39220 : OptReplay.Span certDb 39220 39221 :=
  OptReplay.advanceRup certDb 39220 [(34305,493), (27729,512)] (by decide +kernel)
private theorem r39221 : OptReplay.Span certDb 39221 39222 :=
  OptReplay.advanceRup certDb 39221 [(1670,481), (1645,489), (23237,433), (7430,484), (7400,436), (184,512)] (by decide +kernel)
private theorem r39222 : OptReplay.Span certDb 39222 39223 :=
  OptReplay.advanceRup certDb 39222 [(996,193), (5922,185), (14047,512)] (by decide +kernel)
private theorem r39223 : OptReplay.Span certDb 39223 39224 :=
  OptReplay.advanceRup certDb 39223 [(34645,440), (1635,497), (24071,512)] (by decide +kernel)
private theorem r39224 : OptReplay.Span certDb 39224 39225 :=
  OptReplay.advanceRup certDb 39224 [(7392,168), (7421,240), (7349,128), (5737,185), (914,153), (7371,512)] (by decide +kernel)
private theorem r39225 : OptReplay.Span certDb 39225 39226 :=
  OptReplay.advanceRup certDb 39225 [(21449,420), (24320,512)] (by decide +kernel)
private theorem r39226 : OptReplay.Span certDb 39226 39227 :=
  OptReplay.advanceRup certDb 39226 [(1645,489), (23237,512)] (by decide +kernel)
private theorem r39227 : OptReplay.Span certDb 39227 39228 :=
  OptReplay.advanceRup certDb 39227 [(3088,417), (39223,512)] (by decide +kernel)
private theorem r39228 : OptReplay.Span certDb 39228 39229 :=
  OptReplay.advanceRup certDb 39228 [(1257,482), (17719,403), (28486,451), (99,499), (21381,466), (1263,114), (27415,427), (1242,42), (1191,11), (32485,91), (32744,19), (1189,51), (20267,58), (18151,26), (32778,512)] (by decide +kernel)
private theorem r39229 : OptReplay.Span certDb 39229 39230 :=
  OptReplay.advanceRup certDb 39229 [(1138,27), (38064,51), (8885,442), (26251,427), (31654,114), (1242,42), (32485,91), (27424,512)] (by decide +kernel)
private theorem r39230 : OptReplay.Span certDb 39230 39231 :=
  OptReplay.advanceRup certDb 39230 [(24535,404), (20104,445), (36569,107), (1260,490), (39228,98), (38064,51), (1138,27), (1236,410), (18151,483), (39229,402), (35218,499), (2393,427), (21384,418), (1242,42), (36958,512)] (by decide +kernel)
private theorem r39231 : OptReplay.Span certDb 39231 39232 :=
  OptReplay.advanceRup certDb 39231 [(7424,244), (37145,87), (35009,95), (1252,214), (1255,222), (915,512)] (by decide +kernel)
private theorem r39232 : OptReplay.Span certDb 39232 39233 :=
  OptReplay.advanceRup certDb 39232 [(918,159), (35962,231), (35967,167), (36751,239), (1258,102), (1240,38), (1261,110), (37699,512)] (by decide +kernel)
private theorem r39233 : OptReplay.Span certDb 39233 39234 :=
  OptReplay.advanceRup certDb 39233 [(37958,339), (3502,379), (4044,323), (24145,298), (33527,512)] (by decide +kernel)
private theorem r39234 : OptReplay.Span certDb 39234 39235 :=
  OptReplay.advanceRup certDb 39234 [(607,323), (413,379), (480,339), (27423,283), (7452,354), (7451,274), (3998,512)] (by decide +kernel)
private theorem r39235 : OptReplay.Span certDb 39235 39236 :=
  OptReplay.advanceRup certDb 39235 [(6171,205), (1249,78), (1038,133), (1037,141), (6199,165), (7353,172), (872,237), (6069,221), (922,167), (37182,239), (923,159), (1240,38), (35979,15), (1261,110), (8882,94), (37786,512)] (by decide +kernel)
private theorem r39236 : OptReplay.Span certDb 39236 39237 :=
  OptReplay.advanceRup certDb 39236 [(525,363), (22544,275), (33399,512)] (by decide +kernel)
private theorem r39237 : OptReplay.Span certDb 39237 39238 :=
  OptReplay.advanceRup certDb 39237 [(583,335), (21937,359), (31186,512)] (by decide +kernel)
private theorem r39238 : OptReplay.Span certDb 39238 39239 :=
  OptReplay.advanceRup certDb 39238 [(6856,103), (6714,111), (32983,239), (1261,512)] (by decide +kernel)
private theorem r39239 : OptReplay.Span certDb 39239 39240 :=
  OptReplay.advanceRup certDb 39239 [(1252,214), (915,207), (1249,78), (818,247), (828,237), (840,141), (32948,229), (7413,196), (7366,156), (6199,165), (39235,191), (1246,62), (36936,23), (37326,151), (39238,95), (35984,158), (5930,231), (6031,183), (1258,102), (7388,166), (1129,55), (1106,111), (28826,118), (28600,47), (1046,127), (35286,31), (35311,512)] (by decide +kernel)
private theorem r39240 : OptReplay.Span certDb 39240 39241 :=
  OptReplay.advanceRup certDb 39240 [(915,207), (37182,239), (6029,151), (36922,94), (1261,110), (1234,22), (6716,512)] (by decide +kernel)
private theorem r39241 : OptReplay.Span certDb 39241 39242 :=
  OptReplay.advanceRup certDb 39241 [(20469,485), (34305,493), (27,469), (27638,27), (27746,59), (27741,512)] (by decide +kernel)
private theorem r39242 : OptReplay.Span certDb 39242 39243 :=
  OptReplay.advanceRup certDb 39242 [(27317,451), (27,469), (27746,59), (39241,115), (1245,442), (27717,512)] (by decide +kernel)
private theorem r39243 : OptReplay.Span certDb 39243 39244 :=
  OptReplay.advanceRup certDb 39243 [(27415,427), (27,469), (27746,59), (39242,458), (1245,442), (27736,512)] (by decide +kernel)
private theorem r39244 : OptReplay.Span certDb 39244 39245 :=
  OptReplay.advanceRup certDb 39244 [(38608,453), (38361,389), (27,469), (7533,404), (1482,437), (21485,397), (20,501), (37901,445), (34305,493), (29,413), (16942,507), (37976,466), (27317,451), (28338,114), (34747,475), (19967,403), (27736,443), (7553,418), (36818,99), (2599,483), (1257,512)] (by decide +kernel)
private theorem r39245 : OptReplay.Span certDb 39245 39246 :=
  OptReplay.advanceRup certDb 39245 [(1124,107), (1206,51), (34528,99), (33452,26), (20265,10), (35843,512)] (by decide +kernel)
private theorem r39246 : OptReplay.Span certDb 39246 39247 :=
  OptReplay.advanceRup certDb 39246 [(37182,191), (38785,175), (1246,188), (1243,172), (873,512)] (by decide +kernel)
private theorem r39247 : OptReplay.Span certDb 39247 39248 :=
  OptReplay.advanceRup certDb 39247 [(33537,127), (25632,7), (37949,103), (38596,39), (7336,358), (7296,294), (552,512)] (by decide +kernel)
private theorem r39248 : OptReplay.Span certDb 39248 39249 :=
  OptReplay.advanceRup certDb 39248 [(37182,239), (33310,247), (38817,512)] (by decide +kernel)
private theorem r39249 : OptReplay.Span certDb 39249 39250 :=
  OptReplay.advanceRup certDb 39249 [(32325,286), (32038,382), (3338,512)] (by decide +kernel)
private theorem r39250 : OptReplay.Span certDb 39250 39251 :=
  OptReplay.advanceRup certDb 39250 [(32179,379), (29403,363), (4637,315), (37732,299), (7492,512)] (by decide +kernel)
private theorem r39251 : OptReplay.Span certDb 39251 39252 :=
  OptReplay.advanceRup certDb 39251 [(277,465), (26481,385), (22898,409), (34479,505), (19329,433), (35219,497), (25636,473), (7528,480), (32233,512)] (by decide +kernel)
private theorem r39252 : OptReplay.Span certDb 39252 39253 :=
  OptReplay.advanceRup certDb 39252 [(34305,509), (25673,421), (27298,461), (36408,428), (23508,469), (25396,445), (35385,437), (24866,512)] (by decide +kernel)
private theorem r39253 : OptReplay.Span certDb 39253 39254 :=
  OptReplay.advanceRup certDb 39253 [(6510,119), (28958,512)] (by decide +kernel)
private theorem r39254 : OptReplay.Span certDb 39254 39255 :=
  OptReplay.advanceRup certDb 39254 [(37054,103), (34823,111), (37967,15), (7336,358), (7281,118), (3281,383), (36984,127), (7345,512)] (by decide +kernel)
private theorem r39255 : OptReplay.Span certDb 39255 39256 :=
  OptReplay.advanceRup certDb 39255 [(1234,148), (30851,237), (1261,238), (36751,158), (36747,512)] (by decide +kernel)
private theorem r39256 : OptReplay.Span certDb 39256 39257 :=
  OptReplay.advanceRup certDb 39256 [(35636,183), (36328,247), (33715,231), (5806,167), (7388,512)] (by decide +kernel)
private theorem r39257 : OptReplay.Span certDb 39257 39258 :=
  OptReplay.advanceRup certDb 39257 [(39255,150), (39256,239), (1261,236), (30853,213), (30852,215), (1252,512)] (by decide +kernel)
private theorem r39258 : OptReplay.Span certDb 39258 39259 :=
  OptReplay.advanceRup certDb 39258 [(39257,220), (30843,237), (33482,245), (1261,238), (34390,189), (37182,191), (1246,512)] (by decide +kernel)
private theorem r39259 : OptReplay.Span certDb 39259 39260 :=
  OptReplay.advanceRup certDb 39259 [(27624,375), (7345,382), (13992,350), (3294,512)] (by decide +kernel)
private theorem r39260 : OptReplay.Span certDb 39260 39261 :=
  OptReplay.advanceRup certDb 39260 [(720,287), (1126,43), (38357,67), (7305,302), (7319,326), (3337,383), (5291,263), (17728,270), (23641,512)] (by decide +kernel)
private theorem r39261 : OptReplay.Span certDb 39261 39262 :=
  OptReplay.advanceRup certDb 39261 [(720,287), (698,319), (755,263), (36789,366), (36788,512)] (by decide +kernel)
private theorem r39262 : OptReplay.Span certDb 39262 39263 :=
  OptReplay.advanceRup certDb 39262 [(610,323), (480,339), (4020,275), (7451,512)] (by decide +kernel)
private theorem r39263 : OptReplay.Span certDb 39263 39264 :=
  OptReplay.advanceRup certDb 39263 [(1121,75), (21564,512)] (by decide +kernel)
private theorem r39264 : OptReplay.Span certDb 39264 39265 :=
  OptReplay.advanceRup certDb 39264 [(35286,103), (37002,87), (38944,15), (37957,39), (7271,512)] (by decide +kernel)
private theorem r39265 : OptReplay.Span certDb 39265 39266 :=
  OptReplay.advanceRup certDb 39265 [(1120,43), (1121,11), (7268,512)] (by decide +kernel)
private theorem r39266 : OptReplay.Span certDb 39266 39267 :=
  OptReplay.advanceRup certDb 39266 [(36669,18), (6851,512)] (by decide +kernel)
private theorem r39267 : OptReplay.Span certDb 39267 39268 :=
  OptReplay.advanceRup certDb 39267 [(35800,123), (39263,11), (1220,43), (39266,512)] (by decide +kernel)
private theorem r39268 : OptReplay.Span certDb 39268 39269 :=
  OptReplay.advanceRup certDb 39268 [(7492,298), (37981,274), (5038,512)] (by decide +kernel)
private theorem r39269 : OptReplay.Span certDb 39269 39270 :=
  OptReplay.advanceRup certDb 39269 [(1261,238), (37182,191), (1234,148), (36751,158), (34211,197), (29578,512)] (by decide +kernel)
private theorem r39270 : OptReplay.Span certDb 39270 39271 :=
  OptReplay.advanceRup certDb 39270 [(1261,238), (35636,183), (36328,247), (39269,150), (5806,167), (7388,230), (23535,135), (34054,512)] (by decide +kernel)
private theorem r39271 : OptReplay.Span certDb 39271 39272 :=
  OptReplay.advanceRup certDb 39271 [(35992,225), (33729,241), (5922,161), (5910,177), (7382,512)] (by decide +kernel)
private theorem r39272 : OptReplay.Span certDb 39272 39273 :=
  OptReplay.advanceRup certDb 39272 [(32640,345), (33560,377), (7511,512)] (by decide +kernel)
private theorem r39273 : OptReplay.Span certDb 39273 39274 :=
  OptReplay.advanceRup certDb 39273 [(35992,225), (33729,241), (14012,152), (14081,216), (6146,177), (8622,161), (7382,512)] (by decide +kernel)
private theorem r39274 : OptReplay.Span certDb 39274 39275 :=
  OptReplay.advanceRup certDb 39274 [(970,193), (808,249), (937,217), (36577,512)] (by decide +kernel)
private theorem r39275 : OptReplay.Span certDb 39275 39276 :=
  OptReplay.advanceRup certDb 39275 [(773,175), (5359,207), (5363,183), (7398,512)] (by decide +kernel)
private theorem r39276 : OptReplay.Span certDb 39276 39277 :=
  OptReplay.advanceRup certDb 39276 [(36876,216), (23764,512)] (by decide +kernel)
private theorem r39277 : OptReplay.Span certDb 39277 39278 :=
  OptReplay.advanceRup certDb 39277 [(34256,368), (25357,512)] (by decide +kernel)
private theorem r39278 : OptReplay.Span certDb 39278 39279 :=
  OptReplay.advanceRup certDb 39278 [(5079,335), (38539,512)] (by decide +kernel)
private theorem r39279 : OptReplay.Span certDb 39279 39280 :=
  OptReplay.advanceRup certDb 39279 [(23290,310), (23663,287), (32333,512)] (by decide +kernel)
private theorem r39280 : OptReplay.Span certDb 39280 39281 :=
  OptReplay.advanceRup certDb 39280 [(39279,334), (5085,271), (37465,375), (14015,512)] (by decide +kernel)
private theorem r39281 : OptReplay.Span certDb 39281 39282 :=
  OptReplay.advanceRup certDb 39281 [(918,223), (890,231), (978,143), (7427,350), (7431,358), (7360,270), (4516,319), (4556,303), (36740,512)] (by decide +kernel)
private theorem r39282 : OptReplay.Span certDb 39282 39283 :=
  OptReplay.advanceRup certDb 39282 [(36575,185), (879,201), (36581,512)] (by decide +kernel)
private theorem r39283 : OptReplay.Span certDb 39283 39284 :=
  OptReplay.advanceRup certDb 39283 [(35636,239), (35309,167), (821,215), (816,231), (820,223), (35429,512)] (by decide +kernel)
private theorem r39284 : OptReplay.Span certDb 39284 39285 :=
  OptReplay.advanceRup certDb 39284 [(35636,239), (36582,255), (953,175), (7399,512)] (by decide +kernel)
private theorem r39285 : OptReplay.Span certDb 39285 39286 :=
  OptReplay.advanceRup certDb 39285 [(39283,247), (38605,175), (35309,167), (925,159), (5937,231), (35582,173), (1243,46), (35228,245), (1264,118), (35744,23), (35613,149), (1234,512)] (by decide +kernel)
private theorem r39286 : OptReplay.Span certDb 39286 39287 :=
  OptReplay.advanceRup certDb 39286 [(38605,175), (35636,239), (7399,254), (35309,167), (39283,247), (39285,223), (35732,158), (894,231), (38823,119), (1264,244), (38832,212), (38827,23), (836,149), (1234,512)] (by decide +kernel)
private theorem r39287 : OptReplay.Span certDb 39287 39288 :=
  OptReplay.advanceRup certDb 39287 [(36495,312), (4697,512)] (by decide +kernel)
private theorem r39288 : OptReplay.Span certDb 39288 39289 :=
  OptReplay.advanceRup certDb 39288 [(1010,185), (1020,161), (6018,193), (7383,512)] (by decide +kernel)
private theorem r39289 : OptReplay.Span certDb 39289 39290 :=
  OptReplay.advanceRup certDb 39289 [(780,253), (1243,46), (7397,188), (38291,39), (5689,165), (1240,512)] (by decide +kernel)
private theorem r39290 : OptReplay.Span certDb 39290 39291 :=
  OptReplay.advanceRup certDb 39290 [(824,247), (1264,244), (35636,239), (1001,191), (7399,254), (5371,223), (1034,159), (35309,167), (832,221), (1255,94), (38824,237), (39289,172), (5688,189), (5662,229), (1246,62), (1258,102), (38592,512)] (by decide +kernel)
private theorem r39291 : OptReplay.Span certDb 39291 39292 :=
  OptReplay.advanceRup certDb 39291 [(35636,239), (35309,167), (37117,95), (1255,220), (33109,229), (5674,205), (38603,31), (17266,165), (1249,78), (34844,39), (1240,512)] (by decide +kernel)
private theorem r39292 : OptReplay.Span certDb 39292 39293 :=
  OptReplay.advanceRup certDb 39292 [(39290,213), (1252,86), (824,247), (1264,244), (35636,239), (1001,191), (7399,254), (5371,223), (1034,159), (39291,63), (1246,188), (5679,221), (873,237), (5668,229), (1255,94), (1261,110), (1258,102), (1145,79), (35910,512)] (by decide +kernel)
private theorem r39293 : OptReplay.Span certDb 39293 39294 :=
  OptReplay.advanceRup certDb 39293 [(35636,239), (1001,191), (7399,254), (5371,223), (1034,159), (824,247), (1264,244), (39290,213), (1252,86), (39292,173), (1243,46), (23484,79), (1249,204), (35250,157), (1237,30), (35281,94), (20164,38), (38291,512)] (by decide +kernel)
private theorem r39294 : OptReplay.Span certDb 39294 39295 :=
  OptReplay.advanceRup certDb 39294 [(5857,165), (5858,157), (17538,126), (1240,38), (1237,30), (35812,23), (36984,512)] (by decide +kernel)
private theorem r39295 : OptReplay.Span certDb 39295 39296 :=
  OptReplay.advanceRup certDb 39295 [(1080,15), (37406,55), (1045,127), (38578,62), (23547,103), (37403,38), (36589,512)] (by decide +kernel)
private theorem r39296 : OptReplay.Span certDb 39296 39297 :=
  OptReplay.advanceRup certDb 39296 [(1255,220), (35636,239), (35309,167), (39295,111), (1261,236), (39294,173), (1243,46), (38977,127), (6556,23), (36589,39), (34359,149), (1234,512)] (by decide +kernel)
private theorem r39297 : OptReplay.Span certDb 39297 39298 :=
  OptReplay.advanceRup certDb 39297 [(929,157), (5852,189), (5854,149), (7374,512)] (by decide +kernel)
private theorem r39298 : OptReplay.Span certDb 39298 39299 :=
  OptReplay.advanceRup certDb 39298 [(35636,239), (954,151), (39284,190), (6105,199), (7414,230), (1000,159), (953,175), (821,247), (1255,220), (35309,167), (39296,79), (1249,204), (37417,181), (929,157), (1237,30), (39297,237), (1261,110), (37406,55), (37795,103), (37405,38), (34823,512)] (by decide +kernel)
private theorem r39299 : OptReplay.Span certDb 39299 39300 :=
  OptReplay.advanceRup certDb 39299 [(1255,220), (35636,239), (35309,167), (954,151), (39298,86), (1087,23), (37002,79), (1234,148), (1249,204), (5854,237), (6062,189), (928,197), (1261,110), (6480,63), (6481,47), (8898,70), (25642,512)] (by decide +kernel)
private theorem r39300 : OptReplay.Span certDb 39300 39301 :=
  OptReplay.advanceRup certDb 39300 [(1255,220), (35636,239), (35309,167), (926,213), (37417,181), (928,197), (1252,86), (39297,237), (1261,110), (6480,63), (6481,47), (1243,172), (25642,71), (6061,189), (8898,512)] (by decide +kernel)
private theorem r39301 : OptReplay.Span certDb 39301 39302 :=
  OptReplay.advanceRup certDb 39301 [(35636,239), (1255,220), (39299,215), (38605,175), (39300,205), (1249,78), (37002,87), (39295,111), (1252,212), (1261,236), (5850,173), (5829,229), (5851,149), (1243,46), (28600,103), (6556,23), (1258,230), (1234,150), (816,247), (5366,255), (7425,512)] (by decide +kernel)
private theorem r39302 : OptReplay.Span certDb 39302 39303 :=
  OptReplay.advanceRup certDb 39302 [(816,231), (826,151), (39283,190), (36454,198), (5627,512)] (by decide +kernel)
private theorem r39303 : OptReplay.Span certDb 39303 39304 :=
  OptReplay.advanceRup certDb 39303 [(37284,31), (25141,15), (24062,22), (37137,39), (38509,7), (7271,512)] (by decide +kernel)
private theorem r39304 : OptReplay.Span certDb 39304 39305 :=
  OptReplay.advanceRup certDb 39304 [(1047,127), (35636,239), (35309,167), (37284,31), (39303,103), (7273,6), (38304,39), (1240,164), (37566,54), (6526,63), (6523,71), (32668,79), (19356,205), (1249,512)] (by decide +kernel)
private theorem r39305 : OptReplay.Span certDb 39305 39306 :=
  OptReplay.advanceRup certDb 39305 [(7273,30), (1148,79), (33554,39), (1249,204), (1240,164), (866,229), (5871,181), (8895,512)] (by decide +kernel)
private theorem r39306 : OptReplay.Span certDb 39306 39307 :=
  OptReplay.advanceRup certDb 39306 [(34619,87), (25141,15), (1047,127), (35309,167), (39304,46), (6531,7), (38055,55), (39305,102), (34845,39), (6500,31), (25084,63), (1240,164), (25983,71), (32668,79), (19356,205), (1249,512)] (by decide +kernel)
private theorem r39307 : OptReplay.Span certDb 39307 39308 :=
  OptReplay.advanceRup certDb 39307 [(6174,189), (6170,197), (8898,512)] (by decide +kernel)
private theorem r39308 : OptReplay.Span certDb 39308 39309 :=
  OptReplay.advanceRup certDb 39308 [(39286,214), (39284,512)] (by decide +kernel)
private theorem r39309 : OptReplay.Span certDb 39309 39310 :=
  OptReplay.advanceRup certDb 39309 [(1000,191), (1017,151), (39308,512)] (by decide +kernel)
private theorem r39310 : OptReplay.Span certDb 39310 39311 :=
  OptReplay.advanceRup certDb 39310 [(35636,239), (35309,167), (39306,237), (1261,110), (6473,79), (1079,23), (37361,71), (1249,204), (23559,63), (36599,39), (39307,165), (1240,512)] (by decide +kernel)
private theorem r39311 : OptReplay.Span certDb 39311 39312 :=
  OptReplay.advanceRup certDb 39311 [(929,221), (5685,213), (5647,237), (5698,149), (5400,253), (1261,110), (1234,22), (36355,512)] (by decide +kernel)
private theorem r39312 : OptReplay.Span certDb 39312 39313 :=
  OptReplay.advanceRup certDb 39312 [(1147,71), (32530,15), (1264,244), (35636,239), (35309,167), (6988,55), (6716,111), (1261,236), (33020,229), (5652,189), (828,149), (5654,181), (17629,102), (35028,63), (8898,196), (37137,39), (5649,165), (1240,512)] (by decide +kernel)
private theorem r39313 : OptReplay.Span certDb 39313 39314 :=
  OptReplay.advanceRup certDb 39313 [(998,175), (35636,239), (35309,167), (39310,119), (1264,244), (39311,205), (1249,78), (1145,87), (39312,23), (23484,47), (37437,39), (1234,148), (1243,172), (1240,164), (6208,512)] (by decide +kernel)
private theorem r39314 : OptReplay.Span certDb 39314 39315 :=
  OptReplay.advanceRup certDb 39314 [(35309,167), (35636,239), (998,175), (35732,255), (7425,214), (1237,156), (39313,95), (1255,220), (39299,119), (929,205), (1264,244), (36206,7), (1249,78), (5640,237), (5683,149), (5682,181), (5659,229), (1261,110), (1234,22), (1106,103), (23555,55), (8895,512)] (by decide +kernel)
private theorem r39315 : OptReplay.Span certDb 39315 39316 :=
  OptReplay.advanceRup certDb 39315 [(39302,247), (35636,239), (39301,94), (39306,237), (6477,111), (1261,512)] (by decide +kernel)
private theorem r39316 : OptReplay.Span certDb 39316 39317 :=
  OptReplay.advanceRup certDb 39316 [(1264,244), (1261,236), (7281,22), (7321,102), (777,253), (5641,213), (6876,87), (8904,512)] (by decide +kernel)
private theorem r39317 : OptReplay.Span certDb 39317 39318 :=
  OptReplay.advanceRup certDb 39317 [(1148,79), (1055,127), (33503,15), (32550,63), (28972,71), (1249,204), (39316,110), (37795,103), (33395,38), (35810,23), (33554,86), (32917,221), (38291,47), (1234,148), (6974,55), (32882,512)] (by decide +kernel)
private theorem r39318 : OptReplay.Span certDb 39318 39319 :=
  OptReplay.advanceRup certDb 39318 [(36206,7), (1255,220), (36319,127), (7330,86), (35467,23), (1234,148), (5675,205), (5680,189), (5677,197), (1249,78), (8898,70), (1108,512)] (by decide +kernel)
private theorem r39319 : OptReplay.Span certDb 39319 39320 :=
  OptReplay.advanceRup certDb 39319 [(39309,159), (39302,247), (35636,239), (35309,167), (39308,190), (998,175), (35732,255), (7425,214), (6105,199), (7414,230), (39314,30), (39315,119), (1264,244), (39317,95), (1255,220), (38603,63), (39318,111), (34277,71), (37968,22), (7300,38), (35810,78), (36784,87), (35812,512)] (by decide +kernel)
private theorem r39320 : OptReplay.Span certDb 39320 39321 :=
  OptReplay.advanceRup certDb 39320 [(39319,150), (39302,247), (954,215), (7425,254), (5366,231), (38605,175), (1001,191), (39309,159), (35636,239), (35309,167), (39315,119), (1264,244), (39290,213), (1252,86), (33939,7), (37949,103), (35468,23), (1258,228), (39293,148), (830,181), (32948,220), (5675,205), (35482,173), (7396,512)] (by decide +kernel)
private theorem r39321 : OptReplay.Span certDb 39321 39322 :=
  OptReplay.advanceRup certDb 39321 [(39309,159), (39320,31), (1237,156), (39319,150), (39302,247), (954,215), (7425,254), (5366,231), (38605,175), (1001,191), (35636,239), (35309,167), (1264,244), (39290,213), (1252,86), (35468,23), (35250,205), (39293,148), (1249,78), (35482,173), (35629,512)] (by decide +kernel)
private theorem r39322 : OptReplay.Span certDb 39322 39323 :=
  OptReplay.advanceRup certDb 39322 [(39302,247), (39309,159), (39320,31), (1237,156), (39321,118), (39301,94), (39310,512)] (by decide +kernel)
private theorem r39323 : OptReplay.Span certDb 39323 39324 :=
  OptReplay.advanceRup certDb 39323 [(976,159), (975,175), (949,215), (889,231), (35636,239), (34619,87), (1252,212), (35466,150), (35395,111), (35929,63), (1261,236), (1246,188), (35930,512)] (by decide +kernel)
private theorem r39324 : OptReplay.Span certDb 39324 39325 :=
  OptReplay.advanceRup certDb 39324 [(976,159), (975,175), (949,215), (889,231), (35636,239), (39323,95), (1255,220), (35359,78), (934,189), (37002,87), (39295,111), (1246,62), (1261,236), (35928,512)] (by decide +kernel)
private theorem r39325 : OptReplay.Span certDb 39325 39326 :=
  OptReplay.advanceRup certDb 39325 [(975,175), (949,215), (889,231), (35636,239), (39324,30), (35276,78), (37002,87), (1148,95), (1252,212), (1255,220), (35272,512)] (by decide +kernel)
private theorem r39326 : OptReplay.Span certDb 39326 39327 :=
  OptReplay.advanceRup certDb 39326 [(976,159), (975,175), (949,215), (889,231), (35636,239), (39325,157), (1237,30), (35276,78), (37002,87), (1148,95), (39295,111), (35286,103), (1252,212), (1255,220), (1261,236), (1258,228), (5829,512)] (by decide +kernel)
private theorem r39327 : OptReplay.Span certDb 39327 39328 :=
  OptReplay.advanceRup certDb 39327 [(1264,244), (976,159), (975,175), (949,215), (889,231), (35636,239), (35309,167), (1255,220), (36206,7), (36480,253), (832,213), (1252,86), (35470,150), (33537,127), (37949,103), (35929,63), (36612,189), (1246,512)] (by decide +kernel)
private theorem r39328 : OptReplay.Span certDb 39328 39329 :=
  OptReplay.advanceRup certDb 39328 [(39327,94), (28972,71), (32550,63), (1148,79), (1264,244), (976,159), (975,175), (949,215), (889,231), (35636,239), (35309,167), (35470,150), (33939,7), (37949,103), (35468,23), (20164,38), (38627,111), (7321,512)] (by decide +kernel)
private theorem r39329 : OptReplay.Span certDb 39329 39330 :=
  OptReplay.advanceRup certDb 39329 [(949,215), (35309,167), (39327,94), (32550,63), (28972,71), (1246,188), (39328,87), (33554,39), (1240,164), (38642,512)] (by decide +kernel)
private theorem r39330 : OptReplay.Span certDb 39330 39331 :=
  OptReplay.advanceRup certDb 39330 [(976,159), (975,175), (949,215), (889,231), (35636,239), (35466,150), (5690,189), (35929,63), (1246,512)] (by decide +kernel)
private theorem r39331 : OptReplay.Span certDb 39331 39332 :=
  OptReplay.advanceRup certDb 39331 [(1145,79), (37117,63), (35252,229), (7288,54), (1258,102), (35877,512)] (by decide +kernel)
private theorem r39332 : OptReplay.Span certDb 39332 39333 :=
  OptReplay.advanceRup certDb 39332 [(35636,239), (35309,167), (39322,206), (889,231), (949,215), (975,175), (976,159), (5622,247), (6157,191), (35471,198), (39326,119), (1264,244), (39329,31), (1237,156), (39330,213), (1252,86), (35470,150), (34439,71), (35468,23), (35250,205), (39331,95), (35929,63), (7300,38), (33443,512)] (by decide +kernel)
private theorem r39333 : OptReplay.Span certDb 39333 39334 :=
  OptReplay.advanceRup certDb 39333 [(35636,239), (39332,222), (919,207), (5937,231), (35969,191), (7414,198), (39308,150), (6191,175), (5371,255), (7399,512)] (by decide +kernel)
private theorem r39334 : OptReplay.Span certDb 39334 39335 :=
  OptReplay.advanceRup certDb 39334 [(39333,143), (35636,239), (5371,151), (761,247), (7367,512)] (by decide +kernel)
private theorem r39335 : OptReplay.Span certDb 39335 39336 :=
  OptReplay.advanceRup certDb 39335 [(1246,188), (5701,165), (1240,38), (34844,79), (33442,512)] (by decide +kernel)
private theorem r39336 : OptReplay.Span certDb 39336 39337 :=
  OptReplay.advanceRup certDb 39336 [(34844,79), (32985,111), (1249,204), (1261,236), (5647,512)] (by decide +kernel)
private theorem r39337 : OptReplay.Span certDb 39337 39338 :=
  OptReplay.advanceRup certDb 39337 [(35636,239), (35309,167), (34439,71), (39335,62), (37117,95), (36206,7), (39336,39), (1240,164), (32419,14), (38662,102), (5697,205), (1249,78), (1169,47), (6316,127), (1106,111), (17620,237), (1261,512)] (by decide +kernel)
private theorem r39338 : OptReplay.Span certDb 39338 39339 :=
  OptReplay.advanceRup certDb 39338 [(1264,244), (1252,212), (835,181), (5690,189), (5685,205), (5663,229), (1246,62), (1249,78), (28826,103), (8895,54), (24962,6), (24178,15), (20405,71), (23623,127), (25993,110), (37018,512)] (by decide +kernel)
private theorem r39339 : OptReplay.Span certDb 39339 39340 :=
  OptReplay.advanceRup certDb 39339 [(33939,7), (37949,103), (37951,38), (36784,23), (37117,95), (7232,15), (20453,79), (35774,205), (1249,512)] (by decide +kernel)
private theorem r39340 : OptReplay.Span certDb 39340 39341 :=
  OptReplay.advanceRup certDb 39340 [(35969,191), (35636,239), (39334,255), (7399,174), (5608,247), (1264,244), (953,215), (35309,167), (39338,86), (39337,30), (33939,7), (33537,127), (37949,103), (37951,38), (36784,23), (38596,110), (39339,63), (1246,188), (1009,149), (5669,229), (934,221), (1006,181), (8895,54), (33951,15), (1168,79), (23493,47), (6974,95), (1249,204), (33375,512)] (by decide +kernel)
private theorem r39341 : OptReplay.Span certDb 39341 39342 :=
  OptReplay.advanceRup certDb 39341 [(1264,244), (38582,71), (8882,140), (16480,164), (839,512)] (by decide +kernel)
private theorem r39342 : OptReplay.Span certDb 39342 39343 :=
  OptReplay.advanceRup certDb 39342 [(1249,204), (35969,191), (35636,239), (39334,255), (7399,174), (5608,247), (1264,244), (6046,159), (39340,157), (1237,30), (39339,63), (1246,188), (33939,7), (37949,103), (37951,38), (33537,127), (39333,143), (7367,150), (35309,167), (6974,55), (38291,47), (32885,229), (33418,181), (8895,512)] (by decide +kernel)
private theorem r39343 : OptReplay.Span certDb 39343 39344 :=
  OptReplay.advanceRup certDb 39343 [(35636,239), (35969,191), (39334,255), (7399,174), (6046,159), (39340,157), (1237,30), (33537,127), (33939,7), (37949,103), (37951,38), (38596,110), (35309,167), (5608,247), (1264,244), (39339,63), (1246,188), (38597,221), (36784,23), (6042,199), (1249,204), (37318,197), (39342,95), (38582,71), (39341,14), (16480,164), (33315,173), (1216,47), (5405,253), (8889,512)] (by decide +kernel)
private theorem r39344 : OptReplay.Span certDb 39344 39345 :=
  OptReplay.advanceRup certDb 39344 [(35969,191), (35636,239), (39334,255), (7399,174), (6046,159), (39340,157), (1237,30), (5608,247), (1264,244), (39333,143), (7367,150), (6042,199), (35309,167), (33939,7), (33537,127), (37949,103), (39339,63), (37951,38), (1246,188), (38596,110), (38597,221), (39343,78), (1148,95), (33606,55), (1169,47), (1167,71), (33922,229), (33139,181), (8895,512)] (by decide +kernel)
private theorem r39345 : OptReplay.Span certDb 39345 39346 :=
  OptReplay.advanceRup certDb 39345 [(35636,239), (35969,191), (39334,255), (7399,174), (6042,199), (7414,230), (6046,159), (953,215), (5608,247), (35309,167), (1264,244), (39340,157), (1237,30), (39344,87), (1252,212), (835,181), (836,149), (7374,188), (33076,165), (38565,205), (1240,38), (1249,78), (35812,23), (35856,512)] (by decide +kernel)
private theorem r39346 : OptReplay.Span certDb 39346 39347 :=
  OptReplay.advanceRup certDb 39346 [(35636,239), (35309,167), (1148,95), (33606,55), (35286,103), (39295,111), (17622,237), (1261,512)] (by decide +kernel)
private theorem r39347 : OptReplay.Span certDb 39347 39348 :=
  OptReplay.advanceRup certDb 39347 [(35309,167), (35636,239), (35969,191), (39334,255), (7399,174), (6046,159), (953,215), (6042,199), (7414,230), (39345,118), (5608,247), (37391,39), (1240,164), (1252,212), (5689,245), (1005,181), (39346,31), (1237,156), (32668,62), (5989,229), (38590,103), (8895,54), (6526,95), (6489,111), (37399,512)] (by decide +kernel)
private theorem r39348 : OptReplay.Span certDb 39348 39349 :=
  OptReplay.advanceRup certDb 39348 [(1261,236), (38710,71), (1200,47), (37399,244), (23622,127), (17620,512)] (by decide +kernel)
private theorem r39349 : OptReplay.Span certDb 39349 39350 :=
  OptReplay.advanceRup certDb 39349 [(38397,15), (35588,205), (37396,512)] (by decide +kernel)
private theorem r39350 : OptReplay.Span certDb 39350 39351 :=
  OptReplay.advanceRup certDb 39350 [(35969,191), (35636,239), (39334,255), (7399,174), (6046,159), (953,215), (1252,212), (39347,189), (1246,62), (38590,103), (35309,167), (6042,199), (7414,230), (39345,118), (5608,247), (37391,39), (1240,164), (39295,111), (1261,236), (39348,55), (39349,47), (17595,126), (31328,15), (34056,205), (37396,512)] (by decide +kernel)
private theorem r39351 : OptReplay.Span certDb 39351 39352 :=
  OptReplay.advanceRup certDb 39351 [(39345,118), (35969,191), (39347,189), (1246,62), (38710,71), (35636,239), (39334,255), (7399,174), (6046,159), (953,215), (6042,199), (35309,167), (7414,230), (5608,247), (37391,39), (1252,212), (1237,156), (38590,103), (38662,6), (39350,94), (38684,46), (6531,512)] (by decide +kernel)
private theorem r39352 : OptReplay.Span certDb 39352 39353 :=
  OptReplay.advanceRup certDb 39352 [(39345,118), (35636,239), (35969,191), (39334,255), (7399,174), (6042,199), (7414,230), (6046,159), (953,215), (5608,247), (35309,167), (37391,39), (39347,189), (1246,62), (38710,71), (39351,30), (38601,111), (38649,512)] (by decide +kernel)
private theorem r39353 : OptReplay.Span certDb 39353 39354 :=
  OptReplay.advanceRup certDb 39353 [(39345,118), (35969,191), (35636,239), (39334,255), (7399,174), (6046,159), (953,215), (5608,247), (35309,167), (1252,212), (39352,79), (1249,204), (926,221), (38565,189), (957,197), (1246,62), (7387,164), (37031,30), (35588,47), (34111,55), (7308,512)] (by decide +kernel)
private theorem r39354 : OptReplay.Span certDb 39354 39355 :=
  OptReplay.advanceRup certDb 39354 [(1048,127), (6538,71), (6480,111), (1261,236), (30312,31), (17617,157), (1237,512)] (by decide +kernel)
private theorem r39355 : OptReplay.Span certDb 39355 39356 :=
  OptReplay.advanceRup certDb 39355 [(35636,239), (35309,167), (35969,191), (39334,255), (7399,174), (5608,247), (6046,159), (6042,199), (39345,118), (39353,86), (34619,95), (1086,55), (37002,79), (38393,7), (1048,127), (1249,204), (35587,47), (39354,63), (32667,30), (1246,188), (7309,110), (37949,103), (37318,197), (33418,181), (32738,38), (25642,71), (8895,228), (37393,165), (16480,220), (33956,148), (5980,512)] (by decide +kernel)
private theorem r39356 : OptReplay.Span certDb 39356 39357 :=
  OptReplay.advanceRup certDb 39356 [(39333,143), (35636,239), (35309,167), (39355,223), (7368,158), (894,231), (1000,191), (1017,151), (7367,246), (39284,215), (35429,512)] (by decide +kernel)
private theorem r39357 : OptReplay.Span certDb 39357 39358 :=
  OptReplay.advanceRup certDb 39357 [(39356,206), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (949,215), (34619,95), (1086,55), (1087,23), (37002,79), (39300,205), (37432,181), (8894,512)] (by decide +kernel)
private theorem r39358 : OptReplay.Span certDb 39358 39359 :=
  OptReplay.advanceRup certDb 39358 [(39356,206), (949,215), (39357,87), (1252,212), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (976,159), (889,231), (7308,46), (8894,180), (963,149), (1234,22), (1079,111), (37423,221), (35810,39), (19068,127), (37872,7), (1261,236), (1240,164), (5425,253), (34044,133), (8877,512)] (by decide +kernel)
private theorem r39359 : OptReplay.Span certDb 39359 39360 :=
  OptReplay.advanceRup certDb 39359 [(39356,206), (949,215), (39357,87), (1252,212), (35636,239), (975,175), (39333,143), (35309,167), (7356,134), (35477,151), (889,231), (1089,23), (1088,39), (35612,47), (1234,148), (1240,164), (1243,172), (6130,512)] (by decide +kernel)
private theorem r39360 : OptReplay.Span certDb 39360 39361 :=
  OptReplay.advanceRup certDb 39360 [(39359,55), (39356,206), (949,215), (39357,87), (1252,212), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (976,159), (889,231), (7308,46), (39358,204), (35591,164), (39300,94), (38565,189), (957,197), (5969,229), (23559,63), (1258,102), (8898,70), (6500,31), (25983,512)] (by decide +kernel)
private theorem r39361 : OptReplay.Span certDb 39361 39362 :=
  OptReplay.advanceRup certDb 39361 [(39360,78), (39356,206), (949,215), (39357,87), (1252,212), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (889,231), (1148,31), (1047,127), (22562,39), (6473,111), (32668,62), (1261,236), (6856,103), (35424,23), (1258,228), (1234,148), (33650,512)] (by decide +kernel)
private theorem r39362 : OptReplay.Span certDb 39362 39363 :=
  OptReplay.advanceRup certDb 39362 [(39356,206), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (39361,95), (1255,220), (39360,78), (949,215), (39357,87), (1252,212), (889,231), (5961,229), (6056,173), (1258,102), (1243,46), (28600,512)] (by decide +kernel)
private theorem r39363 : OptReplay.Span certDb 39363 39364 :=
  OptReplay.advanceRup certDb 39363 [(39356,206), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (949,215), (889,231), (39357,87), (1252,212), (39360,78), (39361,95), (1255,220), (39295,111), (1261,236), (39362,165), (5829,229), (1240,38), (1258,102), (26727,512)] (by decide +kernel)
private theorem r39364 : OptReplay.Span certDb 39364 39365 :=
  OptReplay.advanceRup certDb 39364 [(39356,206), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (1255,220), (39363,119), (889,231), (1258,102), (7413,236), (28600,47), (28826,63), (1128,71), (39018,173), (1243,512)] (by decide +kernel)
private theorem r39365 : OptReplay.Span certDb 39365 39366 :=
  OptReplay.advanceRup certDb 39365 [(39363,119), (39356,206), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (1255,220), (36206,7), (7330,126), (926,205), (927,197), (39364,228), (35294,30), (5829,237), (36319,111), (1261,512)] (by decide +kernel)
private theorem r39366 : OptReplay.Span certDb 39366 39367 :=
  OptReplay.advanceRup certDb 39366 [(39356,206), (976,159), (1148,31), (1237,156), (32530,15), (39363,119), (35636,239), (975,175), (39333,143), (35309,167), (7356,134), (35477,151), (949,215), (784,253), (35895,189), (5975,173), (33020,237), (7397,512)] (by decide +kernel)
private theorem r39367 : OptReplay.Span certDb 39367 39368 :=
  OptReplay.advanceRup certDb 39367 [(39363,119), (39356,206), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5324,255), (5600,223), (976,159), (949,215), (889,231), (39365,94), (1148,31), (32530,15), (1147,71), (1237,156), (39366,229), (1258,102), (6856,63), (24027,22), (37137,39), (1240,164), (24109,127), (39307,205), (33078,245), (36058,220), (8883,140), (936,512)] (by decide +kernel)
private theorem r39368 : OptReplay.Span certDb 39368 39369 :=
  OptReplay.advanceRup certDb 39368 [(39356,206), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (976,159), (949,215), (889,231), (39367,86), (35470,245), (1169,47), (35813,23), (1145,95), (1243,172), (1234,148), (1255,220), (959,205), (964,133), (962,181), (6052,189), (789,253), (6130,165), (21793,141), (960,197), (6131,157), (5867,237), (37011,512)] (by decide +kernel)
private theorem r39369 : OptReplay.Span certDb 39369 39370 :=
  OptReplay.advanceRup certDb 39369 [(39356,206), (949,215), (39368,213), (1252,86), (37514,7), (1145,95), (35813,23), (1167,71), (1168,55), (1169,47), (39363,119), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (37792,103), (20453,63), (33537,127), (32492,15), (33355,512)] (by decide +kernel)
private theorem r39370 : OptReplay.Span certDb 39370 39371 :=
  OptReplay.advanceRup certDb 39370 [(39356,206), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (976,159), (949,215), (39368,213), (1252,86), (1169,47), (1145,95), (1243,172), (1255,220), (39369,31), (1237,156), (34844,39), (6073,165), (1240,512)] (by decide +kernel)
private theorem r39371 : OptReplay.Span certDb 39371 39372 :=
  OptReplay.advanceRup certDb 39371 [(39356,206), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (1255,220), (1234,148), (39370,79), (5324,255), (7399,190), (33292,189), (6059,213), (5860,237), (6069,197), (929,205), (37079,229), (7413,512)] (by decide +kernel)
private theorem r39372 : OptReplay.Span certDb 39372 39373 :=
  OptReplay.advanceRup certDb 39372 [(35636,239), (39356,206), (975,175), (39333,143), (35309,167), (7356,134), (35477,151), (7367,246), (39370,79), (35641,23), (1234,148), (39363,119), (5600,223), (976,159), (949,215), (889,231), (1255,220), (36206,7), (37432,181), (36480,253), (39371,157), (1237,30), (37949,103), (33537,127), (37951,38), (1258,228), (36612,189), (8877,132), (38623,55), (37300,205), (8894,512)] (by decide +kernel)
private theorem r39373 : OptReplay.Span certDb 39373 39374 :=
  OptReplay.advanceRup certDb 39373 [(39372,94), (39356,206), (975,175), (35636,239), (39333,143), (35309,167), (7356,134), (35477,151), (7367,246), (39370,79), (35641,23), (39363,119), (20164,38), (6865,103), (38291,47), (38624,512)] (by decide +kernel)
private theorem r39374 : OptReplay.Span certDb 39374 39375 :=
  OptReplay.advanceRup certDb 39374 [(39370,79), (39363,119), (39356,206), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (976,159), (949,215), (889,231), (35641,23), (35470,245), (1234,148), (39372,94), (37117,63), (39373,31), (1237,156), (7288,54), (1037,141), (37707,15), (8883,512)] (by decide +kernel)
private theorem r39375 : OptReplay.Span certDb 39375 39376 :=
  OptReplay.advanceRup certDb 39375 [(39356,206), (949,215), (39374,87), (1252,212), (39370,79), (39363,119), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5324,255), (7399,190), (5627,199), (976,159), (889,231), (836,245), (965,133), (5465,253), (960,197), (1037,141), (5977,229), (6120,205), (35399,111), (8883,14), (1258,102), (16483,70), (6861,512)] (by decide +kernel)
private theorem r39376 : OptReplay.Span certDb 39376 39377 :=
  OptReplay.advanceRup certDb 39376 [(35636,239), (39356,206), (975,175), (39333,143), (35309,167), (7356,134), (35477,151), (39375,149), (1234,22), (949,215), (39374,87), (1252,212), (39370,79), (39363,119), (7367,246), (5324,255), (5600,223), (976,159), (23556,46), (1224,31), (26750,111), (37707,55), (34738,127), (7003,63), (7207,71), (34953,245), (1261,236), (33087,189), (35365,253), (16486,220), (8898,196), (5856,512)] (by decide +kernel)
private theorem r39377 : OptReplay.Span certDb 39377 39378 :=
  OptReplay.advanceRup certDb 39377 [(39376,15), (35309,167), (39370,79), (35636,239), (39356,206), (975,175), (39333,143), (7356,134), (35477,151), (39375,149), (1234,22), (35810,39), (1240,164), (949,215), (39374,87), (1252,212), (39363,119), (7367,246), (5324,255), (5600,223), (8883,140), (936,221), (982,205), (33085,181), (36058,126), (8894,54), (19061,102), (34721,7), (38039,512)] (by decide +kernel)
private theorem r39378 : OptReplay.Span certDb 39378 39379 :=
  OptReplay.advanceRup certDb 39378 [(39356,206), (949,215), (39374,87), (1252,212), (39370,79), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5324,255), (7399,190), (5627,199), (5600,223), (889,231), (39375,149), (1234,22), (35810,39), (1240,164), (39377,244), (832,221), (835,181), (831,229), (5684,205), (5687,197), (36059,111), (8894,54), (1258,102), (16483,70), (6859,512)] (by decide +kernel)
private theorem r39379 : OptReplay.Span certDb 39379 39380 :=
  OptReplay.advanceRup certDb 39379 [(35309,167), (39374,87), (39356,206), (976,159), (39378,157), (1237,30), (33554,39), (1240,164), (1055,127), (39363,119), (28972,71), (33503,15), (32550,63), (949,215), (1252,212), (39370,79), (35636,239), (39333,143), (975,175), (7356,134), (35477,151), (7367,246), (5324,255), (5600,223), (1225,7), (33377,55), (37796,111), (33476,245), (1261,236), (36052,205), (36058,220), (5829,229), (30496,149), (33676,253), (34186,512)] (by decide +kernel)
private theorem r39380 : OptReplay.Span certDb 39380 39381 :=
  OptReplay.advanceRup certDb 39380 [(39356,206), (949,215), (39374,87), (1252,212), (39363,119), (35636,239), (39333,143), (975,175), (35309,167), (7356,134), (35477,151), (7367,246), (5600,223), (976,159), (39378,157), (1237,30), (32550,63), (28972,71), (33554,39), (1240,164), (39379,23), (1234,148), (960,197), (6129,189), (8898,512)] (by decide +kernel)
private theorem r39381 : OptReplay.Span certDb 39381 39382 :=
  OptReplay.advanceRup certDb 39381 [(39363,119), (39374,87), (39380,95), (7330,126), (36206,7), (39370,79), (1052,103), (36319,111), (33538,55), (18292,71), (7321,512)] (by decide +kernel)
private theorem r39382 : OptReplay.Span certDb 39382 39383 :=
  OptReplay.advanceRup certDb 39382 [(35309,167), (35636,239), (39333,143), (39356,206), (949,215), (975,175), (976,159), (7356,134), (35477,151), (7367,246), (5600,223), (39370,79), (39374,87), (1252,212), (39380,95), (1255,220), (39381,31), (1237,156), (7282,14), (39371,22), (6057,173), (37900,47), (1243,512)] (by decide +kernel)
private theorem r39383 : OptReplay.Span certDb 39383 39384 :=
  OptReplay.advanceRup certDb 39383 [(1264,246), (934,221), (34053,236), (32957,239), (8612,141), (8883,512)] (by decide +kernel)
private theorem r39384 : OptReplay.Span certDb 39384 39385 :=
  OptReplay.advanceRup certDb 39384 [(39307,205), (33078,245), (1249,206), (1264,246), (39383,189), (8898,196), (927,221), (5458,253), (6126,173), (32957,239), (7397,236), (8883,140), (8611,512)] (by decide +kernel)
private theorem r39385 : OptReplay.Span certDb 39385 39386 :=
  OptReplay.advanceRup certDb 39385 [(5649,245), (8611,141), (8883,512)] (by decide +kernel)
private theorem r39386 : OptReplay.Span certDb 39386 39387 :=
  OptReplay.advanceRup certDb 39386 [(1264,246), (33788,205), (817,231), (16483,512)] (by decide +kernel)
private theorem r39387 : OptReplay.Span certDb 39387 39388 :=
  OptReplay.advanceRup certDb 39387 [(39382,183), (7375,190), (39384,166), (987,199), (33274,239), (1261,236), (33020,229), (39385,197), (39386,244), (5684,205), (1249,206), (16483,230), (5948,512)] (by decide +kernel)
private theorem r39388 : OptReplay.Span certDb 39388 39389 :=
  OptReplay.advanceRup certDb 39388 [(1261,236), (33020,229), (39386,244), (832,221), (5690,189), (7387,512)] (by decide +kernel)
private theorem r39389 : OptReplay.Span certDb 39389 39390 :=
  OptReplay.advanceRup certDb 39389 [(39382,183), (7375,190), (39387,165), (1240,166), (987,199), (33274,239), (1261,236), (33020,229), (39388,196), (927,221), (871,189), (5642,245), (32959,512)] (by decide +kernel)
private theorem r39390 : OptReplay.Span certDb 39390 39391 :=
  OptReplay.advanceRup certDb 39390 [(863,239), (988,199), (5956,231), (5632,247), (37362,229), (16483,204), (35264,245), (1264,512)] (by decide +kernel)
private theorem r39391 : OptReplay.Span certDb 39391 39392 :=
  OptReplay.advanceRup certDb 39391 [(6118,205), (5690,245), (792,253), (6127,173), (1249,206), (1264,246), (35051,133), (33835,512)] (by decide +kernel)
private theorem r39392 : OptReplay.Span certDb 39392 39393 :=
  OptReplay.advanceRup certDb 39392 [(988,199), (863,239), (1249,206), (5949,231), (37362,229), (16483,196), (961,133), (5459,253), (8877,512)] (by decide +kernel)
private theorem r39393 : OptReplay.Span certDb 39393 39394 :=
  OptReplay.advanceRup certDb 39393 [(7300,94), (39389,150), (39391,189), (1246,190), (39392,204), (957,197), (8898,166), (39390,512)] (by decide +kernel)
private theorem r39394 : OptReplay.Span certDb 39394 39395 :=
  OptReplay.advanceRup certDb 39394 [(1261,236), (5685,245), (5456,253), (6120,149), (35052,133), (1264,246), (33788,150), (33486,206), (33835,512)] (by decide +kernel)
private theorem r39395 : OptReplay.Span certDb 39395 39396 :=
  OptReplay.advanceRup certDb 39395 [(922,167), (37182,239), (1240,164), (1261,236), (39394,205), (1249,206), (39392,151), (5931,231), (39385,197), (33020,229), (16483,512)] (by decide +kernel)
private theorem r39396 : OptReplay.Span certDb 39396 39397 :=
  OptReplay.advanceRup certDb 39396 [(39382,183), (7300,94), (39393,222), (30409,199), (39395,191), (7375,150), (1246,188), (39391,512)] (by decide +kernel)
private theorem r39397 : OptReplay.Span certDb 39397 39398 :=
  OptReplay.advanceRup certDb 39397 [(39382,183), (1252,214), (7375,150), (1246,188), (822,247), (792,253), (1264,244), (8904,222), (5652,237), (34460,512)] (by decide +kernel)
private theorem r39398 : OptReplay.Span certDb 39398 39399 :=
  OptReplay.advanceRup certDb 39398 [(863,239), (6103,207), (1261,236), (1249,204), (21801,149), (37125,512)] (by decide +kernel)
private theorem r39399 : OptReplay.Span certDb 39399 39400 :=
  OptReplay.advanceRup certDb 39399 [(1252,214), (21801,149), (37125,205), (1249,206), (915,223), (6101,167), (5808,239), (1240,164), (38859,253), (8904,246), (32955,245), (8883,140), (7424,220), (936,512)] (by decide +kernel)
private theorem r39400 : OptReplay.Span certDb 39400 39401 :=
  OptReplay.advanceRup certDb 39400 [(39396,213), (1252,214), (39397,190), (39398,151), (39399,237), (1261,238), (5808,207), (5568,247), (33274,167), (1249,204), (1264,244), (1240,164), (5697,512)] (by decide +kernel)
private theorem r39401 : OptReplay.Span certDb 39401 39402 :=
  OptReplay.advanceRup certDb 39401 [(7321,102), (28828,63), (1132,39), (34861,15), (7281,22), (27470,127), (6904,7), (39400,512)] (by decide +kernel)
private theorem r39402 : OptReplay.Span certDb 39402 39403 :=
  OptReplay.advanceRup certDb 39402 [(34737,15), (23493,47), (7271,512)] (by decide +kernel)
private theorem r39403 : OptReplay.Span certDb 39403 39404 :=
  OptReplay.advanceRup certDb 39403 [(39211,253), (1009,189), (21801,237), (37122,205), (7397,172), (1249,206), (6208,165), (6101,167), (1240,512)] (by decide +kernel)
private theorem r39404 : OptReplay.Span certDb 39404 39405 :=
  OptReplay.advanceRup certDb 39404 [(39403,149), (1234,150), (6103,207), (35704,512)] (by decide +kernel)
private theorem r39405 : OptReplay.Span certDb 39405 39406 :=
  OptReplay.advanceRup certDb 39405 [(39382,183), (1252,214), (35112,231), (39404,191), (7375,150), (1246,188), (822,247), (37433,166), (792,253), (8904,222), (6035,512)] (by decide +kernel)
private theorem r39406 : OptReplay.Span certDb 39406 39407 :=
  OptReplay.advanceRup certDb 39406 [(1246,188), (6118,205), (792,253), (6127,173), (1249,206), (34999,512)] (by decide +kernel)
private theorem r39407 : OptReplay.Span certDb 39407 39408 :=
  OptReplay.advanceRup certDb 39407 [(6118,205), (1009,149), (6127,173), (1249,206), (1234,150), (1243,174), (6159,512)] (by decide +kernel)
private theorem r39408 : OptReplay.Span certDb 39408 39409 :=
  OptReplay.advanceRup certDb 39408 [(39406,190), (32946,167), (1243,174), (1240,164), (6037,223), (6159,151), (39384,512)] (by decide +kernel)
private theorem r39409 : OptReplay.Span certDb 39409 39410 :=
  OptReplay.advanceRup certDb 39409 [(1240,164), (8898,196), (6126,512)] (by decide +kernel)
private theorem r39410 : OptReplay.Span certDb 39410 39411 :=
  OptReplay.advanceRup certDb 39410 [(39406,190), (39407,189), (39408,172), (6131,149), (1234,150), (863,239), (6038,223), (39409,166), (5632,247), (35392,143), (1264,244), (5644,237), (959,205), (37095,141), (16464,512)] (by decide +kernel)
private theorem r39411 : OptReplay.Span certDb 39411 39412 :=
  OptReplay.advanceRup certDb 39411 [(1249,204), (957,197), (5685,245), (33359,247), (1264,512)] (by decide +kernel)
private theorem r39412 : OptReplay.Span certDb 39412 39413 :=
  OptReplay.advanceRup certDb 39412 [(39401,110), (34330,39), (39402,6), (34737,15), (7282,94), (6904,23), (37544,229), (39405,212), (39406,190), (39407,189), (39411,206), (39410,252), (788,221), (789,173), (780,245), (5459,197), (35369,167), (36807,223), (8898,512)] (by decide +kernel)
private theorem r39413 : OptReplay.Span certDb 39413 39414 :=
  OptReplay.advanceRup certDb 39413 [(788,221), (792,189), (784,229), (789,173), (5459,197), (35369,167), (1258,230), (8898,222), (5931,512)] (by decide +kernel)
private theorem r39414 : OptReplay.Span certDb 39414 39415 :=
  OptReplay.advanceRup certDb 39414 [(39406,190), (39412,103), (39401,110), (34737,15), (7282,94), (34330,39), (39413,253), (39408,172), (6127,189), (5975,229), (1258,230), (5931,223), (5948,167), (39409,512)] (by decide +kernel)
private theorem r39415 : OptReplay.Span certDb 39415 39416 :=
  OptReplay.advanceRup certDb 39415 [(39414,207), (1249,204), (39411,188), (6118,512)] (by decide +kernel)
private theorem r39416 : OptReplay.Span certDb 39416 39417 :=
  OptReplay.advanceRup certDb 39416 [(1249,204), (899,229), (36267,231), (1258,512)] (by decide +kernel)
private theorem r39417 : OptReplay.Span certDb 39417 39418 :=
  OptReplay.advanceRup certDb 39417 [(899,229), (6176,149), (6172,189), (6175,165), (869,237), (1246,190), (36781,512)] (by decide +kernel)
private theorem r39418 : OptReplay.Span certDb 39418 39419 :=
  OptReplay.advanceRup certDb 39418 [(1252,214), (5939,167), (5585,247), (1240,164), (32964,252), (38859,512)] (by decide +kernel)
private theorem r39419 : OptReplay.Span certDb 39419 39420 :=
  OptReplay.advanceRup certDb 39419 [(39401,110), (34330,39), (39402,6), (34737,15), (7282,94), (39412,103), (37628,22), (39415,213), (1252,214), (39416,206), (950,175), (1243,172), (39417,205), (39418,231), (1258,228), (784,253), (5988,189), (5992,165), (32964,246), (37079,221), (36354,512)] (by decide +kernel)
private theorem r39420 : OptReplay.Span certDb 39420 39421 :=
  OptReplay.advanceRup certDb 39420 [(5769,177), (997,145), (6178,185), (8588,153), (7371,512)] (by decide +kernel)
private theorem r39421 : OptReplay.Span certDb 39421 39422 :=
  OptReplay.advanceRup certDb 39421 [(20216,368), (4073,512)] (by decide +kernel)
private theorem r39422 : OptReplay.Span certDb 39422 39423 :=
  OptReplay.advanceRup certDb 39422 [(4556,303), (3264,383), (4516,319), (36740,512)] (by decide +kernel)
private theorem r39423 : OptReplay.Span certDb 39423 39424 :=
  OptReplay.advanceRup certDb 39423 [(39422,311), (587,335), (3283,303), (384,343), (7496,512)] (by decide +kernel)
private theorem r39424 : OptReplay.Span certDb 39424 39425 :=
  OptReplay.advanceRup certDb 39424 [(1028,161), (1010,177), (35474,241), (7382,512)] (by decide +kernel)
private theorem r39425 : OptReplay.Span certDb 39425 39426 :=
  OptReplay.advanceRup certDb 39425 [(39382,183), (504,367), (38856,383), (37443,303), (7497,512)] (by decide +kernel)
private theorem r39426 : OptReplay.Span certDb 39426 39427 :=
  OptReplay.advanceRup certDb 39426 [(7420,342), (4506,311), (583,335), (14064,512)] (by decide +kernel)
private theorem r39427 : OptReplay.Span certDb 39427 39428 :=
  OptReplay.advanceRup certDb 39427 [(552,295), (4506,351), (4524,327), (7487,512)] (by decide +kernel)
private theorem r39428 : OptReplay.Span certDb 39428 39429 :=
  OptReplay.advanceRup certDb 39428 [(910,129), (6005,209), (878,233), (7347,256), (7420,336), (7435,360), (4473,512)] (by decide +kernel)
private theorem r39429 : OptReplay.Span certDb 39429 39430 :=
  OptReplay.advanceRup certDb 39429 [(7382,160), (943,217), (1028,137), (6203,145), (6140,209), (7421,248), (7361,232), (801,512)] (by decide +kernel)
private theorem r39430 : OptReplay.Span certDb 39430 39431 :=
  OptReplay.advanceRup certDb 39430 [(489,369), (434,377), (4493,265), (624,345), (23738,289), (31130,512)] (by decide +kernel)
private theorem r39431 : OptReplay.Span certDb 39431 39432 :=
  OptReplay.advanceRup certDb 39431 [(39382,183), (767,231), (5327,247), (1031,167), (7388,512)] (by decide +kernel)
private theorem r39432 : OptReplay.Span certDb 39432 39433 :=
  OptReplay.advanceRup certDb 39432 [(39382,183), (763,231), (35742,150), (759,247), (5828,167), (7388,512)] (by decide +kernel)
private theorem r39433 : OptReplay.Span certDb 39433 39434 :=
  OptReplay.advanceRup certDb 39433 [(6716,79), (23795,55), (33781,512)] (by decide +kernel)
private theorem r39434 : OptReplay.Span certDb 39434 39435 :=
  OptReplay.advanceRup certDb 39434 [(1258,102), (33781,54), (16483,70), (6859,512)] (by decide +kernel)
private theorem r39435 : OptReplay.Span certDb 39435 39436 :=
  OptReplay.advanceRup certDb 39435 [(35470,87), (1252,212), (5663,229), (836,149), (832,221), (835,181), (5690,189), (5685,205), (1258,102), (1255,94), (37137,39), (1240,164), (5691,173), (5687,197), (1243,46), (39433,111), (39434,78), (7140,71), (35028,63), (8898,512)] (by decide +kernel)
private theorem r39436 : OptReplay.Span certDb 39436 39437 :=
  OptReplay.advanceRup certDb 39436 [(38397,15), (6556,119), (33020,229), (8883,140), (1258,102), (1039,133), (34114,253), (6884,7), (23783,127), (8877,512)] (by decide +kernel)
private theorem r39437 : OptReplay.Span certDb 39437 39438 :=
  OptReplay.advanceRup certDb 39437 [(35424,63), (39436,47), (1243,172), (962,181), (6131,149), (6057,221), (6127,189), (875,141), (5865,197), (1255,94), (35039,512)] (by decide +kernel)
private theorem r39438 : OptReplay.Span certDb 39438 39439 :=
  OptReplay.advanceRup certDb 39438 [(35810,39), (22127,7), (1243,172), (7271,14), (6057,221), (23556,95), (1255,512)] (by decide +kernel)
private theorem r39439 : OptReplay.Span certDb 39439 39440 :=
  OptReplay.advanceRup certDb 39439 [(1255,220), (37850,55), (926,205), (6055,181), (8894,512)] (by decide +kernel)
private theorem r39440 : OptReplay.Span certDb 39440 39441 :=
  OptReplay.advanceRup certDb 39440 [(35810,39), (8894,54), (1089,119), (39401,70), (1200,63), (37881,7), (23654,102), (38039,127), (35031,512)] (by decide +kernel)
private theorem r39441 : OptReplay.Span certDb 39441 39442 :=
  OptReplay.advanceRup certDb 39441 [(39382,183), (1261,236), (7375,190), (39435,245), (1252,212), (39437,79), (35810,39), (39438,46), (1240,164), (39439,94), (36052,205), (39440,180), (902,229), (5875,197), (1258,102), (16483,70), (6259,127), (34982,63), (6891,15), (6510,119), (6997,7), (34277,31), (6859,55), (33845,512)] (by decide +kernel)
private theorem r39442 : OptReplay.Span certDb 39442 39443 :=
  OptReplay.advanceRup certDb 39442 [(35641,78), (35813,512)] (by decide +kernel)
private theorem r39443 : OptReplay.Span certDb 39443 39444 :=
  OptReplay.advanceRup certDb 39443 [(39382,183), (7375,190), (39435,245), (39442,87), (1252,212), (39441,110), (1079,119), (27738,15), (8883,140), (936,221), (982,205), (1255,94), (6716,79), (35810,39), (1240,164), (1025,173), (33085,181), (1243,46), (8894,54), (23795,512)] (by decide +kernel)
private theorem r39444 : OptReplay.Span certDb 39444 39445 :=
  OptReplay.advanceRup certDb 39444 [(963,181), (5977,229), (6131,173), (6120,205), (1258,102), (1243,46), (8894,54), (37779,512)] (by decide +kernel)
private theorem r39445 : OptReplay.Span certDb 39445 39446 :=
  OptReplay.advanceRup certDb 39445 [(35612,119), (33425,512)] (by decide +kernel)
private theorem r39446 : OptReplay.Span certDb 39446 39447 :=
  OptReplay.advanceRup certDb 39446 [(926,221), (5970,229), (5862,237), (1255,94), (1258,102), (1261,110), (33554,39), (35107,512)] (by decide +kernel)
private theorem r39447 : OptReplay.Span certDb 39447 39448 :=
  OptReplay.advanceRup certDb 39447 [(1234,148), (1252,212), (963,181), (39444,157), (1237,30), (39446,205), (8894,54), (33549,39), (39445,47), (1240,164), (1243,172), (6130,512)] (by decide +kernel)
private theorem r39448 : OptReplay.Span certDb 39448 39449 :=
  OptReplay.advanceRup certDb 39448 [(1234,148), (1252,212), (39447,78), (37437,39), (1240,164), (6058,221), (5976,229), (1255,94), (1258,102), (24027,512)] (by decide +kernel)
private theorem r39449 : OptReplay.Span certDb 39449 39450 :=
  OptReplay.advanceRup certDb 39449 [(960,197), (965,133), (963,181), (926,205), (6059,157), (6058,165), (5851,237), (6052,189), (21793,141), (37011,512)] (by decide +kernel)
private theorem r39450 : OptReplay.Span certDb 39450 39451 :=
  OptReplay.advanceRup certDb 39450 [(36590,126), (37475,512)] (by decide +kernel)
private theorem r39451 : OptReplay.Span certDb 39451 39452 :=
  OptReplay.advanceRup certDb 39451 [(1145,95), (1169,47), (1167,71), (1255,220), (1243,172), (39450,39), (1240,164), (7300,62), (6208,157), (5859,237), (36467,512)] (by decide +kernel)
private theorem r39452 : OptReplay.Span certDb 39452 39453 :=
  OptReplay.advanceRup certDb 39452 [(1255,220), (6074,157), (5859,237), (1237,30), (1261,110), (25625,512)] (by decide +kernel)
private theorem r39453 : OptReplay.Span certDb 39453 39454 :=
  OptReplay.advanceRup certDb 39453 [(39452,94), (34619,119), (1053,127), (37196,103), (20164,31), (36605,221), (1258,228), (1237,156), (37101,512)] (by decide +kernel)
private theorem r39454 : OptReplay.Span certDb 39454 39455 :=
  OptReplay.advanceRup certDb 39454 [(37475,127), (36604,512)] (by decide +kernel)
private theorem r39455 : OptReplay.Span certDb 39455 39456 :=
  OptReplay.advanceRup certDb 39455 [(39382,183), (7375,190), (5330,167), (7398,206), (36584,223), (1234,148), (39448,86), (35470,245), (39451,79), (39454,39), (1240,164), (39453,512)] (by decide +kernel)
private theorem r39456 : OptReplay.Span certDb 39456 39457 :=
  OptReplay.advanceRup certDb 39456 [(5976,229), (33640,512)] (by decide +kernel)
private theorem r39457 : OptReplay.Span certDb 39457 39458 :=
  OptReplay.advanceRup certDb 39457 [(1224,15), (1225,7), (35810,39), (7271,46), (6763,111), (32063,55), (1261,236), (39456,149), (33676,253), (34186,228), (5969,205), (902,181), (8894,512)] (by decide +kernel)
private theorem r39458 : OptReplay.Span certDb 39458 39459 :=
  OptReplay.advanceRup certDb 39458 [(1225,7), (1148,95), (6558,119), (37792,103), (7160,47), (6739,111), (20453,63), (1255,220), (32371,71), (32453,512)] (by decide +kernel)
private theorem r39459 : OptReplay.Span certDb 39459 39460 :=
  OptReplay.advanceRup certDb 39459 [(39382,183), (7398,206), (7375,190), (36584,223), (7367,246), (5383,199), (5330,167), (39455,22), (39442,87), (39443,157), (1252,212), (1237,30), (39458,79), (35810,39), (39457,165), (1240,512)] (by decide +kernel)
private theorem r39460 : OptReplay.Span certDb 39460 39461 :=
  OptReplay.advanceRup certDb 39460 [(39382,183), (772,215), (776,159), (775,175), (767,231), (7398,206), (39431,143), (39432,239), (39459,150), (989,199), (23754,167), (5331,191), (7389,512)] (by decide +kernel)
private theorem r39461 : OptReplay.Span certDb 39461 39462 :=
  OptReplay.advanceRup certDb 39461 [(1255,220), (38292,118), (35274,512)] (by decide +kernel)
private theorem r39462 : OptReplay.Span certDb 39462 39463 :=
  OptReplay.advanceRup certDb 39462 [(39382,183), (1252,212), (7398,206), (1225,7), (1224,15), (39458,79), (35810,39), (7271,46), (6763,111), (32063,55), (39461,94), (6998,71), (1055,127), (35462,119), (39316,205), (1264,244), (33781,512)] (by decide +kernel)
private theorem r39463 : OptReplay.Span certDb 39463 39464 :=
  OptReplay.advanceRup certDb 39463 [(39382,183), (1237,156), (1252,212), (7398,206), (35359,94), (35269,245), (35462,119), (1264,512)] (by decide +kernel)
private theorem r39464 : OptReplay.Span certDb 39464 39465 :=
  OptReplay.advanceRup certDb 39464 [(39382,183), (772,215), (1252,212), (776,159), (775,175), (767,231), (7398,206), (39431,143), (39432,239), (39459,150), (39460,247), (7388,166), (6206,191), (39462,31), (1237,156), (39463,78), (35235,173), (1243,46), (6556,119), (1109,111), (35888,229), (1264,244), (1261,236), (1258,102), (832,221), (780,253), (5690,189), (5642,197), (6884,7), (23783,127), (7387,164), (5705,133), (8877,512)] (by decide +kernel)
private theorem r39465 : OptReplay.Span certDb 39465 39466 :=
  OptReplay.advanceRup certDb 39465 [(39382,183), (772,215), (776,159), (775,175), (767,231), (7398,206), (39431,143), (39432,239), (39459,150), (5602,247), (23755,167), (7388,512)] (by decide +kernel)
private theorem r39466 : OptReplay.Span certDb 39466 39467 :=
  OptReplay.advanceRup certDb 39466 [(39382,183), (772,215), (776,159), (775,175), (767,231), (7398,206), (39431,143), (39432,239), (39459,150), (39465,223), (39460,247), (7388,166), (6206,191), (39464,86), (1087,119), (35813,79), (1175,7), (35467,111), (1170,71), (38794,127), (1264,244), (1261,236), (7321,102), (777,253), (37949,31), (8877,132), (1237,156), (35359,94), (35018,173), (35052,205), (35051,512)] (by decide +kernel)
private theorem r39467 : OptReplay.Span certDb 39467 39468 :=
  OptReplay.advanceRup certDb 39467 [(39382,183), (7398,206), (35359,94), (34619,119), (1264,244), (35250,205), (39331,512)] (by decide +kernel)
private theorem r39468 : OptReplay.Span certDb 39468 39469 :=
  OptReplay.advanceRup certDb 39468 [(33939,7), (33537,127), (37949,103), (37362,229), (1258,512)] (by decide +kernel)
private theorem r39469 : OptReplay.Span certDb 39469 39470 :=
  OptReplay.advanceRup certDb 39469 [(39382,183), (7398,206), (39468,31), (34439,71), (39467,78), (1145,95), (37514,7), (34844,39), (7300,62), (38662,102), (35891,512)] (by decide +kernel)
private theorem r39470 : OptReplay.Span certDb 39470 39471 :=
  OptReplay.advanceRup certDb 39470 [(37002,119), (1145,95), (1169,47), (1264,244), (1255,220), (1243,172), (32847,512)] (by decide +kernel)
private theorem r39471 : OptReplay.Span certDb 39471 39472 :=
  OptReplay.advanceRup certDb 39471 [(39382,183), (33939,7), (37949,103), (1258,228), (7398,206), (1264,244), (37951,38), (35281,205), (830,181), (38623,55), (8894,512)] (by decide +kernel)
private theorem r39472 : OptReplay.Span certDb 39472 39473 :=
  OptReplay.advanceRup certDb 39472 [(39382,183), (33939,7), (37949,103), (1258,228), (33537,127), (7398,206), (1255,220), (39471,118), (1086,55), (35274,213), (35284,205), (8894,180), (830,245), (5967,189), (5965,197), (5431,253), (1246,62), (36951,39), (6538,71), (19334,46), (23558,512)] (by decide +kernel)
private theorem r39473 : OptReplay.Span certDb 39473 39474 :=
  OptReplay.advanceRup certDb 39473 [(39382,183), (7398,206), (39469,157), (1237,30), (33939,7), (33537,127), (37949,103), (1258,228), (39470,79), (39472,94), (34619,119), (20164,38), (38291,47), (38624,512)] (by decide +kernel)
private theorem r39474 : OptReplay.Span certDb 39474 39475 :=
  OptReplay.advanceRup certDb 39474 [(32550,63), (1055,127), (6718,111), (1246,188), (1261,236), (30854,512)] (by decide +kernel)
private theorem r39475 : OptReplay.Span certDb 39475 39476 :=
  OptReplay.advanceRup certDb 39475 [(832,245), (35274,119), (1264,512)] (by decide +kernel)
private theorem r39476 : OptReplay.Span certDb 39476 39477 :=
  OptReplay.advanceRup certDb 39476 [(7272,70), (35084,103), (39474,512)] (by decide +kernel)
private theorem r39477 : OptReplay.Span certDb 39477 39478 :=
  OptReplay.advanceRup certDb 39477 [(1252,212), (39475,221), (1255,94), (32550,63), (39476,6), (1246,188), (26036,110), (7014,47), (6477,119), (1243,172), (1264,244), (5688,512)] (by decide +kernel)
private theorem r39478 : OptReplay.Span certDb 39478 39479 :=
  OptReplay.advanceRup certDb 39478 [(39382,183), (1252,212), (7398,206), (39477,31), (1237,156), (35359,94), (35269,245), (1264,118), (35395,111), (1047,127), (24854,6), (23559,63), (7309,46), (6531,512)] (by decide +kernel)
private theorem r39479 : OptReplay.Span certDb 39479 39480 :=
  OptReplay.advanceRup certDb 39479 [(5975,173), (35888,47), (1243,512)] (by decide +kernel)
private theorem r39480 : OptReplay.Span certDb 39480 39481 :=
  OptReplay.advanceRup certDb 39480 [(39382,183), (1252,212), (7398,206), (35891,63), (24027,95), (35892,189), (1246,512)] (by decide +kernel)
private theorem r39481 : OptReplay.Span certDb 39481 39482 :=
  OptReplay.advanceRup certDb 39481 [(39382,183), (39473,87), (1252,212), (39478,78), (37437,39), (39480,103), (1258,228), (39479,157), (1237,30), (1148,95), (33606,55), (1255,220), (33709,180), (5960,512)] (by decide +kernel)
private theorem r39482 : OptReplay.Span certDb 39482 39483 :=
  OptReplay.advanceRup certDb 39482 [(39382,183), (772,215), (776,159), (775,175), (767,231), (7398,206), (39431,143), (39432,239), (39459,150), (39465,223), (39460,247), (7388,166), (6206,191), (39466,23), (39481,512)] (by decide +kernel)
private theorem r39483 : OptReplay.Span certDb 39483 39484 :=
  OptReplay.advanceRup certDb 39483 [(39382,183), (7375,150), (21806,512)] (by decide +kernel)
private theorem r39484 : OptReplay.Span certDb 39484 39485 :=
  OptReplay.advanceRup certDb 39484 [(39482,255), (7399,174), (955,215), (7425,246), (39483,158), (5635,167), (7389,198), (35440,512)] (by decide +kernel)
private theorem r39485 : OptReplay.Span certDb 39485 39486 :=
  OptReplay.advanceRup certDb 39485 [(39382,183), (39484,222), (39482,255), (7399,174), (955,215), (5601,207), (819,167), (7414,198), (5604,151), (35440,159), (7375,512)] (by decide +kernel)
private theorem r39486 : OptReplay.Span certDb 39486 39487 :=
  OptReplay.advanceRup certDb 39486 [(39382,183), (39482,255), (7399,174), (1024,143), (39485,247), (7367,150), (7388,166), (23536,512)] (by decide +kernel)
private theorem r39487 : OptReplay.Span certDb 39487 39488 :=
  OptReplay.advanceRup certDb 39487 [(21802,157), (35760,172), (6053,189), (37040,63), (1246,512)] (by decide +kernel)
private theorem r39488 : OptReplay.Span certDb 39488 39489 :=
  OptReplay.advanceRup certDb 39488 [(836,245), (960,197), (1264,118), (35480,237), (35762,205), (7413,228), (39487,221), (1255,94), (32943,173), (1148,31), (37109,63), (34606,512)] (by decide +kernel)
private theorem r39489 : OptReplay.Span certDb 39489 39490 :=
  OptReplay.advanceRup certDb 39489 [(1234,148), (1148,31), (1147,71), (7272,6), (6285,127), (8904,252), (5443,189), (784,157), (778,245), (5445,181), (1246,62), (8886,54), (1264,118), (6526,512)] (by decide +kernel)
private theorem r39490 : OptReplay.Span certDb 39490 39491 :=
  OptReplay.advanceRup certDb 39490 [(39382,183), (7272,6), (39486,238), (7388,166), (5819,207), (39482,255), (1185,47), (38395,111), (38387,127), (37715,512)] (by decide +kernel)
private theorem r39491 : OptReplay.Span certDb 39491 39492 :=
  OptReplay.advanceRup certDb 39491 [(1255,220), (8886,180), (898,205), (36413,141), (19345,126), (16465,14), (31849,512)] (by decide +kernel)
private theorem r39492 : OptReplay.Span certDb 39492 39493 :=
  OptReplay.advanceRup certDb 39492 [(39211,253), (33646,110), (8904,126), (1045,512)] (by decide +kernel)
private theorem r39493 : OptReplay.Span certDb 39493 39494 :=
  OptReplay.advanceRup certDb 39493 [(39382,183), (39486,238), (7388,166), (5819,207), (39482,255), (23536,151), (7375,158), (6050,223), (1234,148), (17611,214), (955,175), (39488,213), (39492,157), (7272,6), (39489,95), (1031,143), (39490,55), (39491,512)] (by decide +kernel)
private theorem r39494 : OptReplay.Span certDb 39494 39495 :=
  OptReplay.advanceRup certDb 39494 [(39382,183), (39486,238), (7388,166), (5819,207), (39482,255), (38710,71), (7272,6), (39493,30), (23797,111), (23558,47), (1059,127), (37715,512)] (by decide +kernel)
private theorem r39495 : OptReplay.Span certDb 39495 39496 :=
  OptReplay.advanceRup certDb 39495 [(39382,183), (39482,255), (7388,166), (23536,151), (7375,158), (6050,223), (39486,238), (5819,207), (17611,214), (955,175), (1234,148), (39488,213), (39489,95), (39494,119), (23484,47), (35856,39), (7330,126), (36206,7), (6316,15), (7271,512)] (by decide +kernel)
private theorem r39496 : OptReplay.Span certDb 39496 39497 :=
  OptReplay.advanceRup certDb 39496 [(39382,183), (39486,238), (7388,166), (5819,207), (39482,255), (17611,214), (23536,151), (7375,158), (6050,223), (955,175), (1234,148), (39488,213), (39489,95), (1255,220), (39495,63), (1246,188), (5680,245), (931,197), (787,253), (6062,205), (5830,237), (1264,118), (8904,126), (36983,39), (34606,30), (33605,512)] (by decide +kernel)
private theorem r39497 : OptReplay.Span certDb 39497 39498 :=
  OptReplay.advanceRup certDb 39497 [(39382,183), (39482,255), (7388,166), (23536,151), (1234,148), (39486,238), (5819,207), (17611,214), (955,175), (7375,158), (6050,223), (39488,213), (39496,229), (1258,102), (1128,71), (1129,55), (1106,111), (24027,95), (28600,47), (7272,6), (1255,220), (1243,172), (1135,31), (34721,127), (33643,157), (8904,252), (36679,512)] (by decide +kernel)
private theorem r39498 : OptReplay.Span certDb 39498 39499 :=
  OptReplay.advanceRup certDb 39498 [(1255,220), (7330,118), (35256,30), (6062,189), (29161,15), (1135,7), (1246,62), (25084,512)] (by decide +kernel)
private theorem r39499 : OptReplay.Span certDb 39499 39500 :=
  OptReplay.advanceRup certDb 39499 [(1234,148), (35084,71), (38546,119), (7272,6), (1264,244), (24965,47), (5696,173), (1243,512)] (by decide +kernel)
private theorem r39500 : OptReplay.Span certDb 39500 39501 :=
  OptReplay.advanceRup certDb 39500 [(1234,148), (39499,95), (1255,220), (39498,126), (5675,245), (1046,119), (1264,512)] (by decide +kernel)
private theorem r39501 : OptReplay.Span certDb 39501 39502 :=
  OptReplay.advanceRup certDb 39501 [(39382,183), (39482,255), (7388,166), (23536,151), (1234,148), (39486,238), (5819,207), (17611,214), (955,175), (7375,158), (6050,223), (39497,79), (1249,204), (39500,103), (1258,228), (38549,221), (5665,245), (5980,189), (32818,173), (866,237), (897,197), (1255,94), (1264,118), (1246,62), (37109,512)] (by decide +kernel)
private theorem r39502 : OptReplay.Span certDb 39502 39503 :=
  OptReplay.advanceRup certDb 39502 [(5665,245), (5980,189), (1264,118), (1246,62), (6538,71), (6480,111), (35259,512)] (by decide +kernel)
private theorem r39503 : OptReplay.Span certDb 39503 39504 :=
  OptReplay.advanceRup certDb 39503 [(38791,71), (1249,204), (1234,148), (32667,62), (1086,55), (1080,111), (37222,197), (35428,237), (8901,512)] (by decide +kernel)
private theorem r39504 : OptReplay.Span certDb 39504 39505 :=
  OptReplay.advanceRup certDb 39504 [(1234,148), (1249,204), (39502,229), (1258,102), (38423,14), (20463,7), (37949,31), (38791,71), (39503,119), (1264,244), (5675,221), (828,237), (5694,197), (1255,94), (8901,110), (6713,512)] (by decide +kernel)
private theorem r39505 : OptReplay.Span certDb 39505 39506 :=
  OptReplay.advanceRup certDb 39505 [(39382,183), (7388,166), (39482,255), (23536,151), (7375,158), (6050,223), (39486,238), (5819,207), (1234,148), (39501,86), (39504,78), (37002,119), (1145,95), (1168,55), (1264,244), (1255,220), (5683,157), (5680,189), (838,181), (1246,62), (8886,30), (39339,512)] (by decide +kernel)
private theorem r39506 : OptReplay.Span certDb 39506 39507 :=
  OptReplay.advanceRup certDb 39506 [(1087,119), (35813,79), (1264,244), (1249,204), (35680,30), (36041,95), (35281,512)] (by decide +kernel)
private theorem r39507 : OptReplay.Span certDb 39507 39508 :=
  OptReplay.advanceRup certDb 39507 [(1264,244), (1249,204), (35810,39), (1225,7), (1224,15), (35281,94), (32550,63), (33493,127), (37796,111), (6998,71), (1246,188), (33822,197), (8901,236), (777,253), (5861,213), (8904,512)] (by decide +kernel)
private theorem r39508 : OptReplay.Span certDb 39508 39509 :=
  OptReplay.advanceRup certDb 39508 [(1249,204), (35262,237), (7321,102), (35259,229), (8901,196), (5692,181), (6165,157), (35260,126), (8886,54), (6260,512)] (by decide +kernel)
private theorem r39509 : OptReplay.Span certDb 39509 39510 :=
  OptReplay.advanceRup certDb 39509 [(39382,183), (7388,166), (36037,148), (836,213), (5675,221), (5406,253), (36355,512)] (by decide +kernel)
private theorem r39510 : OptReplay.Span certDb 39510 39511 :=
  OptReplay.advanceRup certDb 39510 [(6259,103), (19061,512)] (by decide +kernel)
private theorem r39511 : OptReplay.Span certDb 39511 39512 :=
  OptReplay.advanceRup certDb 39511 [(39506,87), (39507,31), (1264,244), (1249,204), (35810,39), (39509,111), (39508,70), (1195,7), (39510,127), (7273,102), (35264,157), (33282,181), (6859,55), (8886,512)] (by decide +kernel)
private theorem r39512 : OptReplay.Span certDb 39512 39513 :=
  OptReplay.advanceRup certDb 39512 [(39506,87), (39507,31), (1264,244), (1249,204), (35262,237), (39511,189), (1246,62), (26696,71), (35024,127), (1114,111), (8901,196), (33822,512)] (by decide +kernel)
private theorem r39513 : OptReplay.Span certDb 39513 39514 :=
  OptReplay.advanceRup certDb 39513 [(1249,204), (35810,39), (39506,87), (1264,244), (39512,95), (1255,220), (7330,126), (5656,229), (27855,103), (1258,512)] (by decide +kernel)
private theorem r39514 : OptReplay.Span certDb 39514 39515 :=
  OptReplay.advanceRup certDb 39514 [(39382,183), (39482,255), (7388,166), (23536,151), (39486,238), (5819,207), (7375,158), (6050,223), (39505,22), (39506,87), (17611,214), (955,175), (35810,39), (1249,204), (39513,118), (39199,30), (19068,127), (1225,7), (1224,15), (25086,63), (1246,188), (33494,70), (33281,221), (6998,95), (1255,512)] (by decide +kernel)
private theorem r39515 : OptReplay.Span certDb 39515 39516 :=
  OptReplay.advanceRup certDb 39515 [(39382,183), (1255,220), (7330,118), (6556,47), (1089,55), (1079,111), (1243,172), (7309,62), (17538,237), (7153,15), (38710,71), (37460,6), (8901,196), (34843,39), (6884,103), (17545,512)] (by decide +kernel)
private theorem r39516 : OptReplay.Span certDb 39516 39517 :=
  OptReplay.advanceRup certDb 39516 [(24109,38), (6556,47), (1079,111), (1046,103), (23788,63), (6562,71), (1243,172), (1258,228), (1246,188), (873,237), (38946,197), (8901,512)] (by decide +kernel)
private theorem r39517 : OptReplay.Span certDb 39517 39518 :=
  OptReplay.advanceRup certDb 39517 [(1246,188), (38548,103), (5658,229), (1258,512)] (by decide +kernel)
private theorem r39518 : OptReplay.Span certDb 39518 39519 :=
  OptReplay.advanceRup certDb 39518 [(39506,87), (1255,220), (39515,126), (24109,38), (34843,7), (39516,119), (1264,244), (39517,62), (28826,103), (24962,55), (20453,31), (1258,228), (34206,149), (33109,512)] (by decide +kernel)
private theorem r39519 : OptReplay.Span certDb 39519 39520 :=
  OptReplay.advanceRup certDb 39519 [(1152,39), (6856,103), (26757,512)] (by decide +kernel)
private theorem r39520 : OptReplay.Span certDb 39520 39521 :=
  OptReplay.advanceRup certDb 39520 [(5401,253), (5686,213), (8904,512)] (by decide +kernel)
private theorem r39521 : OptReplay.Span certDb 39521 39522 :=
  OptReplay.advanceRup certDb 39521 [(39518,94), (1147,71), (1148,31), (6716,111), (39506,87), (1264,244), (39519,63), (1246,188), (39517,221), (36329,229), (1258,102), (37137,39), (24109,127), (39520,197), (8901,236), (35262,205), (33812,512)] (by decide +kernel)
private theorem r39522 : OptReplay.Span certDb 39522 39523 :=
  OptReplay.advanceRup certDb 39522 [(39518,94), (32530,15), (6716,111), (37959,7), (39521,118), (6556,47), (1047,127), (25086,63), (7309,512)] (by decide +kernel)
private theorem r39523 : OptReplay.Span certDb 39523 39524 :=
  OptReplay.advanceRup certDb 39523 [(39382,183), (39486,238), (39482,255), (7388,166), (23536,151), (5819,207), (7375,158), (17611,214), (6050,223), (955,175), (39505,22), (39514,78), (39522,512)] (by decide +kernel)
private theorem r39524 : OptReplay.Span certDb 39524 39525 :=
  OptReplay.advanceRup certDb 39524 [(39382,183), (39486,238), (39523,246), (814,151), (5579,159), (7375,512)] (by decide +kernel)
private theorem r39525 : OptReplay.Span certDb 39525 39526 :=
  OptReplay.advanceRup certDb 39525 [(39382,183), (1237,156), (6556,47), (1089,55), (1243,172), (6127,189), (962,181), (6057,221), (6131,149), (5975,229), (16468,62), (1255,94), (1258,102), (6856,512)] (by decide +kernel)
private theorem r39526 : OptReplay.Span certDb 39526 39527 :=
  OptReplay.advanceRup certDb 39526 [(35563,173), (39519,95), (1243,46), (23557,512)] (by decide +kernel)
private theorem r39527 : OptReplay.Span certDb 39527 39528 :=
  OptReplay.advanceRup certDb 39527 [(33357,206), (37182,223), (862,175), (39442,87), (39458,31), (5568,215), (1252,212), (1255,220), (7330,126), (22859,229), (6057,173), (24109,38), (1258,102), (1243,46), (34845,512)] (by decide +kernel)
private theorem r39528 : OptReplay.Span certDb 39528 39529 :=
  OptReplay.advanceRup certDb 39528 [(1147,71), (5568,215), (1252,212), (33357,206), (37182,223), (6989,39), (20166,127), (1240,164), (33078,245), (32957,220), (927,197), (32931,512)] (by decide +kernel)
private theorem r39529 : OptReplay.Span certDb 39529 39530 :=
  OptReplay.advanceRup certDb 39529 [(39382,183), (5568,215), (33357,206), (33274,167), (37182,223), (862,175), (39442,87), (1252,212), (39458,31), (1237,156), (39525,119), (39526,63), (39527,94), (6988,55), (39528,47), (1243,172), (6127,189), (962,181), (6131,149), (16468,512)] (by decide +kernel)
private theorem r39530 : OptReplay.Span certDb 39530 39531 :=
  OptReplay.advanceRup certDb 39530 [(24027,103), (1145,87), (7299,38), (35856,512)] (by decide +kernel)
private theorem r39531 : OptReplay.Span certDb 39531 39532 :=
  OptReplay.advanceRup certDb 39531 [(23484,47), (35856,39), (33602,512)] (by decide +kernel)
private theorem r39532 : OptReplay.Span certDb 39532 39533 :=
  OptReplay.advanceRup certDb 39532 [(1167,71), (1240,164), (7300,62), (5881,237), (6074,157), (36467,512)] (by decide +kernel)
private theorem r39533 : OptReplay.Span certDb 39533 39534 :=
  OptReplay.advanceRup certDb 39533 [(23484,47), (1243,172), (39530,95), (1255,220), (36206,7), (39531,86), (1167,71), (39532,38), (34844,30), (37475,127), (7070,15), (37949,103), (20453,63), (33365,512)] (by decide +kernel)
private theorem r39534 : OptReplay.Span certDb 39534 39535 :=
  OptReplay.advanceRup certDb 39534 [(37002,87), (37054,103), (6551,71), (1258,228), (7272,6), (5977,157), (34831,31), (1237,512)] (by decide +kernel)
private theorem r39535 : OptReplay.Span certDb 39535 39536 :=
  OptReplay.advanceRup certDb 39535 [(5568,215), (33357,206), (33274,167), (37182,223), (862,175), (39529,23), (1234,148), (35621,55), (39533,118), (37002,87), (1252,212), (39534,39), (1240,164), (33602,46), (6058,221), (35537,30), (1255,94), (1148,512)] (by decide +kernel)
private theorem r39536 : OptReplay.Span certDb 39536 39537 :=
  OptReplay.advanceRup certDb 39536 [(6058,221), (5976,229), (1255,94), (1258,102), (6500,512)] (by decide +kernel)
private theorem r39537 : OptReplay.Span certDb 39537 39538 :=
  OptReplay.advanceRup certDb 39537 [(836,245), (963,181), (39444,157), (1237,30), (39536,165), (1240,38), (7386,228), (1088,55), (5970,205), (8894,512)] (by decide +kernel)
private theorem r39538 : OptReplay.Span certDb 39538 39539 :=
  OptReplay.advanceRup certDb 39538 [(1234,148), (39535,79), (5568,215), (33357,206), (33274,167), (37182,223), (862,175), (39537,213), (1252,86), (34619,95), (1086,55), (38393,7), (1048,127), (1255,220), (37432,181), (8894,204), (929,157), (6062,189), (5854,237), (1237,30), (36986,39), (37949,103), (25151,70), (36488,253), (36754,62), (6538,512)] (by decide +kernel)
private theorem r39539 : OptReplay.Span certDb 39539 39540 :=
  OptReplay.advanceRup certDb 39539 [(33939,7), (37949,103), (37951,512)] (by decide +kernel)
private theorem r39540 : OptReplay.Span certDb 39540 39541 :=
  OptReplay.advanceRup certDb 39540 [(1240,164), (39539,31), (1237,156), (39444,213), (38859,253), (21801,237), (1009,189), (6208,173), (7397,512)] (by decide +kernel)
private theorem r39541 : OptReplay.Span certDb 39541 39542 :=
  OptReplay.advanceRup certDb 39541 [(1237,156), (33516,204), (39444,213), (1009,189), (37122,512)] (by decide +kernel)
private theorem r39542 : OptReplay.Span certDb 39542 39543 :=
  OptReplay.advanceRup certDb 39542 [(37949,103), (1258,228), (866,237), (34386,173), (1243,46), (7397,252), (37237,132), (785,512)] (by decide +kernel)
private theorem r39543 : OptReplay.Span certDb 39543 39544 :=
  OptReplay.advanceRup certDb 39543 [(39540,38), (37475,127), (34627,7), (38623,55), (39541,30), (37949,103), (1258,228), (32814,189), (39542,205), (8894,180), (37421,94), (38291,47), (38624,512)] (by decide +kernel)
private theorem r39544 : OptReplay.Span certDb 39544 39545 :=
  OptReplay.advanceRup certDb 39544 [(34831,7), (28945,71), (7272,512)] (by decide +kernel)
private theorem r39545 : OptReplay.Span certDb 39545 39546 :=
  OptReplay.advanceRup certDb 39545 [(39535,79), (5568,215), (33357,206), (33274,167), (37182,223), (862,175), (1234,148), (39538,119), (39543,87), (1252,212), (39444,157), (1237,30), (39544,39), (1240,164), (33602,46), (5976,229), (6058,221), (39445,55), (1258,102), (1255,94), (33381,62), (28958,71), (32537,512)] (by decide +kernel)
private theorem r39546 : OptReplay.Span certDb 39546 39547 :=
  OptReplay.advanceRup certDb 39546 [(960,197), (6058,221), (6129,189), (39536,119), (1255,94), (34277,71), (32537,63), (8898,512)] (by decide +kernel)
private theorem r39547 : OptReplay.Span certDb 39547 39548 :=
  OptReplay.advanceRup certDb 39547 [(5568,215), (1252,212), (33357,206), (38292,94), (34277,71), (1055,127), (32537,63), (32957,220), (927,197), (32931,512)] (by decide +kernel)
private theorem r39548 : OptReplay.Span certDb 39548 39549 :=
  OptReplay.advanceRup certDb 39548 [(35810,39), (862,175), (39442,87), (33357,206), (1225,7), (1224,15), (7271,46), (6763,111), (32063,55), (32954,245), (39547,118), (19068,127), (25086,63), (33494,70), (39253,103), (6998,95), (1258,228), (34021,512)] (by decide +kernel)
private theorem r39549 : OptReplay.Span certDb 39549 39550 :=
  OptReplay.advanceRup certDb 39549 [(35810,39), (1240,164), (39442,87), (1252,212), (1089,55), (1079,111), (26753,46), (37031,63), (33087,189), (37872,7), (25097,71), (39307,205), (8898,196), (33824,236), (8894,180), (5864,512)] (by decide +kernel)
private theorem r39550 : OptReplay.Span certDb 39550 39551 :=
  OptReplay.advanceRup certDb 39550 [(1237,156), (1252,212), (39401,55), (33824,236), (33087,189), (8894,180), (5876,197), (8898,512)] (by decide +kernel)
private theorem r39551 : OptReplay.Span certDb 39551 39552 :=
  OptReplay.advanceRup certDb 39551 [(35810,39), (1237,156), (39549,119), (24876,102), (39442,87), (1252,212), (39439,94), (1240,164), (39307,205), (39550,110), (27738,15), (35104,127), (39384,512)] (by decide +kernel)
private theorem r39552 : OptReplay.Span certDb 39552 39553 :=
  OptReplay.advanceRup certDb 39552 [(1237,156), (39549,119), (35810,39), (1240,164), (39442,87), (1252,212), (39439,94), (24876,102), (39551,62), (1114,111), (28828,55), (35024,127), (7006,7), (32954,245), (33837,205), (33824,236), (8894,180), (35365,253), (6071,221), (16486,512)] (by decide +kernel)
private theorem r39553 : OptReplay.Span certDb 39553 39554 :=
  OptReplay.advanceRup certDb 39553 [(1237,156), (39549,119), (35810,39), (1240,164), (39442,87), (1252,212), (39552,47), (7308,54), (39438,110), (23555,6), (25129,15), (1114,63), (24108,127), (39384,512)] (by decide +kernel)
private theorem r39554 : OptReplay.Span certDb 39554 39555 :=
  OptReplay.advanceRup certDb 39554 [(1195,7), (27738,15), (1107,103), (7271,46), (24876,512)] (by decide +kernel)
private theorem r39555 : OptReplay.Span certDb 39555 39556 :=
  OptReplay.advanceRup certDb 39555 [(862,175), (37182,223), (33274,167), (33357,206), (5568,215), (39535,79), (39545,22), (39442,87), (35810,39), (1252,212), (39548,31), (1237,156), (39549,119), (39553,70), (1195,7), (39554,111), (39438,46), (39439,94), (24876,102), (7207,15), (39510,127), (6859,55), (32954,245), (33836,205), (33845,62), (26696,512)] (by decide +kernel)
private theorem r39556 : OptReplay.Span certDb 39556 39557 :=
  OptReplay.advanceRup certDb 39556 [(39382,183), (1170,87), (1252,212), (35810,39), (1240,164), (1195,7), (1237,156), (39438,46), (39439,94), (24876,102), (7207,15), (26696,63), (39510,127), (6859,55), (33070,149), (33087,189), (34953,245), (36044,205), (33845,512)] (by decide +kernel)
private theorem r39557 : OptReplay.Span certDb 39557 39558 :=
  OptReplay.advanceRup certDb 39557 [(35810,39), (1261,236), (1195,7), (1170,87), (1237,156), (24876,102), (7207,15), (34982,63), (7282,94), (33070,149), (39510,127), (6859,55), (33269,180), (34953,245), (5871,205), (33845,512)] (by decide +kernel)
private theorem r39558 : OptReplay.Span certDb 39558 39559 :=
  OptReplay.advanceRup certDb 39558 [(39382,183), (35810,39), (1240,164), (1195,7), (1170,87), (7398,206), (1252,212), (39556,222), (39557,47), (7308,54), (1243,172), (7271,14), (32966,102), (6903,512)] (by decide +kernel)
private theorem r39559 : OptReplay.Span certDb 39559 39560 :=
  OptReplay.advanceRup certDb 39559 [(1243,172), (39438,213), (5881,149), (5877,197), (6073,221), (35951,512)] (by decide +kernel)
private theorem r39560 : OptReplay.Span certDb 39560 39561 :=
  OptReplay.advanceRup certDb 39560 [(35810,39), (1195,7), (1170,87), (7308,54), (7271,14), (6903,103), (23556,95), (1258,228), (19107,512)] (by decide +kernel)
private theorem r39561 : OptReplay.Span certDb 39561 39562 :=
  OptReplay.advanceRup certDb 39561 [(1261,236), (1195,7), (1170,87), (1237,156), (35810,39), (39560,46), (24876,102), (7207,15), (34982,63), (7282,94), (39510,127), (6859,55), (39399,212), (34953,245), (33788,205), (33845,512)] (by decide +kernel)
private theorem r39562 : OptReplay.Span certDb 39562 39563 :=
  OptReplay.advanceRup certDb 39562 [(39382,183), (1195,7), (1237,156), (1261,236), (39561,78), (1128,103), (1258,228), (7273,126), (903,181), (5847,149), (33020,14), (5839,189), (24109,38), (6316,63), (23786,55), (16468,512)] (by decide +kernel)
private theorem r39563 : OptReplay.Span certDb 39563 39564 :=
  OptReplay.advanceRup certDb 39563 [(1170,87), (39562,110), (20440,39), (39554,512)] (by decide +kernel)
private theorem r39564 : OptReplay.Span certDb 39564 39565 :=
  OptReplay.advanceRup certDb 39564 [(39563,71), (1114,63), (7300,94), (27738,15), (1237,156), (33020,229), (1258,102), (35104,127), (6716,79), (35467,87), (23555,55), (39399,212), (34953,245), (8883,140), (1039,133), (34114,253), (8877,512)] (by decide +kernel)
private theorem r39565 : OptReplay.Span certDb 39565 39566 :=
  OptReplay.advanceRup certDb 39565 [(27738,15), (1114,63), (1237,156), (33020,229), (1258,102), (39564,6), (6904,55), (38488,512)] (by decide +kernel)
private theorem r39566 : OptReplay.Span certDb 39566 39567 :=
  OptReplay.advanceRup certDb 39566 [(1114,63), (7300,94), (6716,79), (35467,87), (1237,156), (24108,127), (23809,47), (38488,54), (39419,512)] (by decide +kernel)
private theorem r39567 : OptReplay.Span certDb 39567 39568 :=
  OptReplay.advanceRup certDb 39567 [(1237,156), (37362,229), (21802,149), (34953,245), (7365,140), (982,205), (1039,133), (7413,196), (8877,252), (5459,512)] (by decide +kernel)
private theorem r39568 : OptReplay.Span certDb 39568 39569 :=
  OptReplay.advanceRup certDb 39568 [(27738,15), (1114,63), (35467,87), (39524,190), (39482,255), (39555,239), (39563,71), (7300,94), (6716,79), (39565,237), (39566,7), (38662,102), (23555,55), (35104,127), (39567,213), (1252,214), (33074,207), (952,199), (7414,512)] (by decide +kernel)
private theorem r39569 : OptReplay.Span certDb 39569 39570 :=
  OptReplay.advanceRup certDb 39569 [(903,181), (899,205), (39524,190), (1252,214), (7396,172), (952,199), (37191,220), (5988,189), (7414,206), (5966,197), (35045,512)] (by decide +kernel)
private theorem r39570 : OptReplay.Span certDb 39570 39571 :=
  OptReplay.advanceRup certDb 39570 [(39524,190), (39482,255), (39555,239), (39563,71), (1237,156), (35467,87), (1114,63), (39568,38), (34843,7), (35810,78), (34825,47), (37699,103), (23639,95), (1258,228), (39569,212), (5975,173), (5962,221), (1243,174), (1255,222), (5606,512)] (by decide +kernel)
private theorem r39571 : OptReplay.Span certDb 39571 39572 :=
  OptReplay.advanceRup certDb 39571 [(39382,183), (1237,156), (903,181), (33020,14), (5839,189), (5847,149), (7156,55), (16468,512)] (by decide +kernel)
private theorem r39572 : OptReplay.Span certDb 39572 39573 :=
  OptReplay.advanceRup certDb 39572 [(6883,15), (35088,87), (24963,47), (39020,220), (39021,223), (39018,173), (929,205), (934,189), (5860,149), (5856,197), (39022,213), (5640,245), (37068,512)] (by decide +kernel)
private theorem r39573 : OptReplay.Span certDb 39573 39574 :=
  OptReplay.advanceRup certDb 39573 [(39382,183), (1237,156), (16468,180), (5654,245), (980,205), (5878,173), (5876,197), (39436,213), (35051,133), (7354,512)] (by decide +kernel)
private theorem r39574 : OptReplay.Span certDb 39574 39575 :=
  OptReplay.advanceRup certDb 39574 [(828,245), (30496,512)] (by decide +kernel)
private theorem r39575 : OptReplay.Span certDb 39575 39576 :=
  OptReplay.advanceRup certDb 39575 [(1261,236), (39563,71), (1237,156), (39571,229), (1258,102), (6883,15), (1129,55), (39572,94), (37137,39), (7271,46), (39574,149), (39573,188), (934,221), (792,253), (5652,245), (7424,212), (39436,512)] (by decide +kernel)
private theorem r39576 : OptReplay.Span certDb 39576 39577 :=
  OptReplay.advanceRup certDb 39576 [(7308,46), (1237,156), (33278,205), (1009,149), (792,253), (1006,181), (873,173), (33269,14), (35051,133), (34730,127), (8877,512)] (by decide +kernel)
private theorem r39577 : OptReplay.Span certDb 39577 39578 :=
  OptReplay.advanceRup certDb 39577 [(980,205), (5878,173), (5426,253), (35051,133), (8877,512)] (by decide +kernel)
private theorem r39578 : OptReplay.Span certDb 39578 39579 :=
  OptReplay.advanceRup certDb 39578 [(39382,183), (1237,156), (39577,181), (16468,148), (39211,253), (1038,133), (8877,512)] (by decide +kernel)
private theorem r39579 : OptReplay.Span certDb 39579 39580 :=
  OptReplay.advanceRup certDb 39579 [(1261,236), (39563,71), (1237,156), (35088,87), (39575,79), (35810,39), (39401,55), (7300,94), (33276,245), (39576,189), (39578,126), (34738,15), (39574,149), (8883,140), (33269,180), (936,221), (5876,197), (5426,253), (7424,212), (7387,164), (33085,512)] (by decide +kernel)
private theorem r39580 : OptReplay.Span certDb 39580 39581 :=
  OptReplay.advanceRup certDb 39580 [(35058,172), (964,512)] (by decide +kernel)
private theorem r39581 : OptReplay.Span certDb 39581 39582 :=
  OptReplay.advanceRup certDb 39581 [(1237,156), (24880,87), (33020,229), (1258,102), (28826,79), (24309,39), (24307,127), (7282,94), (39399,212), (39580,133), (8877,252), (780,245), (34114,141), (8883,512)] (by decide +kernel)
private theorem r39582 : OptReplay.Span certDb 39582 39583 :=
  OptReplay.advanceRup certDb 39582 [(1261,236), (39563,71), (1237,156), (39579,62), (39581,14), (7153,79), (38808,95), (37900,47), (32569,55), (35810,39), (35356,173), (7308,86), (24111,127), (1243,174), (17263,229), (17274,167), (5606,223), (35422,206), (1255,220), (6149,199), (929,205), (5856,197), (16483,512)] (by decide +kernel)
private theorem r39583 : OptReplay.Span certDb 39583 39584 :=
  OptReplay.advanceRup certDb 39583 [(1237,156), (39482,255), (39524,190), (39555,239), (39563,71), (39570,111), (1261,236), (39582,6), (36206,94), (17282,15), (34843,39), (1175,87), (7006,63), (24108,127), (37959,79), (39574,149), (39401,55), (33269,180), (34830,206), (33276,245), (1006,189), (5878,173), (5426,253), (33074,212), (8883,140), (35387,164), (33085,512)] (by decide +kernel)
private theorem r39584 : OptReplay.Span certDb 39584 39585 :=
  OptReplay.advanceRup certDb 39584 [(1079,111), (1089,55), (1087,87), (1237,156), (1047,127), (7309,46), (6556,79), (34824,39), (37872,7), (33276,245), (39578,188), (37362,229), (39577,181), (7386,164), (33278,205), (792,253), (873,173), (7396,212), (8613,133), (8877,512)] (by decide +kernel)
private theorem r39585 : OptReplay.Span certDb 39585 39586 :=
  OptReplay.advanceRup certDb 39585 [(39382,183), (1237,156), (903,181), (5839,189), (5847,149), (16468,512)] (by decide +kernel)
private theorem r39586 : OptReplay.Span certDb 39586 39587 :=
  OptReplay.advanceRup certDb 39586 [(1079,111), (1089,55), (1087,87), (39584,95), (39585,229), (1258,102), (1046,127), (29161,15), (7309,46), (7282,78), (6556,512)] (by decide +kernel)
private theorem r39587 : OptReplay.Span certDb 39587 39588 :=
  OptReplay.advanceRup certDb 39587 [(39482,255), (39524,190), (39555,239), (1237,156), (39583,118), (1087,87), (1079,111), (1261,236), (39586,62), (37031,78), (7153,15), (6556,47), (25086,6), (34843,39), (7006,95), (24108,127), (6884,103), (1258,228), (33629,206), (5832,221), (5844,173), (1255,222), (1243,174), (6037,512)] (by decide +kernel)
private theorem r39588 : OptReplay.Span certDb 39588 39589 :=
  OptReplay.advanceRup certDb 39588 [(1224,15), (1225,7), (32550,95), (20453,79), (25086,119), (24880,87), (32371,71), (32408,38), (35810,512)] (by decide +kernel)
private theorem r39589 : OptReplay.Span certDb 39589 39590 :=
  OptReplay.advanceRup certDb 39589 [(7414,198), (39248,223), (7368,142), (5628,512)] (by decide +kernel)
private theorem r39590 : OptReplay.Span certDb 39590 39591 :=
  OptReplay.advanceRup certDb 39590 [(34277,71), (39588,63), (1224,15), (7330,126), (33493,78), (1052,103), (7160,47), (32481,512)] (by decide +kernel)
private theorem r39591 : OptReplay.Span certDb 39591 39592 :=
  OptReplay.advanceRup certDb 39591 [(1261,236), (33676,253), (7355,132), (34186,165), (961,197), (1240,166), (16483,198), (39196,512)] (by decide +kernel)
private theorem r39592 : OptReplay.Span certDb 39592 39593 :=
  OptReplay.advanceRup certDb 39592 [(1261,236), (39524,190), (1252,214), (7396,180), (952,199), (5617,167), (16483,196), (1240,164), (5875,512)] (by decide +kernel)
private theorem r39593 : OptReplay.Span certDb 39593 39594 :=
  OptReplay.advanceRup certDb 39593 [(39482,255), (39524,190), (39555,239), (1261,236), (39587,30), (39588,63), (33377,55), (35088,87), (1224,15), (1225,7), (39589,206), (34277,71), (39574,149), (39590,94), (1148,79), (1055,127), (33554,39), (39400,157), (33476,245), (19088,229), (33788,205), (8883,140), (875,173), (39592,212), (33676,253), (39591,174), (34186,165), (1002,167), (1240,512)] (by decide +kernel)
private theorem r39594 : OptReplay.Span certDb 39594 39595 :=
  OptReplay.advanceRup certDb 39594 [(39587,30), (39588,63), (33377,55), (35088,87), (1225,7), (39524,190), (39482,255), (39555,239), (39589,206), (1261,236), (39593,118), (6558,79), (35810,39), (19068,127), (38649,70), (39253,103), (6998,95), (1258,228), (19063,167), (34036,165), (1240,512)] (by decide +kernel)
private theorem r39595 : OptReplay.Span certDb 39595 39596 :=
  OptReplay.advanceRup certDb 39595 [(39587,30), (39588,63), (33377,55), (39594,110), (38034,512)] (by decide +kernel)
private theorem r39596 : OptReplay.Span certDb 39596 39597 :=
  OptReplay.advanceRup certDb 39596 [(6477,95), (38487,7), (36319,127), (37795,103), (34823,39), (38578,79), (37373,512)] (by decide +kernel)
private theorem r39597 : OptReplay.Span certDb 39597 39598 :=
  OptReplay.advanceRup certDb 39597 [(38487,7), (36319,127), (37795,103), (1234,148), (6477,95), (39596,86), (37002,79), (23992,38), (6481,47), (34387,223), (6539,71), (1255,220), (36481,512)] (by decide +kernel)
private theorem r39598 : OptReplay.Span certDb 39598 39599 :=
  OptReplay.advanceRup certDb 39598 [(38487,7), (36319,127), (37795,103), (39597,119), (32787,38), (34823,86), (36590,79), (33313,46), (6711,95), (31019,15), (38700,71), (33127,213), (33115,512)] (by decide +kernel)
private theorem r39599 : OptReplay.Span certDb 39599 39600 :=
  OptReplay.advanceRup certDb 39599 [(37362,157), (36480,253), (32898,181), (33196,173), (32791,189), (38839,236), (5854,205), (36954,512)] (by decide +kernel)
private theorem r39600 : OptReplay.Span certDb 39600 39601 :=
  OptReplay.advanceRup certDb 39600 [(1255,222), (33172,205), (33132,512)] (by decide +kernel)
private theorem r39601 : OptReplay.Span certDb 39601 39602 :=
  OptReplay.advanceRup certDb 39601 [(37795,103), (1258,228), (1234,148), (39589,206), (38487,7), (36319,127), (39598,62), (32550,95), (38601,38), (20453,79), (18449,15), (25253,71), (34823,86), (23558,47), (6480,119), (39600,220), (33197,213), (39599,512)] (by decide +kernel)
private theorem r39602 : OptReplay.Span certDb 39602 39603 :=
  OptReplay.advanceRup certDb 39602 [(1234,148), (39589,206), (37795,103), (39601,54), (33606,79), (38621,87), (33538,127), (34111,63), (33951,15), (34823,39), (39402,6), (38003,119), (20410,94), (33425,47), (28972,71), (33394,220), (32930,512)] (by decide +kernel)
private theorem r39603 : OptReplay.Span certDb 39603 39604 :=
  OptReplay.advanceRup certDb 39603 [(37361,71), (34330,39), (7300,94), (34737,15), (1234,148), (1237,156), (1037,141), (39574,237), (8883,244), (21802,213), (5672,229), (1258,102), (38423,87), (1129,79), (39405,126), (35104,512)] (by decide +kernel)
private theorem r39604 : OptReplay.Span certDb 39604 39605 :=
  OptReplay.advanceRup certDb 39604 [(34330,39), (37361,71), (7300,94), (39603,118), (32667,87), (23457,79), (35111,103), (38055,47), (1258,228), (32942,172), (17244,512)] (by decide +kernel)
private theorem r39605 : OptReplay.Span certDb 39605 39606 :=
  OptReplay.advanceRup certDb 39605 [(1237,156), (1234,148), (34330,39), (34737,15), (39604,62), (1050,127), (23547,103), (1200,47), (6489,119), (1258,228), (23600,87), (34274,212), (5977,512)] (by decide +kernel)
private theorem r39606 : OptReplay.Span certDb 39606 39607 :=
  OptReplay.advanceRup certDb 39606 [(1234,148), (39589,206), (39602,31), (1237,156), (1009,189), (39211,253), (1037,141), (1038,133), (39605,55), (7288,62), (1050,127), (8877,6), (25742,15), (23547,103), (1258,228), (899,205), (5847,237), (5977,213), (5993,165), (5672,245), (37101,220), (35401,167), (7397,172), (35399,118), (37079,78), (1240,38), (35554,87), (37437,512)] (by decide +kernel)
private theorem r39607 : OptReplay.Span certDb 39607 39608 :=
  OptReplay.advanceRup certDb 39607 [(24062,95), (1046,127), (1255,222), (8877,6), (6037,175), (6897,47), (1243,512)] (by decide +kernel)
private theorem r39608 : OptReplay.Span certDb 39608 39609 :=
  OptReplay.advanceRup certDb 39608 [(1237,156), (1038,133), (39211,253), (7288,62), (39607,119), (7281,14), (17282,7), (38808,95), (8877,126), (1255,222), (6316,79), (33123,512)] (by decide +kernel)
private theorem r39609 : OptReplay.Span certDb 39609 39610 :=
  OptReplay.advanceRup certDb 39609 [(1237,156), (5860,221), (5882,173), (5873,205), (21801,212), (5847,229), (1258,102), (39608,54), (1129,79), (1081,119), (37779,47), (7281,14), (38123,95), (1243,174), (1255,222), (5606,512)] (by decide +kernel)
private theorem r39610 : OptReplay.Span certDb 39610 39611 :=
  OptReplay.advanceRup certDb 39610 [(828,245), (33606,79), (30098,87), (1133,103), (33538,127), (34111,63), (31750,39), (1258,228), (30858,221), (781,253), (5836,213), (7424,512)] (by decide +kernel)
private theorem r39611 : OptReplay.Span certDb 39611 39612 :=
  OptReplay.advanceRup certDb 39611 [(1258,228), (866,205), (876,141), (5847,157), (7366,220), (874,189), (5842,181), (36954,172), (8603,133), (781,253), (39610,55), (7321,70), (33760,38), (30111,7), (34277,118), (36984,127), (8877,512)] (by decide +kernel)
private theorem r39612 : OptReplay.Span certDb 39612 39613 :=
  OptReplay.advanceRup certDb 39612 [(1148,95), (1261,236), (32805,6), (36590,39), (37511,71), (36206,118), (38649,512)] (by decide +kernel)
private theorem r39613 : OptReplay.Span certDb 39613 39614 :=
  OptReplay.advanceRup certDb 39613 [(1261,236), (874,189), (876,141), (1258,228), (5847,157), (866,205), (5842,181), (7366,220), (36954,172), (39611,78), (39612,126), (33537,87), (37437,39), (33605,512)] (by decide +kernel)
private theorem r39614 : OptReplay.Span certDb 39614 39615 :=
  OptReplay.advanceRup certDb 39614 [(39524,190), (39482,255), (39555,239), (39589,206), (39595,23), (1234,148), (39606,111), (1261,236), (874,189), (872,197), (39609,30), (39613,102), (1052,127), (1135,7), (37949,87), (37792,79), (37054,39), (7272,70), (35084,95), (34982,63), (30858,221), (7387,164), (1255,222), (37191,215), (34036,229), (6037,175), (1252,212), (39444,157), (33640,512)] (by decide +kernel)
private theorem r39615 : OptReplay.Span certDb 39615 39616 :=
  OptReplay.advanceRup certDb 39615 [(37795,111), (1135,7), (37949,87), (37054,39), (1252,212), (1240,164), (39546,512)] (by decide +kernel)
private theorem r39616 : OptReplay.Span certDb 39616 39617 :=
  OptReplay.advanceRup certDb 39616 [(1258,228), (5618,215), (1261,236), (39610,55), (866,205), (5845,165), (5836,213), (5842,181), (1240,38), (1252,86), (33191,78), (34831,7), (37967,15), (38596,126), (38948,512)] (by decide +kernel)
private theorem r39617 : OptReplay.Span certDb 39617 39618 :=
  OptReplay.advanceRup certDb 39617 [(1234,148), (5618,215), (923,223), (39615,103), (39616,110), (1249,206), (38621,55), (39598,62), (33191,180), (32550,95), (37432,512)] (by decide +kernel)
private theorem r39618 : OptReplay.Span certDb 39618 39619 :=
  OptReplay.advanceRup certDb 39618 [(1234,148), (5618,215), (923,223), (39615,103), (39616,110), (34831,7), (36319,127), (34823,86), (1258,228), (39617,204), (897,197), (5665,245), (5980,189), (7387,220), (36986,119), (930,141), (8883,14), (18449,63), (33951,55), (38699,71), (24347,47), (33393,206), (39598,512)] (by decide +kernel)
private theorem r39619 : OptReplay.Span certDb 39619 39620 :=
  OptReplay.advanceRup certDb 39619 [(34831,7), (36319,127), (34823,86), (23787,71), (23639,95), (1109,47), (36573,15), (36590,207), (20453,63), (37002,119), (1255,220), (33366,205), (33362,512)] (by decide +kernel)
private theorem r39620 : OptReplay.Span certDb 39620 39621 :=
  OptReplay.advanceRup certDb 39620 [(1234,148), (5618,215), (923,223), (39615,103), (39616,110), (1258,228), (34823,86), (39619,79), (39617,204), (39618,164), (5964,221), (1255,94), (6477,119), (38291,47), (35771,512)] (by decide +kernel)
private theorem r39621 : OptReplay.Span certDb 39621 39622 :=
  OptReplay.advanceRup certDb 39621 [(923,223), (5618,215), (1234,148), (39615,103), (1258,228), (39616,110), (39620,39), (38601,63), (1240,164), (5976,213), (1252,86), (39539,118), (32738,512)] (by decide +kernel)
private theorem r39622 : OptReplay.Span certDb 39622 39623 :=
  OptReplay.advanceRup certDb 39622 [(923,223), (5834,181), (5829,221), (866,205), (1255,94), (33191,78), (1148,512)] (by decide +kernel)
private theorem r39623 : OptReplay.Span certDb 39623 39624 :=
  OptReplay.advanceRup certDb 39623 [(923,223), (5618,215), (39621,22), (1225,7), (1224,15), (39588,63), (35088,87), (33377,55), (1252,212), (38034,111), (1261,236), (39622,229), (1258,102), (39253,71), (1052,127), (37792,79), (38595,39), (38649,119), (1240,164), (39574,149), (39384,157), (34186,252), (33676,512)] (by decide +kernel)
private theorem r39624 : OptReplay.Span certDb 39624 39625 :=
  OptReplay.advanceRup certDb 39624 [(5685,245), (36052,512)] (by decide +kernel)
private theorem r39625 : OptReplay.Span certDb 39625 39626 :=
  OptReplay.advanceRup certDb 39625 [(35810,39), (1240,164), (1261,236), (923,223), (7282,94), (39624,205), (33191,180), (1249,206), (5654,245), (33085,141), (33184,512)] (by decide +kernel)
private theorem r39626 : OptReplay.Span certDb 39626 39627 :=
  OptReplay.advanceRup certDb 39626 [(923,223), (19356,205), (33191,180), (1249,206), (5876,197), (33005,512)] (by decide +kernel)
private theorem r39627 : OptReplay.Span certDb 39627 39628 :=
  OptReplay.advanceRup certDb 39627 [(35810,39), (1240,164), (1261,236), (39626,70), (1195,7), (25097,119), (6891,15), (39625,512)] (by decide +kernel)
private theorem r39628 : OptReplay.Span certDb 39628 39629 :=
  OptReplay.advanceRup certDb 39628 [(39456,149), (34186,252), (33676,512)] (by decide +kernel)
private theorem r39629 : OptReplay.Span certDb 39629 39630 :=
  OptReplay.advanceRup certDb 39629 [(1261,236), (5618,215), (1252,212), (35810,39), (1240,164), (39628,156), (7308,46), (39627,512)] (by decide +kernel)
private theorem r39630 : OptReplay.Span certDb 39630 39631 :=
  OptReplay.advanceRup certDb 39630 [(5618,215), (1252,212), (1261,236), (923,223), (35810,39), (1240,164), (39628,156), (39629,54), (1089,119), (6903,15), (27470,127), (31332,71), (39384,512)] (by decide +kernel)
private theorem r39631 : OptReplay.Span certDb 39631 39632 :=
  OptReplay.advanceRup certDb 39631 [(24109,127), (32668,119), (8883,140), (36058,220), (936,512)] (by decide +kernel)
private theorem r39632 : OptReplay.Span certDb 39632 39633 :=
  OptReplay.advanceRup certDb 39632 [(1128,71), (26727,119), (37137,95), (39572,512)] (by decide +kernel)
private theorem r39633 : OptReplay.Span certDb 39633 39634 :=
  OptReplay.advanceRup certDb 39633 [(1128,71), (6883,15), (1252,212), (1261,236), (39632,39), (1240,164), (19356,205), (33078,245), (39631,512)] (by decide +kernel)
private theorem r39634 : OptReplay.Span certDb 39634 39635 :=
  OptReplay.advanceRup certDb 39634 [(5618,215), (1252,212), (1261,236), (923,223), (39630,78), (6883,15), (1128,71), (39633,157), (39628,165), (1240,38), (26727,119), (37137,95), (34845,47), (39020,220), (39023,512)] (by decide +kernel)
private theorem r39635 : OptReplay.Span certDb 39635 39636 :=
  OptReplay.advanceRup certDb 39635 [(5618,215), (1252,212), (1261,236), (39623,31), (923,223), (39634,62), (31853,15), (35424,79), (38804,39), (36313,7), (37031,119), (1240,164), (24308,55), (39625,157), (39628,512)] (by decide +kernel)
private theorem r39636 : OptReplay.Span certDb 39636 39637 :=
  OptReplay.advanceRup certDb 39636 [(33191,54), (1249,206), (1089,119), (6903,15), (33184,512)] (by decide +kernel)
private theorem r39637 : OptReplay.Span certDb 39637 39638 :=
  OptReplay.advanceRup certDb 39637 [(1261,236), (923,223), (5618,215), (1252,212), (39635,228), (36811,197), (5834,181), (5836,149), (5829,221), (827,245), (866,205), (1255,94), (37137,39), (1240,164), (5838,189), (5846,141), (39636,78), (6856,63), (35039,512)] (by decide +kernel)
private theorem r39638 : OptReplay.Span certDb 39638 39639 :=
  OptReplay.advanceRup certDb 39638 [(39637,86), (39442,174), (35088,62), (35422,206), (6158,512)] (by decide +kernel)
private theorem r39639 : OptReplay.Span certDb 39639 39640 :=
  OptReplay.advanceRup certDb 39639 [(6054,181), (6058,149), (933,189), (7374,512)] (by decide +kernel)
private theorem r39640 : OptReplay.Span certDb 39640 39641 :=
  OptReplay.advanceRup certDb 39640 [(39382,183), (5579,239), (39524,190), (5618,215), (7414,198), (7398,174), (8560,512)] (by decide +kernel)
private theorem r39641 : OptReplay.Span certDb 39641 39642 :=
  OptReplay.advanceRup certDb 39641 [(19061,102), (35104,111), (39638,512)] (by decide +kernel)
private theorem r39642 : OptReplay.Span certDb 39642 39643 :=
  OptReplay.advanceRup certDb 39642 [(39623,31), (1195,7), (39554,111), (7273,102), (39638,512)] (by decide +kernel)
private theorem r39643 : OptReplay.Span certDb 39643 39644 :=
  OptReplay.advanceRup certDb 39643 [(923,223), (1255,94), (39641,127), (1240,164), (5618,215), (6158,175), (39442,87), (1252,212), (39623,31), (39642,71), (33077,156), (33078,245), (39307,205), (16486,252), (36058,14), (784,229), (27738,111), (1258,102), (39634,512)] (by decide +kernel)
private theorem r39644 : OptReplay.Span certDb 39644 39645 :=
  OptReplay.advanceRup certDb 39644 [(39623,31), (923,223), (1255,94), (39641,127), (39643,118), (1079,111), (32668,79), (26753,46), (39638,103), (22088,7), (7273,512)] (by decide +kernel)
private theorem r39645 : OptReplay.Span certDb 39645 39646 :=
  OptReplay.advanceRup certDb 39645 [(5618,215), (6158,175), (39442,87), (1252,212), (923,223), (1240,164), (39644,220), (5961,229), (6054,181), (36562,197), (926,205), (832,245), (935,141), (933,189), (1258,102), (39636,78), (8898,70), (1128,512)] (by decide +kernel)
private theorem r39646 : OptReplay.Span certDb 39646 39647 :=
  OptReplay.advanceRup certDb 39646 [(39638,110), (37699,512)] (by decide +kernel)
private theorem r39647 : OptReplay.Span certDb 39647 39648 :=
  OptReplay.advanceRup certDb 39647 [(927,197), (5829,237), (1261,110), (23789,47), (1108,71), (1243,172), (8898,188), (6052,512)] (by decide +kernel)
private theorem r39648 : OptReplay.Span certDb 39648 39649 :=
  OptReplay.advanceRup certDb 39648 [(5618,215), (6158,175), (39442,87), (1252,212), (923,223), (39645,38), (35810,78), (36590,126), (39646,103), (1258,228), (39647,221), (1255,94), (6989,47), (37786,111), (1243,172), (1261,236), (5835,512)] (by decide +kernel)
private theorem r39649 : OptReplay.Span certDb 39649 39650 :=
  OptReplay.advanceRup certDb 39649 [(6158,175), (923,223), (5618,215), (39442,87), (1252,212), (39648,62), (1114,111), (1261,236), (39638,103), (35424,79), (7321,70), (35810,39), (26696,95), (33289,512)] (by decide +kernel)
private theorem r39650 : OptReplay.Span certDb 39650 39651 :=
  OptReplay.advanceRup certDb 39650 [(1258,228), (5845,237), (5976,213), (1261,110), (1252,86), (1050,127), (37117,95), (6480,119), (19361,512)] (by decide +kernel)
private theorem r39651 : OptReplay.Span certDb 39651 39652 :=
  OptReplay.advanceRup certDb 39651 [(34982,71), (6158,175), (923,223), (1106,79), (23547,14), (24263,95), (38968,47), (34737,55), (1255,220), (37432,181), (1243,172), (33191,204), (6065,512)] (by decide +kernel)
private theorem r39652 : OptReplay.Span certDb 39652 39653 :=
  OptReplay.advanceRup certDb 39652 [(1234,148), (6158,175), (923,223), (5618,215), (1240,164), (39650,102), (34982,71), (39651,111), (1261,236), (5859,221), (5881,173), (1255,94), (1243,46), (37117,87), (24027,79), (24965,7), (7272,512)] (by decide +kernel)
private theorem r39653 : OptReplay.Span certDb 39653 39654 :=
  OptReplay.advanceRup certDb 39653 [(923,223), (1152,95), (1255,220), (1201,55), (1234,148), (37699,111), (6878,79), (1261,236), (37432,181), (33191,204), (5854,512)] (by decide +kernel)
private theorem r39654 : OptReplay.Span certDb 39654 39655 :=
  OptReplay.advanceRup certDb 39654 [(39623,31), (39652,38), (39653,103), (38635,78), (38550,87), (37437,512)] (by decide +kernel)
private theorem r39655 : OptReplay.Span certDb 39655 39656 :=
  OptReplay.advanceRup certDb 39655 [(7288,54), (33443,118), (1088,512)] (by decide +kernel)
private theorem r39656 : OptReplay.Span certDb 39656 39657 :=
  OptReplay.advanceRup certDb 39656 [(39655,39), (1240,164), (900,197), (5845,237), (5990,189), (1261,110), (8898,70), (37361,512)] (by decide +kernel)
private theorem r39657 : OptReplay.Span certDb 39657 39658 :=
  OptReplay.advanceRup certDb 39657 [(39524,190), (39482,255), (39614,158), (5618,215), (923,223), (5635,167), (5579,239), (39623,31), (39640,206), (6158,175), (39649,23), (1234,148), (39654,63), (7288,54), (39655,39), (1240,164), (39656,229), (1258,102), (37779,47), (28791,87), (1243,172), (1252,212), (6130,512)] (by decide +kernel)
private theorem r39658 : OptReplay.Span certDb 39658 39659 :=
  OptReplay.advanceRup certDb 39658 [(7288,54), (822,215), (37779,47), (28791,87), (1243,172), (1252,212), (6126,197), (5975,229), (17266,221), (1008,189), (1255,94), (23989,70), (24583,512)] (by decide +kernel)
private theorem r39659 : OptReplay.Span certDb 39659 39660 :=
  OptReplay.advanceRup certDb 39659 [(1237,156), (7288,54), (39655,39), (1240,164), (39658,103), (1258,228), (900,197), (5968,221), (5992,173), (5989,189), (1255,94), (1243,46), (23989,70), (37877,6), (6997,512)] (by decide +kernel)
private theorem r39660 : OptReplay.Span certDb 39660 39661 :=
  OptReplay.advanceRup certDb 39660 [(904,133), (822,215), (37698,127), (29251,87), (1252,212), (5961,221), (5974,173), (5434,253), (1255,94), (1243,46), (33835,6), (7014,512)] (by decide +kernel)
private theorem r39661 : OptReplay.Span certDb 39661 39662 :=
  OptReplay.advanceRup certDb 39661 [(902,181), (5961,221), (5969,205), (1255,94), (8894,78), (1148,512)] (by decide +kernel)
private theorem r39662 : OptReplay.Span certDb 39662 39663 :=
  OptReplay.advanceRup certDb 39662 [(1258,228), (904,133), (900,197), (822,215), (814,239), (39660,55), (7299,118), (39661,213), (7354,148), (1252,86), (39613,110), (32738,512)] (by decide +kernel)
private theorem r39663 : OptReplay.Span certDb 39663 39664 :=
  OptReplay.advanceRup certDb 39663 [(34831,7), (902,181), (904,133), (900,197), (39661,213), (7354,148), (1252,86), (5990,189), (33537,127), (39450,79), (39542,205), (8894,512)] (by decide +kernel)
private theorem r39664 : OptReplay.Span certDb 39664 39665 :=
  OptReplay.advanceRup certDb 39664 [(39663,54), (33549,86), (38623,512)] (by decide +kernel)
private theorem r39665 : OptReplay.Span certDb 39665 39666 :=
  OptReplay.advanceRup certDb 39665 [(1258,228), (822,215), (814,239), (39662,38), (39664,512)] (by decide +kernel)
private theorem r39666 : OptReplay.Span certDb 39666 39667 :=
  OptReplay.advanceRup certDb 39666 [(33549,86), (38623,512)] (by decide +kernel)
private theorem r39667 : OptReplay.Span certDb 39667 39668 :=
  OptReplay.advanceRup certDb 39667 [(814,239), (39450,79), (33864,94), (38624,512)] (by decide +kernel)
private theorem r39668 : OptReplay.Span certDb 39668 39669 :=
  OptReplay.advanceRup certDb 39668 [(33115,212), (33127,512)] (by decide +kernel)
private theorem r39669 : OptReplay.Span certDb 39669 39670 :=
  OptReplay.advanceRup certDb 39669 [(39666,55), (34831,7), (814,239), (33537,127), (39450,79), (38596,110), (39667,46), (1216,15), (6711,95), (6481,119), (6728,71), (39668,512)] (by decide +kernel)
private theorem r39670 : OptReplay.Span certDb 39670 39671 :=
  OptReplay.advanceRup certDb 39670 [(39659,30), (822,215), (814,239), (1258,228), (39665,165), (1240,38), (39666,55), (39669,87), (1252,212), (37437,79), (34823,111), (33554,95), (33004,221), (1255,512)] (by decide +kernel)
private theorem r39671 : OptReplay.Span certDb 39671 39672 :=
  OptReplay.advanceRup certDb 39671 [(822,215), (39659,30), (39670,102), (1133,55), (1135,7), (38595,39), (33381,118), (37949,87), (37792,79), (1240,164), (6500,95), (1252,212), (1255,220), (926,205), (6054,181), (8894,512)] (by decide +kernel)
private theorem r39672 : OptReplay.Span certDb 39672 39673 :=
  OptReplay.advanceRup certDb 39672 [(1252,212), (35704,206), (6038,223), (6159,175), (39458,79), (33377,55), (1225,7), (1224,15), (35810,39), (38034,111), (7308,46), (1240,164), (39661,229), (39457,156), (1258,102), (39439,94), (1052,127), (39253,71), (6500,119), (39394,205), (39392,512)] (by decide +kernel)
private theorem r39673 : OptReplay.Span certDb 39673 39674 :=
  OptReplay.advanceRup certDb 39673 [(35955,236), (5876,197), (39577,126), (23989,70), (6259,512)] (by decide +kernel)
private theorem r39674 : OptReplay.Span certDb 39674 39675 :=
  OptReplay.advanceRup certDb 39674 [(822,215), (33087,189), (39673,181), (8894,204), (959,173), (5456,253), (39307,70), (35592,126), (6259,512)] (by decide +kernel)
private theorem r39675 : OptReplay.Span certDb 39675 39676 :=
  OptReplay.advanceRup certDb 39675 [(1240,164), (1237,156), (822,215), (39671,22), (39442,87), (1252,212), (39549,119), (7308,46), (39439,94), (39674,6), (1195,71), (24538,15), (23809,111), (34956,205), (39550,512)] (by decide +kernel)
private theorem r39676 : OptReplay.Span certDb 39676 39677 :=
  OptReplay.advanceRup certDb 39676 [(1240,164), (1237,156), (822,215), (39671,22), (39442,87), (1252,212), (814,239), (39675,78), (6884,7), (24109,127), (32668,119), (1128,71), (1106,111), (35896,189), (37362,229), (7330,94), (23989,196), (33078,245), (1261,236), (39673,181), (36562,221), (5423,253), (16486,512)] (by decide +kernel)
private theorem r39677 : OptReplay.Span certDb 39677 39678 :=
  OptReplay.advanceRup certDb 39677 [(32668,79), (39549,512)] (by decide +kernel)
private theorem r39678 : OptReplay.Span certDb 39678 39679 :=
  OptReplay.advanceRup certDb 39678 [(822,215), (39671,22), (1237,156), (39677,119), (39676,103), (7299,512)] (by decide +kernel)
private theorem r39679 : OptReplay.Span certDb 39679 39680 :=
  OptReplay.advanceRup certDb 39679 [(1258,228), (23654,47), (5974,173), (1243,512)] (by decide +kernel)
private theorem r39680 : OptReplay.Span certDb 39680 39681 :=
  OptReplay.advanceRup certDb 39680 [(1237,156), (822,215), (39671,22), (39442,87), (1252,212), (1240,164), (39677,119), (39678,54), (24102,79), (39679,102), (6904,7), (6903,15), (28592,111), (7282,94), (27470,127), (39400,70), (6859,512)] (by decide +kernel)
private theorem r39681 : OptReplay.Span certDb 39681 39682 :=
  OptReplay.advanceRup certDb 39681 [(35810,78), (1089,119), (34330,111), (34122,15), (33552,95), (1212,47), (1132,103), (23786,71), (32481,512)] (by decide +kernel)
private theorem r39682 : OptReplay.Span certDb 39682 39683 :=
  OptReplay.advanceRup certDb 39682 [(36811,197), (5962,221), (23989,70), (1255,94), (1151,512)] (by decide +kernel)
private theorem r39683 : OptReplay.Span certDb 39683 39684 :=
  OptReplay.advanceRup certDb 39683 [(35704,206), (6038,223), (6159,175), (822,215), (814,239), (39671,22), (39442,87), (1252,212), (39672,31), (1237,156), (39680,38), (35810,78), (35896,189), (39682,229), (1258,102), (37699,111), (1261,236), (39632,512)] (by decide +kernel)
private theorem r39684 : OptReplay.Span certDb 39684 39685 :=
  OptReplay.advanceRup certDb 39684 [(37699,111), (34845,47), (34261,512)] (by decide +kernel)
private theorem r39685 : OptReplay.Span certDb 39685 39686 :=
  OptReplay.advanceRup certDb 39685 [(822,215), (1152,95), (1255,220), (39684,103), (1258,228), (21520,15), (5962,213), (34527,87), (1252,512)] (by decide +kernel)
private theorem r39686 : OptReplay.Span certDb 39686 39687 :=
  OptReplay.advanceRup certDb 39686 [(1258,228), (784,253), (5968,221), (5992,173), (831,245), (1255,94), (1243,46), (37117,87), (26696,71), (35024,127), (38662,6), (16486,118), (6531,512)] (by decide +kernel)
private theorem r39687 : OptReplay.Span certDb 39687 39688 :=
  OptReplay.advanceRup certDb 39687 [(34982,71), (37117,87), (35024,127), (38808,15), (6856,79), (1252,212), (23547,111), (36313,7), (23559,119), (39580,133), (1261,236), (39401,55), (8877,252), (35365,512)] (by decide +kernel)
private theorem r39688 : OptReplay.Span certDb 39688 39689 :=
  OptReplay.advanceRup certDb 39688 [(822,215), (814,239), (1237,156), (39685,39), (1240,164), (39686,102), (39687,95), (1255,220), (38858,253), (929,205), (6071,181), (6073,173), (1243,46), (35042,133), (1057,127), (6897,7), (8877,512)] (by decide +kernel)
private theorem r39689 : OptReplay.Span certDb 39689 39690 :=
  OptReplay.advanceRup certDb 39689 [(38601,111), (1240,164), (1261,236), (5831,229), (5857,173), (1258,102), (1243,46), (34982,71), (23558,512)] (by decide +kernel)
private theorem r39690 : OptReplay.Span certDb 39690 39691 :=
  OptReplay.advanceRup certDb 39690 [(39524,190), (39482,255), (39657,150), (1035,159), (23536,167), (35704,206), (814,239), (6159,175), (6038,223), (39683,62), (39688,30), (32550,95), (34111,55), (39588,23), (1255,220), (39689,38), (34831,7), (1193,71), (7232,15), (20453,79), (23558,47), (7272,86), (38804,103), (34525,127), (39667,512)] (by decide +kernel)
private theorem r39691 : OptReplay.Span certDb 39691 39692 :=
  OptReplay.advanceRup certDb 39691 [(39382,183), (39482,255), (39524,190), (39690,247), (7388,166), (1031,143), (23536,151), (922,223), (7367,238), (7425,214), (33274,158), (8601,512)] (by decide +kernel)
private theorem r39692 : OptReplay.Span certDb 39692 39693 :=
  OptReplay.advanceRup certDb 39692 [(6061,189), (928,197), (8898,512)] (by decide +kernel)
private theorem r39693 : OptReplay.Span certDb 39693 39694 :=
  OptReplay.advanceRup certDb 39693 [(34823,86), (37002,119), (1264,244), (39318,512)] (by decide +kernel)
private theorem r39694 : OptReplay.Span certDb 39694 39695 :=
  OptReplay.advanceRup certDb 39694 [(7367,142), (38600,63), (34831,7), (39692,205), (1249,78), (39693,111), (39264,119), (1261,236), (32454,512)] (by decide +kernel)
private theorem r39695 : OptReplay.Span certDb 39695 39696 :=
  OptReplay.advanceRup certDb 39695 [(33606,55), (1167,87), (39264,119), (18292,127), (7330,512)] (by decide +kernel)
private theorem r39696 : OptReplay.Span certDb 39696 39697 :=
  OptReplay.advanceRup certDb 39696 [(34831,7), (1243,172), (39694,70), (39695,79), (1249,204), (869,237), (5674,245), (1261,110), (1264,118), (25642,512)] (by decide +kernel)
private theorem r39697 : OptReplay.Span certDb 39697 39698 :=
  OptReplay.advanceRup certDb 39697 [(35810,23), (1249,204), (1234,148), (37417,181), (39297,237), (928,197), (6062,189), (1261,110), (8898,70), (34823,86), (6728,512)] (by decide +kernel)
private theorem r39698 : OptReplay.Span certDb 39698 39699 :=
  OptReplay.advanceRup certDb 39698 [(39697,78), (7160,23), (1169,87), (37437,512)] (by decide +kernel)
private theorem r39699 : OptReplay.Span certDb 39699 39700 :=
  OptReplay.advanceRup certDb 39699 [(7367,142), (35984,220), (38600,63), (39696,46), (39698,512)] (by decide +kernel)
private theorem r39700 : OptReplay.Span certDb 39700 39701 :=
  OptReplay.advanceRup certDb 39700 [(39699,94), (39317,118), (1148,79), (36599,512)] (by decide +kernel)
private theorem r39701 : OptReplay.Span certDb 39701 39702 :=
  OptReplay.advanceRup certDb 39701 [(39317,118), (20164,87), (1055,127), (32550,63), (33494,70), (6500,103), (6477,111), (37284,46), (6531,7), (6523,55), (1261,236), (39305,512)] (by decide +kernel)
private theorem r39702 : OptReplay.Span certDb 39702 39703 :=
  OptReplay.advanceRup certDb 39702 [(5853,205), (5859,149), (1249,78), (1234,22), (7160,512)] (by decide +kernel)
private theorem r39703 : OptReplay.Span certDb 39703 39704 :=
  OptReplay.advanceRup certDb 39703 [(37795,103), (1108,79), (34916,7), (39402,55), (1249,204), (37405,512)] (by decide +kernel)
private theorem r39704 : OptReplay.Span certDb 39704 39705 :=
  OptReplay.advanceRup certDb 39704 [(7367,142), (39700,39), (1240,164), (39701,95), (35984,220), (38603,63), (7300,70), (39703,111), (1261,236), (5857,173), (39702,47), (1243,512)] (by decide +kernel)
private theorem r39705 : OptReplay.Span certDb 39705 39706 :=
  OptReplay.advanceRup certDb 39705 [(35984,220), (929,205), (6074,149), (6073,173), (1249,78), (1234,22), (1243,46), (20165,118), (6556,512)] (by decide +kernel)
private theorem r39706 : OptReplay.Span certDb 39706 39707 :=
  OptReplay.advanceRup certDb 39706 [(933,189), (929,205), (6074,149), (6071,181), (5968,229), (1249,78), (36562,197), (35028,63), (1147,71), (8898,512)] (by decide +kernel)
private theorem r39707 : OptReplay.Span certDb 39707 39708 :=
  OptReplay.advanceRup certDb 39707 [(39382,183), (1109,111), (1261,236), (1185,55), (32530,15), (1237,156), (1234,22), (6556,119), (1264,244), (39519,63), (33020,229), (35717,189), (837,181), (16468,512)] (by decide +kernel)
private theorem r39708 : OptReplay.Span certDb 39708 39709 :=
  OptReplay.advanceRup certDb 39708 [(1237,156), (1240,164), (39705,94), (32530,15), (1109,111), (1261,236), (39707,148), (35724,119), (33070,512)] (by decide +kernel)
private theorem r39709 : OptReplay.Span certDb 39709 39710 :=
  OptReplay.advanceRup certDb 39709 [(1237,156), (1240,164), (39705,94), (39708,79), (1249,204), (39311,245), (1264,118), (23559,63), (6531,7), (38055,55), (7288,22), (39307,70), (25097,512)] (by decide +kernel)
private theorem r39710 : OptReplay.Span certDb 39710 39711 :=
  OptReplay.advanceRup certDb 39710 [(1237,156), (1240,164), (39705,94), (39709,47), (1243,172), (38277,15), (6175,205), (6208,149), (7271,6), (1249,78), (1234,22), (37959,512)] (by decide +kernel)
private theorem r39711 : OptReplay.Span certDb 39711 39712 :=
  OptReplay.advanceRup certDb 39711 [(33498,87), (33552,55), (1151,71), (1152,63), (38304,7), (33551,78), (39655,22), (23639,111), (6989,47), (37137,103), (1261,236), (1243,172), (17519,512)] (by decide +kernel)
private theorem r39712 : OptReplay.Span certDb 39712 39713 :=
  OptReplay.advanceRup certDb 39712 [(34844,87), (37437,22), (934,189), (5858,237), (6070,181), (1261,110), (1114,63), (1106,103), (1108,71), (34330,55), (8898,196), (8895,228), (5966,512)] (by decide +kernel)
private theorem r39713 : OptReplay.Span certDb 39713 39714 :=
  OptReplay.advanceRup certDb 39713 [(39704,31), (1237,156), (39710,38), (39711,95), (35984,220), (929,205), (934,189), (788,253), (1249,78), (34844,87), (37437,22), (39712,173), (1243,46), (7397,236), (38694,71), (23557,63), (5856,197), (8898,512)] (by decide +kernel)
private theorem r39714 : OptReplay.Span certDb 39714 39715 :=
  OptReplay.advanceRup certDb 39714 [(39382,183), (39482,255), (39691,230), (23535,239), (7367,142), (1024,175), (7399,190), (1036,159), (1031,167), (7425,214), (8636,207), (39713,512)] (by decide +kernel)
private theorem r39715 : OptReplay.Span certDb 39715 39716 :=
  OptReplay.advanceRup certDb 39715 [(39382,183), (39691,230), (23535,239), (39482,255), (7367,142), (1024,175), (7399,190), (39714,222), (35962,207), (8632,215), (7398,512)] (by decide +kernel)
private theorem r39716 : OptReplay.Span certDb 39716 39717 :=
  OptReplay.advanceRup certDb 39716 [(39382,183), (39691,230), (23535,239), (5584,223), (39484,190), (5595,159), (5598,175), (7368,142), (7398,214), (8557,512)] (by decide +kernel)
private theorem r39717 : OptReplay.Span certDb 39717 39718 :=
  OptReplay.advanceRup certDb 39717 [(39382,183), (39715,246), (39691,230), (23535,239), (5584,223), (39484,190), (5595,159), (1237,156), (936,141), (934,189), (39716,206), (5585,215), (39450,87), (36590,126), (37437,22), (1252,212), (832,245), (6055,181), (6059,149), (35145,63), (16468,54), (39681,512)] (by decide +kernel)
private theorem r39718 : OptReplay.Span certDb 39718 39719 :=
  OptReplay.advanceRup certDb 39718 [(39382,183), (39715,246), (39691,230), (23535,239), (5584,223), (39484,190), (5595,159), (1237,156), (39716,206), (817,167), (1255,220), (929,205), (39717,79), (35810,23), (38635,102), (37432,181), (33192,54), (1132,512)] (by decide +kernel)
private theorem r39719 : OptReplay.Span certDb 39719 39720 :=
  OptReplay.advanceRup certDb 39719 [(39382,183), (39715,246), (39691,230), (23535,239), (5584,223), (39484,190), (5595,159), (1237,156), (39716,206), (5585,215), (5598,175), (39718,94), (33498,87), (38354,15), (33552,55), (1151,71), (1152,63), (38304,7), (1252,212), (33551,78), (23639,111), (36590,126), (6989,47), (1261,236), (1047,119), (1243,172), (5878,181), (39574,149), (6127,189), (16468,512)] (by decide +kernel)
private theorem r39720 : OptReplay.Span certDb 39720 39721 :=
  OptReplay.advanceRup certDb 39720 [(32530,15), (6856,103), (6714,111), (25993,118), (7273,6), (1261,236), (37959,23), (6531,47), (1234,148), (1243,172), (5881,512)] (by decide +kernel)
private theorem r39721 : OptReplay.Span certDb 39721 39722 :=
  OptReplay.advanceRup certDb 39721 [(39382,183), (39691,230), (39715,246), (817,167), (39719,39), (1240,164), (23535,239), (5584,223), (39484,190), (5595,159), (1237,156), (39716,206), (5585,215), (5598,175), (39482,255), (1145,87), (32530,15), (1147,71), (32527,127), (1252,212), (39720,63), (32668,119), (39307,205), (33078,245), (33070,149), (39631,23), (1234,512)] (by decide +kernel)
private theorem r39722 : OptReplay.Span certDb 39722 39723 :=
  OptReplay.advanceRup certDb 39722 [(39382,183), (39691,230), (39715,246), (817,167), (39719,39), (1240,164), (23535,239), (5584,223), (39484,190), (5595,159), (1237,156), (5598,175), (17250,173), (1234,148), (7288,54), (1243,46), (33070,118), (38055,512)] (by decide +kernel)
private theorem r39723 : OptReplay.Span certDb 39723 39724 :=
  OptReplay.advanceRup certDb 39723 [(39382,183), (39691,230), (39715,246), (817,167), (5584,223), (39719,39), (1240,164), (23535,239), (39484,190), (5595,159), (1237,156), (39307,205), (39721,79), (39716,206), (5585,215), (5598,175), (39722,22), (39677,119), (39551,47), (39550,110), (7271,6), (39566,512)] (by decide +kernel)
private theorem r39724 : OptReplay.Span certDb 39724 39725 :=
  OptReplay.advanceRup certDb 39724 [(39382,183), (39721,79), (39691,230), (39715,246), (817,167), (39719,39), (1240,164), (23535,239), (5584,223), (39484,190), (5595,159), (1237,156), (39716,206), (5585,215), (5598,175), (39307,205), (39723,14), (26750,111), (25141,119), (39550,512)] (by decide +kernel)
private theorem r39725 : OptReplay.Span certDb 39725 39726 :=
  OptReplay.advanceRup certDb 39725 [(25130,54), (37707,512)] (by decide +kernel)
private theorem r39726 : OptReplay.Span certDb 39726 39727 :=
  OptReplay.advanceRup certDb 39726 [(39725,15), (1237,156), (6523,119), (33070,149), (1234,22), (1195,7), (39558,110), (23555,512)] (by decide +kernel)
private theorem r39727 : OptReplay.Span certDb 39727 39728 :=
  OptReplay.advanceRup certDb 39727 [(1240,164), (1237,156), (39726,55), (7288,22), (39677,119), (39558,110), (39554,512)] (by decide +kernel)
private theorem r39728 : OptReplay.Span certDb 39728 39729 :=
  OptReplay.advanceRup certDb 39728 [(39382,183), (39721,79), (39719,39), (39691,230), (39715,246), (39716,206), (5585,215), (23535,239), (5584,223), (39484,190), (5595,159), (5598,175), (817,167), (39727,71), (39724,86), (39442,23), (32667,119), (7288,54), (37877,6), (39722,14), (17282,512)] (by decide +kernel)
private theorem r39729 : OptReplay.Span certDb 39729 39730 :=
  OptReplay.advanceRup certDb 39729 [(39382,183), (39691,230), (39715,246), (817,167), (39719,39), (1240,164), (23535,239), (5584,223), (39484,190), (5595,159), (1237,156), (39716,206), (5585,215), (5598,175), (39482,255), (39721,79), (39728,62), (37117,87), (35024,127), (38808,15), (37031,119), (1252,212), (33070,149), (1234,22), (7006,7), (1114,111), (7271,46), (24308,55), (39624,205), (35616,245), (33192,180), (36058,220), (6055,512)] (by decide +kernel)
private theorem r39730 : OptReplay.Span certDb 39730 39731 :=
  OptReplay.advanceRup certDb 39730 [(39382,183), (39691,230), (39715,246), (39716,206), (5585,215), (23535,239), (5584,223), (39484,190), (5595,159), (5598,175), (817,167), (1237,156), (39719,39), (1240,164), (39729,95), (1255,220), (929,205), (6074,149), (6071,181), (6073,173), (1234,22), (7396,212), (1243,46), (39439,78), (20165,118), (6556,512)] (by decide +kernel)
private theorem r39731 : OptReplay.Span certDb 39731 39732 :=
  OptReplay.advanceRup certDb 39731 [(1255,220), (37002,87), (39458,23), (39295,111), (1252,212), (1234,148), (1261,236), (5851,512)] (by decide +kernel)
private theorem r39732 : OptReplay.Span certDb 39732 39733 :=
  OptReplay.advanceRup certDb 39732 [(926,205), (5851,237), (37026,111), (1261,512)] (by decide +kernel)
private theorem r39733 : OptReplay.Span certDb 39733 39734 :=
  OptReplay.advanceRup certDb 39733 [(39382,183), (39691,230), (23535,239), (39715,246), (5584,223), (39716,206), (5585,215), (39730,30), (39731,79), (1255,220), (39484,190), (817,167), (1234,148), (37432,181), (39732,213), (1252,86), (1086,55), (33192,204), (39297,237), (6062,189), (1261,110), (36986,39), (38601,63), (32738,512)] (by decide +kernel)
private theorem r39734 : OptReplay.Span certDb 39734 39735 :=
  OptReplay.advanceRup certDb 39734 [(39382,183), (39691,230), (39715,246), (5584,223), (1255,220), (39730,30), (39716,206), (5585,215), (5598,175), (817,167), (23535,239), (39731,79), (39733,22), (39588,63), (39442,87), (33377,55), (37423,181), (1252,212), (33192,204), (926,512)] (by decide +kernel)
private theorem r39735 : OptReplay.Span certDb 39735 39736 :=
  OptReplay.advanceRup certDb 39735 [(39588,63), (35810,39), (32371,71), (7300,512)] (by decide +kernel)
private theorem r39736 : OptReplay.Span certDb 39736 39737 :=
  OptReplay.advanceRup certDb 39736 [(39735,23), (33493,127), (37968,110), (7330,86), (37795,103), (25625,38), (37008,55), (33192,204), (33313,46), (926,213), (38700,71), (36476,512)] (by decide +kernel)
private theorem r39737 : OptReplay.Span certDb 39737 39738 :=
  OptReplay.advanceRup certDb 39737 [(39382,183), (39734,119), (39691,230), (39715,246), (5584,223), (1255,220), (39730,30), (39716,206), (5585,215), (23535,239), (39484,190), (817,167), (39735,23), (1234,148), (37432,181), (39736,62), (34111,55), (33192,204), (926,213), (5675,245), (930,141), (1252,86), (8883,14), (35775,512)] (by decide +kernel)
private theorem r39738 : OptReplay.Span certDb 39738 39739 :=
  OptReplay.advanceRup certDb 39738 [(39382,183), (39730,30), (39715,246), (39716,206), (39691,230), (5584,223), (23535,239), (39734,119), (36206,7), (39737,78), (33606,55), (37792,103), (7299,38), (39450,87), (37437,22), (39458,512)] (by decide +kernel)
private theorem r39739 : OptReplay.Span certDb 39739 39740 :=
  OptReplay.advanceRup certDb 39739 [(39442,87), (35810,39), (33377,55), (1225,7), (38034,111), (1252,212), (1240,164), (39400,157), (39457,512)] (by decide +kernel)
private theorem r39740 : OptReplay.Span certDb 39740 39741 :=
  OptReplay.advanceRup certDb 39740 [(33503,15), (7281,110), (37795,103), (28972,71), (32550,63), (1055,127), (1148,79), (34823,39), (7272,6), (33394,46), (7014,512)] (by decide +kernel)
private theorem r39741 : OptReplay.Span certDb 39741 39742 :=
  OptReplay.advanceRup certDb 39741 [(33503,15), (32550,63), (1055,127), (1148,79), (28972,71), (39739,23), (1234,148), (7281,110), (37795,103), (32930,221), (39740,86), (33939,7), (6974,55), (6711,47), (32874,512)] (by decide +kernel)
private theorem r39742 : OptReplay.Span certDb 39742 39743 :=
  OptReplay.advanceRup certDb 39742 [(39382,183), (39691,230), (23535,239), (39715,246), (817,167), (5584,223), (5598,175), (39484,190), (5595,159), (39716,206), (5585,215), (39730,30), (39738,94), (1148,79), (39741,118), (34619,87), (6477,111), (37284,46), (36599,39), (1252,212), (1261,236), (38649,70), (38055,55), (1240,164), (6998,23), (1234,148), (19327,181), (5862,205), (8894,512)] (by decide +kernel)
private theorem r39743 : OptReplay.Span certDb 39743 39744 :=
  OptReplay.advanceRup certDb 39743 [(39382,183), (39482,255), (39691,230), (23535,239), (39742,150), (5957,191), (7399,174), (955,215), (23536,167), (1035,159), (1252,212), (38565,512)] (by decide +kernel)
private theorem r39744 : OptReplay.Span certDb 39744 39745 :=
  OptReplay.advanceRup certDb 39744 [(39382,183), (39742,150), (39691,230), (39482,255), (23535,239), (5957,191), (7399,174), (39484,222), (8633,207), (5598,247), (23536,167), (1148,79), (1055,127), (32550,63), (1249,204), (1246,188), (39743,86), (33939,7), (20164,38), (6974,55), (34619,119), (37949,103), (38291,47), (32885,229), (33418,181), (8895,512)] (by decide +kernel)
private theorem r39745 : OptReplay.Span certDb 39745 39746 :=
  OptReplay.advanceRup certDb 39745 [(39382,183), (39744,95), (39735,23), (39742,150), (39691,230), (39482,255), (23535,239), (5957,191), (7399,174), (39484,222), (8633,207), (1249,204), (36206,7), (5598,247), (1264,244), (23536,167), (1035,159), (892,199), (33537,127), (35279,103), (39339,63), (1246,188), (37968,110), (37318,197), (38597,221), (38582,71), (39341,14), (33139,181), (16480,164), (33951,55), (8895,228), (5979,512)] (by decide +kernel)
private theorem r39746 : OptReplay.Span certDb 39746 39747 :=
  OptReplay.advanceRup certDb 39746 [(39382,183), (39691,230), (39482,255), (23535,239), (39742,150), (5957,191), (7399,174), (5598,247), (1264,244), (39744,95), (39484,222), (8633,207), (955,215), (23536,167), (1035,159), (39745,87), (1252,212), (7330,126), (35773,63), (33493,512)] (by decide +kernel)
private theorem r39747 : OptReplay.Span certDb 39747 39748 :=
  OptReplay.advanceRup certDb 39747 [(39544,22), (35812,512)] (by decide +kernel)
private theorem r39748 : OptReplay.Span certDb 39748 39749 :=
  OptReplay.advanceRup certDb 39748 [(39382,183), (39744,95), (39691,230), (39482,255), (23535,239), (39742,150), (5957,191), (7399,174), (5598,247), (23536,167), (892,199), (1264,244), (36206,7), (39746,78), (33606,55), (37792,103), (20453,63), (7299,38), (1246,188), (39747,86), (33537,127), (1167,71), (1169,47), (38596,110), (38597,221), (33922,229), (33139,181), (8895,512)] (by decide +kernel)
private theorem r39749 : OptReplay.Span certDb 39749 39750 :=
  OptReplay.advanceRup certDb 39749 [(39382,183), (39748,118), (39482,255), (39691,230), (23535,239), (39742,150), (5957,191), (7399,174), (955,215), (5598,247), (23536,167), (1035,159), (892,199), (37391,39), (37002,87), (6558,23), (37059,111), (1240,164), (1252,212), (1261,236), (38649,70), (38648,6), (38646,512)] (by decide +kernel)
private theorem r39750 : OptReplay.Span certDb 39750 39751 :=
  OptReplay.advanceRup certDb 39750 [(39382,183), (39742,150), (39691,230), (39482,255), (23535,239), (5957,191), (7399,174), (39484,222), (8633,207), (39749,79), (1249,204), (39748,118), (955,215), (5598,247), (23536,167), (1252,212), (39743,189), (926,221), (957,197), (1246,62), (7387,164), (34111,55), (35588,47), (7308,512)] (by decide +kernel)
private theorem r39751 : OptReplay.Span certDb 39751 39752 :=
  OptReplay.advanceRup certDb 39751 [(39382,183), (39742,150), (39691,230), (39482,255), (23535,239), (5957,191), (7399,174), (39484,222), (8633,207), (5598,247), (23536,167), (1035,159), (892,199), (39744,95), (39748,118), (39749,79), (1249,204), (39750,86), (33939,7), (33537,127), (6505,103), (35587,47), (22384,15), (39354,63), (7271,38), (1246,188), (6539,71), (37393,165), (37318,197), (16480,220), (34390,244), (33923,512)] (by decide +kernel)
private theorem r39752 : OptReplay.Span certDb 39752 39753 :=
  OptReplay.advanceRup certDb 39752 [(39382,183), (39742,150), (39691,230), (39482,255), (23535,239), (5957,191), (7399,174), (39484,222), (8633,207), (1249,204), (1035,159), (39751,31), (1237,156), (5598,247), (23536,167), (34439,71), (32667,62), (34619,95), (38588,103), (19266,512)] (by decide +kernel)
private theorem r39753 : OptReplay.Span certDb 39753 39754 :=
  OptReplay.advanceRup certDb 39753 [(39382,183), (39751,31), (39742,150), (39691,230), (39482,255), (23535,239), (5957,191), (7399,174), (39484,222), (8633,207), (1249,204), (39752,87), (39743,189), (37031,63), (1246,512)] (by decide +kernel)
private theorem r39754 : OptReplay.Span certDb 39754 39755 :=
  OptReplay.advanceRup certDb 39754 [(39382,183), (39691,230), (23535,239), (39742,150), (1035,159), (39751,31), (1237,156), (39753,78), (37002,87), (39482,255), (5957,191), (7399,174), (955,215), (1252,212), (39484,222), (8633,207), (892,199), (23536,167), (5598,247), (37391,39), (32668,62), (38590,103), (1240,164), (899,229), (980,181), (35588,47), (5684,245), (8895,54), (38684,95), (37399,110), (6489,512)] (by decide +kernel)
private theorem r39755 : OptReplay.Span certDb 39755 39756 :=
  OptReplay.advanceRup certDb 39755 [(39382,183), (39754,205), (39691,230), (23535,239), (39742,150), (1035,159), (39751,31), (1237,156), (39753,78), (37002,87), (39482,255), (5957,191), (7399,174), (955,215), (1252,212), (39484,222), (8633,207), (892,199), (23536,167), (5598,247), (37391,39), (32668,62), (38590,103), (1240,164), (39295,111), (1261,236), (39348,55), (39349,47), (37396,14), (34110,126), (31328,512)] (by decide +kernel)
private theorem r39756 : OptReplay.Span certDb 39756 39757 :=
  OptReplay.advanceRup certDb 39756 [(39382,183), (39742,150), (1035,159), (39751,31), (1237,156), (39691,230), (39482,255), (23535,239), (5957,191), (7399,174), (39484,222), (8633,207), (955,215), (5598,247), (23536,167), (892,199), (39753,78), (37391,39), (37002,87), (32668,62), (1252,212), (38590,103), (38710,71), (38662,6), (39755,94), (38684,46), (6531,512)] (by decide +kernel)
private theorem r39757 : OptReplay.Span certDb 39757 39758 :=
  OptReplay.advanceRup certDb 39757 [(39382,183), (39482,255), (39691,230), (23535,239), (39742,150), (5957,191), (1035,159), (23536,167), (7399,174), (39484,222), (5598,247), (955,215), (8633,207), (39751,31), (1237,156), (39756,119), (1264,244), (39338,86), (34439,71), (39335,62), (37117,95), (39336,39), (36206,7), (1240,164), (32419,14), (38662,102), (5697,205), (1249,78), (1169,47), (6316,127), (1106,111), (17620,237), (1261,512)] (by decide +kernel)
private theorem r39758 : OptReplay.Span certDb 39758 39759 :=
  OptReplay.advanceRup certDb 39758 [(34982,71), (6878,39), (6856,95), (28826,86), (20463,7), (1106,111), (1240,164), (32419,14), (20165,47), (1261,236), (6316,127), (17620,512)] (by decide +kernel)
private theorem r39759 : OptReplay.Span certDb 39759 39760 :=
  OptReplay.advanceRup certDb 39759 [(39382,183), (1264,244), (39758,103), (38550,87), (7388,230), (36206,7), (7330,126), (20453,31), (24962,55), (1050,111), (1261,236), (17629,157), (827,229), (1237,158), (8895,180), (766,255), (835,213), (7399,174), (1252,214), (5944,512)] (by decide +kernel)
private theorem r39760 : OptReplay.Span certDb 39760 39761 :=
  OptReplay.advanceRup certDb 39760 [(1264,244), (39758,103), (39759,94), (6714,111), (25142,512)] (by decide +kernel)
private theorem r39761 : OptReplay.Span certDb 39761 39762 :=
  OptReplay.advanceRup certDb 39761 [(1264,244), (39338,157), (1252,212), (35856,39), (836,149), (33076,165), (1240,512)] (by decide +kernel)
private theorem r39762 : OptReplay.Span certDb 39762 39763 :=
  OptReplay.advanceRup certDb 39762 [(20477,287), (23667,327), (7459,358), (7458,278), (4534,512)] (by decide +kernel)
private theorem r39763 : OptReplay.Span certDb 39763 39764 :=
  OptReplay.advanceRup certDb 39763 [(35131,361), (7480,288), (7503,352), (3683,512)] (by decide +kernel)
private theorem r39764 : OptReplay.Span certDb 39764 39765 :=
  OptReplay.advanceRup certDb 39764 [(27702,489), (27380,393), (23194,433), (34703,481), (23530,473), (7359,396), (7400,436), (7430,484), (7426,476), (2583,389), (19002,512)] (by decide +kernel)
private theorem r39765 : OptReplay.Span certDb 39765 39766 :=
  OptReplay.advanceRup certDb 39765 [(35687,421), (373,389), (7555,476), (19002,437), (21485,509), (25892,461), (7400,432), (7442,504), (7415,456), (39227,512)] (by decide +kernel)
private theorem r39766 : OptReplay.Span certDb 39766 39767 :=
  OptReplay.advanceRup certDb 39766 [(39764,401), (7369,404), (39765,397), (7359,392), (34930,433), (3142,449), (36696,473), (7400,436), (28493,505), (7426,476), (1482,509), (7442,512)] (by decide +kernel)
private theorem r39767 : OptReplay.Span certDb 39767 39768 :=
  OptReplay.advanceRup certDb 39767 [(34930,433), (27380,401), (3142,449), (36696,473), (7400,436), (7369,404), (28493,505), (7426,476), (1482,509), (7442,512)] (by decide +kernel)
private theorem r39768 : OptReplay.Span certDb 39768 39769 :=
  OptReplay.advanceRup certDb 39768 [(225,421), (36330,469), (38503,428), (2759,512)] (by decide +kernel)
private theorem r39769 : OptReplay.Span certDb 39769 39770 :=
  OptReplay.advanceRup certDb 39769 [(7404,440), (39766,452), (39767,393), (7359,396), (31450,493), (39768,477), (7426,472), (37477,425), (14062,504), (24071,496), (31200,512)] (by decide +kernel)
private theorem r39770 : OptReplay.Span certDb 39770 39771 :=
  OptReplay.advanceRup certDb 39770 [(35665,405), (39209,457), (35702,505), (7415,460), (7442,508), (38382,389), (36570,468), (39212,512)] (by decide +kernel)
private theorem r39771 : OptReplay.Span certDb 39771 39772 :=
  OptReplay.advanceRup certDb 39771 [(35665,405), (7369,400), (27380,393), (370,409), (39770,473), (7426,476), (7539,456), (39768,453), (2770,389), (2446,489), (19002,437), (23194,433), (7400,512)] (by decide +kernel)
private theorem r39772 : OptReplay.Span certDb 39772 39773 :=
  OptReplay.advanceRup certDb 39772 [(23624,428), (20104,500), (1949,512)] (by decide +kernel)
private theorem r39773 : OptReplay.Span certDb 39773 39774 :=
  OptReplay.advanceRup certDb 39773 [(39769,444), (39771,397), (7359,392), (27380,401), (371,409), (39767,441), (7369,404), (7546,432), (32260,457), (7415,460), (39772,477), (7426,472), (2842,449), (38516,488), (28493,505), (14039,420), (34600,481), (7442,508), (1466,485), (7430,512)] (by decide +kernel)
private theorem r39774 : OptReplay.Span certDb 39774 39775 :=
  OptReplay.advanceRup certDb 39774 [(373,397), (1521,509), (3169,421), (7359,392), (7442,504), (14002,424), (1705,512)] (by decide +kernel)
private theorem r39775 : OptReplay.Span certDb 39775 39776 :=
  OptReplay.advanceRup certDb 39775 [(2846,441), (2841,449), (1707,505), (14039,420), (7442,508), (1519,512)] (by decide +kernel)
private theorem r39776 : OptReplay.Span certDb 39776 39777 :=
  OptReplay.advanceRup certDb 39776 [(7426,472), (39774,405), (7369,400), (39775,393), (7359,396), (38382,509), (38374,485), (3162,437), (7442,504), (7430,480), (7400,432), (1690,512)] (by decide +kernel)
private theorem r39777 : OptReplay.Span certDb 39777 39778 :=
  OptReplay.advanceRup certDb 39777 [(39776,476), (2770,397), (25292,429), (25132,421), (38361,509), (7359,392), (23624,405), (14002,424), (7442,504), (7369,400), (1752,512)] (by decide +kernel)
private theorem r39778 : OptReplay.Span certDb 39778 39779 :=
  OptReplay.advanceRup certDb 39778 [(1741,393), (1688,481), (7359,396), (7430,484), (38374,512)] (by decide +kernel)
private theorem r39779 : OptReplay.Span certDb 39779 39780 :=
  OptReplay.advanceRup certDb 39779 [(38361,509), (7442,504), (67,425), (39778,401), (7369,404), (373,397), (367,413), (35182,428), (14002,420), (34383,512)] (by decide +kernel)
private theorem r39780 : OptReplay.Span certDb 39780 39781 :=
  OptReplay.advanceRup certDb 39780 [(22430,460), (37932,512)] (by decide +kernel)
private theorem r39781 : OptReplay.Span certDb 39781 39782 :=
  OptReplay.advanceRup certDb 39781 [(970,129), (849,177), (938,217), (969,145), (5712,233), (34583,137), (5755,161), (7348,168), (6005,225), (39773,385), (7346,388), (39777,445), (7404,440), (39779,477), (7426,472), (39780,405), (7369,400), (39778,505), (2846,393), (7442,508), (7359,396), (38382,512)] (by decide +kernel)
private theorem r39782 : OptReplay.Span certDb 39782 39783 :=
  OptReplay.advanceRup certDb 39782 [(38361,477), (38382,397), (35,413), (37934,500), (37933,436), (7543,460), (1401,512)] (by decide +kernel)
private theorem r39783 : OptReplay.Span certDb 39783 39784 :=
  OptReplay.advanceRup certDb 39783 [(1482,509), (342,413), (24320,421), (7534,484), (2581,397), (14002,512)] (by decide +kernel)
private theorem r39784 : OptReplay.Span certDb 39784 39785 :=
  OptReplay.advanceRup certDb 39784 [(38426,82), (1178,75), (38653,512)] (by decide +kernel)
private theorem r39785 : OptReplay.Span certDb 39785 39786 :=
  OptReplay.advanceRup certDb 39785 [(38696,11), (13942,512)] (by decide +kernel)
private theorem r39786 : OptReplay.Span certDb 39786 39787 :=
  OptReplay.advanceRup certDb 39786 [(1072,83), (38428,26), (6468,512)] (by decide +kernel)
private theorem r39787 : OptReplay.Span certDb 39787 39788 :=
  OptReplay.advanceRup certDb 39787 [(1209,59), (7298,66), (26672,107), (7217,43), (7307,512)] (by decide +kernel)
private theorem r39788 : OptReplay.Span certDb 39788 39789 :=
  OptReplay.advanceRup certDb 39788 [(1214,43), (1141,99), (23652,75), (7305,298), (38690,3), (3597,323), (7270,26), (7319,66), (7219,512)] (by decide +kernel)
private theorem r39789 : OptReplay.Span certDb 39789 39790 :=
  OptReplay.advanceRup certDb 39789 [(37808,3), (7305,298), (7268,10), (3612,283), (35711,75), (28458,27), (7291,512)] (by decide +kernel)
private theorem r39790 : OptReplay.Span certDb 39790 39791 :=
  OptReplay.advanceRup certDb 39790 [(37808,3), (7291,282), (7270,98), (38667,107), (37783,512)] (by decide +kernel)
private theorem r39791 : OptReplay.Span certDb 39791 39792 :=
  OptReplay.advanceRup certDb 39791 [(39789,42), (39790,26), (7057,91), (27405,107), (7333,346), (7339,362), (3508,512)] (by decide +kernel)
private theorem r39792 : OptReplay.Span certDb 39792 39793 :=
  OptReplay.advanceRup certDb 39792 [(39788,35), (7296,290), (39791,67), (7319,322), (5242,283), (3560,347), (3597,299), (7291,26), (7333,90), (7305,42), (7057,512)] (by decide +kernel)
private theorem r39793 : OptReplay.Span certDb 39793 39794 :=
  OptReplay.advanceRup certDb 39793 [(7296,290), (7297,114), (4885,347), (21514,91), (7333,512)] (by decide +kernel)
private theorem r39794 : OptReplay.Span certDb 39794 39795 :=
  OptReplay.advanceRup certDb 39794 [(535,267), (417,299), (3509,347), (23496,323), (7305,42), (7333,90), (7319,66), (21828,10), (7045,512)] (by decide +kernel)
private theorem r39795 : OptReplay.Span certDb 39795 39796 :=
  OptReplay.advanceRup certDb 39795 [(35076,107), (1190,75), (37271,42), (6470,11), (21828,512)] (by decide +kernel)
private theorem r39796 : OptReplay.Span certDb 39796 39797 :=
  OptReplay.advanceRup certDb 39796 [(39382,183), (7401,304), (18545,369), (725,289), (14049,512)] (by decide +kernel)
private theorem r39797 : OptReplay.Span certDb 39797 39798 :=
  OptReplay.advanceRup certDb 39797 [(7309,62), (1234,150), (7281,118), (37031,78), (35937,94), (6526,55), (35028,191), (6856,103), (8895,246), (8889,238), (19028,512)] (by decide +kernel)
private theorem r39798 : OptReplay.Span certDb 39798 39799 :=
  OptReplay.advanceRup certDb 39798 [(31333,55), (6515,103), (8895,512)] (by decide +kernel)
private theorem r39799 : OptReplay.Span certDb 39799 39800 :=
  OptReplay.advanceRup certDb 39799 [(35701,505), (36508,449), (37477,473), (7442,508), (7408,452), (7426,476), (38608,512)] (by decide +kernel)
private theorem r39800 : OptReplay.Span certDb 39800 39801 :=
  OptReplay.advanceRup certDb 39800 [(38362,507), (27415,467), (19932,403), (19934,512)] (by decide +kernel)
private theorem r39801 : OptReplay.Span certDb 39801 39802 :=
  OptReplay.advanceRup certDb 39801 [(36391,225), (1033,129), (5506,249), (38555,208), (7350,152), (8630,512)] (by decide +kernel)
private theorem r39802 : OptReplay.Span certDb 39802 39803 :=
  OptReplay.advanceRup certDb 39802 [(39801,161), (38556,153), (36391,225), (843,241), (5909,193), (35390,249), (39276,129), (7350,512)] (by decide +kernel)
private theorem r39803 : OptReplay.Span certDb 39803 39804 :=
  OptReplay.advanceRup certDb 39803 [(837,181), (5693,205), (5687,213), (7396,512)] (by decide +kernel)
private theorem r39804 : OptReplay.Span certDb 39804 39805 :=
  OptReplay.advanceRup certDb 39804 [(780,253), (5642,237), (7397,512)] (by decide +kernel)
private theorem r39805 : OptReplay.Span certDb 39805 39806 :=
  OptReplay.advanceRup certDb 39805 [(1013,145), (38612,129), (5542,209), (7349,512)] (by decide +kernel)
private theorem r39806 : OptReplay.Span certDb 39806 39807 :=
  OptReplay.advanceRup certDb 39806 [(39805,185), (35116,217), (5528,225), (7383,160), (7410,200), (8551,512)] (by decide +kernel)
private theorem r39807 : OptReplay.Span certDb 39807 39808 :=
  OptReplay.advanceRup certDb 39807 [(5545,161), (35390,512)] (by decide +kernel)
private theorem r39808 : OptReplay.Span certDb 39808 39809 :=
  OptReplay.advanceRup certDb 39808 [(39029,241), (39806,145), (39807,209), (7349,128), (37388,201), (803,225), (7410,512)] (by decide +kernel)
private theorem r39809 : OptReplay.Span certDb 39809 39810 :=
  OptReplay.advanceRup certDb 39809 [(35116,217), (972,209), (7421,512)] (by decide +kernel)
private theorem r39810 : OptReplay.Span certDb 39810 39811 :=
  OptReplay.advanceRup certDb 39810 [(37456,404), (20438,512)] (by decide +kernel)
private theorem r39811 : OptReplay.Span certDb 39811 39812 :=
  OptReplay.advanceRup certDb 39811 [(28038,509), (260,469), (7572,512)] (by decide +kernel)
private theorem r39812 : OptReplay.Span certDb 39812 39813 :=
  OptReplay.advanceRup certDb 39812 [(7354,132), (905,157), (1027,141), (7374,188), (7365,236), (873,512)] (by decide +kernel)
private theorem r39813 : OptReplay.Span certDb 39813 39814 :=
  OptReplay.advanceRup certDb 39813 [(7396,172), (39812,148), (32943,220), (1038,157), (785,253), (904,165), (8603,237), (5991,189), (37003,512)] (by decide +kernel)
private theorem r39814 : OptReplay.Span certDb 39814 39815 :=
  OptReplay.advanceRup certDb 39814 [(7386,164), (17266,221), (5470,253), (7424,512)] (by decide +kernel)
private theorem r39815 : OptReplay.Span certDb 39815 39816 :=
  OptReplay.advanceRup certDb 39815 [(964,133), (5835,237), (5975,157), (7346,384), (7434,488), (7376,408), (31827,512)] (by decide +kernel)
private theorem r39816 : OptReplay.Span certDb 39816 39817 :=
  OptReplay.advanceRup certDb 39816 [(7390,424), (7434,488), (7397,188), (34869,385), (2061,473), (2078,417), (168,393), (7346,132), (7426,220), (904,165), (36421,141), (13993,512)] (by decide +kernel)
private theorem r39817 : OptReplay.Span certDb 39817 39818 :=
  OptReplay.advanceRup certDb 39817 [(5829,221), (5836,149), (34351,133), (7426,472), (7346,384), (38346,512)] (by decide +kernel)
private theorem r39818 : OptReplay.Span certDb 39818 39819 :=
  OptReplay.advanceRup certDb 39818 [(39815,173), (7390,424), (39817,237), (7434,488), (39816,252), (34869,385), (785,133), (7346,512)] (by decide +kernel)
private theorem r39819 : OptReplay.Span certDb 39819 39820 :=
  OptReplay.advanceRup certDb 39819 [(21379,304), (25752,265), (35985,377), (7460,266), (7524,378), (28708,512)] (by decide +kernel)
private theorem r39820 : OptReplay.Span certDb 39820 39821 :=
  OptReplay.advanceRup certDb 39820 [(1216,39), (38397,79), (34859,23), (1249,206), (1234,150), (5602,247), (6038,191), (1264,118), (1246,62), (6565,512)] (by decide +kernel)
private theorem r39821 : OptReplay.Span certDb 39821 39822 :=
  OptReplay.advanceRup certDb 39821 [(6038,191), (1246,62), (1200,55), (33178,102), (25084,6), (6897,512)] (by decide +kernel)
private theorem r39822 : OptReplay.Span certDb 39822 39823 :=
  OptReplay.advanceRup certDb 39822 [(1255,222), (1264,118), (39821,207), (1249,78), (8882,158), (1185,55), (1169,87), (6049,167), (28600,103), (8895,512)] (by decide +kernel)
private theorem r39823 : OptReplay.Span certDb 39823 39824 :=
  OptReplay.advanceRup certDb 39823 [(39757,135), (1255,222), (39822,246), (761,255), (35935,231), (5610,159), (7358,512)] (by decide +kernel)
private theorem r39824 : OptReplay.Span certDb 39824 39825 :=
  OptReplay.advanceRup certDb 39824 [(39757,135), (1255,222), (39820,15), (39823,151), (1234,22), (23557,63), (1246,190), (769,255), (22850,231), (923,159), (7358,512)] (by decide +kernel)
private theorem r39825 : OptReplay.Span certDb 39825 39826 :=
  OptReplay.advanceRup certDb 39825 [(39382,183), (1243,174), (1255,222), (8889,190), (17517,167), (22850,231), (5606,247), (7388,512)] (by decide +kernel)
private theorem r39826 : OptReplay.Span certDb 39826 39827 :=
  OptReplay.advanceRup certDb 39826 [(1243,174), (1255,222), (39825,238), (36328,247), (5795,215), (37247,230), (38558,150), (35937,512)] (by decide +kernel)
private theorem r39827 : OptReplay.Span certDb 39827 39828 :=
  OptReplay.advanceRup certDb 39827 [(5804,167), (19338,78), (8895,102), (37002,87), (29161,512)] (by decide +kernel)
private theorem r39828 : OptReplay.Span certDb 39828 39829 :=
  OptReplay.advanceRup certDb 39828 [(1243,174), (1264,118), (31333,55), (39827,239), (8889,190), (17517,167), (5931,207), (8895,102), (1249,78), (29161,86), (37002,512)] (by decide +kernel)
private theorem r39829 : OptReplay.Span certDb 39829 39830 :=
  OptReplay.advanceRup certDb 39829 [(1243,174), (5606,191), (36328,239), (8889,512)] (by decide +kernel)
private theorem r39830 : OptReplay.Span certDb 39830 39831 :=
  OptReplay.advanceRup certDb 39830 [(39382,183), (1243,174), (1255,222), (39826,14), (39829,247), (39828,231), (7388,166), (37247,239), (17517,512)] (by decide +kernel)
private theorem r39831 : OptReplay.Span certDb 39831 39832 :=
  OptReplay.advanceRup certDb 39831 [(34743,111), (35075,31), (31849,7), (1048,87), (1090,39), (19068,23), (31328,54), (32408,70), (1234,150), (23798,63), (6553,79), (1246,190), (1249,206), (19213,512)] (by decide +kernel)
private theorem r39832 : OptReplay.Span certDb 39832 39833 :=
  OptReplay.advanceRup certDb 39832 [(39831,119), (1264,246), (5606,191), (5601,207), (1246,62), (1249,78), (6316,512)] (by decide +kernel)
private theorem r39833 : OptReplay.Span certDb 39833 39834 :=
  OptReplay.advanceRup certDb 39833 [(1255,222), (1046,103), (38981,39), (1258,230), (19062,23), (7271,6), (1234,150), (1059,31), (38387,55), (33178,207), (33654,159), (8882,512)] (by decide +kernel)
private theorem r39834 : OptReplay.Span certDb 39834 39835 :=
  OptReplay.advanceRup certDb 39834 [(832,221), (1255,222), (836,149), (39833,119), (36206,7), (24308,55), (24307,103), (17629,166), (33178,207), (1258,230), (5938,159), (8882,512)] (by decide +kernel)
private theorem r39835 : OptReplay.Span certDb 39835 39836 :=
  OptReplay.advanceRup certDb 39835 [(832,221), (1255,222), (5690,189), (39834,63), (1246,190), (34507,231), (37182,239), (38817,512)] (by decide +kernel)
private theorem r39836 : OptReplay.Span certDb 39836 39837 :=
  OptReplay.advanceRup certDb 39836 [(1243,174), (780,253), (35386,141), (5690,189), (832,221), (836,149), (1255,222), (39826,126), (39835,246), (5606,191), (5601,207), (1246,62), (8882,158), (5610,151), (5583,231), (1234,22), (1258,102), (19062,38), (38804,512)] (by decide +kernel)
private theorem r39837 : OptReplay.Span certDb 39837 39838 :=
  OptReplay.advanceRup certDb 39837 [(39757,135), (1053,87), (35024,63), (1246,190), (773,255), (862,239), (1002,167), (5629,151), (5594,231), (5606,223), (5616,215), (1234,22), (1258,102), (7358,158), (36059,111), (39638,512)] (by decide +kernel)
private theorem r39838 : OptReplay.Span certDb 39838 39839 :=
  OptReplay.advanceRup certDb 39838 [(39757,135), (773,255), (862,239), (1002,167), (5629,151), (5594,231), (5616,215), (1234,22), (1258,102), (7358,158), (25385,87), (39638,110), (36059,512)] (by decide +kernel)
private theorem r39839 : OptReplay.Span certDb 39839 39840 :=
  OptReplay.advanceRup certDb 39839 [(1243,174), (39837,127), (39829,223), (39838,191), (8889,238), (814,151), (38784,23), (1234,512)] (by decide +kernel)
private theorem r39840 : OptReplay.Span certDb 39840 39841 :=
  OptReplay.advanceRup certDb 39840 [(1243,174), (8889,238), (34999,207), (1246,62), (1249,78), (32550,31), (1152,39), (37117,87), (6714,111), (6856,103), (7271,6), (1258,230), (37959,23), (5789,167), (39797,512)] (by decide +kernel)
private theorem r39841 : OptReplay.Span certDb 39841 39842 :=
  OptReplay.advanceRup certDb 39841 [(35985,377), (676,329), (4167,369), (32575,371), (7522,512)] (by decide +kernel)
private theorem r39842 : OptReplay.Span certDb 39842 39843 :=
  OptReplay.advanceRup certDb 39842 [(29502,345), (499,289), (38844,313), (7480,512)] (by decide +kernel)
private theorem r39843 : OptReplay.Span certDb 39843 39844 :=
  OptReplay.advanceRup certDb 39843 [(755,279), (507,367), (14026,512)] (by decide +kernel)
private theorem r39844 : OptReplay.Span certDb 39844 39845 :=
  OptReplay.advanceRup certDb 39844 [(37706,11), (23781,91), (6676,59), (34857,512)] (by decide +kernel)
private theorem r39845 : OptReplay.Span certDb 39845 39846 :=
  OptReplay.advanceRup certDb 39845 [(23782,91), (6618,99), (1254,474), (1257,482), (34750,512)] (by decide +kernel)
private theorem r39846 : OptReplay.Span certDb 39846 39847 :=
  OptReplay.advanceRup certDb 39846 [(28492,321), (38966,361), (754,281), (7435,366), (7377,286), (4230,335), (4195,359), (14073,512)] (by decide +kernel)
private theorem r39847 : OptReplay.Span certDb 39847 39848 :=
  OptReplay.advanceRup certDb 39847 [(29417,321), (29571,512)] (by decide +kernel)
private theorem r39848 : OptReplay.Span certDb 39848 39849 :=
  OptReplay.advanceRup certDb 39848 [(37706,11), (21450,90), (24893,512)] (by decide +kernel)
private theorem r39849 : OptReplay.Span certDb 39849 39850 :=
  OptReplay.advanceRup certDb 39849 [(37959,7), (6988,55), (7271,38), (17629,102), (37137,512)] (by decide +kernel)
private theorem r39850 : OptReplay.Span certDb 39850 39851 :=
  OptReplay.advanceRup certDb 39850 [(1246,62), (39840,126), (35024,512)] (by decide +kernel)
private theorem r39851 : OptReplay.Span certDb 39851 39852 :=
  OptReplay.advanceRup certDb 39851 [(31853,103), (7330,118), (8895,54), (31333,512)] (by decide +kernel)
private theorem r39852 : OptReplay.Span certDb 39852 39853 :=
  OptReplay.advanceRup certDb 39852 [(39382,183), (24055,305), (24982,281), (14031,512)] (by decide +kernel)
private theorem r39853 : OptReplay.Span certDb 39853 39854 :=
  OptReplay.advanceRup certDb 39853 [(21520,102), (6324,127), (6878,79), (34999,207), (1249,512)] (by decide +kernel)
private theorem r39854 : OptReplay.Span certDb 39854 39855 :=
  OptReplay.advanceRup certDb 39854 [(38277,95), (29335,31), (25334,87), (22137,71), (25742,111), (25129,55), (24538,23), (31849,127), (31853,103), (21678,512)] (by decide +kernel)
private theorem r39855 : OptReplay.Span certDb 39855 39856 :=
  OptReplay.advanceRup certDb 39855 [(832,221), (5642,197), (33812,189), (7387,512)] (by decide +kernel)
private theorem r39856 : OptReplay.Span certDb 39856 39857 :=
  OptReplay.advanceRup certDb 39856 [(5999,193), (5994,209), (35116,145), (7349,512)] (by decide +kernel)
private theorem r39857 : OptReplay.Span certDb 39857 39858 :=
  OptReplay.advanceRup certDb 39857 [(780,253), (7434,488), (7397,188), (2427,409), (5690,157), (7376,512)] (by decide +kernel)
private theorem r39858 : OptReplay.Span certDb 39858 39859 :=
  OptReplay.advanceRup certDb 39858 [(5641,205), (39855,512)] (by decide +kernel)
private theorem r39859 : OptReplay.Span certDb 39859 39860 :=
  OptReplay.advanceRup certDb 39859 [(7390,424), (39857,512)] (by decide +kernel)
private theorem r39860 : OptReplay.Span certDb 39860 39861 :=
  OptReplay.advanceRup certDb 39860 [(5686,197), (5690,157), (780,253), (7413,204), (7355,132), (8568,512)] (by decide +kernel)
private theorem r39861 : OptReplay.Span certDb 39861 39862 :=
  OptReplay.advanceRup certDb 39861 [(23334,461), (7543,396), (35383,509), (2267,485), (38478,512)] (by decide +kernel)
private theorem r39862 : OptReplay.Span certDb 39862 39863 :=
  OptReplay.advanceRup certDb 39862 [(31713,337), (7511,512)] (by decide +kernel)
private theorem r39863 : OptReplay.Span certDb 39863 39864 :=
  OptReplay.advanceRup certDb 39863 [(24055,305), (4109,353), (21390,512)] (by decide +kernel)
private theorem r39864 : OptReplay.Span certDb 39864 39865 :=
  OptReplay.advanceRup certDb 39864 [(38550,79), (36934,512)] (by decide +kernel)
private theorem r39865 : OptReplay.Span certDb 39865 39866 :=
  OptReplay.advanceRup certDb 39865 [(33008,212), (5834,512)] (by decide +kernel)
private theorem r39866 : OptReplay.Span certDb 39866 39867 :=
  OptReplay.advanceRup certDb 39866 [(392,383), (7342,374), (13990,342), (3820,512)] (by decide +kernel)
private theorem r39867 : OptReplay.Span certDb 39867 39868 :=
  OptReplay.advanceRup certDb 39867 [(5271,259), (28730,322), (4052,512)] (by decide +kernel)
private theorem r39868 : OptReplay.Span certDb 39868 39869 :=
  OptReplay.advanceRup certDb 39868 [(26690,257), (716,305), (7522,498), (99,483), (24647,459), (33984,289), (21390,352), (7508,328), (26341,377), (31128,337), (39272,512)] (by decide +kernel)
private theorem r39869 : OptReplay.Span certDb 39869 39870 :=
  OptReplay.advanceRup certDb 39869 [(33537,87), (33538,55), (34525,78), (37957,512)] (by decide +kernel)
private theorem r39870 : OptReplay.Span certDb 39870 39871 :=
  OptReplay.advanceRup certDb 39870 [(38810,500), (94,512)] (by decide +kernel)
private theorem r39871 : OptReplay.Span certDb 39871 39872 :=
  OptReplay.advanceRup certDb 39871 [(39757,135), (39382,183), (1255,222), (30409,199), (7357,214), (818,247), (915,207), (33785,167), (7388,230), (34042,165), (1240,512)] (by decide +kernel)
private theorem r39872 : OptReplay.Span certDb 39872 39873 :=
  OptReplay.advanceRup certDb 39872 [(1195,7), (25097,512)] (by decide +kernel)
private theorem r39873 : OptReplay.Span certDb 39873 39874 :=
  OptReplay.advanceRup certDb 39873 [(7319,326), (37466,335), (35487,359), (13987,512)] (by decide +kernel)
private theorem r39874 : OptReplay.Span certDb 39874 39875 :=
  OptReplay.advanceRup certDb 39874 [(32596,347), (38693,323), (674,331), (34760,290), (4363,355), (23817,315), (23300,490), (7500,442), (26607,475), (7516,344), (31039,498), (99,483), (25127,395), (25258,410), (26683,512)] (by decide +kernel)
private theorem r39875 : OptReplay.Span certDb 39875 39876 :=
  OptReplay.advanceRup certDb 39875 [(19060,392), (2455,489), (2842,473), (278,465), (33731,457), (7558,432), (32053,409), (36565,441), (27317,451), (32596,347), (674,331), (23113,371), (7488,296), (7491,338), (443,313), (435,361), (38693,323), (39874,363), (32698,291), (7520,490), (23331,442), (26607,475), (7516,344), (31039,498), (99,483), (25127,395), (25258,410), (26683,512)] (by decide +kernel)
private theorem r39876 : OptReplay.Span certDb 39876 39877 :=
  OptReplay.advanceRup certDb 39876 [(19060,392), (2455,489), (2842,473), (26481,401), (445,257), (443,313), (435,361), (441,337), (37726,281), (23331,442), (7520,490), (7448,272), (26607,475), (7516,344), (3696,265), (30923,305), (431,369), (23280,410), (38363,395), (26683,499), (14095,512)] (by decide +kernel)
private theorem r39877 : OptReplay.Span certDb 39877 39878 :=
  OptReplay.advanceRup certDb 39877 [(7558,432), (26824,272), (3696,265), (30923,305), (26664,281), (26665,361), (438,337), (431,369), (23280,410), (7520,490), (32587,458), (22773,512)] (by decide +kernel)
private theorem r39878 : OptReplay.Span certDb 39878 39879 :=
  OptReplay.advanceRup certDb 39878 [(25190,483), (31772,459), (26607,443), (7518,352), (7508,328), (7500,312), (33560,512)] (by decide +kernel)
private theorem r39879 : OptReplay.Span certDb 39879 39880 :=
  OptReplay.advanceRup certDb 39879 [(25186,499), (39878,491), (14123,360), (38965,394), (36555,305), (38363,411), (231,459), (32587,336), (23325,280), (7508,328), (23883,512)] (by decide +kernel)
private theorem r39880 : OptReplay.Span certDb 39880 39881 :=
  OptReplay.advanceRup certDb 39880 [(35701,425), (7520,360), (434,313), (435,297), (34481,321), (7500,442), (24256,499), (232,451), (38965,394), (39879,426), (2803,512)] (by decide +kernel)
private theorem r39881 : OptReplay.Span certDb 39881 39882 :=
  OptReplay.advanceRup certDb 39881 [(39880,490), (26607,443), (39878,426), (2364,419), (2365,411), (7500,312), (31735,280), (444,512)] (by decide +kernel)
private theorem r39882 : OptReplay.Span certDb 39882 39883 :=
  OptReplay.advanceRup certDb 39882 [(19060,392), (2455,489), (2842,473), (35701,425), (278,465), (33731,457), (7558,432), (24397,409), (36565,441), (26481,401), (33529,417), (200,481), (751,259), (32596,347), (25076,275), (674,331), (38042,363), (3613,379), (733,291), (23106,370), (4682,355), (25079,307), (4039,339), (7504,322), (4052,315), (39881,475), (7516,344), (25226,313), (30923,305), (26664,281), (32268,321), (438,337), (39877,296), (7500,442), (23280,410), (7510,466), (39876,450), (2933,512)] (by decide +kernel)
private theorem r39883 : OptReplay.Span certDb 39883 39884 :=
  OptReplay.advanceRup certDb 39883 [(25226,313), (30923,305), (26664,281), (26665,361), (431,369), (7500,442), (23280,410), (7520,490), (7522,498), (26683,512)] (by decide +kernel)
private theorem r39884 : OptReplay.Span certDb 39884 39885 :=
  OptReplay.advanceRup certDb 39884 [(26607,491), (24256,499), (7520,360), (7522,368), (429,512)] (by decide +kernel)
private theorem r39885 : OptReplay.Span certDb 39885 39886 :=
  OptReplay.advanceRup certDb 39885 [(23113,371), (35701,425), (751,259), (32596,347), (25076,275), (674,331), (38693,339), (7491,306), (5308,291), (709,315), (31771,363), (39883,345), (7516,474), (39884,443), (7500,312), (444,281), (443,297), (434,361), (7488,426), (7520,490), (38920,411), (28426,419), (31735,512)] (by decide +kernel)
private theorem r39886 : OptReplay.Span certDb 39886 39887 :=
  OptReplay.advanceRup certDb 39886 [(443,297), (3625,289), (7488,426), (7478,418), (28426,512)] (by decide +kernel)
private theorem r39887 : OptReplay.Span certDb 39887 39888 :=
  OptReplay.advanceRup certDb 39887 [(31772,459), (27828,499), (7508,328), (27344,451), (7522,368), (39886,313), (14110,320), (3716,281), (38553,512)] (by decide +kernel)
private theorem r39888 : OptReplay.Span certDb 39888 39889 :=
  OptReplay.advanceRup certDb 39888 [(39882,299), (23113,371), (19060,392), (2455,489), (2842,473), (32254,497), (35701,425), (33529,417), (33731,457), (751,259), (32596,347), (674,331), (32698,291), (39884,443), (39887,491), (7520,360), (434,313), (36555,305), (34481,321), (433,353), (21390,482), (23331,450), (28486,512)] (by decide +kernel)
private theorem r39889 : OptReplay.Span certDb 39889 39890 :=
  OptReplay.advanceRup certDb 39889 [(34760,290), (23817,315), (7500,442), (34746,307), (751,259), (674,331), (24256,499), (26809,459), (232,451), (7522,368), (7508,328), (429,361), (39874,320), (3716,281), (38553,512)] (by decide +kernel)
private theorem r39890 : OptReplay.Span certDb 39890 39891 :=
  OptReplay.advanceRup certDb 39890 [(751,259), (25076,275), (33529,417), (26481,401), (32254,497), (24397,409), (33731,457), (36565,441), (35701,425), (278,465), (7558,432), (19060,392), (2842,473), (2455,489), (39882,299), (39885,323), (7451,338), (34760,290), (23817,315), (4363,355), (34746,307), (23113,371), (200,481), (32596,347), (674,331), (7500,442), (39889,475), (7516,344), (30923,305), (26664,281), (32268,321), (431,369), (23325,410), (39875,426), (7522,498), (2009,483), (39800,459), (7518,352), (7508,328), (3661,512)] (by decide +kernel)
private theorem r39891 : OptReplay.Span certDb 39891 39892 :=
  OptReplay.advanceRup certDb 39891 [(39800,459), (232,451), (7508,328), (23300,320), (33575,512)] (by decide +kernel)
private theorem r39892 : OptReplay.Span certDb 39892 39893 :=
  OptReplay.advanceRup certDb 39892 [(36641,498), (33575,329), (2015,459), (7508,512)] (by decide +kernel)
private theorem r39893 : OptReplay.Span certDb 39893 39894 :=
  OptReplay.advanceRup certDb 39893 [(27344,498), (28486,483), (2015,459), (7518,352), (7508,328), (33560,512)] (by decide +kernel)
private theorem r39894 : OptReplay.Span certDb 39894 39895 :=
  OptReplay.advanceRup certDb 39894 [(444,281), (27828,499), (2365,411), (7522,368), (23280,304), (3624,512)] (by decide +kernel)
private theorem r39895 : OptReplay.Span certDb 39895 39896 :=
  OptReplay.advanceRup certDb 39895 [(751,259), (25076,275), (33529,417), (26481,401), (32254,497), (24397,409), (33731,457), (36565,441), (35701,425), (278,465), (7558,432), (19060,392), (2842,473), (2455,489), (39882,299), (39885,323), (7451,338), (23113,371), (200,481), (32596,347), (674,331), (34760,290), (4363,355), (23817,315), (39890,312), (443,297), (25226,345), (434,361), (7488,426), (7516,474), (39893,451), (39894,491), (39891,443), (23300,320), (39892,512)] (by decide +kernel)
private theorem r39896 : OptReplay.Span certDb 39896 39897 :=
  OptReplay.advanceRup certDb 39896 [(19060,392), (2455,489), (2842,473), (35701,425), (278,465), (33731,457), (7558,432), (24397,409), (36565,441), (32254,497), (26481,401), (33529,417), (751,259), (32596,347), (25076,275), (39882,299), (23113,371), (39885,323), (7451,338), (34746,307), (39895,363), (32698,291), (39888,475), (7516,344), (25226,313), (30923,305), (26665,361), (32268,321), (431,369), (7520,490), (39875,426), (7522,498), (37975,288), (99,483), (3663,353), (21390,512)] (by decide +kernel)
private theorem r39897 : OptReplay.Span certDb 39897 39898 :=
  OptReplay.advanceRup certDb 39897 [(27415,467), (38362,507), (37931,419), (7571,498), (14127,336), (7478,288), (616,329), (25243,280), (7508,458), (4904,273), (2045,403), (7470,512)] (by decide +kernel)
private theorem r39898 : OptReplay.Span certDb 39898 39899 :=
  OptReplay.advanceRup certDb 39898 [(25311,419), (22942,403), (23491,459), (7478,288), (7470,272), (7508,328), (31125,336), (5067,512)] (by decide +kernel)
private theorem r39899 : OptReplay.Span certDb 39899 39900 :=
  OptReplay.advanceRup certDb 39899 [(19060,392), (2455,489), (32254,497), (26481,401), (33529,417), (33731,457), (23331,442), (39898,499), (7522,368), (25215,289), (494,337), (23610,281), (7478,418), (18545,305), (36766,257), (31118,361), (21885,329), (7520,490), (7508,458), (2377,512)] (by decide +kernel)
private theorem r39900 : OptReplay.Span certDb 39900 39901 :=
  OptReplay.advanceRup certDb 39900 [(31210,305), (618,329), (36677,361), (7508,458), (7520,490), (148,483), (24647,499), (21390,352), (7522,368), (4095,512)] (by decide +kernel)
private theorem r39901 : OptReplay.Span certDb 39901 39902 :=
  OptReplay.advanceRup certDb 39901 [(33731,457), (33529,417), (32254,497), (19060,392), (2455,489), (39900,321), (35701,425), (27344,451), (7522,368), (23331,442), (39899,297), (25215,289), (7488,426), (7478,418), (38360,512)] (by decide +kernel)
private theorem r39902 : OptReplay.Span certDb 39902 39903 :=
  OptReplay.advanceRup certDb 39902 [(27415,467), (38362,507), (39897,474), (14127,336), (2015,459), (616,329), (7508,512)] (by decide +kernel)
private theorem r39903 : OptReplay.Span certDb 39903 39904 :=
  OptReplay.advanceRup certDb 39903 [(19060,392), (2455,489), (2842,473), (32254,497), (35701,425), (26481,401), (33529,417), (33731,457), (39900,321), (39901,498), (39902,427), (27317,451), (7488,296), (39899,512)] (by decide +kernel)
private theorem r39904 : OptReplay.Span certDb 39904 39905 :=
  OptReplay.advanceRup certDb 39904 [(27828,491), (25186,426), (24256,443), (103,467), (2015,459), (7520,360), (38362,507), (7508,328), (14127,336), (30660,273), (538,321), (7470,402), (14110,450), (37351,512)] (by decide +kernel)
private theorem r39905 : OptReplay.Span certDb 39905 39906 :=
  OptReplay.advanceRup certDb 39905 [(27415,467), (38362,507), (21381,402), (14127,336), (497,305), (36766,257), (31829,329), (7508,458), (32679,491), (26808,320), (7520,360), (4077,512)] (by decide +kernel)
private theorem r39906 : OptReplay.Span certDb 39906 39907 :=
  OptReplay.advanceRup certDb 39906 [(34747,467), (31772,491), (231,395), (37976,506), (7520,360), (21380,418), (1567,483), (489,353), (490,273), (4091,257), (4077,337), (21390,304), (31092,512)] (by decide +kernel)
private theorem r39907 : OptReplay.Span certDb 39907 39908 :=
  OptReplay.advanceRup certDb 39907 [(7508,328), (21385,466), (34719,273), (37733,403), (7470,512)] (by decide +kernel)
private theorem r39908 : OptReplay.Span certDb 39908 39909 :=
  OptReplay.advanceRup certDb 39908 [(19060,392), (2455,489), (2842,473), (32254,497), (35701,425), (26481,401), (33529,417), (33731,457), (39903,345), (7516,474), (39904,499), (27344,451), (7522,368), (39905,427), (7488,296), (39907,458), (26809,443), (39906,321), (23331,512)] (by decide +kernel)
private theorem r39909 : OptReplay.Span certDb 39909 39910 :=
  OptReplay.advanceRup certDb 39909 [(7488,296), (39907,458), (543,361), (31772,491), (7520,512)] (by decide +kernel)
private theorem r39910 : OptReplay.Span certDb 39910 39911 :=
  OptReplay.advanceRup certDb 39910 [(32679,491), (2797,419), (34453,257), (7478,288), (17288,512)] (by decide +kernel)
private theorem r39911 : OptReplay.Span certDb 39911 39912 :=
  OptReplay.advanceRup certDb 39911 [(27344,451), (7522,368), (39909,426), (27415,467), (38362,507), (21381,402), (14127,336), (39910,459), (7508,328), (31915,289), (22555,361), (7478,418), (7520,490), (28426,512)] (by decide +kernel)
private theorem r39912 : OptReplay.Span certDb 39912 39913 :=
  OptReplay.advanceRup certDb 39912 [(39911,498), (25186,426), (103,467), (2015,459), (38358,419), (38362,507), (7508,328), (7478,288), (14127,336), (31926,512)] (by decide +kernel)
private theorem r39913 : OptReplay.Span certDb 39913 39914 :=
  OptReplay.advanceRup certDb 39913 [(39912,475), (7516,344), (39897,427), (621,321), (624,281), (7488,296), (543,361), (4925,257), (4924,265), (7520,490), (7449,352), (36802,337), (4096,369), (7448,272), (39868,512)] (by decide +kernel)
private theorem r39914 : OptReplay.Span certDb 39914 39915 :=
  OptReplay.advanceRup certDb 39914 [(23113,371), (39896,377), (19060,392), (2455,489), (2842,473), (32254,497), (35701,425), (26481,401), (33529,417), (33731,457), (751,259), (32596,347), (25076,275), (674,331), (32698,291), (39908,312), (39913,512)] (by decide +kernel)
private theorem r39915 : OptReplay.Span certDb 39915 39916 :=
  OptReplay.advanceRup certDb 39915 [(543,361), (621,321), (624,281), (4925,257), (14123,490), (7449,352), (4096,369), (32640,329), (7522,498), (7508,458), (24647,512)] (by decide +kernel)
private theorem r39916 : OptReplay.Span certDb 39916 39917 :=
  OptReplay.advanceRup certDb 39916 [(27317,451), (7488,296), (39915,345), (7516,474), (25186,499), (7522,368), (39907,458), (4109,353), (37179,402), (231,395), (7518,482), (21380,418), (23706,512)] (by decide +kernel)
private theorem r39917 : OptReplay.Span certDb 39917 39918 :=
  OptReplay.advanceRup certDb 39917 [(543,361), (656,329), (661,257), (4109,353), (7503,320), (7449,280), (5050,512)] (by decide +kernel)
private theorem r39918 : OptReplay.Span certDb 39918 39919 :=
  OptReplay.advanceRup certDb 39918 [(497,305), (33575,321), (31926,289), (31829,256), (22555,361), (31774,281), (14123,490), (23280,410), (2365,512)] (by decide +kernel)
private theorem r39919 : OptReplay.Span certDb 39919 39920 :=
  OptReplay.advanceRup certDb 39919 [(38017,273), (7470,402), (37351,451), (39917,297), (39918,329), (23662,257), (7508,458), (34667,352), (24842,321), (32679,491), (489,361), (23300,512)] (by decide +kernel)
private theorem r39920 : OptReplay.Span certDb 39920 39921 :=
  OptReplay.advanceRup certDb 39920 [(39919,369), (7522,498), (27828,491), (2015,459), (38358,419), (7508,328), (33575,321), (36069,305), (23664,361), (31926,289), (21411,482), (14123,450), (28486,512)] (by decide +kernel)
private theorem r39921 : OptReplay.Span certDb 39921 39922 :=
  OptReplay.advanceRup certDb 39921 [(35701,425), (39916,426), (27415,467), (38362,507), (14127,336), (39920,475), (7516,344), (37931,419), (7571,498), (624,281), (616,329), (494,369), (36802,264), (25212,289), (7508,458), (29560,305), (25628,483), (21411,512)] (by decide +kernel)
private theorem r39922 : OptReplay.Span certDb 39922 39923 :=
  OptReplay.advanceRup certDb 39922 [(24256,475), (23491,459), (22942,403), (7516,344), (22389,507), (7508,328), (7470,272), (4915,257), (616,337), (36309,305), (32582,281), (14127,466), (23280,410), (2035,512)] (by decide +kernel)
private theorem r39923 : OptReplay.Span certDb 39923 39924 :=
  OptReplay.advanceRup certDb 39923 [(7522,368), (27344,451), (24148,361), (36496,257), (7490,296), (32327,345), (31829,337), (29729,353), (34719,273), (7516,474), (7518,482), (7470,402), (26607,491), (23611,507), (37733,467), (14127,512)] (by decide +kernel)
private theorem r39924 : OptReplay.Span certDb 39924 39925 :=
  OptReplay.advanceRup certDb 39924 [(19934,402), (34250,491), (2608,483), (7518,352), (4095,321), (489,361), (23300,512)] (by decide +kernel)
private theorem r39925 : OptReplay.Span certDb 39925 39926 :=
  OptReplay.advanceRup certDb 39925 [(39896,377), (19060,392), (2455,489), (2842,473), (35701,425), (278,465), (33731,457), (7558,432), (24397,409), (36565,441), (32254,497), (26481,401), (33529,417), (200,481), (751,259), (32596,347), (25076,275), (674,331), (23113,371), (39914,362), (38409,307), (27313,379), (34760,290), (30087,338), (4363,355), (23817,315), (39921,313), (7500,442), (39922,499), (27344,451), (7522,368), (39923,329), (7508,458), (26809,475), (39800,427), (7516,344), (39924,466), (21868,507), (2927,419), (19967,403), (37270,491), (7470,272), (16815,360), (490,512)] (by decide +kernel)
private theorem r39926 : OptReplay.Span certDb 39926 39927 :=
  OptReplay.advanceRup certDb 39926 [(26809,475), (39800,427), (7516,344), (27317,451), (25215,289), (39924,466), (7478,418), (2927,512)] (by decide +kernel)
private theorem r39927 : OptReplay.Span certDb 39927 39928 :=
  OptReplay.advanceRup certDb 39927 [(39926,459), (7508,328), (24148,361), (36496,257), (7520,490), (32660,345), (26607,475), (7516,512)] (by decide +kernel)
private theorem r39928 : OptReplay.Span certDb 39928 39929 :=
  OptReplay.advanceRup certDb 39928 [(35701,425), (616,337), (31125,289), (32730,281), (7510,466), (7478,418), (2939,403), (25311,499), (2927,459), (7470,272), (36307,305), (24467,394), (23325,410), (38363,512)] (by decide +kernel)
private theorem r39929 : OptReplay.Span certDb 39929 39930 :=
  OptReplay.advanceRup certDb 39929 [(19060,392), (2842,473), (32254,497), (278,465), (7516,474), (7511,336), (24256,499), (26809,459), (33525,297), (22389,507), (33530,426), (16835,466), (27415,512)] (by decide +kernel)
private theorem r39930 : OptReplay.Span certDb 39930 39931 :=
  OptReplay.advanceRup certDb 39930 [(39800,427), (21868,507), (19967,403), (2927,419), (14116,296), (7470,272), (7478,288), (27421,411), (725,305), (5067,337), (19162,281), (23280,512)] (by decide +kernel)
private theorem r39931 : OptReplay.Span certDb 39931 39932 :=
  OptReplay.advanceRup certDb 39931 [(7504,322), (4052,315), (19060,392), (2455,489), (2842,473), (35701,425), (278,465), (33731,457), (7558,432), (24397,409), (36565,441), (26481,401), (33529,417), (200,481), (7500,442), (39927,369), (39929,344), (39928,329), (7508,458), (39800,427), (27317,451), (39930,467), (7510,336), (19934,402), (34250,491), (2608,483), (32076,512)] (by decide +kernel)
private theorem r39932 : OptReplay.Span certDb 39932 39933 :=
  OptReplay.advanceRup certDb 39932 [(34957,451), (35701,425), (7558,432), (39930,467), (2607,483), (2377,491), (7510,336), (32076,512)] (by decide +kernel)
private theorem r39933 : OptReplay.Span certDb 39933 39934 :=
  OptReplay.advanceRup certDb 39933 [(624,281), (7510,336), (21381,402), (36802,264), (29560,305), (37700,361), (23325,410), (7520,490), (2382,512)] (by decide +kernel)
private theorem r39934 : OptReplay.Span certDb 39934 39935 :=
  OptReplay.advanceRup certDb 39934 [(624,281), (25212,289), (7478,418), (34957,451), (39932,443), (39933,466), (21868,507), (27415,427), (19967,403), (34512,490), (14116,296), (7470,272), (21383,410), (4924,265), (4124,369), (22773,512)] (by decide +kernel)
private theorem r39935 : OptReplay.Span certDb 39935 39936 :=
  OptReplay.advanceRup certDb 39935 [(4473,257), (19541,305), (39430,281), (23325,512)] (by decide +kernel)
private theorem r39936 : OptReplay.Span certDb 39936 39937 :=
  OptReplay.advanceRup certDb 39936 [(7508,458), (39934,345), (7516,474), (34747,467), (31772,491), (37179,402), (32760,411), (231,395), (2016,499), (7510,336), (7520,360), (543,297), (4473,257), (39935,353), (34667,369), (22888,305), (31870,265), (14095,512)] (by decide +kernel)
private theorem r39937 : OptReplay.Span certDb 39937 39938 :=
  OptReplay.advanceRup certDb 39937 [(39936,328), (33575,321), (39934,345), (7516,474), (34747,467), (31772,491), (7510,336), (7520,360), (31926,289), (23672,280), (4473,257), (26424,512)] (by decide +kernel)
private theorem r39938 : OptReplay.Span certDb 39938 39939 :=
  OptReplay.advanceRup certDb 39938 [(22389,507), (35701,425), (7558,432), (21385,426), (7510,336), (616,345), (31926,289), (7516,474), (7478,418), (38358,499), (39919,369), (16835,512)] (by decide +kernel)
private theorem r39939 : OptReplay.Span certDb 39939 39940 :=
  OptReplay.advanceRup certDb 39939 [(27317,451), (38358,499), (39907,369), (14095,512)] (by decide +kernel)
private theorem r39940 : OptReplay.Span certDb 39940 39941 :=
  OptReplay.advanceRup certDb 39940 [(751,259), (32596,347), (25076,275), (674,331), (278,465), (200,481), (33731,457), (33529,417), (26481,401), (35701,425), (32254,497), (24397,409), (19060,392), (36565,441), (7558,432), (2842,473), (2455,489), (39896,377), (39925,298), (38042,363), (3613,379), (733,291), (23106,370), (4682,355), (25079,307), (4039,339), (7504,322), (4052,315), (39931,312), (39936,328), (33575,321), (39937,459), (22389,507), (36307,305), (39938,466), (27415,427), (33530,296), (677,265), (24982,281), (23280,410), (38363,395), (27421,418), (39939,475), (7516,344), (32640,353), (29814,512)] (by decide +kernel)
private theorem r39941 : OptReplay.Span certDb 39941 39942 :=
  OptReplay.advanceRup certDb 39941 [(21378,256), (34562,321), (27415,427), (27317,451), (14116,296), (32225,345), (543,361), (5283,273), (4109,353), (7516,472), (23303,490), (14087,402), (7518,482), (2340,512)] (by decide +kernel)
private theorem r39942 : OptReplay.Span certDb 39942 39943 :=
  OptReplay.advanceRup certDb 39942 [(67,425), (243,473), (36307,305), (7516,344), (616,337), (4925,297), (32587,512)] (by decide +kernel)
private theorem r39943 : OptReplay.Span certDb 39943 39944 :=
  OptReplay.advanceRup certDb 39943 [(21378,256), (23674,368), (27415,427), (14116,296), (39941,433), (24055,305), (21379,512)] (by decide +kernel)
private theorem r39944 : OptReplay.Span certDb 39944 39945 :=
  OptReplay.advanceRup certDb 39944 [(22389,507), (21378,256), (39943,440), (19274,457), (39942,512)] (by decide +kernel)
private theorem r39945 : OptReplay.Span certDb 39945 39946 :=
  OptReplay.advanceRup certDb 39945 [(27415,427), (22389,507), (21378,256), (39944,329), (7508,456), (24979,473), (19274,441), (7516,344), (38759,368), (32225,512)] (by decide +kernel)
private theorem r39946 : OptReplay.Span certDb 39946 39947 :=
  OptReplay.advanceRup certDb 39946 [(21378,256), (34562,321), (27317,451), (14087,272), (5283,297), (716,305), (36629,512)] (by decide +kernel)
private theorem r39947 : OptReplay.Span certDb 39947 39948 :=
  OptReplay.advanceRup certDb 39947 [(27415,427), (27317,451), (22389,507), (21378,256), (31071,370), (39946,402), (37733,475), (39945,480), (1683,441), (1671,473), (38759,368), (32225,345), (7516,512)] (by decide +kernel)
private theorem r39948 : OptReplay.Span certDb 39948 39949 :=
  OptReplay.advanceRup certDb 39948 [(27415,427), (1683,441), (1671,473), (38759,368), (32225,345), (7516,512)] (by decide +kernel)
private theorem r39949 : OptReplay.Span certDb 39949 39950 :=
  OptReplay.advanceRup certDb 39949 [(21378,256), (39948,481), (27415,427), (38759,368), (32225,345), (39941,433), (7516,472), (22418,393), (23599,512)] (by decide +kernel)
private theorem r39950 : OptReplay.Span certDb 39950 39951 :=
  OptReplay.advanceRup certDb 39950 [(67,425), (312,401), (243,473), (35186,417), (19274,457), (1625,497), (23528,392), (39913,512)] (by decide +kernel)
private theorem r39951 : OptReplay.Span certDb 39951 39952 :=
  OptReplay.advanceRup certDb 39951 [(27415,427), (27317,451), (22389,507), (751,259), (32596,347), (7482,322), (38693,339), (25706,355), (34760,363), (39940,385), (21378,256), (25076,275), (674,331), (34562,321), (39947,306), (31147,378), (23703,371), (3613,299), (39950,441), (14116,296), (39949,474), (5283,273), (37733,403), (14087,512)] (by decide +kernel)
private theorem r39952 : OptReplay.Span certDb 39952 39953 :=
  OptReplay.advanceRup certDb 39952 [(39951,313), (27415,427), (22389,507), (34760,363), (751,259), (39940,385), (21378,256), (674,331), (14116,296), (7500,442), (24052,329), (234,419), (7508,456), (36643,497), (1725,425), (34761,512)] (by decide +kernel)
private theorem r39953 : OptReplay.Span certDb 39953 39954 :=
  OptReplay.advanceRup certDb 39953 [(39951,313), (27415,427), (27317,451), (751,259), (32596,347), (7482,322), (38693,339), (39940,385), (21378,256), (25076,275), (674,331), (37733,403), (25342,337), (39952,440), (312,401), (19274,457), (7470,272), (7508,328), (4915,345), (33577,512)] (by decide +kernel)
private theorem r39954 : OptReplay.Span certDb 39954 39955 :=
  OptReplay.advanceRup certDb 39954 [(751,259), (39940,385), (21378,256), (32596,347), (674,331), (67,425), (243,473), (19274,457), (7516,344), (7508,328), (32516,297), (20212,304), (7488,298), (36307,371), (23106,512)] (by decide +kernel)
private theorem r39955 : OptReplay.Span certDb 39955 39956 :=
  OptReplay.advanceRup certDb 39955 [(751,259), (21378,256), (23106,299), (7522,498), (21391,304), (22942,403), (5315,273), (14087,512)] (by decide +kernel)
private theorem r39956 : OptReplay.Span certDb 39956 39957 :=
  OptReplay.advanceRup certDb 39956 [(196,481), (32613,419), (22942,499), (7478,416), (14107,432), (3087,393), (34685,512)] (by decide +kernel)
private theorem r39957 : OptReplay.Span certDb 39957 39958 :=
  OptReplay.advanceRup certDb 39957 [(27415,427), (27317,451), (22389,507), (751,259), (32596,347), (7482,322), (38693,339), (25706,355), (34760,363), (39940,385), (21378,256), (25076,275), (674,331), (39951,313), (39953,475), (39954,441), (14116,296), (7500,442), (24052,329), (737,289), (738,265), (7508,456), (24979,473), (1620,497), (1725,425), (7516,344), (28468,321), (32225,369), (21890,281), (39955,370), (23703,307), (39956,403), (14087,272), (5315,305), (21379,432), (34674,361), (19138,392), (36560,401), (7520,490), (34675,410), (38363,395), (26683,499), (14095,512)] (by decide +kernel)
private theorem r39958 : OptReplay.Span certDb 39958 39959 :=
  OptReplay.advanceRup certDb 39958 [(751,259), (39940,385), (21378,256), (26552,337), (445,297), (35985,305), (32596,347), (38693,339), (34760,363), (674,331), (31200,497), (24979,457), (1698,425), (244,417), (36766,370), (32587,306), (23703,512)] (by decide +kernel)
private theorem r39959 : OptReplay.Span certDb 39959 39960 :=
  OptReplay.advanceRup certDb 39959 [(751,259), (39940,385), (21378,256), (39957,376), (446,281), (34914,353), (31172,328), (35985,305), (32449,345), (27415,427), (25706,355), (32596,347), (7482,322), (34760,363), (36496,369), (34674,361), (7520,490), (39958,473), (7516,474), (26607,443), (25190,483), (7500,440), (7518,480), (1683,512)] (by decide +kernel)
private theorem r39960 : OptReplay.Span certDb 39960 39961 :=
  OptReplay.advanceRup certDb 39960 [(22389,507), (751,259), (32596,347), (7482,322), (38693,339), (25706,355), (34760,363), (39940,385), (21378,256), (27415,427), (27317,451), (39957,376), (27489,321), (34914,353), (39959,312), (434,361), (31740,368), (7520,490), (3626,273), (14087,402), (37733,475), (2340,483), (39948,481), (7518,512)] (by decide +kernel)
private theorem r39961 : OptReplay.Span certDb 39961 39962 :=
  OptReplay.advanceRup certDb 39961 [(751,259), (32596,347), (7482,322), (38693,339), (7510,336), (25706,355), (34760,363), (39940,385), (21378,256), (25076,275), (5061,281), (4473,361), (38043,289), (7520,490), (23661,345), (38934,305), (34250,443), (28426,419), (7478,416), (1626,497), (35186,441), (1734,425), (244,473), (1736,409), (7516,474), (32641,481), (2365,411), (27828,499), (21389,400), (34100,456), (33962,306), (36560,433), (23703,371), (7522,368), (21409,352), (4103,512)] (by decide +kernel)
private theorem r39962 : OptReplay.Span certDb 39962 39963 :=
  OptReplay.advanceRup certDb 39962 [(661,297), (26552,377), (7490,360), (38024,289), (22555,512)] (by decide +kernel)
private theorem r39963 : OptReplay.Span certDb 39963 39964 :=
  OptReplay.advanceRup certDb 39963 [(24979,473), (751,259), (32596,347), (7482,322), (38693,339), (7510,336), (25706,355), (34760,363), (25076,275), (2803,395), (26811,402), (24256,499), (14095,400), (7522,370), (36560,433), (23703,307), (29138,379), (39956,288), (21379,304), (16835,344), (4896,512)] (by decide +kernel)
private theorem r39964 : OptReplay.Span certDb 39964 39965 :=
  OptReplay.advanceRup certDb 39964 [(22389,507), (751,259), (32596,347), (7482,322), (38693,339), (25706,355), (39940,385), (21378,256), (674,331), (39960,467), (21385,426), (7510,336), (26552,377), (661,297), (39961,313), (7490,360), (38966,265), (39962,369), (31834,329), (7508,456), (24979,473), (196,481), (1620,497), (1725,425), (19274,441), (7500,442), (39963,475), (7571,498), (7516,344), (2008,483), (31121,304), (7518,352), (5063,289), (19867,512)] (by decide +kernel)
private theorem r39965 : OptReplay.Span certDb 39965 39966 :=
  OptReplay.advanceRup certDb 39965 [(674,331), (7508,328), (24052,297), (36496,369), (31834,337), (7510,466), (27415,427), (7488,298), (23106,370), (36068,307), (36307,305), (32587,512)] (by decide +kernel)
private theorem r39966 : OptReplay.Span certDb 39966 39967 :=
  OptReplay.advanceRup certDb 39966 [(674,331), (7488,298), (32587,306), (23106,370), (36068,512)] (by decide +kernel)
private theorem r39967 : OptReplay.Span certDb 39967 39968 :=
  OptReplay.advanceRup certDb 39967 [(27317,451), (7508,328), (32516,345), (39907,475), (7516,512)] (by decide +kernel)
private theorem r39968 : OptReplay.Span certDb 39968 39969 :=
  OptReplay.advanceRup certDb 39968 [(751,259), (39940,385), (21378,256), (674,331), (7508,328), (39965,312), (23674,368), (32596,347), (25076,275), (27415,427), (27317,451), (39967,297), (7488,298), (23106,370), (36068,307), (36307,305), (23145,377), (39946,402), (39966,336), (37733,475), (616,345), (7516,512)] (by decide +kernel)
private theorem r39969 : OptReplay.Span certDb 39969 39970 :=
  OptReplay.advanceRup certDb 39969 [(751,259), (32596,347), (7482,322), (38693,339), (25706,355), (34760,363), (39940,385), (21378,256), (25076,275), (674,331), (39964,488), (59,425), (58,441), (1658,417), (1646,473), (27843,481), (1659,409), (34479,392), (32649,401), (163,457), (7508,328), (39965,312), (23674,368), (39968,467), (7510,336), (662,273), (36069,305), (31926,289), (5061,281), (4103,353), (7470,402), (7478,418), (21389,410), (7518,482), (2622,512)] (by decide +kernel)
private theorem r39970 : OptReplay.Span certDb 39970 39971 :=
  OptReplay.advanceRup certDb 39970 [(31834,368), (38038,289), (22555,361), (7478,418), (7520,490), (23230,512)] (by decide +kernel)
private theorem r39971 : OptReplay.Span certDb 39971 39972 :=
  OptReplay.advanceRup certDb 39971 [(23230,491), (37931,474), (2808,411), (7520,360), (4086,305), (38613,281), (21389,512)] (by decide +kernel)
private theorem r39972 : OptReplay.Span certDb 39972 39973 :=
  OptReplay.advanceRup certDb 39972 [(36496,312), (39971,419), (7478,288), (714,305), (5285,281), (23893,273), (4092,361), (21389,410), (7470,402), (7520,490), (2393,512)] (by decide +kernel)
private theorem r39973 : OptReplay.Span certDb 39973 39974 :=
  OptReplay.advanceRup certDb 39973 [(22389,507), (21385,426), (39970,337), (39972,369), (23674,313), (7500,442), (34250,491), (38360,419), (7520,360), (7478,288), (34633,512)] (by decide +kernel)
private theorem r39974 : OptReplay.Span certDb 39974 39975 :=
  OptReplay.advanceRup certDb 39974 [(27415,427), (1713,441), (62,473), (1714,417), (25526,392), (1651,489), (38759,313), (7500,442), (24052,297), (32468,376), (38762,490), (32449,345), (26607,475), (7516,512)] (by decide +kernel)
private theorem r39975 : OptReplay.Span certDb 39975 39976 :=
  OptReplay.advanceRup certDb 39975 [(34760,363), (751,259), (39940,385), (21378,256), (32596,347), (25076,275), (674,331), (22389,507), (39969,464), (277,401), (24984,457), (1714,417), (1651,489), (25526,392), (62,473), (1713,441), (7508,328), (39973,466), (27415,427), (27317,451), (39974,368), (36496,312), (32225,345), (39967,297), (7516,474), (32468,376), (37733,403), (3626,273), (7470,512)] (by decide +kernel)
private theorem r39976 : OptReplay.Span certDb 39976 39977 :=
  OptReplay.advanceRup certDb 39976 [(62,473), (25526,392), (34747,475), (267,451), (19967,403), (7516,344), (7470,272), (37774,442), (4937,289), (2927,419), (7478,512)] (by decide +kernel)
private theorem r39977 : OptReplay.Span certDb 39977 39978 :=
  OptReplay.advanceRup certDb 39977 [(19934,443), (7470,272), (7500,312), (4927,512)] (by decide +kernel)
private theorem r39978 : OptReplay.Span certDb 39978 39979 :=
  OptReplay.advanceRup certDb 39978 [(32678,395), (24790,265), (23491,499), (2608,483), (32534,368), (7518,352), (4098,512)] (by decide +kernel)
private theorem r39979 : OptReplay.Span certDb 39979 39980 :=
  OptReplay.advanceRup certDb 39979 [(277,401), (24790,265), (39977,402), (32678,395), (39978,443), (7500,312), (4697,353), (7518,482), (25628,499), (148,491), (32534,368), (7520,360), (4073,512)] (by decide +kernel)
private theorem r39980 : OptReplay.Span certDb 39980 39981 :=
  OptReplay.advanceRup certDb 39980 [(277,401), (1714,417), (34987,481), (25526,392), (62,473), (1713,441), (39976,467), (39979,345), (7516,474), (26809,443), (31772,491), (37179,402), (32760,411), (231,395), (2016,499), (7500,312), (7520,360), (38965,377), (4473,337), (7511,368), (34639,328), (4086,305), (38613,281), (21389,512)] (by decide +kernel)
private theorem r39981 : OptReplay.Span certDb 39981 39982 :=
  OptReplay.advanceRup certDb 39981 [(34747,467), (31772,491), (37179,402), (231,395), (2016,499), (7510,336), (7520,360), (4473,313), (38966,265), (39962,369), (14095,512)] (by decide +kernel)
private theorem r39982 : OptReplay.Span certDb 39982 39983 :=
  OptReplay.advanceRup certDb 39982 [(7571,506), (14095,264), (28597,418), (25752,305), (754,281), (24790,345), (38966,361), (7516,472), (7520,490), (243,441), (23825,411), (21389,512)] (by decide +kernel)
private theorem r39983 : OptReplay.Span certDb 39983 39984 :=
  OptReplay.advanceRup certDb 39983 [(658,321), (23492,451), (23491,443), (100,491), (7520,360), (4473,313), (7500,440), (243,473), (35186,417), (14110,512)] (by decide +kernel)
private theorem r39984 : OptReplay.Span certDb 39984 39985 :=
  OptReplay.advanceRup certDb 39984 [(39981,475), (19967,467), (32678,395), (7510,336), (39983,499), (7571,506), (39982,368), (28597,418), (39962,312), (494,345), (497,305), (5061,281), (4473,361), (7516,472), (7520,490), (243,441), (23825,411), (21389,512)] (by decide +kernel)
private theorem r39985 : OptReplay.Span certDb 39985 39986 :=
  OptReplay.advanceRup certDb 39985 [(21378,256), (662,337), (7510,466), (34306,312), (4130,345), (3626,377), (7516,472), (39949,440), (243,512)] (by decide +kernel)
private theorem r39986 : OptReplay.Span certDb 39986 39987 :=
  OptReplay.advanceRup certDb 39986 [(21378,256), (39980,465), (39981,475), (39984,403), (22399,507), (7470,272), (662,337), (26490,321), (24653,265), (753,281), (7510,466), (19984,499), (39985,369), (26690,313), (14095,394), (25214,491), (2930,419), (7520,360), (4450,353), (4505,289), (34674,304), (7480,344), (27451,377), (7478,416), (5315,297), (35186,441), (26723,512)] (by decide +kernel)
private theorem r39987 : OptReplay.Span certDb 39987 39988 :=
  OptReplay.advanceRup certDb 39987 [(22399,507), (39940,385), (751,259), (32596,347), (674,331), (27415,427), (19984,499), (39949,313), (34759,490), (7500,442), (37270,418), (2377,512)] (by decide +kernel)
private theorem r39988 : OptReplay.Span certDb 39988 39989 :=
  OptReplay.advanceRup certDb 39988 [(7510,336), (19934,443), (36802,313), (7500,512)] (by decide +kernel)
private theorem r39989 : OptReplay.Span certDb 39989 39990 :=
  OptReplay.advanceRup certDb 39989 [(751,259), (39940,385), (21378,256), (24790,265), (32449,377), (22399,507), (39988,466), (27415,427), (39987,368), (32225,512)] (by decide +kernel)
private theorem r39990 : OptReplay.Span certDb 39990 39991 :=
  OptReplay.advanceRup certDb 39990 [(751,259), (39940,385), (21378,256), (32596,347), (7516,344), (24790,265), (39989,402), (19967,467), (7510,336), (31121,304), (23661,360), (36802,313), (5063,289), (7500,442), (19867,353), (2608,483), (7518,512)] (by decide +kernel)
private theorem r39991 : OptReplay.Span certDb 39991 39992 :=
  OptReplay.advanceRup certDb 39991 [(39975,458), (751,259), (32596,347), (7482,322), (38693,339), (25706,355), (34760,363), (39940,385), (21378,256), (25076,275), (674,331), (39980,465), (39986,400), (312,441), (1699,473), (1627,497), (1685,481), (39990,474), (26809,443), (34747,467), (31772,491), (7500,312), (7510,336), (7520,360), (4473,512)] (by decide +kernel)
private theorem r39992 : OptReplay.Span certDb 39992 39993 :=
  OptReplay.advanceRup certDb 39992 [(26809,443), (34747,467), (31772,491), (37179,402), (7500,312), (7510,336), (37351,451), (34562,321), (4473,361), (23434,512)] (by decide +kernel)
private theorem r39993 : OptReplay.Span certDb 39993 39994 :=
  OptReplay.advanceRup certDb 39993 [(24790,265), (7510,336), (39977,402), (36802,313), (23492,451), (7500,442), (34250,491), (2608,483), (32076,512)] (by decide +kernel)
private theorem r39994 : OptReplay.Span certDb 39994 39995 :=
  OptReplay.advanceRup certDb 39994 [(751,259), (39940,385), (21378,256), (32596,347), (25076,275), (674,331), (7482,322), (25706,355), (38693,339), (39975,458), (39991,488), (58,441), (1658,417), (1646,473), (27843,481), (1651,465), (1659,409), (34479,392), (32649,401), (163,457), (39992,475), (7516,344), (28468,321), (39993,466), (267,451), (19967,403), (20035,272), (4927,313), (4937,289), (7500,442), (7478,418), (2927,512)] (by decide +kernel)
private theorem r39995 : OptReplay.Span certDb 39995 39996 :=
  OptReplay.advanceRup certDb 39995 [(751,259), (25076,275), (4039,339), (4052,323), (7451,512)] (by decide +kernel)
private theorem r39996 : OptReplay.Span certDb 39996 39997 :=
  OptReplay.advanceRup certDb 39996 [(4098,353), (28468,321), (32516,329), (4091,361), (7503,512)] (by decide +kernel)
private theorem r39997 : OptReplay.Span certDb 39997 39998 :=
  OptReplay.advanceRup certDb 39997 [(19790,74), (23508,493), (1120,107), (1260,512)] (by decide +kernel)
private theorem r39998 : OptReplay.Span certDb 39998 39999 :=
  OptReplay.advanceRup certDb 39998 [(27317,451), (21381,402), (332,411), (2608,483), (34250,491), (37976,506), (28597,418), (16942,509), (39997,429), (33386,501), (1263,114), (37482,492), (33491,107), (37129,67), (32485,75), (20120,27), (25259,445), (32117,3), (1236,412), (28727,388), (38956,476), (2255,485), (19639,512)] (by decide +kernel)
private theorem r39999 : OptReplay.Span certDb 39999 40000 :=
  OptReplay.advanceRup certDb 39999 [(28597,418), (16942,509), (36817,107), (32485,75), (1260,492), (32117,3), (39031,389), (28727,512)] (by decide +kernel)
private theorem r40000 : OptReplay.Span certDb 40000 40001 :=
  OptReplay.advanceRup certDb 40000 [(34250,491), (37976,506), (16942,509), (27317,451), (21381,402), (39998,420), (39999,115), (1263,500), (33386,428), (28635,512)] (by decide +kernel)
private theorem r40001 : OptReplay.Span certDb 40001 40002 :=
  OptReplay.advanceRup certDb 40001 [(1251,468), (40000,43), (7306,74), (23543,512)] (by decide +kernel)
private theorem r40002 : OptReplay.Span certDb 40002 40003 :=
  OptReplay.advanceRup certDb 40002 [(27317,451), (21381,402), (332,411), (37976,506), (28597,418), (40001,50), (6918,67), (39203,3), (1095,115), (38064,75), (19539,493), (7269,18), (1263,500), (32332,512)] (by decide +kernel)
private theorem r40003 : OptReplay.Span certDb 40003 40004 :=
  OptReplay.advanceRup certDb 40003 [(34843,39), (24108,512)] (by decide +kernel)
private theorem r40004 : OptReplay.Span certDb 40004 40005 :=
  OptReplay.advanceRup certDb 40004 [(7404,188), (7405,190), (862,175), (5576,247), (5786,231), (1243,172), (1264,244), (1258,228), (5668,512)] (by decide +kernel)
private theorem r40005 : OptReplay.Span certDb 40005 40006 :=
  OptReplay.advanceRup certDb 40005 [(1246,188), (1008,173), (5442,253), (8889,512)] (by decide +kernel)
private theorem r40006 : OptReplay.Span certDb 40006 40007 :=
  OptReplay.advanceRup certDb 40006 [(890,207), (5587,247), (5944,175), (1249,204), (1264,244), (1243,172), (5695,512)] (by decide +kernel)
private theorem r40007 : OptReplay.Span certDb 40007 40008 :=
  OptReplay.advanceRup certDb 40007 [(6119,213), (5980,229), (6173,173), (1252,214), (1258,230), (1243,174), (5944,512)] (by decide +kernel)
private theorem r40008 : OptReplay.Span certDb 40008 40009 :=
  OptReplay.advanceRup certDb 40008 [(39382,183), (38108,15), (1047,119), (1055,31), (35024,63), (1053,87), (7281,110), (39655,39), (35104,103), (1051,47), (25251,71), (32527,79), (37544,229), (33429,206), (1258,230), (33742,239), (890,159), (1237,156), (33614,151), (1234,148), (7375,190), (33070,165), (1037,141), (33304,245), (37024,512)] (by decide +kernel)
private theorem r40009 : OptReplay.Span certDb 40009 40010 :=
  OptReplay.advanceRup certDb 40009 [(27317,451), (21381,402), (332,411), (1236,26), (1257,484), (1251,468), (34250,491), (37976,506), (28597,418), (16942,509), (1263,114), (37492,389), (19893,91), (36866,444), (1254,476), (21328,461), (19906,512)] (by decide +kernel)
private theorem r40010 : OptReplay.Span certDb 40010 40011 :=
  OptReplay.advanceRup certDb 40010 [(27317,451), (21381,402), (2608,483), (1257,484), (1251,468), (37976,506), (16942,509), (40009,500), (27224,477), (33386,428), (31982,461), (1907,397), (7543,512)] (by decide +kernel)
private theorem r40011 : OptReplay.Span certDb 40011 40012 :=
  OptReplay.advanceRup certDb 40011 [(27317,451), (21381,402), (2608,483), (1257,484), (1251,468), (332,411), (34250,491), (37976,506), (16942,509), (40010,412), (22433,477), (1254,90), (19893,115), (1263,500), (33386,428), (1904,445), (25094,512)] (by decide +kernel)
private theorem r40012 : OptReplay.Span certDb 40012 40013 :=
  OptReplay.advanceRup certDb 40012 [(27817,91), (1061,99), (26333,107), (1254,476), (1257,484), (1260,492), (28557,512)] (by decide +kernel)
private theorem r40013 : OptReplay.Span certDb 40013 40014 :=
  OptReplay.advanceRup certDb 40013 [(22634,115), (27317,451), (21381,402), (332,411), (37976,506), (28597,418), (1254,476), (33946,493), (31547,99), (26533,461), (24508,397), (23576,437), (1257,484), (38473,512)] (by decide +kernel)
private theorem r40014 : OptReplay.Span certDb 40014 40015 :=
  OptReplay.advanceRup certDb 40014 [(27317,451), (21381,402), (332,411), (2608,483), (34250,491), (37976,506), (31446,395), (28597,418), (16942,509), (33386,428), (22634,115), (40013,90), (35791,123), (1157,67), (37905,75), (17853,99), (7320,106), (1257,484), (26203,11), (85,493), (1907,397), (1908,389), (16462,18), (23427,2), (1184,512)] (by decide +kernel)
private theorem r40015 : OptReplay.Span certDb 40015 40016 :=
  OptReplay.advanceRup certDb 40015 [(739,295), (729,303), (755,279), (34710,343), (27365,287), (32522,375), (507,335), (18976,447), (18968,317), (32341,319), (7501,512)] (by decide +kernel)
private theorem r40016 : OptReplay.Span certDb 40016 40017 :=
  OptReplay.advanceRup certDb 40016 [(1037,141), (1009,189), (784,253), (905,133), (5977,213), (5847,237), (5987,197), (5672,245), (37093,215), (1252,512)] (by decide +kernel)
private theorem r40017 : OptReplay.Span certDb 40017 40018 :=
  OptReplay.advanceRup certDb 40017 [(33654,231), (1258,512)] (by decide +kernel)
private theorem r40018 : OptReplay.Span certDb 40018 40019 :=
  OptReplay.advanceRup certDb 40018 [(21315,319), (22245,375), (7468,270), (34753,335), (739,295), (32420,327), (17543,512)] (by decide +kernel)
private theorem r40019 : OptReplay.Span certDb 40019 40020 :=
  OptReplay.advanceRup certDb 40019 [(40018,278), (3299,383), (32018,512)] (by decide +kernel)
private theorem r40020 : OptReplay.Span certDb 40020 40021 :=
  OptReplay.advanceRup certDb 40020 [(4767,335), (4559,359), (13987,512)] (by decide +kernel)
private theorem r40021 : OptReplay.Span certDb 40021 40022 :=
  OptReplay.advanceRup certDb 40021 [(1152,63), (34821,31), (39655,512)] (by decide +kernel)
private theorem r40022 : OptReplay.Span certDb 40022 40023 :=
  OptReplay.advanceRup certDb 40022 [(590,319), (4786,311), (4212,367), (36200,119), (13971,358), (36206,94), (3265,383), (40008,127), (7345,512)] (by decide +kernel)
private theorem r40023 : OptReplay.Span certDb 40023 40024 :=
  OptReplay.advanceRup certDb 40023 [(39418,207), (1249,204), (982,141), (35103,252), (38859,165), (5469,173), (794,133), (7353,512)] (by decide +kernel)
private theorem r40024 : OptReplay.Span certDb 40024 40025 :=
  OptReplay.advanceRup certDb 40024 [(39757,135), (39382,183), (1237,156), (1252,214), (40023,231), (39404,191), (1258,228), (7358,254), (7375,150), (784,253), (5345,239), (34198,512)] (by decide +kernel)
private theorem r40025 : OptReplay.Span certDb 40025 40026 :=
  OptReplay.advanceRup certDb 40025 [(890,207), (5946,151), (1249,204), (1234,148), (6119,512)] (by decide +kernel)
private theorem r40026 : OptReplay.Span certDb 40026 40027 :=
  OptReplay.advanceRup certDb 40026 [(5980,205), (6128,173), (5443,253), (1249,206), (37192,191), (34999,512)] (by decide +kernel)
private theorem r40027 : OptReplay.Span certDb 40027 40028 :=
  OptReplay.advanceRup certDb 40027 [(39382,183), (39303,103), (37284,31), (34619,87), (40008,127), (40025,231), (1258,228), (7388,166), (40026,149), (1234,150), (6104,207), (35704,191), (6116,175), (6035,223), (35261,512)] (by decide +kernel)
private theorem r40028 : OptReplay.Span certDb 40028 40029 :=
  OptReplay.advanceRup certDb 40028 [(37284,31), (34606,79), (40008,127), (7309,110), (40027,189), (1246,190), (6102,207), (37192,172), (1249,204), (959,512)] (by decide +kernel)
private theorem r40029 : OptReplay.Span certDb 40029 40030 :=
  OptReplay.advanceRup certDb 40029 [(923,223), (774,255), (7425,512)] (by decide +kernel)
private theorem r40030 : OptReplay.Span certDb 40030 40031 :=
  OptReplay.advanceRup certDb 40030 [(39406,190), (34847,247), (33090,207), (40029,214), (1249,204), (6112,175), (959,173), (1243,512)] (by decide +kernel)
private theorem r40031 : OptReplay.Span certDb 40031 40032 :=
  OptReplay.advanceRup certDb 40031 [(40030,213), (1252,214), (40023,231), (1258,228), (39404,191), (899,205), (903,181), (1246,188), (7396,172), (5988,512)] (by decide +kernel)
private theorem r40032 : OptReplay.Span certDb 40032 40033 :=
  OptReplay.advanceRup certDb 40032 [(1263,114), (26022,75), (1100,51), (38485,91), (1063,123), (22677,436), (1254,476), (38508,3), (38609,493), (28727,388), (18955,512)] (by decide +kernel)
private theorem r40033 : OptReplay.Span certDb 40033 40034 :=
  OptReplay.advanceRup certDb 40033 [(27317,451), (21381,402), (332,411), (2608,483), (34250,491), (37976,506), (28597,418), (16942,509), (40032,500), (33386,428), (86,493), (36060,453), (31288,389), (26247,437), (31282,445), (1968,421), (1260,106), (7555,476), (17046,27), (34473,413), (1236,512)] (by decide +kernel)
private theorem r40034 : OptReplay.Span certDb 40034 40035 :=
  OptReplay.advanceRup certDb 40034 [(33386,428), (1949,512)] (by decide +kernel)
private theorem r40035 : OptReplay.Span certDb 40035 40036 :=
  OptReplay.advanceRup certDb 40035 [(27357,437), (32768,428), (39811,476), (37614,115), (39024,493), (36433,397), (39772,445), (35907,413), (28338,512)] (by decide +kernel)
private theorem r40036 : OptReplay.Span certDb 40036 40037 :=
  OptReplay.advanceRup certDb 40036 [(37976,506), (28597,418), (27317,451), (21381,402), (2057,411), (100,491), (25628,483), (23491,443), (16942,509), (39870,469), (40035,500), (22634,115), (34959,477), (37377,485), (86,493), (16854,512)] (by decide +kernel)
private theorem r40037 : OptReplay.Span certDb 40037 40038 :=
  OptReplay.advanceRup certDb 40037 [(37976,506), (16942,509), (22634,115), (34959,477), (86,493), (36060,453), (31282,445), (23228,421), (7555,512)] (by decide +kernel)
private theorem r40038 : OptReplay.Span certDb 40038 40039 :=
  OptReplay.advanceRup certDb 40038 [(7572,468), (31270,445), (23228,421), (261,453), (7555,512)] (by decide +kernel)
private theorem r40039 : OptReplay.Span certDb 40039 40040 :=
  OptReplay.advanceRup certDb 40039 [(1245,58), (22518,82), (24244,90), (31814,3), (26759,512)] (by decide +kernel)
private theorem r40040 : OptReplay.Span certDb 40040 40041 :=
  OptReplay.advanceRup certDb 40040 [(37976,506), (28597,418), (16942,509), (40039,444), (38348,469), (326,413), (32745,428), (3166,389), (324,437), (1251,82), (1236,26), (17046,512)] (by decide +kernel)
private theorem r40041 : OptReplay.Span certDb 40041 40042 :=
  OptReplay.advanceRup certDb 40041 [(36815,484), (36795,512)] (by decide +kernel)
private theorem r40042 : OptReplay.Span certDb 40042 40043 :=
  OptReplay.advanceRup certDb 40042 [(37976,506), (28597,418), (27317,451), (21381,402), (2057,411), (100,491), (25628,483), (23491,443), (16942,509), (40036,461), (40037,501), (40041,493), (1260,106), (40038,476), (40040,114), (22590,91), (36817,99), (35067,11), (1257,484), (34549,75), (7280,26), (19889,512)] (by decide +kernel)
private theorem r40043 : OptReplay.Span certDb 40043 40044 :=
  OptReplay.advanceRup certDb 40043 [(6531,119), (6997,71), (7342,374), (7319,326), (37465,512)] (by decide +kernel)
private theorem r40044 : OptReplay.Span certDb 40044 40045 :=
  OptReplay.advanceRup certDb 40044 [(40008,127), (7288,54), (37877,6), (40043,47), (7305,302), (7309,110), (5319,287), (719,311), (38222,327), (37361,71), (7319,512)] (by decide +kernel)
private theorem r40045 : OptReplay.Span certDb 40045 40046 :=
  OptReplay.advanceRup certDb 40045 [(7324,334), (40044,62), (37031,119), (26696,71), (7342,374), (7319,326), (37465,512)] (by decide +kernel)
private theorem r40046 : OptReplay.Span certDb 40046 40047 :=
  OptReplay.advanceRup certDb 40046 [(40008,127), (40045,78), (24027,103), (1147,71), (7273,6), (7319,326), (39278,303), (39279,334), (7305,46), (40043,512)] (by decide +kernel)
private theorem r40047 : OptReplay.Span certDb 40047 40048 :=
  OptReplay.advanceRup certDb 40047 [(37465,327), (3223,319), (13973,512)] (by decide +kernel)
private theorem r40048 : OptReplay.Span certDb 40048 40049 :=
  OptReplay.advanceRup certDb 40048 [(24855,334), (40047,512)] (by decide +kernel)
private theorem r40049 : OptReplay.Span certDb 40049 40050 :=
  OptReplay.advanceRup certDb 40049 [(7286,278), (24881,343), (27624,311), (40048,38), (3233,287), (3229,303), (3235,263), (3223,319), (35072,327), (7305,46), (36199,7), (7319,70), (20444,111), (16560,86), (34974,512)] (by decide +kernel)
private theorem r40050 : OptReplay.Span certDb 40050 40051 :=
  OptReplay.advanceRup certDb 40050 [(37406,55), (1109,79), (13977,512)] (by decide +kernel)
private theorem r40051 : OptReplay.Span certDb 40051 40052 :=
  OptReplay.advanceRup certDb 40051 [(3342,287), (3337,311), (5079,335), (32529,512)] (by decide +kernel)
private theorem r40052 : OptReplay.Span certDb 40052 40053 :=
  OptReplay.advanceRup certDb 40052 [(39382,183), (7368,206), (7375,190), (36486,512)] (by decide +kernel)
private theorem r40053 : OptReplay.Span certDb 40053 40054 :=
  OptReplay.advanceRup certDb 40053 [(1258,228), (7414,198), (38816,512)] (by decide +kernel)
private theorem r40054 : OptReplay.Span certDb 40054 40055 :=
  OptReplay.advanceRup certDb 40054 [(5587,215), (5583,223), (5595,191), (1252,212), (1255,220), (1246,188), (5849,512)] (by decide +kernel)
private theorem r40055 : OptReplay.Span certDb 40055 40056 :=
  OptReplay.advanceRup certDb 40055 [(6558,31), (26727,103), (33212,126), (1047,95), (1087,87), (38806,231), (863,191), (35772,175), (39516,512)] (by decide +kernel)
private theorem r40056 : OptReplay.Span certDb 40056 40057 :=
  OptReplay.advanceRup certDb 40056 [(1734,417), (1698,473), (14110,512)] (by decide +kernel)
private theorem r40057 : OptReplay.Span certDb 40057 40058 :=
  OptReplay.advanceRup certDb 40057 [(35889,239), (19173,237), (1261,512)] (by decide +kernel)
private theorem r40058 : OptReplay.Span certDb 40058 40059 :=
  OptReplay.advanceRup certDb 40058 [(35889,239), (40057,173), (1261,236), (1243,174), (19213,191), (950,215), (6162,159), (1246,188), (1252,212), (1237,156), (5849,221), (5866,181), (5839,229), (1255,222), (33178,512)] (by decide +kernel)
private theorem r40059 : OptReplay.Span certDb 40059 40060 :=
  OptReplay.advanceRup certDb 40059 [(783,253), (873,189), (5841,229), (5878,157), (36946,512)] (by decide +kernel)
private theorem r40060 : OptReplay.Span certDb 40060 40061 :=
  OptReplay.advanceRup certDb 40060 [(33090,159), (19290,167), (1237,156), (17519,512)] (by decide +kernel)
private theorem r40061 : OptReplay.Span certDb 40061 40062 :=
  OptReplay.advanceRup certDb 40061 [(39382,183), (783,253), (873,189), (6558,31), (39872,71), (6556,47), (1087,87), (1079,111), (1089,55), (40060,191), (1246,62), (7153,15), (25086,6), (40003,127), (34843,39), (21724,255), (32964,212), (7399,238), (5835,229), (33742,231), (1258,512)] (by decide +kernel)
private theorem r40062 : OptReplay.Span certDb 40062 40063 :=
  OptReplay.advanceRup certDb 40062 [(1087,87), (40061,102), (1046,127), (29161,15), (6884,7), (37460,512)] (by decide +kernel)
private theorem r40063 : OptReplay.Span certDb 40063 40064 :=
  OptReplay.advanceRup certDb 40063 [(6558,31), (6556,47), (37959,7), (1047,127), (39303,103), (7273,512)] (by decide +kernel)
private theorem r40064 : OptReplay.Span certDb 40064 40065 :=
  OptReplay.advanceRup certDb 40064 [(40063,95), (6558,31), (1087,87), (1089,55), (873,189), (40062,174), (950,215), (36048,150), (6162,159), (6159,191), (1252,212), (19173,62), (35234,229), (35235,230), (5850,221), (5644,245), (7153,15), (32959,164), (5950,167), (25086,6), (17521,102), (6884,512)] (by decide +kernel)
private theorem r40065 : OptReplay.Span certDb 40065 40066 :=
  OptReplay.advanceRup certDb 40065 [(40063,95), (1087,87), (1046,127), (29161,15), (6884,7), (37460,512)] (by decide +kernel)
private theorem r40066 : OptReplay.Span certDb 40066 40067 :=
  OptReplay.advanceRup certDb 40066 [(40065,103), (40063,95), (6558,31), (6556,47), (1087,87), (1079,111), (1089,55), (40058,151), (36048,175), (1243,172), (40064,237), (1261,238), (33742,231), (36486,191), (1258,228), (1246,188), (33431,149), (17552,213), (38946,197), (5668,245), (1004,181), (39812,512)] (by decide +kernel)
private theorem r40067 : OptReplay.Span certDb 40067 40068 :=
  OptReplay.advanceRup certDb 40067 [(39382,183), (40063,95), (6558,31), (1087,87), (1089,55), (39516,230), (7375,158), (8886,156), (5779,223), (934,221), (1255,512)] (by decide +kernel)
private theorem r40068 : OptReplay.Span certDb 40068 40069 :=
  OptReplay.advanceRup certDb 40068 [(39382,183), (7398,214), (1079,111), (1261,238), (40063,95), (6558,31), (39872,71), (1004,181), (40067,190), (37191,220), (931,197), (934,157), (8901,230), (1237,158), (5786,512)] (by decide +kernel)
private theorem r40069 : OptReplay.Span certDb 40069 40070 :=
  OptReplay.advanceRup certDb 40069 [(39382,183), (1237,156), (16468,148), (6069,512)] (by decide +kernel)
private theorem r40070 : OptReplay.Span certDb 40070 40071 :=
  OptReplay.advanceRup certDb 40070 [(39382,183), (1087,87), (6558,31), (39872,71), (40063,95), (32408,38), (40065,103), (7273,126), (23788,63), (40066,207), (1079,111), (1261,238), (40055,151), (1090,15), (1089,55), (7398,214), (40068,189), (36973,220), (1246,190), (37182,223), (22860,196), (6066,181), (928,205), (40069,158), (5786,231), (7388,166), (1258,228), (38836,143), (5966,157), (16465,140), (7374,148), (8640,512)] (by decide +kernel)
private theorem r40071 : OptReplay.Span certDb 40071 40072 :=
  OptReplay.advanceRup certDb 40071 [(1087,87), (6558,31), (39872,71), (40063,95), (32408,38), (40065,103), (7273,126), (23788,63), (40066,207), (1079,111), (1261,238), (40055,151), (40070,174), (38558,214), (38785,223), (862,191), (5782,231), (1255,220), (1246,188), (8901,196), (931,512)] (by decide +kernel)
private theorem r40072 : OptReplay.Span certDb 40072 40073 :=
  OptReplay.advanceRup certDb 40072 [(1087,87), (6558,31), (39872,71), (40063,95), (32408,38), (40065,103), (7273,126), (23788,63), (40066,207), (1090,15), (40071,236), (873,189), (869,205), (875,141), (1246,190), (22854,220), (5858,157), (5850,213), (5855,197), (1237,158), (1252,214), (923,223), (6112,175), (16465,142), (8898,166), (35736,238), (38836,512)] (by decide +kernel)
private theorem r40073 : OptReplay.Span certDb 40073 40074 :=
  OptReplay.advanceRup certDb 40073 [(929,205), (5832,229), (5860,149), (5856,197), (8895,180), (37068,212), (6055,512)] (by decide +kernel)
private theorem r40074 : OptReplay.Span certDb 40074 40075 :=
  OptReplay.advanceRup certDb 40074 [(39382,183), (1246,190), (1002,167), (7388,230), (5954,159), (1237,156), (33626,245), (40073,221), (8882,140), (37191,215), (5848,229), (870,205), (1252,212), (32959,164), (37396,512)] (by decide +kernel)
private theorem r40075 : OptReplay.Span certDb 40075 40076 :=
  OptReplay.advanceRup certDb 40075 [(39382,183), (1002,167), (7388,230), (5954,159), (1237,156), (1006,181), (5839,229), (8895,512)] (by decide +kernel)
private theorem r40076 : OptReplay.Span certDb 40076 40077 :=
  OptReplay.advanceRup certDb 40076 [(1237,156), (33626,245), (5870,205), (1006,181), (5839,229), (7396,212), (7386,164), (34057,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 36877 40077 :=
  (OptReplay.join certDb 36877 38477 40077 (OptReplay.join certDb 36877 37677 38477 (OptReplay.join certDb 36877 37277 37677 (OptReplay.join certDb 36877 37077 37277 (OptReplay.join certDb 36877 36977 37077 (OptReplay.join certDb 36877 36927 36977 (OptReplay.join certDb 36877 36902 36927 (OptReplay.join certDb 36877 36889 36902 (OptReplay.join certDb 36877 36883 36889 (OptReplay.join certDb 36877 36880 36883 (OptReplay.join certDb 36877 36878 36880 r36877 (OptReplay.join certDb 36878 36879 36880 r36878 r36879)) (OptReplay.join certDb 36880 36881 36883 r36880 (OptReplay.join certDb 36881 36882 36883 r36881 r36882))) (OptReplay.join certDb 36883 36886 36889 (OptReplay.join certDb 36883 36884 36886 r36883 (OptReplay.join certDb 36884 36885 36886 r36884 r36885)) (OptReplay.join certDb 36886 36887 36889 r36886 (OptReplay.join certDb 36887 36888 36889 r36887 r36888)))) (OptReplay.join certDb 36889 36895 36902 (OptReplay.join certDb 36889 36892 36895 (OptReplay.join certDb 36889 36890 36892 r36889 (OptReplay.join certDb 36890 36891 36892 r36890 r36891)) (OptReplay.join certDb 36892 36893 36895 r36892 (OptReplay.join certDb 36893 36894 36895 r36893 r36894))) (OptReplay.join certDb 36895 36898 36902 (OptReplay.join certDb 36895 36896 36898 r36895 (OptReplay.join certDb 36896 36897 36898 r36896 r36897)) (OptReplay.join certDb 36898 36900 36902 (OptReplay.join certDb 36898 36899 36900 r36898 r36899) (OptReplay.join certDb 36900 36901 36902 r36900 r36901))))) (OptReplay.join certDb 36902 36914 36927 (OptReplay.join certDb 36902 36908 36914 (OptReplay.join certDb 36902 36905 36908 (OptReplay.join certDb 36902 36903 36905 r36902 (OptReplay.join certDb 36903 36904 36905 r36903 r36904)) (OptReplay.join certDb 36905 36906 36908 r36905 (OptReplay.join certDb 36906 36907 36908 r36906 r36907))) (OptReplay.join certDb 36908 36911 36914 (OptReplay.join certDb 36908 36909 36911 r36908 (OptReplay.join certDb 36909 36910 36911 r36909 r36910)) (OptReplay.join certDb 36911 36912 36914 r36911 (OptReplay.join certDb 36912 36913 36914 r36912 r36913)))) (OptReplay.join certDb 36914 36920 36927 (OptReplay.join certDb 36914 36917 36920 (OptReplay.join certDb 36914 36915 36917 r36914 (OptReplay.join certDb 36915 36916 36917 r36915 r36916)) (OptReplay.join certDb 36917 36918 36920 r36917 (OptReplay.join certDb 36918 36919 36920 r36918 r36919))) (OptReplay.join certDb 36920 36923 36927 (OptReplay.join certDb 36920 36921 36923 r36920 (OptReplay.join certDb 36921 36922 36923 r36921 r36922)) (OptReplay.join certDb 36923 36925 36927 (OptReplay.join certDb 36923 36924 36925 r36923 r36924) (OptReplay.join certDb 36925 36926 36927 r36925 r36926)))))) (OptReplay.join certDb 36927 36952 36977 (OptReplay.join certDb 36927 36939 36952 (OptReplay.join certDb 36927 36933 36939 (OptReplay.join certDb 36927 36930 36933 (OptReplay.join certDb 36927 36928 36930 r36927 (OptReplay.join certDb 36928 36929 36930 r36928 r36929)) (OptReplay.join certDb 36930 36931 36933 r36930 (OptReplay.join certDb 36931 36932 36933 r36931 r36932))) (OptReplay.join certDb 36933 36936 36939 (OptReplay.join certDb 36933 36934 36936 r36933 (OptReplay.join certDb 36934 36935 36936 r36934 r36935)) (OptReplay.join certDb 36936 36937 36939 r36936 (OptReplay.join certDb 36937 36938 36939 r36937 r36938)))) (OptReplay.join certDb 36939 36945 36952 (OptReplay.join certDb 36939 36942 36945 (OptReplay.join certDb 36939 36940 36942 r36939 (OptReplay.join certDb 36940 36941 36942 r36940 r36941)) (OptReplay.join certDb 36942 36943 36945 r36942 (OptReplay.join certDb 36943 36944 36945 r36943 r36944))) (OptReplay.join certDb 36945 36948 36952 (OptReplay.join certDb 36945 36946 36948 r36945 (OptReplay.join certDb 36946 36947 36948 r36946 r36947)) (OptReplay.join certDb 36948 36950 36952 (OptReplay.join certDb 36948 36949 36950 r36948 r36949) (OptReplay.join certDb 36950 36951 36952 r36950 r36951))))) (OptReplay.join certDb 36952 36964 36977 (OptReplay.join certDb 36952 36958 36964 (OptReplay.join certDb 36952 36955 36958 (OptReplay.join certDb 36952 36953 36955 r36952 (OptReplay.join certDb 36953 36954 36955 r36953 r36954)) (OptReplay.join certDb 36955 36956 36958 r36955 (OptReplay.join certDb 36956 36957 36958 r36956 r36957))) (OptReplay.join certDb 36958 36961 36964 (OptReplay.join certDb 36958 36959 36961 r36958 (OptReplay.join certDb 36959 36960 36961 r36959 r36960)) (OptReplay.join certDb 36961 36962 36964 r36961 (OptReplay.join certDb 36962 36963 36964 r36962 r36963)))) (OptReplay.join certDb 36964 36970 36977 (OptReplay.join certDb 36964 36967 36970 (OptReplay.join certDb 36964 36965 36967 r36964 (OptReplay.join certDb 36965 36966 36967 r36965 r36966)) (OptReplay.join certDb 36967 36968 36970 r36967 (OptReplay.join certDb 36968 36969 36970 r36968 r36969))) (OptReplay.join certDb 36970 36973 36977 (OptReplay.join certDb 36970 36971 36973 r36970 (OptReplay.join certDb 36971 36972 36973 r36971 r36972)) (OptReplay.join certDb 36973 36975 36977 (OptReplay.join certDb 36973 36974 36975 r36973 r36974) (OptReplay.join certDb 36975 36976 36977 r36975 r36976))))))) (OptReplay.join certDb 36977 37027 37077 (OptReplay.join certDb 36977 37002 37027 (OptReplay.join certDb 36977 36989 37002 (OptReplay.join certDb 36977 36983 36989 (OptReplay.join certDb 36977 36980 36983 (OptReplay.join certDb 36977 36978 36980 r36977 (OptReplay.join certDb 36978 36979 36980 r36978 r36979)) (OptReplay.join certDb 36980 36981 36983 r36980 (OptReplay.join certDb 36981 36982 36983 r36981 r36982))) (OptReplay.join certDb 36983 36986 36989 (OptReplay.join certDb 36983 36984 36986 r36983 (OptReplay.join certDb 36984 36985 36986 r36984 r36985)) (OptReplay.join certDb 36986 36987 36989 r36986 (OptReplay.join certDb 36987 36988 36989 r36987 r36988)))) (OptReplay.join certDb 36989 36995 37002 (OptReplay.join certDb 36989 36992 36995 (OptReplay.join certDb 36989 36990 36992 r36989 (OptReplay.join certDb 36990 36991 36992 r36990 r36991)) (OptReplay.join certDb 36992 36993 36995 r36992 (OptReplay.join certDb 36993 36994 36995 r36993 r36994))) (OptReplay.join certDb 36995 36998 37002 (OptReplay.join certDb 36995 36996 36998 r36995 (OptReplay.join certDb 36996 36997 36998 r36996 r36997)) (OptReplay.join certDb 36998 37000 37002 (OptReplay.join certDb 36998 36999 37000 r36998 r36999) (OptReplay.join certDb 37000 37001 37002 r37000 r37001))))) (OptReplay.join certDb 37002 37014 37027 (OptReplay.join certDb 37002 37008 37014 (OptReplay.join certDb 37002 37005 37008 (OptReplay.join certDb 37002 37003 37005 r37002 (OptReplay.join certDb 37003 37004 37005 r37003 r37004)) (OptReplay.join certDb 37005 37006 37008 r37005 (OptReplay.join certDb 37006 37007 37008 r37006 r37007))) (OptReplay.join certDb 37008 37011 37014 (OptReplay.join certDb 37008 37009 37011 r37008 (OptReplay.join certDb 37009 37010 37011 r37009 r37010)) (OptReplay.join certDb 37011 37012 37014 r37011 (OptReplay.join certDb 37012 37013 37014 r37012 r37013)))) (OptReplay.join certDb 37014 37020 37027 (OptReplay.join certDb 37014 37017 37020 (OptReplay.join certDb 37014 37015 37017 r37014 (OptReplay.join certDb 37015 37016 37017 r37015 r37016)) (OptReplay.join certDb 37017 37018 37020 r37017 (OptReplay.join certDb 37018 37019 37020 r37018 r37019))) (OptReplay.join certDb 37020 37023 37027 (OptReplay.join certDb 37020 37021 37023 r37020 (OptReplay.join certDb 37021 37022 37023 r37021 r37022)) (OptReplay.join certDb 37023 37025 37027 (OptReplay.join certDb 37023 37024 37025 r37023 r37024) (OptReplay.join certDb 37025 37026 37027 r37025 r37026)))))) (OptReplay.join certDb 37027 37052 37077 (OptReplay.join certDb 37027 37039 37052 (OptReplay.join certDb 37027 37033 37039 (OptReplay.join certDb 37027 37030 37033 (OptReplay.join certDb 37027 37028 37030 r37027 (OptReplay.join certDb 37028 37029 37030 r37028 r37029)) (OptReplay.join certDb 37030 37031 37033 r37030 (OptReplay.join certDb 37031 37032 37033 r37031 r37032))) (OptReplay.join certDb 37033 37036 37039 (OptReplay.join certDb 37033 37034 37036 r37033 (OptReplay.join certDb 37034 37035 37036 r37034 r37035)) (OptReplay.join certDb 37036 37037 37039 r37036 (OptReplay.join certDb 37037 37038 37039 r37037 r37038)))) (OptReplay.join certDb 37039 37045 37052 (OptReplay.join certDb 37039 37042 37045 (OptReplay.join certDb 37039 37040 37042 r37039 (OptReplay.join certDb 37040 37041 37042 r37040 r37041)) (OptReplay.join certDb 37042 37043 37045 r37042 (OptReplay.join certDb 37043 37044 37045 r37043 r37044))) (OptReplay.join certDb 37045 37048 37052 (OptReplay.join certDb 37045 37046 37048 r37045 (OptReplay.join certDb 37046 37047 37048 r37046 r37047)) (OptReplay.join certDb 37048 37050 37052 (OptReplay.join certDb 37048 37049 37050 r37048 r37049) (OptReplay.join certDb 37050 37051 37052 r37050 r37051))))) (OptReplay.join certDb 37052 37064 37077 (OptReplay.join certDb 37052 37058 37064 (OptReplay.join certDb 37052 37055 37058 (OptReplay.join certDb 37052 37053 37055 r37052 (OptReplay.join certDb 37053 37054 37055 r37053 r37054)) (OptReplay.join certDb 37055 37056 37058 r37055 (OptReplay.join certDb 37056 37057 37058 r37056 r37057))) (OptReplay.join certDb 37058 37061 37064 (OptReplay.join certDb 37058 37059 37061 r37058 (OptReplay.join certDb 37059 37060 37061 r37059 r37060)) (OptReplay.join certDb 37061 37062 37064 r37061 (OptReplay.join certDb 37062 37063 37064 r37062 r37063)))) (OptReplay.join certDb 37064 37070 37077 (OptReplay.join certDb 37064 37067 37070 (OptReplay.join certDb 37064 37065 37067 r37064 (OptReplay.join certDb 37065 37066 37067 r37065 r37066)) (OptReplay.join certDb 37067 37068 37070 r37067 (OptReplay.join certDb 37068 37069 37070 r37068 r37069))) (OptReplay.join certDb 37070 37073 37077 (OptReplay.join certDb 37070 37071 37073 r37070 (OptReplay.join certDb 37071 37072 37073 r37071 r37072)) (OptReplay.join certDb 37073 37075 37077 (OptReplay.join certDb 37073 37074 37075 r37073 r37074) (OptReplay.join certDb 37075 37076 37077 r37075 r37076)))))))) (OptReplay.join certDb 37077 37177 37277 (OptReplay.join certDb 37077 37127 37177 (OptReplay.join certDb 37077 37102 37127 (OptReplay.join certDb 37077 37089 37102 (OptReplay.join certDb 37077 37083 37089 (OptReplay.join certDb 37077 37080 37083 (OptReplay.join certDb 37077 37078 37080 r37077 (OptReplay.join certDb 37078 37079 37080 r37078 r37079)) (OptReplay.join certDb 37080 37081 37083 r37080 (OptReplay.join certDb 37081 37082 37083 r37081 r37082))) (OptReplay.join certDb 37083 37086 37089 (OptReplay.join certDb 37083 37084 37086 r37083 (OptReplay.join certDb 37084 37085 37086 r37084 r37085)) (OptReplay.join certDb 37086 37087 37089 r37086 (OptReplay.join certDb 37087 37088 37089 r37087 r37088)))) (OptReplay.join certDb 37089 37095 37102 (OptReplay.join certDb 37089 37092 37095 (OptReplay.join certDb 37089 37090 37092 r37089 (OptReplay.join certDb 37090 37091 37092 r37090 r37091)) (OptReplay.join certDb 37092 37093 37095 r37092 (OptReplay.join certDb 37093 37094 37095 r37093 r37094))) (OptReplay.join certDb 37095 37098 37102 (OptReplay.join certDb 37095 37096 37098 r37095 (OptReplay.join certDb 37096 37097 37098 r37096 r37097)) (OptReplay.join certDb 37098 37100 37102 (OptReplay.join certDb 37098 37099 37100 r37098 r37099) (OptReplay.join certDb 37100 37101 37102 r37100 r37101))))) (OptReplay.join certDb 37102 37114 37127 (OptReplay.join certDb 37102 37108 37114 (OptReplay.join certDb 37102 37105 37108 (OptReplay.join certDb 37102 37103 37105 r37102 (OptReplay.join certDb 37103 37104 37105 r37103 r37104)) (OptReplay.join certDb 37105 37106 37108 r37105 (OptReplay.join certDb 37106 37107 37108 r37106 r37107))) (OptReplay.join certDb 37108 37111 37114 (OptReplay.join certDb 37108 37109 37111 r37108 (OptReplay.join certDb 37109 37110 37111 r37109 r37110)) (OptReplay.join certDb 37111 37112 37114 r37111 (OptReplay.join certDb 37112 37113 37114 r37112 r37113)))) (OptReplay.join certDb 37114 37120 37127 (OptReplay.join certDb 37114 37117 37120 (OptReplay.join certDb 37114 37115 37117 r37114 (OptReplay.join certDb 37115 37116 37117 r37115 r37116)) (OptReplay.join certDb 37117 37118 37120 r37117 (OptReplay.join certDb 37118 37119 37120 r37118 r37119))) (OptReplay.join certDb 37120 37123 37127 (OptReplay.join certDb 37120 37121 37123 r37120 (OptReplay.join certDb 37121 37122 37123 r37121 r37122)) (OptReplay.join certDb 37123 37125 37127 (OptReplay.join certDb 37123 37124 37125 r37123 r37124) (OptReplay.join certDb 37125 37126 37127 r37125 r37126)))))) (OptReplay.join certDb 37127 37152 37177 (OptReplay.join certDb 37127 37139 37152 (OptReplay.join certDb 37127 37133 37139 (OptReplay.join certDb 37127 37130 37133 (OptReplay.join certDb 37127 37128 37130 r37127 (OptReplay.join certDb 37128 37129 37130 r37128 r37129)) (OptReplay.join certDb 37130 37131 37133 r37130 (OptReplay.join certDb 37131 37132 37133 r37131 r37132))) (OptReplay.join certDb 37133 37136 37139 (OptReplay.join certDb 37133 37134 37136 r37133 (OptReplay.join certDb 37134 37135 37136 r37134 r37135)) (OptReplay.join certDb 37136 37137 37139 r37136 (OptReplay.join certDb 37137 37138 37139 r37137 r37138)))) (OptReplay.join certDb 37139 37145 37152 (OptReplay.join certDb 37139 37142 37145 (OptReplay.join certDb 37139 37140 37142 r37139 (OptReplay.join certDb 37140 37141 37142 r37140 r37141)) (OptReplay.join certDb 37142 37143 37145 r37142 (OptReplay.join certDb 37143 37144 37145 r37143 r37144))) (OptReplay.join certDb 37145 37148 37152 (OptReplay.join certDb 37145 37146 37148 r37145 (OptReplay.join certDb 37146 37147 37148 r37146 r37147)) (OptReplay.join certDb 37148 37150 37152 (OptReplay.join certDb 37148 37149 37150 r37148 r37149) (OptReplay.join certDb 37150 37151 37152 r37150 r37151))))) (OptReplay.join certDb 37152 37164 37177 (OptReplay.join certDb 37152 37158 37164 (OptReplay.join certDb 37152 37155 37158 (OptReplay.join certDb 37152 37153 37155 r37152 (OptReplay.join certDb 37153 37154 37155 r37153 r37154)) (OptReplay.join certDb 37155 37156 37158 r37155 (OptReplay.join certDb 37156 37157 37158 r37156 r37157))) (OptReplay.join certDb 37158 37161 37164 (OptReplay.join certDb 37158 37159 37161 r37158 (OptReplay.join certDb 37159 37160 37161 r37159 r37160)) (OptReplay.join certDb 37161 37162 37164 r37161 (OptReplay.join certDb 37162 37163 37164 r37162 r37163)))) (OptReplay.join certDb 37164 37170 37177 (OptReplay.join certDb 37164 37167 37170 (OptReplay.join certDb 37164 37165 37167 r37164 (OptReplay.join certDb 37165 37166 37167 r37165 r37166)) (OptReplay.join certDb 37167 37168 37170 r37167 (OptReplay.join certDb 37168 37169 37170 r37168 r37169))) (OptReplay.join certDb 37170 37173 37177 (OptReplay.join certDb 37170 37171 37173 r37170 (OptReplay.join certDb 37171 37172 37173 r37171 r37172)) (OptReplay.join certDb 37173 37175 37177 (OptReplay.join certDb 37173 37174 37175 r37173 r37174) (OptReplay.join certDb 37175 37176 37177 r37175 r37176))))))) (OptReplay.join certDb 37177 37227 37277 (OptReplay.join certDb 37177 37202 37227 (OptReplay.join certDb 37177 37189 37202 (OptReplay.join certDb 37177 37183 37189 (OptReplay.join certDb 37177 37180 37183 (OptReplay.join certDb 37177 37178 37180 r37177 (OptReplay.join certDb 37178 37179 37180 r37178 r37179)) (OptReplay.join certDb 37180 37181 37183 r37180 (OptReplay.join certDb 37181 37182 37183 r37181 r37182))) (OptReplay.join certDb 37183 37186 37189 (OptReplay.join certDb 37183 37184 37186 r37183 (OptReplay.join certDb 37184 37185 37186 r37184 r37185)) (OptReplay.join certDb 37186 37187 37189 r37186 (OptReplay.join certDb 37187 37188 37189 r37187 r37188)))) (OptReplay.join certDb 37189 37195 37202 (OptReplay.join certDb 37189 37192 37195 (OptReplay.join certDb 37189 37190 37192 r37189 (OptReplay.join certDb 37190 37191 37192 r37190 r37191)) (OptReplay.join certDb 37192 37193 37195 r37192 (OptReplay.join certDb 37193 37194 37195 r37193 r37194))) (OptReplay.join certDb 37195 37198 37202 (OptReplay.join certDb 37195 37196 37198 r37195 (OptReplay.join certDb 37196 37197 37198 r37196 r37197)) (OptReplay.join certDb 37198 37200 37202 (OptReplay.join certDb 37198 37199 37200 r37198 r37199) (OptReplay.join certDb 37200 37201 37202 r37200 r37201))))) (OptReplay.join certDb 37202 37214 37227 (OptReplay.join certDb 37202 37208 37214 (OptReplay.join certDb 37202 37205 37208 (OptReplay.join certDb 37202 37203 37205 r37202 (OptReplay.join certDb 37203 37204 37205 r37203 r37204)) (OptReplay.join certDb 37205 37206 37208 r37205 (OptReplay.join certDb 37206 37207 37208 r37206 r37207))) (OptReplay.join certDb 37208 37211 37214 (OptReplay.join certDb 37208 37209 37211 r37208 (OptReplay.join certDb 37209 37210 37211 r37209 r37210)) (OptReplay.join certDb 37211 37212 37214 r37211 (OptReplay.join certDb 37212 37213 37214 r37212 r37213)))) (OptReplay.join certDb 37214 37220 37227 (OptReplay.join certDb 37214 37217 37220 (OptReplay.join certDb 37214 37215 37217 r37214 (OptReplay.join certDb 37215 37216 37217 r37215 r37216)) (OptReplay.join certDb 37217 37218 37220 r37217 (OptReplay.join certDb 37218 37219 37220 r37218 r37219))) (OptReplay.join certDb 37220 37223 37227 (OptReplay.join certDb 37220 37221 37223 r37220 (OptReplay.join certDb 37221 37222 37223 r37221 r37222)) (OptReplay.join certDb 37223 37225 37227 (OptReplay.join certDb 37223 37224 37225 r37223 r37224) (OptReplay.join certDb 37225 37226 37227 r37225 r37226)))))) (OptReplay.join certDb 37227 37252 37277 (OptReplay.join certDb 37227 37239 37252 (OptReplay.join certDb 37227 37233 37239 (OptReplay.join certDb 37227 37230 37233 (OptReplay.join certDb 37227 37228 37230 r37227 (OptReplay.join certDb 37228 37229 37230 r37228 r37229)) (OptReplay.join certDb 37230 37231 37233 r37230 (OptReplay.join certDb 37231 37232 37233 r37231 r37232))) (OptReplay.join certDb 37233 37236 37239 (OptReplay.join certDb 37233 37234 37236 r37233 (OptReplay.join certDb 37234 37235 37236 r37234 r37235)) (OptReplay.join certDb 37236 37237 37239 r37236 (OptReplay.join certDb 37237 37238 37239 r37237 r37238)))) (OptReplay.join certDb 37239 37245 37252 (OptReplay.join certDb 37239 37242 37245 (OptReplay.join certDb 37239 37240 37242 r37239 (OptReplay.join certDb 37240 37241 37242 r37240 r37241)) (OptReplay.join certDb 37242 37243 37245 r37242 (OptReplay.join certDb 37243 37244 37245 r37243 r37244))) (OptReplay.join certDb 37245 37248 37252 (OptReplay.join certDb 37245 37246 37248 r37245 (OptReplay.join certDb 37246 37247 37248 r37246 r37247)) (OptReplay.join certDb 37248 37250 37252 (OptReplay.join certDb 37248 37249 37250 r37248 r37249) (OptReplay.join certDb 37250 37251 37252 r37250 r37251))))) (OptReplay.join certDb 37252 37264 37277 (OptReplay.join certDb 37252 37258 37264 (OptReplay.join certDb 37252 37255 37258 (OptReplay.join certDb 37252 37253 37255 r37252 (OptReplay.join certDb 37253 37254 37255 r37253 r37254)) (OptReplay.join certDb 37255 37256 37258 r37255 (OptReplay.join certDb 37256 37257 37258 r37256 r37257))) (OptReplay.join certDb 37258 37261 37264 (OptReplay.join certDb 37258 37259 37261 r37258 (OptReplay.join certDb 37259 37260 37261 r37259 r37260)) (OptReplay.join certDb 37261 37262 37264 r37261 (OptReplay.join certDb 37262 37263 37264 r37262 r37263)))) (OptReplay.join certDb 37264 37270 37277 (OptReplay.join certDb 37264 37267 37270 (OptReplay.join certDb 37264 37265 37267 r37264 (OptReplay.join certDb 37265 37266 37267 r37265 r37266)) (OptReplay.join certDb 37267 37268 37270 r37267 (OptReplay.join certDb 37268 37269 37270 r37268 r37269))) (OptReplay.join certDb 37270 37273 37277 (OptReplay.join certDb 37270 37271 37273 r37270 (OptReplay.join certDb 37271 37272 37273 r37271 r37272)) (OptReplay.join certDb 37273 37275 37277 (OptReplay.join certDb 37273 37274 37275 r37273 r37274) (OptReplay.join certDb 37275 37276 37277 r37275 r37276))))))))) (OptReplay.join certDb 37277 37477 37677 (OptReplay.join certDb 37277 37377 37477 (OptReplay.join certDb 37277 37327 37377 (OptReplay.join certDb 37277 37302 37327 (OptReplay.join certDb 37277 37289 37302 (OptReplay.join certDb 37277 37283 37289 (OptReplay.join certDb 37277 37280 37283 (OptReplay.join certDb 37277 37278 37280 r37277 (OptReplay.join certDb 37278 37279 37280 r37278 r37279)) (OptReplay.join certDb 37280 37281 37283 r37280 (OptReplay.join certDb 37281 37282 37283 r37281 r37282))) (OptReplay.join certDb 37283 37286 37289 (OptReplay.join certDb 37283 37284 37286 r37283 (OptReplay.join certDb 37284 37285 37286 r37284 r37285)) (OptReplay.join certDb 37286 37287 37289 r37286 (OptReplay.join certDb 37287 37288 37289 r37287 r37288)))) (OptReplay.join certDb 37289 37295 37302 (OptReplay.join certDb 37289 37292 37295 (OptReplay.join certDb 37289 37290 37292 r37289 (OptReplay.join certDb 37290 37291 37292 r37290 r37291)) (OptReplay.join certDb 37292 37293 37295 r37292 (OptReplay.join certDb 37293 37294 37295 r37293 r37294))) (OptReplay.join certDb 37295 37298 37302 (OptReplay.join certDb 37295 37296 37298 r37295 (OptReplay.join certDb 37296 37297 37298 r37296 r37297)) (OptReplay.join certDb 37298 37300 37302 (OptReplay.join certDb 37298 37299 37300 r37298 r37299) (OptReplay.join certDb 37300 37301 37302 r37300 r37301))))) (OptReplay.join certDb 37302 37314 37327 (OptReplay.join certDb 37302 37308 37314 (OptReplay.join certDb 37302 37305 37308 (OptReplay.join certDb 37302 37303 37305 r37302 (OptReplay.join certDb 37303 37304 37305 r37303 r37304)) (OptReplay.join certDb 37305 37306 37308 r37305 (OptReplay.join certDb 37306 37307 37308 r37306 r37307))) (OptReplay.join certDb 37308 37311 37314 (OptReplay.join certDb 37308 37309 37311 r37308 (OptReplay.join certDb 37309 37310 37311 r37309 r37310)) (OptReplay.join certDb 37311 37312 37314 r37311 (OptReplay.join certDb 37312 37313 37314 r37312 r37313)))) (OptReplay.join certDb 37314 37320 37327 (OptReplay.join certDb 37314 37317 37320 (OptReplay.join certDb 37314 37315 37317 r37314 (OptReplay.join certDb 37315 37316 37317 r37315 r37316)) (OptReplay.join certDb 37317 37318 37320 r37317 (OptReplay.join certDb 37318 37319 37320 r37318 r37319))) (OptReplay.join certDb 37320 37323 37327 (OptReplay.join certDb 37320 37321 37323 r37320 (OptReplay.join certDb 37321 37322 37323 r37321 r37322)) (OptReplay.join certDb 37323 37325 37327 (OptReplay.join certDb 37323 37324 37325 r37323 r37324) (OptReplay.join certDb 37325 37326 37327 r37325 r37326)))))) (OptReplay.join certDb 37327 37352 37377 (OptReplay.join certDb 37327 37339 37352 (OptReplay.join certDb 37327 37333 37339 (OptReplay.join certDb 37327 37330 37333 (OptReplay.join certDb 37327 37328 37330 r37327 (OptReplay.join certDb 37328 37329 37330 r37328 r37329)) (OptReplay.join certDb 37330 37331 37333 r37330 (OptReplay.join certDb 37331 37332 37333 r37331 r37332))) (OptReplay.join certDb 37333 37336 37339 (OptReplay.join certDb 37333 37334 37336 r37333 (OptReplay.join certDb 37334 37335 37336 r37334 r37335)) (OptReplay.join certDb 37336 37337 37339 r37336 (OptReplay.join certDb 37337 37338 37339 r37337 r37338)))) (OptReplay.join certDb 37339 37345 37352 (OptReplay.join certDb 37339 37342 37345 (OptReplay.join certDb 37339 37340 37342 r37339 (OptReplay.join certDb 37340 37341 37342 r37340 r37341)) (OptReplay.join certDb 37342 37343 37345 r37342 (OptReplay.join certDb 37343 37344 37345 r37343 r37344))) (OptReplay.join certDb 37345 37348 37352 (OptReplay.join certDb 37345 37346 37348 r37345 (OptReplay.join certDb 37346 37347 37348 r37346 r37347)) (OptReplay.join certDb 37348 37350 37352 (OptReplay.join certDb 37348 37349 37350 r37348 r37349) (OptReplay.join certDb 37350 37351 37352 r37350 r37351))))) (OptReplay.join certDb 37352 37364 37377 (OptReplay.join certDb 37352 37358 37364 (OptReplay.join certDb 37352 37355 37358 (OptReplay.join certDb 37352 37353 37355 r37352 (OptReplay.join certDb 37353 37354 37355 r37353 r37354)) (OptReplay.join certDb 37355 37356 37358 r37355 (OptReplay.join certDb 37356 37357 37358 r37356 r37357))) (OptReplay.join certDb 37358 37361 37364 (OptReplay.join certDb 37358 37359 37361 r37358 (OptReplay.join certDb 37359 37360 37361 r37359 r37360)) (OptReplay.join certDb 37361 37362 37364 r37361 (OptReplay.join certDb 37362 37363 37364 r37362 r37363)))) (OptReplay.join certDb 37364 37370 37377 (OptReplay.join certDb 37364 37367 37370 (OptReplay.join certDb 37364 37365 37367 r37364 (OptReplay.join certDb 37365 37366 37367 r37365 r37366)) (OptReplay.join certDb 37367 37368 37370 r37367 (OptReplay.join certDb 37368 37369 37370 r37368 r37369))) (OptReplay.join certDb 37370 37373 37377 (OptReplay.join certDb 37370 37371 37373 r37370 (OptReplay.join certDb 37371 37372 37373 r37371 r37372)) (OptReplay.join certDb 37373 37375 37377 (OptReplay.join certDb 37373 37374 37375 r37373 r37374) (OptReplay.join certDb 37375 37376 37377 r37375 r37376))))))) (OptReplay.join certDb 37377 37427 37477 (OptReplay.join certDb 37377 37402 37427 (OptReplay.join certDb 37377 37389 37402 (OptReplay.join certDb 37377 37383 37389 (OptReplay.join certDb 37377 37380 37383 (OptReplay.join certDb 37377 37378 37380 r37377 (OptReplay.join certDb 37378 37379 37380 r37378 r37379)) (OptReplay.join certDb 37380 37381 37383 r37380 (OptReplay.join certDb 37381 37382 37383 r37381 r37382))) (OptReplay.join certDb 37383 37386 37389 (OptReplay.join certDb 37383 37384 37386 r37383 (OptReplay.join certDb 37384 37385 37386 r37384 r37385)) (OptReplay.join certDb 37386 37387 37389 r37386 (OptReplay.join certDb 37387 37388 37389 r37387 r37388)))) (OptReplay.join certDb 37389 37395 37402 (OptReplay.join certDb 37389 37392 37395 (OptReplay.join certDb 37389 37390 37392 r37389 (OptReplay.join certDb 37390 37391 37392 r37390 r37391)) (OptReplay.join certDb 37392 37393 37395 r37392 (OptReplay.join certDb 37393 37394 37395 r37393 r37394))) (OptReplay.join certDb 37395 37398 37402 (OptReplay.join certDb 37395 37396 37398 r37395 (OptReplay.join certDb 37396 37397 37398 r37396 r37397)) (OptReplay.join certDb 37398 37400 37402 (OptReplay.join certDb 37398 37399 37400 r37398 r37399) (OptReplay.join certDb 37400 37401 37402 r37400 r37401))))) (OptReplay.join certDb 37402 37414 37427 (OptReplay.join certDb 37402 37408 37414 (OptReplay.join certDb 37402 37405 37408 (OptReplay.join certDb 37402 37403 37405 r37402 (OptReplay.join certDb 37403 37404 37405 r37403 r37404)) (OptReplay.join certDb 37405 37406 37408 r37405 (OptReplay.join certDb 37406 37407 37408 r37406 r37407))) (OptReplay.join certDb 37408 37411 37414 (OptReplay.join certDb 37408 37409 37411 r37408 (OptReplay.join certDb 37409 37410 37411 r37409 r37410)) (OptReplay.join certDb 37411 37412 37414 r37411 (OptReplay.join certDb 37412 37413 37414 r37412 r37413)))) (OptReplay.join certDb 37414 37420 37427 (OptReplay.join certDb 37414 37417 37420 (OptReplay.join certDb 37414 37415 37417 r37414 (OptReplay.join certDb 37415 37416 37417 r37415 r37416)) (OptReplay.join certDb 37417 37418 37420 r37417 (OptReplay.join certDb 37418 37419 37420 r37418 r37419))) (OptReplay.join certDb 37420 37423 37427 (OptReplay.join certDb 37420 37421 37423 r37420 (OptReplay.join certDb 37421 37422 37423 r37421 r37422)) (OptReplay.join certDb 37423 37425 37427 (OptReplay.join certDb 37423 37424 37425 r37423 r37424) (OptReplay.join certDb 37425 37426 37427 r37425 r37426)))))) (OptReplay.join certDb 37427 37452 37477 (OptReplay.join certDb 37427 37439 37452 (OptReplay.join certDb 37427 37433 37439 (OptReplay.join certDb 37427 37430 37433 (OptReplay.join certDb 37427 37428 37430 r37427 (OptReplay.join certDb 37428 37429 37430 r37428 r37429)) (OptReplay.join certDb 37430 37431 37433 r37430 (OptReplay.join certDb 37431 37432 37433 r37431 r37432))) (OptReplay.join certDb 37433 37436 37439 (OptReplay.join certDb 37433 37434 37436 r37433 (OptReplay.join certDb 37434 37435 37436 r37434 r37435)) (OptReplay.join certDb 37436 37437 37439 r37436 (OptReplay.join certDb 37437 37438 37439 r37437 r37438)))) (OptReplay.join certDb 37439 37445 37452 (OptReplay.join certDb 37439 37442 37445 (OptReplay.join certDb 37439 37440 37442 r37439 (OptReplay.join certDb 37440 37441 37442 r37440 r37441)) (OptReplay.join certDb 37442 37443 37445 r37442 (OptReplay.join certDb 37443 37444 37445 r37443 r37444))) (OptReplay.join certDb 37445 37448 37452 (OptReplay.join certDb 37445 37446 37448 r37445 (OptReplay.join certDb 37446 37447 37448 r37446 r37447)) (OptReplay.join certDb 37448 37450 37452 (OptReplay.join certDb 37448 37449 37450 r37448 r37449) (OptReplay.join certDb 37450 37451 37452 r37450 r37451))))) (OptReplay.join certDb 37452 37464 37477 (OptReplay.join certDb 37452 37458 37464 (OptReplay.join certDb 37452 37455 37458 (OptReplay.join certDb 37452 37453 37455 r37452 (OptReplay.join certDb 37453 37454 37455 r37453 r37454)) (OptReplay.join certDb 37455 37456 37458 r37455 (OptReplay.join certDb 37456 37457 37458 r37456 r37457))) (OptReplay.join certDb 37458 37461 37464 (OptReplay.join certDb 37458 37459 37461 r37458 (OptReplay.join certDb 37459 37460 37461 r37459 r37460)) (OptReplay.join certDb 37461 37462 37464 r37461 (OptReplay.join certDb 37462 37463 37464 r37462 r37463)))) (OptReplay.join certDb 37464 37470 37477 (OptReplay.join certDb 37464 37467 37470 (OptReplay.join certDb 37464 37465 37467 r37464 (OptReplay.join certDb 37465 37466 37467 r37465 r37466)) (OptReplay.join certDb 37467 37468 37470 r37467 (OptReplay.join certDb 37468 37469 37470 r37468 r37469))) (OptReplay.join certDb 37470 37473 37477 (OptReplay.join certDb 37470 37471 37473 r37470 (OptReplay.join certDb 37471 37472 37473 r37471 r37472)) (OptReplay.join certDb 37473 37475 37477 (OptReplay.join certDb 37473 37474 37475 r37473 r37474) (OptReplay.join certDb 37475 37476 37477 r37475 r37476)))))))) (OptReplay.join certDb 37477 37577 37677 (OptReplay.join certDb 37477 37527 37577 (OptReplay.join certDb 37477 37502 37527 (OptReplay.join certDb 37477 37489 37502 (OptReplay.join certDb 37477 37483 37489 (OptReplay.join certDb 37477 37480 37483 (OptReplay.join certDb 37477 37478 37480 r37477 (OptReplay.join certDb 37478 37479 37480 r37478 r37479)) (OptReplay.join certDb 37480 37481 37483 r37480 (OptReplay.join certDb 37481 37482 37483 r37481 r37482))) (OptReplay.join certDb 37483 37486 37489 (OptReplay.join certDb 37483 37484 37486 r37483 (OptReplay.join certDb 37484 37485 37486 r37484 r37485)) (OptReplay.join certDb 37486 37487 37489 r37486 (OptReplay.join certDb 37487 37488 37489 r37487 r37488)))) (OptReplay.join certDb 37489 37495 37502 (OptReplay.join certDb 37489 37492 37495 (OptReplay.join certDb 37489 37490 37492 r37489 (OptReplay.join certDb 37490 37491 37492 r37490 r37491)) (OptReplay.join certDb 37492 37493 37495 r37492 (OptReplay.join certDb 37493 37494 37495 r37493 r37494))) (OptReplay.join certDb 37495 37498 37502 (OptReplay.join certDb 37495 37496 37498 r37495 (OptReplay.join certDb 37496 37497 37498 r37496 r37497)) (OptReplay.join certDb 37498 37500 37502 (OptReplay.join certDb 37498 37499 37500 r37498 r37499) (OptReplay.join certDb 37500 37501 37502 r37500 r37501))))) (OptReplay.join certDb 37502 37514 37527 (OptReplay.join certDb 37502 37508 37514 (OptReplay.join certDb 37502 37505 37508 (OptReplay.join certDb 37502 37503 37505 r37502 (OptReplay.join certDb 37503 37504 37505 r37503 r37504)) (OptReplay.join certDb 37505 37506 37508 r37505 (OptReplay.join certDb 37506 37507 37508 r37506 r37507))) (OptReplay.join certDb 37508 37511 37514 (OptReplay.join certDb 37508 37509 37511 r37508 (OptReplay.join certDb 37509 37510 37511 r37509 r37510)) (OptReplay.join certDb 37511 37512 37514 r37511 (OptReplay.join certDb 37512 37513 37514 r37512 r37513)))) (OptReplay.join certDb 37514 37520 37527 (OptReplay.join certDb 37514 37517 37520 (OptReplay.join certDb 37514 37515 37517 r37514 (OptReplay.join certDb 37515 37516 37517 r37515 r37516)) (OptReplay.join certDb 37517 37518 37520 r37517 (OptReplay.join certDb 37518 37519 37520 r37518 r37519))) (OptReplay.join certDb 37520 37523 37527 (OptReplay.join certDb 37520 37521 37523 r37520 (OptReplay.join certDb 37521 37522 37523 r37521 r37522)) (OptReplay.join certDb 37523 37525 37527 (OptReplay.join certDb 37523 37524 37525 r37523 r37524) (OptReplay.join certDb 37525 37526 37527 r37525 r37526)))))) (OptReplay.join certDb 37527 37552 37577 (OptReplay.join certDb 37527 37539 37552 (OptReplay.join certDb 37527 37533 37539 (OptReplay.join certDb 37527 37530 37533 (OptReplay.join certDb 37527 37528 37530 r37527 (OptReplay.join certDb 37528 37529 37530 r37528 r37529)) (OptReplay.join certDb 37530 37531 37533 r37530 (OptReplay.join certDb 37531 37532 37533 r37531 r37532))) (OptReplay.join certDb 37533 37536 37539 (OptReplay.join certDb 37533 37534 37536 r37533 (OptReplay.join certDb 37534 37535 37536 r37534 r37535)) (OptReplay.join certDb 37536 37537 37539 r37536 (OptReplay.join certDb 37537 37538 37539 r37537 r37538)))) (OptReplay.join certDb 37539 37545 37552 (OptReplay.join certDb 37539 37542 37545 (OptReplay.join certDb 37539 37540 37542 r37539 (OptReplay.join certDb 37540 37541 37542 r37540 r37541)) (OptReplay.join certDb 37542 37543 37545 r37542 (OptReplay.join certDb 37543 37544 37545 r37543 r37544))) (OptReplay.join certDb 37545 37548 37552 (OptReplay.join certDb 37545 37546 37548 r37545 (OptReplay.join certDb 37546 37547 37548 r37546 r37547)) (OptReplay.join certDb 37548 37550 37552 (OptReplay.join certDb 37548 37549 37550 r37548 r37549) (OptReplay.join certDb 37550 37551 37552 r37550 r37551))))) (OptReplay.join certDb 37552 37564 37577 (OptReplay.join certDb 37552 37558 37564 (OptReplay.join certDb 37552 37555 37558 (OptReplay.join certDb 37552 37553 37555 r37552 (OptReplay.join certDb 37553 37554 37555 r37553 r37554)) (OptReplay.join certDb 37555 37556 37558 r37555 (OptReplay.join certDb 37556 37557 37558 r37556 r37557))) (OptReplay.join certDb 37558 37561 37564 (OptReplay.join certDb 37558 37559 37561 r37558 (OptReplay.join certDb 37559 37560 37561 r37559 r37560)) (OptReplay.join certDb 37561 37562 37564 r37561 (OptReplay.join certDb 37562 37563 37564 r37562 r37563)))) (OptReplay.join certDb 37564 37570 37577 (OptReplay.join certDb 37564 37567 37570 (OptReplay.join certDb 37564 37565 37567 r37564 (OptReplay.join certDb 37565 37566 37567 r37565 r37566)) (OptReplay.join certDb 37567 37568 37570 r37567 (OptReplay.join certDb 37568 37569 37570 r37568 r37569))) (OptReplay.join certDb 37570 37573 37577 (OptReplay.join certDb 37570 37571 37573 r37570 (OptReplay.join certDb 37571 37572 37573 r37571 r37572)) (OptReplay.join certDb 37573 37575 37577 (OptReplay.join certDb 37573 37574 37575 r37573 r37574) (OptReplay.join certDb 37575 37576 37577 r37575 r37576))))))) (OptReplay.join certDb 37577 37627 37677 (OptReplay.join certDb 37577 37602 37627 (OptReplay.join certDb 37577 37589 37602 (OptReplay.join certDb 37577 37583 37589 (OptReplay.join certDb 37577 37580 37583 (OptReplay.join certDb 37577 37578 37580 r37577 (OptReplay.join certDb 37578 37579 37580 r37578 r37579)) (OptReplay.join certDb 37580 37581 37583 r37580 (OptReplay.join certDb 37581 37582 37583 r37581 r37582))) (OptReplay.join certDb 37583 37586 37589 (OptReplay.join certDb 37583 37584 37586 r37583 (OptReplay.join certDb 37584 37585 37586 r37584 r37585)) (OptReplay.join certDb 37586 37587 37589 r37586 (OptReplay.join certDb 37587 37588 37589 r37587 r37588)))) (OptReplay.join certDb 37589 37595 37602 (OptReplay.join certDb 37589 37592 37595 (OptReplay.join certDb 37589 37590 37592 r37589 (OptReplay.join certDb 37590 37591 37592 r37590 r37591)) (OptReplay.join certDb 37592 37593 37595 r37592 (OptReplay.join certDb 37593 37594 37595 r37593 r37594))) (OptReplay.join certDb 37595 37598 37602 (OptReplay.join certDb 37595 37596 37598 r37595 (OptReplay.join certDb 37596 37597 37598 r37596 r37597)) (OptReplay.join certDb 37598 37600 37602 (OptReplay.join certDb 37598 37599 37600 r37598 r37599) (OptReplay.join certDb 37600 37601 37602 r37600 r37601))))) (OptReplay.join certDb 37602 37614 37627 (OptReplay.join certDb 37602 37608 37614 (OptReplay.join certDb 37602 37605 37608 (OptReplay.join certDb 37602 37603 37605 r37602 (OptReplay.join certDb 37603 37604 37605 r37603 r37604)) (OptReplay.join certDb 37605 37606 37608 r37605 (OptReplay.join certDb 37606 37607 37608 r37606 r37607))) (OptReplay.join certDb 37608 37611 37614 (OptReplay.join certDb 37608 37609 37611 r37608 (OptReplay.join certDb 37609 37610 37611 r37609 r37610)) (OptReplay.join certDb 37611 37612 37614 r37611 (OptReplay.join certDb 37612 37613 37614 r37612 r37613)))) (OptReplay.join certDb 37614 37620 37627 (OptReplay.join certDb 37614 37617 37620 (OptReplay.join certDb 37614 37615 37617 r37614 (OptReplay.join certDb 37615 37616 37617 r37615 r37616)) (OptReplay.join certDb 37617 37618 37620 r37617 (OptReplay.join certDb 37618 37619 37620 r37618 r37619))) (OptReplay.join certDb 37620 37623 37627 (OptReplay.join certDb 37620 37621 37623 r37620 (OptReplay.join certDb 37621 37622 37623 r37621 r37622)) (OptReplay.join certDb 37623 37625 37627 (OptReplay.join certDb 37623 37624 37625 r37623 r37624) (OptReplay.join certDb 37625 37626 37627 r37625 r37626)))))) (OptReplay.join certDb 37627 37652 37677 (OptReplay.join certDb 37627 37639 37652 (OptReplay.join certDb 37627 37633 37639 (OptReplay.join certDb 37627 37630 37633 (OptReplay.join certDb 37627 37628 37630 r37627 (OptReplay.join certDb 37628 37629 37630 r37628 r37629)) (OptReplay.join certDb 37630 37631 37633 r37630 (OptReplay.join certDb 37631 37632 37633 r37631 r37632))) (OptReplay.join certDb 37633 37636 37639 (OptReplay.join certDb 37633 37634 37636 r37633 (OptReplay.join certDb 37634 37635 37636 r37634 r37635)) (OptReplay.join certDb 37636 37637 37639 r37636 (OptReplay.join certDb 37637 37638 37639 r37637 r37638)))) (OptReplay.join certDb 37639 37645 37652 (OptReplay.join certDb 37639 37642 37645 (OptReplay.join certDb 37639 37640 37642 r37639 (OptReplay.join certDb 37640 37641 37642 r37640 r37641)) (OptReplay.join certDb 37642 37643 37645 r37642 (OptReplay.join certDb 37643 37644 37645 r37643 r37644))) (OptReplay.join certDb 37645 37648 37652 (OptReplay.join certDb 37645 37646 37648 r37645 (OptReplay.join certDb 37646 37647 37648 r37646 r37647)) (OptReplay.join certDb 37648 37650 37652 (OptReplay.join certDb 37648 37649 37650 r37648 r37649) (OptReplay.join certDb 37650 37651 37652 r37650 r37651))))) (OptReplay.join certDb 37652 37664 37677 (OptReplay.join certDb 37652 37658 37664 (OptReplay.join certDb 37652 37655 37658 (OptReplay.join certDb 37652 37653 37655 r37652 (OptReplay.join certDb 37653 37654 37655 r37653 r37654)) (OptReplay.join certDb 37655 37656 37658 r37655 (OptReplay.join certDb 37656 37657 37658 r37656 r37657))) (OptReplay.join certDb 37658 37661 37664 (OptReplay.join certDb 37658 37659 37661 r37658 (OptReplay.join certDb 37659 37660 37661 r37659 r37660)) (OptReplay.join certDb 37661 37662 37664 r37661 (OptReplay.join certDb 37662 37663 37664 r37662 r37663)))) (OptReplay.join certDb 37664 37670 37677 (OptReplay.join certDb 37664 37667 37670 (OptReplay.join certDb 37664 37665 37667 r37664 (OptReplay.join certDb 37665 37666 37667 r37665 r37666)) (OptReplay.join certDb 37667 37668 37670 r37667 (OptReplay.join certDb 37668 37669 37670 r37668 r37669))) (OptReplay.join certDb 37670 37673 37677 (OptReplay.join certDb 37670 37671 37673 r37670 (OptReplay.join certDb 37671 37672 37673 r37671 r37672)) (OptReplay.join certDb 37673 37675 37677 (OptReplay.join certDb 37673 37674 37675 r37673 r37674) (OptReplay.join certDb 37675 37676 37677 r37675 r37676)))))))))) (OptReplay.join certDb 37677 38077 38477 (OptReplay.join certDb 37677 37877 38077 (OptReplay.join certDb 37677 37777 37877 (OptReplay.join certDb 37677 37727 37777 (OptReplay.join certDb 37677 37702 37727 (OptReplay.join certDb 37677 37689 37702 (OptReplay.join certDb 37677 37683 37689 (OptReplay.join certDb 37677 37680 37683 (OptReplay.join certDb 37677 37678 37680 r37677 (OptReplay.join certDb 37678 37679 37680 r37678 r37679)) (OptReplay.join certDb 37680 37681 37683 r37680 (OptReplay.join certDb 37681 37682 37683 r37681 r37682))) (OptReplay.join certDb 37683 37686 37689 (OptReplay.join certDb 37683 37684 37686 r37683 (OptReplay.join certDb 37684 37685 37686 r37684 r37685)) (OptReplay.join certDb 37686 37687 37689 r37686 (OptReplay.join certDb 37687 37688 37689 r37687 r37688)))) (OptReplay.join certDb 37689 37695 37702 (OptReplay.join certDb 37689 37692 37695 (OptReplay.join certDb 37689 37690 37692 r37689 (OptReplay.join certDb 37690 37691 37692 r37690 r37691)) (OptReplay.join certDb 37692 37693 37695 r37692 (OptReplay.join certDb 37693 37694 37695 r37693 r37694))) (OptReplay.join certDb 37695 37698 37702 (OptReplay.join certDb 37695 37696 37698 r37695 (OptReplay.join certDb 37696 37697 37698 r37696 r37697)) (OptReplay.join certDb 37698 37700 37702 (OptReplay.join certDb 37698 37699 37700 r37698 r37699) (OptReplay.join certDb 37700 37701 37702 r37700 r37701))))) (OptReplay.join certDb 37702 37714 37727 (OptReplay.join certDb 37702 37708 37714 (OptReplay.join certDb 37702 37705 37708 (OptReplay.join certDb 37702 37703 37705 r37702 (OptReplay.join certDb 37703 37704 37705 r37703 r37704)) (OptReplay.join certDb 37705 37706 37708 r37705 (OptReplay.join certDb 37706 37707 37708 r37706 r37707))) (OptReplay.join certDb 37708 37711 37714 (OptReplay.join certDb 37708 37709 37711 r37708 (OptReplay.join certDb 37709 37710 37711 r37709 r37710)) (OptReplay.join certDb 37711 37712 37714 r37711 (OptReplay.join certDb 37712 37713 37714 r37712 r37713)))) (OptReplay.join certDb 37714 37720 37727 (OptReplay.join certDb 37714 37717 37720 (OptReplay.join certDb 37714 37715 37717 r37714 (OptReplay.join certDb 37715 37716 37717 r37715 r37716)) (OptReplay.join certDb 37717 37718 37720 r37717 (OptReplay.join certDb 37718 37719 37720 r37718 r37719))) (OptReplay.join certDb 37720 37723 37727 (OptReplay.join certDb 37720 37721 37723 r37720 (OptReplay.join certDb 37721 37722 37723 r37721 r37722)) (OptReplay.join certDb 37723 37725 37727 (OptReplay.join certDb 37723 37724 37725 r37723 r37724) (OptReplay.join certDb 37725 37726 37727 r37725 r37726)))))) (OptReplay.join certDb 37727 37752 37777 (OptReplay.join certDb 37727 37739 37752 (OptReplay.join certDb 37727 37733 37739 (OptReplay.join certDb 37727 37730 37733 (OptReplay.join certDb 37727 37728 37730 r37727 (OptReplay.join certDb 37728 37729 37730 r37728 r37729)) (OptReplay.join certDb 37730 37731 37733 r37730 (OptReplay.join certDb 37731 37732 37733 r37731 r37732))) (OptReplay.join certDb 37733 37736 37739 (OptReplay.join certDb 37733 37734 37736 r37733 (OptReplay.join certDb 37734 37735 37736 r37734 r37735)) (OptReplay.join certDb 37736 37737 37739 r37736 (OptReplay.join certDb 37737 37738 37739 r37737 r37738)))) (OptReplay.join certDb 37739 37745 37752 (OptReplay.join certDb 37739 37742 37745 (OptReplay.join certDb 37739 37740 37742 r37739 (OptReplay.join certDb 37740 37741 37742 r37740 r37741)) (OptReplay.join certDb 37742 37743 37745 r37742 (OptReplay.join certDb 37743 37744 37745 r37743 r37744))) (OptReplay.join certDb 37745 37748 37752 (OptReplay.join certDb 37745 37746 37748 r37745 (OptReplay.join certDb 37746 37747 37748 r37746 r37747)) (OptReplay.join certDb 37748 37750 37752 (OptReplay.join certDb 37748 37749 37750 r37748 r37749) (OptReplay.join certDb 37750 37751 37752 r37750 r37751))))) (OptReplay.join certDb 37752 37764 37777 (OptReplay.join certDb 37752 37758 37764 (OptReplay.join certDb 37752 37755 37758 (OptReplay.join certDb 37752 37753 37755 r37752 (OptReplay.join certDb 37753 37754 37755 r37753 r37754)) (OptReplay.join certDb 37755 37756 37758 r37755 (OptReplay.join certDb 37756 37757 37758 r37756 r37757))) (OptReplay.join certDb 37758 37761 37764 (OptReplay.join certDb 37758 37759 37761 r37758 (OptReplay.join certDb 37759 37760 37761 r37759 r37760)) (OptReplay.join certDb 37761 37762 37764 r37761 (OptReplay.join certDb 37762 37763 37764 r37762 r37763)))) (OptReplay.join certDb 37764 37770 37777 (OptReplay.join certDb 37764 37767 37770 (OptReplay.join certDb 37764 37765 37767 r37764 (OptReplay.join certDb 37765 37766 37767 r37765 r37766)) (OptReplay.join certDb 37767 37768 37770 r37767 (OptReplay.join certDb 37768 37769 37770 r37768 r37769))) (OptReplay.join certDb 37770 37773 37777 (OptReplay.join certDb 37770 37771 37773 r37770 (OptReplay.join certDb 37771 37772 37773 r37771 r37772)) (OptReplay.join certDb 37773 37775 37777 (OptReplay.join certDb 37773 37774 37775 r37773 r37774) (OptReplay.join certDb 37775 37776 37777 r37775 r37776))))))) (OptReplay.join certDb 37777 37827 37877 (OptReplay.join certDb 37777 37802 37827 (OptReplay.join certDb 37777 37789 37802 (OptReplay.join certDb 37777 37783 37789 (OptReplay.join certDb 37777 37780 37783 (OptReplay.join certDb 37777 37778 37780 r37777 (OptReplay.join certDb 37778 37779 37780 r37778 r37779)) (OptReplay.join certDb 37780 37781 37783 r37780 (OptReplay.join certDb 37781 37782 37783 r37781 r37782))) (OptReplay.join certDb 37783 37786 37789 (OptReplay.join certDb 37783 37784 37786 r37783 (OptReplay.join certDb 37784 37785 37786 r37784 r37785)) (OptReplay.join certDb 37786 37787 37789 r37786 (OptReplay.join certDb 37787 37788 37789 r37787 r37788)))) (OptReplay.join certDb 37789 37795 37802 (OptReplay.join certDb 37789 37792 37795 (OptReplay.join certDb 37789 37790 37792 r37789 (OptReplay.join certDb 37790 37791 37792 r37790 r37791)) (OptReplay.join certDb 37792 37793 37795 r37792 (OptReplay.join certDb 37793 37794 37795 r37793 r37794))) (OptReplay.join certDb 37795 37798 37802 (OptReplay.join certDb 37795 37796 37798 r37795 (OptReplay.join certDb 37796 37797 37798 r37796 r37797)) (OptReplay.join certDb 37798 37800 37802 (OptReplay.join certDb 37798 37799 37800 r37798 r37799) (OptReplay.join certDb 37800 37801 37802 r37800 r37801))))) (OptReplay.join certDb 37802 37814 37827 (OptReplay.join certDb 37802 37808 37814 (OptReplay.join certDb 37802 37805 37808 (OptReplay.join certDb 37802 37803 37805 r37802 (OptReplay.join certDb 37803 37804 37805 r37803 r37804)) (OptReplay.join certDb 37805 37806 37808 r37805 (OptReplay.join certDb 37806 37807 37808 r37806 r37807))) (OptReplay.join certDb 37808 37811 37814 (OptReplay.join certDb 37808 37809 37811 r37808 (OptReplay.join certDb 37809 37810 37811 r37809 r37810)) (OptReplay.join certDb 37811 37812 37814 r37811 (OptReplay.join certDb 37812 37813 37814 r37812 r37813)))) (OptReplay.join certDb 37814 37820 37827 (OptReplay.join certDb 37814 37817 37820 (OptReplay.join certDb 37814 37815 37817 r37814 (OptReplay.join certDb 37815 37816 37817 r37815 r37816)) (OptReplay.join certDb 37817 37818 37820 r37817 (OptReplay.join certDb 37818 37819 37820 r37818 r37819))) (OptReplay.join certDb 37820 37823 37827 (OptReplay.join certDb 37820 37821 37823 r37820 (OptReplay.join certDb 37821 37822 37823 r37821 r37822)) (OptReplay.join certDb 37823 37825 37827 (OptReplay.join certDb 37823 37824 37825 r37823 r37824) (OptReplay.join certDb 37825 37826 37827 r37825 r37826)))))) (OptReplay.join certDb 37827 37852 37877 (OptReplay.join certDb 37827 37839 37852 (OptReplay.join certDb 37827 37833 37839 (OptReplay.join certDb 37827 37830 37833 (OptReplay.join certDb 37827 37828 37830 r37827 (OptReplay.join certDb 37828 37829 37830 r37828 r37829)) (OptReplay.join certDb 37830 37831 37833 r37830 (OptReplay.join certDb 37831 37832 37833 r37831 r37832))) (OptReplay.join certDb 37833 37836 37839 (OptReplay.join certDb 37833 37834 37836 r37833 (OptReplay.join certDb 37834 37835 37836 r37834 r37835)) (OptReplay.join certDb 37836 37837 37839 r37836 (OptReplay.join certDb 37837 37838 37839 r37837 r37838)))) (OptReplay.join certDb 37839 37845 37852 (OptReplay.join certDb 37839 37842 37845 (OptReplay.join certDb 37839 37840 37842 r37839 (OptReplay.join certDb 37840 37841 37842 r37840 r37841)) (OptReplay.join certDb 37842 37843 37845 r37842 (OptReplay.join certDb 37843 37844 37845 r37843 r37844))) (OptReplay.join certDb 37845 37848 37852 (OptReplay.join certDb 37845 37846 37848 r37845 (OptReplay.join certDb 37846 37847 37848 r37846 r37847)) (OptReplay.join certDb 37848 37850 37852 (OptReplay.join certDb 37848 37849 37850 r37848 r37849) (OptReplay.join certDb 37850 37851 37852 r37850 r37851))))) (OptReplay.join certDb 37852 37864 37877 (OptReplay.join certDb 37852 37858 37864 (OptReplay.join certDb 37852 37855 37858 (OptReplay.join certDb 37852 37853 37855 r37852 (OptReplay.join certDb 37853 37854 37855 r37853 r37854)) (OptReplay.join certDb 37855 37856 37858 r37855 (OptReplay.join certDb 37856 37857 37858 r37856 r37857))) (OptReplay.join certDb 37858 37861 37864 (OptReplay.join certDb 37858 37859 37861 r37858 (OptReplay.join certDb 37859 37860 37861 r37859 r37860)) (OptReplay.join certDb 37861 37862 37864 r37861 (OptReplay.join certDb 37862 37863 37864 r37862 r37863)))) (OptReplay.join certDb 37864 37870 37877 (OptReplay.join certDb 37864 37867 37870 (OptReplay.join certDb 37864 37865 37867 r37864 (OptReplay.join certDb 37865 37866 37867 r37865 r37866)) (OptReplay.join certDb 37867 37868 37870 r37867 (OptReplay.join certDb 37868 37869 37870 r37868 r37869))) (OptReplay.join certDb 37870 37873 37877 (OptReplay.join certDb 37870 37871 37873 r37870 (OptReplay.join certDb 37871 37872 37873 r37871 r37872)) (OptReplay.join certDb 37873 37875 37877 (OptReplay.join certDb 37873 37874 37875 r37873 r37874) (OptReplay.join certDb 37875 37876 37877 r37875 r37876)))))))) (OptReplay.join certDb 37877 37977 38077 (OptReplay.join certDb 37877 37927 37977 (OptReplay.join certDb 37877 37902 37927 (OptReplay.join certDb 37877 37889 37902 (OptReplay.join certDb 37877 37883 37889 (OptReplay.join certDb 37877 37880 37883 (OptReplay.join certDb 37877 37878 37880 r37877 (OptReplay.join certDb 37878 37879 37880 r37878 r37879)) (OptReplay.join certDb 37880 37881 37883 r37880 (OptReplay.join certDb 37881 37882 37883 r37881 r37882))) (OptReplay.join certDb 37883 37886 37889 (OptReplay.join certDb 37883 37884 37886 r37883 (OptReplay.join certDb 37884 37885 37886 r37884 r37885)) (OptReplay.join certDb 37886 37887 37889 r37886 (OptReplay.join certDb 37887 37888 37889 r37887 r37888)))) (OptReplay.join certDb 37889 37895 37902 (OptReplay.join certDb 37889 37892 37895 (OptReplay.join certDb 37889 37890 37892 r37889 (OptReplay.join certDb 37890 37891 37892 r37890 r37891)) (OptReplay.join certDb 37892 37893 37895 r37892 (OptReplay.join certDb 37893 37894 37895 r37893 r37894))) (OptReplay.join certDb 37895 37898 37902 (OptReplay.join certDb 37895 37896 37898 r37895 (OptReplay.join certDb 37896 37897 37898 r37896 r37897)) (OptReplay.join certDb 37898 37900 37902 (OptReplay.join certDb 37898 37899 37900 r37898 r37899) (OptReplay.join certDb 37900 37901 37902 r37900 r37901))))) (OptReplay.join certDb 37902 37914 37927 (OptReplay.join certDb 37902 37908 37914 (OptReplay.join certDb 37902 37905 37908 (OptReplay.join certDb 37902 37903 37905 r37902 (OptReplay.join certDb 37903 37904 37905 r37903 r37904)) (OptReplay.join certDb 37905 37906 37908 r37905 (OptReplay.join certDb 37906 37907 37908 r37906 r37907))) (OptReplay.join certDb 37908 37911 37914 (OptReplay.join certDb 37908 37909 37911 r37908 (OptReplay.join certDb 37909 37910 37911 r37909 r37910)) (OptReplay.join certDb 37911 37912 37914 r37911 (OptReplay.join certDb 37912 37913 37914 r37912 r37913)))) (OptReplay.join certDb 37914 37920 37927 (OptReplay.join certDb 37914 37917 37920 (OptReplay.join certDb 37914 37915 37917 r37914 (OptReplay.join certDb 37915 37916 37917 r37915 r37916)) (OptReplay.join certDb 37917 37918 37920 r37917 (OptReplay.join certDb 37918 37919 37920 r37918 r37919))) (OptReplay.join certDb 37920 37923 37927 (OptReplay.join certDb 37920 37921 37923 r37920 (OptReplay.join certDb 37921 37922 37923 r37921 r37922)) (OptReplay.join certDb 37923 37925 37927 (OptReplay.join certDb 37923 37924 37925 r37923 r37924) (OptReplay.join certDb 37925 37926 37927 r37925 r37926)))))) (OptReplay.join certDb 37927 37952 37977 (OptReplay.join certDb 37927 37939 37952 (OptReplay.join certDb 37927 37933 37939 (OptReplay.join certDb 37927 37930 37933 (OptReplay.join certDb 37927 37928 37930 r37927 (OptReplay.join certDb 37928 37929 37930 r37928 r37929)) (OptReplay.join certDb 37930 37931 37933 r37930 (OptReplay.join certDb 37931 37932 37933 r37931 r37932))) (OptReplay.join certDb 37933 37936 37939 (OptReplay.join certDb 37933 37934 37936 r37933 (OptReplay.join certDb 37934 37935 37936 r37934 r37935)) (OptReplay.join certDb 37936 37937 37939 r37936 (OptReplay.join certDb 37937 37938 37939 r37937 r37938)))) (OptReplay.join certDb 37939 37945 37952 (OptReplay.join certDb 37939 37942 37945 (OptReplay.join certDb 37939 37940 37942 r37939 (OptReplay.join certDb 37940 37941 37942 r37940 r37941)) (OptReplay.join certDb 37942 37943 37945 r37942 (OptReplay.join certDb 37943 37944 37945 r37943 r37944))) (OptReplay.join certDb 37945 37948 37952 (OptReplay.join certDb 37945 37946 37948 r37945 (OptReplay.join certDb 37946 37947 37948 r37946 r37947)) (OptReplay.join certDb 37948 37950 37952 (OptReplay.join certDb 37948 37949 37950 r37948 r37949) (OptReplay.join certDb 37950 37951 37952 r37950 r37951))))) (OptReplay.join certDb 37952 37964 37977 (OptReplay.join certDb 37952 37958 37964 (OptReplay.join certDb 37952 37955 37958 (OptReplay.join certDb 37952 37953 37955 r37952 (OptReplay.join certDb 37953 37954 37955 r37953 r37954)) (OptReplay.join certDb 37955 37956 37958 r37955 (OptReplay.join certDb 37956 37957 37958 r37956 r37957))) (OptReplay.join certDb 37958 37961 37964 (OptReplay.join certDb 37958 37959 37961 r37958 (OptReplay.join certDb 37959 37960 37961 r37959 r37960)) (OptReplay.join certDb 37961 37962 37964 r37961 (OptReplay.join certDb 37962 37963 37964 r37962 r37963)))) (OptReplay.join certDb 37964 37970 37977 (OptReplay.join certDb 37964 37967 37970 (OptReplay.join certDb 37964 37965 37967 r37964 (OptReplay.join certDb 37965 37966 37967 r37965 r37966)) (OptReplay.join certDb 37967 37968 37970 r37967 (OptReplay.join certDb 37968 37969 37970 r37968 r37969))) (OptReplay.join certDb 37970 37973 37977 (OptReplay.join certDb 37970 37971 37973 r37970 (OptReplay.join certDb 37971 37972 37973 r37971 r37972)) (OptReplay.join certDb 37973 37975 37977 (OptReplay.join certDb 37973 37974 37975 r37973 r37974) (OptReplay.join certDb 37975 37976 37977 r37975 r37976))))))) (OptReplay.join certDb 37977 38027 38077 (OptReplay.join certDb 37977 38002 38027 (OptReplay.join certDb 37977 37989 38002 (OptReplay.join certDb 37977 37983 37989 (OptReplay.join certDb 37977 37980 37983 (OptReplay.join certDb 37977 37978 37980 r37977 (OptReplay.join certDb 37978 37979 37980 r37978 r37979)) (OptReplay.join certDb 37980 37981 37983 r37980 (OptReplay.join certDb 37981 37982 37983 r37981 r37982))) (OptReplay.join certDb 37983 37986 37989 (OptReplay.join certDb 37983 37984 37986 r37983 (OptReplay.join certDb 37984 37985 37986 r37984 r37985)) (OptReplay.join certDb 37986 37987 37989 r37986 (OptReplay.join certDb 37987 37988 37989 r37987 r37988)))) (OptReplay.join certDb 37989 37995 38002 (OptReplay.join certDb 37989 37992 37995 (OptReplay.join certDb 37989 37990 37992 r37989 (OptReplay.join certDb 37990 37991 37992 r37990 r37991)) (OptReplay.join certDb 37992 37993 37995 r37992 (OptReplay.join certDb 37993 37994 37995 r37993 r37994))) (OptReplay.join certDb 37995 37998 38002 (OptReplay.join certDb 37995 37996 37998 r37995 (OptReplay.join certDb 37996 37997 37998 r37996 r37997)) (OptReplay.join certDb 37998 38000 38002 (OptReplay.join certDb 37998 37999 38000 r37998 r37999) (OptReplay.join certDb 38000 38001 38002 r38000 r38001))))) (OptReplay.join certDb 38002 38014 38027 (OptReplay.join certDb 38002 38008 38014 (OptReplay.join certDb 38002 38005 38008 (OptReplay.join certDb 38002 38003 38005 r38002 (OptReplay.join certDb 38003 38004 38005 r38003 r38004)) (OptReplay.join certDb 38005 38006 38008 r38005 (OptReplay.join certDb 38006 38007 38008 r38006 r38007))) (OptReplay.join certDb 38008 38011 38014 (OptReplay.join certDb 38008 38009 38011 r38008 (OptReplay.join certDb 38009 38010 38011 r38009 r38010)) (OptReplay.join certDb 38011 38012 38014 r38011 (OptReplay.join certDb 38012 38013 38014 r38012 r38013)))) (OptReplay.join certDb 38014 38020 38027 (OptReplay.join certDb 38014 38017 38020 (OptReplay.join certDb 38014 38015 38017 r38014 (OptReplay.join certDb 38015 38016 38017 r38015 r38016)) (OptReplay.join certDb 38017 38018 38020 r38017 (OptReplay.join certDb 38018 38019 38020 r38018 r38019))) (OptReplay.join certDb 38020 38023 38027 (OptReplay.join certDb 38020 38021 38023 r38020 (OptReplay.join certDb 38021 38022 38023 r38021 r38022)) (OptReplay.join certDb 38023 38025 38027 (OptReplay.join certDb 38023 38024 38025 r38023 r38024) (OptReplay.join certDb 38025 38026 38027 r38025 r38026)))))) (OptReplay.join certDb 38027 38052 38077 (OptReplay.join certDb 38027 38039 38052 (OptReplay.join certDb 38027 38033 38039 (OptReplay.join certDb 38027 38030 38033 (OptReplay.join certDb 38027 38028 38030 r38027 (OptReplay.join certDb 38028 38029 38030 r38028 r38029)) (OptReplay.join certDb 38030 38031 38033 r38030 (OptReplay.join certDb 38031 38032 38033 r38031 r38032))) (OptReplay.join certDb 38033 38036 38039 (OptReplay.join certDb 38033 38034 38036 r38033 (OptReplay.join certDb 38034 38035 38036 r38034 r38035)) (OptReplay.join certDb 38036 38037 38039 r38036 (OptReplay.join certDb 38037 38038 38039 r38037 r38038)))) (OptReplay.join certDb 38039 38045 38052 (OptReplay.join certDb 38039 38042 38045 (OptReplay.join certDb 38039 38040 38042 r38039 (OptReplay.join certDb 38040 38041 38042 r38040 r38041)) (OptReplay.join certDb 38042 38043 38045 r38042 (OptReplay.join certDb 38043 38044 38045 r38043 r38044))) (OptReplay.join certDb 38045 38048 38052 (OptReplay.join certDb 38045 38046 38048 r38045 (OptReplay.join certDb 38046 38047 38048 r38046 r38047)) (OptReplay.join certDb 38048 38050 38052 (OptReplay.join certDb 38048 38049 38050 r38048 r38049) (OptReplay.join certDb 38050 38051 38052 r38050 r38051))))) (OptReplay.join certDb 38052 38064 38077 (OptReplay.join certDb 38052 38058 38064 (OptReplay.join certDb 38052 38055 38058 (OptReplay.join certDb 38052 38053 38055 r38052 (OptReplay.join certDb 38053 38054 38055 r38053 r38054)) (OptReplay.join certDb 38055 38056 38058 r38055 (OptReplay.join certDb 38056 38057 38058 r38056 r38057))) (OptReplay.join certDb 38058 38061 38064 (OptReplay.join certDb 38058 38059 38061 r38058 (OptReplay.join certDb 38059 38060 38061 r38059 r38060)) (OptReplay.join certDb 38061 38062 38064 r38061 (OptReplay.join certDb 38062 38063 38064 r38062 r38063)))) (OptReplay.join certDb 38064 38070 38077 (OptReplay.join certDb 38064 38067 38070 (OptReplay.join certDb 38064 38065 38067 r38064 (OptReplay.join certDb 38065 38066 38067 r38065 r38066)) (OptReplay.join certDb 38067 38068 38070 r38067 (OptReplay.join certDb 38068 38069 38070 r38068 r38069))) (OptReplay.join certDb 38070 38073 38077 (OptReplay.join certDb 38070 38071 38073 r38070 (OptReplay.join certDb 38071 38072 38073 r38071 r38072)) (OptReplay.join certDb 38073 38075 38077 (OptReplay.join certDb 38073 38074 38075 r38073 r38074) (OptReplay.join certDb 38075 38076 38077 r38075 r38076))))))))) (OptReplay.join certDb 38077 38277 38477 (OptReplay.join certDb 38077 38177 38277 (OptReplay.join certDb 38077 38127 38177 (OptReplay.join certDb 38077 38102 38127 (OptReplay.join certDb 38077 38089 38102 (OptReplay.join certDb 38077 38083 38089 (OptReplay.join certDb 38077 38080 38083 (OptReplay.join certDb 38077 38078 38080 r38077 (OptReplay.join certDb 38078 38079 38080 r38078 r38079)) (OptReplay.join certDb 38080 38081 38083 r38080 (OptReplay.join certDb 38081 38082 38083 r38081 r38082))) (OptReplay.join certDb 38083 38086 38089 (OptReplay.join certDb 38083 38084 38086 r38083 (OptReplay.join certDb 38084 38085 38086 r38084 r38085)) (OptReplay.join certDb 38086 38087 38089 r38086 (OptReplay.join certDb 38087 38088 38089 r38087 r38088)))) (OptReplay.join certDb 38089 38095 38102 (OptReplay.join certDb 38089 38092 38095 (OptReplay.join certDb 38089 38090 38092 r38089 (OptReplay.join certDb 38090 38091 38092 r38090 r38091)) (OptReplay.join certDb 38092 38093 38095 r38092 (OptReplay.join certDb 38093 38094 38095 r38093 r38094))) (OptReplay.join certDb 38095 38098 38102 (OptReplay.join certDb 38095 38096 38098 r38095 (OptReplay.join certDb 38096 38097 38098 r38096 r38097)) (OptReplay.join certDb 38098 38100 38102 (OptReplay.join certDb 38098 38099 38100 r38098 r38099) (OptReplay.join certDb 38100 38101 38102 r38100 r38101))))) (OptReplay.join certDb 38102 38114 38127 (OptReplay.join certDb 38102 38108 38114 (OptReplay.join certDb 38102 38105 38108 (OptReplay.join certDb 38102 38103 38105 r38102 (OptReplay.join certDb 38103 38104 38105 r38103 r38104)) (OptReplay.join certDb 38105 38106 38108 r38105 (OptReplay.join certDb 38106 38107 38108 r38106 r38107))) (OptReplay.join certDb 38108 38111 38114 (OptReplay.join certDb 38108 38109 38111 r38108 (OptReplay.join certDb 38109 38110 38111 r38109 r38110)) (OptReplay.join certDb 38111 38112 38114 r38111 (OptReplay.join certDb 38112 38113 38114 r38112 r38113)))) (OptReplay.join certDb 38114 38120 38127 (OptReplay.join certDb 38114 38117 38120 (OptReplay.join certDb 38114 38115 38117 r38114 (OptReplay.join certDb 38115 38116 38117 r38115 r38116)) (OptReplay.join certDb 38117 38118 38120 r38117 (OptReplay.join certDb 38118 38119 38120 r38118 r38119))) (OptReplay.join certDb 38120 38123 38127 (OptReplay.join certDb 38120 38121 38123 r38120 (OptReplay.join certDb 38121 38122 38123 r38121 r38122)) (OptReplay.join certDb 38123 38125 38127 (OptReplay.join certDb 38123 38124 38125 r38123 r38124) (OptReplay.join certDb 38125 38126 38127 r38125 r38126)))))) (OptReplay.join certDb 38127 38152 38177 (OptReplay.join certDb 38127 38139 38152 (OptReplay.join certDb 38127 38133 38139 (OptReplay.join certDb 38127 38130 38133 (OptReplay.join certDb 38127 38128 38130 r38127 (OptReplay.join certDb 38128 38129 38130 r38128 r38129)) (OptReplay.join certDb 38130 38131 38133 r38130 (OptReplay.join certDb 38131 38132 38133 r38131 r38132))) (OptReplay.join certDb 38133 38136 38139 (OptReplay.join certDb 38133 38134 38136 r38133 (OptReplay.join certDb 38134 38135 38136 r38134 r38135)) (OptReplay.join certDb 38136 38137 38139 r38136 (OptReplay.join certDb 38137 38138 38139 r38137 r38138)))) (OptReplay.join certDb 38139 38145 38152 (OptReplay.join certDb 38139 38142 38145 (OptReplay.join certDb 38139 38140 38142 r38139 (OptReplay.join certDb 38140 38141 38142 r38140 r38141)) (OptReplay.join certDb 38142 38143 38145 r38142 (OptReplay.join certDb 38143 38144 38145 r38143 r38144))) (OptReplay.join certDb 38145 38148 38152 (OptReplay.join certDb 38145 38146 38148 r38145 (OptReplay.join certDb 38146 38147 38148 r38146 r38147)) (OptReplay.join certDb 38148 38150 38152 (OptReplay.join certDb 38148 38149 38150 r38148 r38149) (OptReplay.join certDb 38150 38151 38152 r38150 r38151))))) (OptReplay.join certDb 38152 38164 38177 (OptReplay.join certDb 38152 38158 38164 (OptReplay.join certDb 38152 38155 38158 (OptReplay.join certDb 38152 38153 38155 r38152 (OptReplay.join certDb 38153 38154 38155 r38153 r38154)) (OptReplay.join certDb 38155 38156 38158 r38155 (OptReplay.join certDb 38156 38157 38158 r38156 r38157))) (OptReplay.join certDb 38158 38161 38164 (OptReplay.join certDb 38158 38159 38161 r38158 (OptReplay.join certDb 38159 38160 38161 r38159 r38160)) (OptReplay.join certDb 38161 38162 38164 r38161 (OptReplay.join certDb 38162 38163 38164 r38162 r38163)))) (OptReplay.join certDb 38164 38170 38177 (OptReplay.join certDb 38164 38167 38170 (OptReplay.join certDb 38164 38165 38167 r38164 (OptReplay.join certDb 38165 38166 38167 r38165 r38166)) (OptReplay.join certDb 38167 38168 38170 r38167 (OptReplay.join certDb 38168 38169 38170 r38168 r38169))) (OptReplay.join certDb 38170 38173 38177 (OptReplay.join certDb 38170 38171 38173 r38170 (OptReplay.join certDb 38171 38172 38173 r38171 r38172)) (OptReplay.join certDb 38173 38175 38177 (OptReplay.join certDb 38173 38174 38175 r38173 r38174) (OptReplay.join certDb 38175 38176 38177 r38175 r38176))))))) (OptReplay.join certDb 38177 38227 38277 (OptReplay.join certDb 38177 38202 38227 (OptReplay.join certDb 38177 38189 38202 (OptReplay.join certDb 38177 38183 38189 (OptReplay.join certDb 38177 38180 38183 (OptReplay.join certDb 38177 38178 38180 r38177 (OptReplay.join certDb 38178 38179 38180 r38178 r38179)) (OptReplay.join certDb 38180 38181 38183 r38180 (OptReplay.join certDb 38181 38182 38183 r38181 r38182))) (OptReplay.join certDb 38183 38186 38189 (OptReplay.join certDb 38183 38184 38186 r38183 (OptReplay.join certDb 38184 38185 38186 r38184 r38185)) (OptReplay.join certDb 38186 38187 38189 r38186 (OptReplay.join certDb 38187 38188 38189 r38187 r38188)))) (OptReplay.join certDb 38189 38195 38202 (OptReplay.join certDb 38189 38192 38195 (OptReplay.join certDb 38189 38190 38192 r38189 (OptReplay.join certDb 38190 38191 38192 r38190 r38191)) (OptReplay.join certDb 38192 38193 38195 r38192 (OptReplay.join certDb 38193 38194 38195 r38193 r38194))) (OptReplay.join certDb 38195 38198 38202 (OptReplay.join certDb 38195 38196 38198 r38195 (OptReplay.join certDb 38196 38197 38198 r38196 r38197)) (OptReplay.join certDb 38198 38200 38202 (OptReplay.join certDb 38198 38199 38200 r38198 r38199) (OptReplay.join certDb 38200 38201 38202 r38200 r38201))))) (OptReplay.join certDb 38202 38214 38227 (OptReplay.join certDb 38202 38208 38214 (OptReplay.join certDb 38202 38205 38208 (OptReplay.join certDb 38202 38203 38205 r38202 (OptReplay.join certDb 38203 38204 38205 r38203 r38204)) (OptReplay.join certDb 38205 38206 38208 r38205 (OptReplay.join certDb 38206 38207 38208 r38206 r38207))) (OptReplay.join certDb 38208 38211 38214 (OptReplay.join certDb 38208 38209 38211 r38208 (OptReplay.join certDb 38209 38210 38211 r38209 r38210)) (OptReplay.join certDb 38211 38212 38214 r38211 (OptReplay.join certDb 38212 38213 38214 r38212 r38213)))) (OptReplay.join certDb 38214 38220 38227 (OptReplay.join certDb 38214 38217 38220 (OptReplay.join certDb 38214 38215 38217 r38214 (OptReplay.join certDb 38215 38216 38217 r38215 r38216)) (OptReplay.join certDb 38217 38218 38220 r38217 (OptReplay.join certDb 38218 38219 38220 r38218 r38219))) (OptReplay.join certDb 38220 38223 38227 (OptReplay.join certDb 38220 38221 38223 r38220 (OptReplay.join certDb 38221 38222 38223 r38221 r38222)) (OptReplay.join certDb 38223 38225 38227 (OptReplay.join certDb 38223 38224 38225 r38223 r38224) (OptReplay.join certDb 38225 38226 38227 r38225 r38226)))))) (OptReplay.join certDb 38227 38252 38277 (OptReplay.join certDb 38227 38239 38252 (OptReplay.join certDb 38227 38233 38239 (OptReplay.join certDb 38227 38230 38233 (OptReplay.join certDb 38227 38228 38230 r38227 (OptReplay.join certDb 38228 38229 38230 r38228 r38229)) (OptReplay.join certDb 38230 38231 38233 r38230 (OptReplay.join certDb 38231 38232 38233 r38231 r38232))) (OptReplay.join certDb 38233 38236 38239 (OptReplay.join certDb 38233 38234 38236 r38233 (OptReplay.join certDb 38234 38235 38236 r38234 r38235)) (OptReplay.join certDb 38236 38237 38239 r38236 (OptReplay.join certDb 38237 38238 38239 r38237 r38238)))) (OptReplay.join certDb 38239 38245 38252 (OptReplay.join certDb 38239 38242 38245 (OptReplay.join certDb 38239 38240 38242 r38239 (OptReplay.join certDb 38240 38241 38242 r38240 r38241)) (OptReplay.join certDb 38242 38243 38245 r38242 (OptReplay.join certDb 38243 38244 38245 r38243 r38244))) (OptReplay.join certDb 38245 38248 38252 (OptReplay.join certDb 38245 38246 38248 r38245 (OptReplay.join certDb 38246 38247 38248 r38246 r38247)) (OptReplay.join certDb 38248 38250 38252 (OptReplay.join certDb 38248 38249 38250 r38248 r38249) (OptReplay.join certDb 38250 38251 38252 r38250 r38251))))) (OptReplay.join certDb 38252 38264 38277 (OptReplay.join certDb 38252 38258 38264 (OptReplay.join certDb 38252 38255 38258 (OptReplay.join certDb 38252 38253 38255 r38252 (OptReplay.join certDb 38253 38254 38255 r38253 r38254)) (OptReplay.join certDb 38255 38256 38258 r38255 (OptReplay.join certDb 38256 38257 38258 r38256 r38257))) (OptReplay.join certDb 38258 38261 38264 (OptReplay.join certDb 38258 38259 38261 r38258 (OptReplay.join certDb 38259 38260 38261 r38259 r38260)) (OptReplay.join certDb 38261 38262 38264 r38261 (OptReplay.join certDb 38262 38263 38264 r38262 r38263)))) (OptReplay.join certDb 38264 38270 38277 (OptReplay.join certDb 38264 38267 38270 (OptReplay.join certDb 38264 38265 38267 r38264 (OptReplay.join certDb 38265 38266 38267 r38265 r38266)) (OptReplay.join certDb 38267 38268 38270 r38267 (OptReplay.join certDb 38268 38269 38270 r38268 r38269))) (OptReplay.join certDb 38270 38273 38277 (OptReplay.join certDb 38270 38271 38273 r38270 (OptReplay.join certDb 38271 38272 38273 r38271 r38272)) (OptReplay.join certDb 38273 38275 38277 (OptReplay.join certDb 38273 38274 38275 r38273 r38274) (OptReplay.join certDb 38275 38276 38277 r38275 r38276)))))))) (OptReplay.join certDb 38277 38377 38477 (OptReplay.join certDb 38277 38327 38377 (OptReplay.join certDb 38277 38302 38327 (OptReplay.join certDb 38277 38289 38302 (OptReplay.join certDb 38277 38283 38289 (OptReplay.join certDb 38277 38280 38283 (OptReplay.join certDb 38277 38278 38280 r38277 (OptReplay.join certDb 38278 38279 38280 r38278 r38279)) (OptReplay.join certDb 38280 38281 38283 r38280 (OptReplay.join certDb 38281 38282 38283 r38281 r38282))) (OptReplay.join certDb 38283 38286 38289 (OptReplay.join certDb 38283 38284 38286 r38283 (OptReplay.join certDb 38284 38285 38286 r38284 r38285)) (OptReplay.join certDb 38286 38287 38289 r38286 (OptReplay.join certDb 38287 38288 38289 r38287 r38288)))) (OptReplay.join certDb 38289 38295 38302 (OptReplay.join certDb 38289 38292 38295 (OptReplay.join certDb 38289 38290 38292 r38289 (OptReplay.join certDb 38290 38291 38292 r38290 r38291)) (OptReplay.join certDb 38292 38293 38295 r38292 (OptReplay.join certDb 38293 38294 38295 r38293 r38294))) (OptReplay.join certDb 38295 38298 38302 (OptReplay.join certDb 38295 38296 38298 r38295 (OptReplay.join certDb 38296 38297 38298 r38296 r38297)) (OptReplay.join certDb 38298 38300 38302 (OptReplay.join certDb 38298 38299 38300 r38298 r38299) (OptReplay.join certDb 38300 38301 38302 r38300 r38301))))) (OptReplay.join certDb 38302 38314 38327 (OptReplay.join certDb 38302 38308 38314 (OptReplay.join certDb 38302 38305 38308 (OptReplay.join certDb 38302 38303 38305 r38302 (OptReplay.join certDb 38303 38304 38305 r38303 r38304)) (OptReplay.join certDb 38305 38306 38308 r38305 (OptReplay.join certDb 38306 38307 38308 r38306 r38307))) (OptReplay.join certDb 38308 38311 38314 (OptReplay.join certDb 38308 38309 38311 r38308 (OptReplay.join certDb 38309 38310 38311 r38309 r38310)) (OptReplay.join certDb 38311 38312 38314 r38311 (OptReplay.join certDb 38312 38313 38314 r38312 r38313)))) (OptReplay.join certDb 38314 38320 38327 (OptReplay.join certDb 38314 38317 38320 (OptReplay.join certDb 38314 38315 38317 r38314 (OptReplay.join certDb 38315 38316 38317 r38315 r38316)) (OptReplay.join certDb 38317 38318 38320 r38317 (OptReplay.join certDb 38318 38319 38320 r38318 r38319))) (OptReplay.join certDb 38320 38323 38327 (OptReplay.join certDb 38320 38321 38323 r38320 (OptReplay.join certDb 38321 38322 38323 r38321 r38322)) (OptReplay.join certDb 38323 38325 38327 (OptReplay.join certDb 38323 38324 38325 r38323 r38324) (OptReplay.join certDb 38325 38326 38327 r38325 r38326)))))) (OptReplay.join certDb 38327 38352 38377 (OptReplay.join certDb 38327 38339 38352 (OptReplay.join certDb 38327 38333 38339 (OptReplay.join certDb 38327 38330 38333 (OptReplay.join certDb 38327 38328 38330 r38327 (OptReplay.join certDb 38328 38329 38330 r38328 r38329)) (OptReplay.join certDb 38330 38331 38333 r38330 (OptReplay.join certDb 38331 38332 38333 r38331 r38332))) (OptReplay.join certDb 38333 38336 38339 (OptReplay.join certDb 38333 38334 38336 r38333 (OptReplay.join certDb 38334 38335 38336 r38334 r38335)) (OptReplay.join certDb 38336 38337 38339 r38336 (OptReplay.join certDb 38337 38338 38339 r38337 r38338)))) (OptReplay.join certDb 38339 38345 38352 (OptReplay.join certDb 38339 38342 38345 (OptReplay.join certDb 38339 38340 38342 r38339 (OptReplay.join certDb 38340 38341 38342 r38340 r38341)) (OptReplay.join certDb 38342 38343 38345 r38342 (OptReplay.join certDb 38343 38344 38345 r38343 r38344))) (OptReplay.join certDb 38345 38348 38352 (OptReplay.join certDb 38345 38346 38348 r38345 (OptReplay.join certDb 38346 38347 38348 r38346 r38347)) (OptReplay.join certDb 38348 38350 38352 (OptReplay.join certDb 38348 38349 38350 r38348 r38349) (OptReplay.join certDb 38350 38351 38352 r38350 r38351))))) (OptReplay.join certDb 38352 38364 38377 (OptReplay.join certDb 38352 38358 38364 (OptReplay.join certDb 38352 38355 38358 (OptReplay.join certDb 38352 38353 38355 r38352 (OptReplay.join certDb 38353 38354 38355 r38353 r38354)) (OptReplay.join certDb 38355 38356 38358 r38355 (OptReplay.join certDb 38356 38357 38358 r38356 r38357))) (OptReplay.join certDb 38358 38361 38364 (OptReplay.join certDb 38358 38359 38361 r38358 (OptReplay.join certDb 38359 38360 38361 r38359 r38360)) (OptReplay.join certDb 38361 38362 38364 r38361 (OptReplay.join certDb 38362 38363 38364 r38362 r38363)))) (OptReplay.join certDb 38364 38370 38377 (OptReplay.join certDb 38364 38367 38370 (OptReplay.join certDb 38364 38365 38367 r38364 (OptReplay.join certDb 38365 38366 38367 r38365 r38366)) (OptReplay.join certDb 38367 38368 38370 r38367 (OptReplay.join certDb 38368 38369 38370 r38368 r38369))) (OptReplay.join certDb 38370 38373 38377 (OptReplay.join certDb 38370 38371 38373 r38370 (OptReplay.join certDb 38371 38372 38373 r38371 r38372)) (OptReplay.join certDb 38373 38375 38377 (OptReplay.join certDb 38373 38374 38375 r38373 r38374) (OptReplay.join certDb 38375 38376 38377 r38375 r38376))))))) (OptReplay.join certDb 38377 38427 38477 (OptReplay.join certDb 38377 38402 38427 (OptReplay.join certDb 38377 38389 38402 (OptReplay.join certDb 38377 38383 38389 (OptReplay.join certDb 38377 38380 38383 (OptReplay.join certDb 38377 38378 38380 r38377 (OptReplay.join certDb 38378 38379 38380 r38378 r38379)) (OptReplay.join certDb 38380 38381 38383 r38380 (OptReplay.join certDb 38381 38382 38383 r38381 r38382))) (OptReplay.join certDb 38383 38386 38389 (OptReplay.join certDb 38383 38384 38386 r38383 (OptReplay.join certDb 38384 38385 38386 r38384 r38385)) (OptReplay.join certDb 38386 38387 38389 r38386 (OptReplay.join certDb 38387 38388 38389 r38387 r38388)))) (OptReplay.join certDb 38389 38395 38402 (OptReplay.join certDb 38389 38392 38395 (OptReplay.join certDb 38389 38390 38392 r38389 (OptReplay.join certDb 38390 38391 38392 r38390 r38391)) (OptReplay.join certDb 38392 38393 38395 r38392 (OptReplay.join certDb 38393 38394 38395 r38393 r38394))) (OptReplay.join certDb 38395 38398 38402 (OptReplay.join certDb 38395 38396 38398 r38395 (OptReplay.join certDb 38396 38397 38398 r38396 r38397)) (OptReplay.join certDb 38398 38400 38402 (OptReplay.join certDb 38398 38399 38400 r38398 r38399) (OptReplay.join certDb 38400 38401 38402 r38400 r38401))))) (OptReplay.join certDb 38402 38414 38427 (OptReplay.join certDb 38402 38408 38414 (OptReplay.join certDb 38402 38405 38408 (OptReplay.join certDb 38402 38403 38405 r38402 (OptReplay.join certDb 38403 38404 38405 r38403 r38404)) (OptReplay.join certDb 38405 38406 38408 r38405 (OptReplay.join certDb 38406 38407 38408 r38406 r38407))) (OptReplay.join certDb 38408 38411 38414 (OptReplay.join certDb 38408 38409 38411 r38408 (OptReplay.join certDb 38409 38410 38411 r38409 r38410)) (OptReplay.join certDb 38411 38412 38414 r38411 (OptReplay.join certDb 38412 38413 38414 r38412 r38413)))) (OptReplay.join certDb 38414 38420 38427 (OptReplay.join certDb 38414 38417 38420 (OptReplay.join certDb 38414 38415 38417 r38414 (OptReplay.join certDb 38415 38416 38417 r38415 r38416)) (OptReplay.join certDb 38417 38418 38420 r38417 (OptReplay.join certDb 38418 38419 38420 r38418 r38419))) (OptReplay.join certDb 38420 38423 38427 (OptReplay.join certDb 38420 38421 38423 r38420 (OptReplay.join certDb 38421 38422 38423 r38421 r38422)) (OptReplay.join certDb 38423 38425 38427 (OptReplay.join certDb 38423 38424 38425 r38423 r38424) (OptReplay.join certDb 38425 38426 38427 r38425 r38426)))))) (OptReplay.join certDb 38427 38452 38477 (OptReplay.join certDb 38427 38439 38452 (OptReplay.join certDb 38427 38433 38439 (OptReplay.join certDb 38427 38430 38433 (OptReplay.join certDb 38427 38428 38430 r38427 (OptReplay.join certDb 38428 38429 38430 r38428 r38429)) (OptReplay.join certDb 38430 38431 38433 r38430 (OptReplay.join certDb 38431 38432 38433 r38431 r38432))) (OptReplay.join certDb 38433 38436 38439 (OptReplay.join certDb 38433 38434 38436 r38433 (OptReplay.join certDb 38434 38435 38436 r38434 r38435)) (OptReplay.join certDb 38436 38437 38439 r38436 (OptReplay.join certDb 38437 38438 38439 r38437 r38438)))) (OptReplay.join certDb 38439 38445 38452 (OptReplay.join certDb 38439 38442 38445 (OptReplay.join certDb 38439 38440 38442 r38439 (OptReplay.join certDb 38440 38441 38442 r38440 r38441)) (OptReplay.join certDb 38442 38443 38445 r38442 (OptReplay.join certDb 38443 38444 38445 r38443 r38444))) (OptReplay.join certDb 38445 38448 38452 (OptReplay.join certDb 38445 38446 38448 r38445 (OptReplay.join certDb 38446 38447 38448 r38446 r38447)) (OptReplay.join certDb 38448 38450 38452 (OptReplay.join certDb 38448 38449 38450 r38448 r38449) (OptReplay.join certDb 38450 38451 38452 r38450 r38451))))) (OptReplay.join certDb 38452 38464 38477 (OptReplay.join certDb 38452 38458 38464 (OptReplay.join certDb 38452 38455 38458 (OptReplay.join certDb 38452 38453 38455 r38452 (OptReplay.join certDb 38453 38454 38455 r38453 r38454)) (OptReplay.join certDb 38455 38456 38458 r38455 (OptReplay.join certDb 38456 38457 38458 r38456 r38457))) (OptReplay.join certDb 38458 38461 38464 (OptReplay.join certDb 38458 38459 38461 r38458 (OptReplay.join certDb 38459 38460 38461 r38459 r38460)) (OptReplay.join certDb 38461 38462 38464 r38461 (OptReplay.join certDb 38462 38463 38464 r38462 r38463)))) (OptReplay.join certDb 38464 38470 38477 (OptReplay.join certDb 38464 38467 38470 (OptReplay.join certDb 38464 38465 38467 r38464 (OptReplay.join certDb 38465 38466 38467 r38465 r38466)) (OptReplay.join certDb 38467 38468 38470 r38467 (OptReplay.join certDb 38468 38469 38470 r38468 r38469))) (OptReplay.join certDb 38470 38473 38477 (OptReplay.join certDb 38470 38471 38473 r38470 (OptReplay.join certDb 38471 38472 38473 r38471 r38472)) (OptReplay.join certDb 38473 38475 38477 (OptReplay.join certDb 38473 38474 38475 r38473 r38474) (OptReplay.join certDb 38475 38476 38477 r38475 r38476))))))))))) (OptReplay.join certDb 38477 39277 40077 (OptReplay.join certDb 38477 38877 39277 (OptReplay.join certDb 38477 38677 38877 (OptReplay.join certDb 38477 38577 38677 (OptReplay.join certDb 38477 38527 38577 (OptReplay.join certDb 38477 38502 38527 (OptReplay.join certDb 38477 38489 38502 (OptReplay.join certDb 38477 38483 38489 (OptReplay.join certDb 38477 38480 38483 (OptReplay.join certDb 38477 38478 38480 r38477 (OptReplay.join certDb 38478 38479 38480 r38478 r38479)) (OptReplay.join certDb 38480 38481 38483 r38480 (OptReplay.join certDb 38481 38482 38483 r38481 r38482))) (OptReplay.join certDb 38483 38486 38489 (OptReplay.join certDb 38483 38484 38486 r38483 (OptReplay.join certDb 38484 38485 38486 r38484 r38485)) (OptReplay.join certDb 38486 38487 38489 r38486 (OptReplay.join certDb 38487 38488 38489 r38487 r38488)))) (OptReplay.join certDb 38489 38495 38502 (OptReplay.join certDb 38489 38492 38495 (OptReplay.join certDb 38489 38490 38492 r38489 (OptReplay.join certDb 38490 38491 38492 r38490 r38491)) (OptReplay.join certDb 38492 38493 38495 r38492 (OptReplay.join certDb 38493 38494 38495 r38493 r38494))) (OptReplay.join certDb 38495 38498 38502 (OptReplay.join certDb 38495 38496 38498 r38495 (OptReplay.join certDb 38496 38497 38498 r38496 r38497)) (OptReplay.join certDb 38498 38500 38502 (OptReplay.join certDb 38498 38499 38500 r38498 r38499) (OptReplay.join certDb 38500 38501 38502 r38500 r38501))))) (OptReplay.join certDb 38502 38514 38527 (OptReplay.join certDb 38502 38508 38514 (OptReplay.join certDb 38502 38505 38508 (OptReplay.join certDb 38502 38503 38505 r38502 (OptReplay.join certDb 38503 38504 38505 r38503 r38504)) (OptReplay.join certDb 38505 38506 38508 r38505 (OptReplay.join certDb 38506 38507 38508 r38506 r38507))) (OptReplay.join certDb 38508 38511 38514 (OptReplay.join certDb 38508 38509 38511 r38508 (OptReplay.join certDb 38509 38510 38511 r38509 r38510)) (OptReplay.join certDb 38511 38512 38514 r38511 (OptReplay.join certDb 38512 38513 38514 r38512 r38513)))) (OptReplay.join certDb 38514 38520 38527 (OptReplay.join certDb 38514 38517 38520 (OptReplay.join certDb 38514 38515 38517 r38514 (OptReplay.join certDb 38515 38516 38517 r38515 r38516)) (OptReplay.join certDb 38517 38518 38520 r38517 (OptReplay.join certDb 38518 38519 38520 r38518 r38519))) (OptReplay.join certDb 38520 38523 38527 (OptReplay.join certDb 38520 38521 38523 r38520 (OptReplay.join certDb 38521 38522 38523 r38521 r38522)) (OptReplay.join certDb 38523 38525 38527 (OptReplay.join certDb 38523 38524 38525 r38523 r38524) (OptReplay.join certDb 38525 38526 38527 r38525 r38526)))))) (OptReplay.join certDb 38527 38552 38577 (OptReplay.join certDb 38527 38539 38552 (OptReplay.join certDb 38527 38533 38539 (OptReplay.join certDb 38527 38530 38533 (OptReplay.join certDb 38527 38528 38530 r38527 (OptReplay.join certDb 38528 38529 38530 r38528 r38529)) (OptReplay.join certDb 38530 38531 38533 r38530 (OptReplay.join certDb 38531 38532 38533 r38531 r38532))) (OptReplay.join certDb 38533 38536 38539 (OptReplay.join certDb 38533 38534 38536 r38533 (OptReplay.join certDb 38534 38535 38536 r38534 r38535)) (OptReplay.join certDb 38536 38537 38539 r38536 (OptReplay.join certDb 38537 38538 38539 r38537 r38538)))) (OptReplay.join certDb 38539 38545 38552 (OptReplay.join certDb 38539 38542 38545 (OptReplay.join certDb 38539 38540 38542 r38539 (OptReplay.join certDb 38540 38541 38542 r38540 r38541)) (OptReplay.join certDb 38542 38543 38545 r38542 (OptReplay.join certDb 38543 38544 38545 r38543 r38544))) (OptReplay.join certDb 38545 38548 38552 (OptReplay.join certDb 38545 38546 38548 r38545 (OptReplay.join certDb 38546 38547 38548 r38546 r38547)) (OptReplay.join certDb 38548 38550 38552 (OptReplay.join certDb 38548 38549 38550 r38548 r38549) (OptReplay.join certDb 38550 38551 38552 r38550 r38551))))) (OptReplay.join certDb 38552 38564 38577 (OptReplay.join certDb 38552 38558 38564 (OptReplay.join certDb 38552 38555 38558 (OptReplay.join certDb 38552 38553 38555 r38552 (OptReplay.join certDb 38553 38554 38555 r38553 r38554)) (OptReplay.join certDb 38555 38556 38558 r38555 (OptReplay.join certDb 38556 38557 38558 r38556 r38557))) (OptReplay.join certDb 38558 38561 38564 (OptReplay.join certDb 38558 38559 38561 r38558 (OptReplay.join certDb 38559 38560 38561 r38559 r38560)) (OptReplay.join certDb 38561 38562 38564 r38561 (OptReplay.join certDb 38562 38563 38564 r38562 r38563)))) (OptReplay.join certDb 38564 38570 38577 (OptReplay.join certDb 38564 38567 38570 (OptReplay.join certDb 38564 38565 38567 r38564 (OptReplay.join certDb 38565 38566 38567 r38565 r38566)) (OptReplay.join certDb 38567 38568 38570 r38567 (OptReplay.join certDb 38568 38569 38570 r38568 r38569))) (OptReplay.join certDb 38570 38573 38577 (OptReplay.join certDb 38570 38571 38573 r38570 (OptReplay.join certDb 38571 38572 38573 r38571 r38572)) (OptReplay.join certDb 38573 38575 38577 (OptReplay.join certDb 38573 38574 38575 r38573 r38574) (OptReplay.join certDb 38575 38576 38577 r38575 r38576))))))) (OptReplay.join certDb 38577 38627 38677 (OptReplay.join certDb 38577 38602 38627 (OptReplay.join certDb 38577 38589 38602 (OptReplay.join certDb 38577 38583 38589 (OptReplay.join certDb 38577 38580 38583 (OptReplay.join certDb 38577 38578 38580 r38577 (OptReplay.join certDb 38578 38579 38580 r38578 r38579)) (OptReplay.join certDb 38580 38581 38583 r38580 (OptReplay.join certDb 38581 38582 38583 r38581 r38582))) (OptReplay.join certDb 38583 38586 38589 (OptReplay.join certDb 38583 38584 38586 r38583 (OptReplay.join certDb 38584 38585 38586 r38584 r38585)) (OptReplay.join certDb 38586 38587 38589 r38586 (OptReplay.join certDb 38587 38588 38589 r38587 r38588)))) (OptReplay.join certDb 38589 38595 38602 (OptReplay.join certDb 38589 38592 38595 (OptReplay.join certDb 38589 38590 38592 r38589 (OptReplay.join certDb 38590 38591 38592 r38590 r38591)) (OptReplay.join certDb 38592 38593 38595 r38592 (OptReplay.join certDb 38593 38594 38595 r38593 r38594))) (OptReplay.join certDb 38595 38598 38602 (OptReplay.join certDb 38595 38596 38598 r38595 (OptReplay.join certDb 38596 38597 38598 r38596 r38597)) (OptReplay.join certDb 38598 38600 38602 (OptReplay.join certDb 38598 38599 38600 r38598 r38599) (OptReplay.join certDb 38600 38601 38602 r38600 r38601))))) (OptReplay.join certDb 38602 38614 38627 (OptReplay.join certDb 38602 38608 38614 (OptReplay.join certDb 38602 38605 38608 (OptReplay.join certDb 38602 38603 38605 r38602 (OptReplay.join certDb 38603 38604 38605 r38603 r38604)) (OptReplay.join certDb 38605 38606 38608 r38605 (OptReplay.join certDb 38606 38607 38608 r38606 r38607))) (OptReplay.join certDb 38608 38611 38614 (OptReplay.join certDb 38608 38609 38611 r38608 (OptReplay.join certDb 38609 38610 38611 r38609 r38610)) (OptReplay.join certDb 38611 38612 38614 r38611 (OptReplay.join certDb 38612 38613 38614 r38612 r38613)))) (OptReplay.join certDb 38614 38620 38627 (OptReplay.join certDb 38614 38617 38620 (OptReplay.join certDb 38614 38615 38617 r38614 (OptReplay.join certDb 38615 38616 38617 r38615 r38616)) (OptReplay.join certDb 38617 38618 38620 r38617 (OptReplay.join certDb 38618 38619 38620 r38618 r38619))) (OptReplay.join certDb 38620 38623 38627 (OptReplay.join certDb 38620 38621 38623 r38620 (OptReplay.join certDb 38621 38622 38623 r38621 r38622)) (OptReplay.join certDb 38623 38625 38627 (OptReplay.join certDb 38623 38624 38625 r38623 r38624) (OptReplay.join certDb 38625 38626 38627 r38625 r38626)))))) (OptReplay.join certDb 38627 38652 38677 (OptReplay.join certDb 38627 38639 38652 (OptReplay.join certDb 38627 38633 38639 (OptReplay.join certDb 38627 38630 38633 (OptReplay.join certDb 38627 38628 38630 r38627 (OptReplay.join certDb 38628 38629 38630 r38628 r38629)) (OptReplay.join certDb 38630 38631 38633 r38630 (OptReplay.join certDb 38631 38632 38633 r38631 r38632))) (OptReplay.join certDb 38633 38636 38639 (OptReplay.join certDb 38633 38634 38636 r38633 (OptReplay.join certDb 38634 38635 38636 r38634 r38635)) (OptReplay.join certDb 38636 38637 38639 r38636 (OptReplay.join certDb 38637 38638 38639 r38637 r38638)))) (OptReplay.join certDb 38639 38645 38652 (OptReplay.join certDb 38639 38642 38645 (OptReplay.join certDb 38639 38640 38642 r38639 (OptReplay.join certDb 38640 38641 38642 r38640 r38641)) (OptReplay.join certDb 38642 38643 38645 r38642 (OptReplay.join certDb 38643 38644 38645 r38643 r38644))) (OptReplay.join certDb 38645 38648 38652 (OptReplay.join certDb 38645 38646 38648 r38645 (OptReplay.join certDb 38646 38647 38648 r38646 r38647)) (OptReplay.join certDb 38648 38650 38652 (OptReplay.join certDb 38648 38649 38650 r38648 r38649) (OptReplay.join certDb 38650 38651 38652 r38650 r38651))))) (OptReplay.join certDb 38652 38664 38677 (OptReplay.join certDb 38652 38658 38664 (OptReplay.join certDb 38652 38655 38658 (OptReplay.join certDb 38652 38653 38655 r38652 (OptReplay.join certDb 38653 38654 38655 r38653 r38654)) (OptReplay.join certDb 38655 38656 38658 r38655 (OptReplay.join certDb 38656 38657 38658 r38656 r38657))) (OptReplay.join certDb 38658 38661 38664 (OptReplay.join certDb 38658 38659 38661 r38658 (OptReplay.join certDb 38659 38660 38661 r38659 r38660)) (OptReplay.join certDb 38661 38662 38664 r38661 (OptReplay.join certDb 38662 38663 38664 r38662 r38663)))) (OptReplay.join certDb 38664 38670 38677 (OptReplay.join certDb 38664 38667 38670 (OptReplay.join certDb 38664 38665 38667 r38664 (OptReplay.join certDb 38665 38666 38667 r38665 r38666)) (OptReplay.join certDb 38667 38668 38670 r38667 (OptReplay.join certDb 38668 38669 38670 r38668 r38669))) (OptReplay.join certDb 38670 38673 38677 (OptReplay.join certDb 38670 38671 38673 r38670 (OptReplay.join certDb 38671 38672 38673 r38671 r38672)) (OptReplay.join certDb 38673 38675 38677 (OptReplay.join certDb 38673 38674 38675 r38673 r38674) (OptReplay.join certDb 38675 38676 38677 r38675 r38676)))))))) (OptReplay.join certDb 38677 38777 38877 (OptReplay.join certDb 38677 38727 38777 (OptReplay.join certDb 38677 38702 38727 (OptReplay.join certDb 38677 38689 38702 (OptReplay.join certDb 38677 38683 38689 (OptReplay.join certDb 38677 38680 38683 (OptReplay.join certDb 38677 38678 38680 r38677 (OptReplay.join certDb 38678 38679 38680 r38678 r38679)) (OptReplay.join certDb 38680 38681 38683 r38680 (OptReplay.join certDb 38681 38682 38683 r38681 r38682))) (OptReplay.join certDb 38683 38686 38689 (OptReplay.join certDb 38683 38684 38686 r38683 (OptReplay.join certDb 38684 38685 38686 r38684 r38685)) (OptReplay.join certDb 38686 38687 38689 r38686 (OptReplay.join certDb 38687 38688 38689 r38687 r38688)))) (OptReplay.join certDb 38689 38695 38702 (OptReplay.join certDb 38689 38692 38695 (OptReplay.join certDb 38689 38690 38692 r38689 (OptReplay.join certDb 38690 38691 38692 r38690 r38691)) (OptReplay.join certDb 38692 38693 38695 r38692 (OptReplay.join certDb 38693 38694 38695 r38693 r38694))) (OptReplay.join certDb 38695 38698 38702 (OptReplay.join certDb 38695 38696 38698 r38695 (OptReplay.join certDb 38696 38697 38698 r38696 r38697)) (OptReplay.join certDb 38698 38700 38702 (OptReplay.join certDb 38698 38699 38700 r38698 r38699) (OptReplay.join certDb 38700 38701 38702 r38700 r38701))))) (OptReplay.join certDb 38702 38714 38727 (OptReplay.join certDb 38702 38708 38714 (OptReplay.join certDb 38702 38705 38708 (OptReplay.join certDb 38702 38703 38705 r38702 (OptReplay.join certDb 38703 38704 38705 r38703 r38704)) (OptReplay.join certDb 38705 38706 38708 r38705 (OptReplay.join certDb 38706 38707 38708 r38706 r38707))) (OptReplay.join certDb 38708 38711 38714 (OptReplay.join certDb 38708 38709 38711 r38708 (OptReplay.join certDb 38709 38710 38711 r38709 r38710)) (OptReplay.join certDb 38711 38712 38714 r38711 (OptReplay.join certDb 38712 38713 38714 r38712 r38713)))) (OptReplay.join certDb 38714 38720 38727 (OptReplay.join certDb 38714 38717 38720 (OptReplay.join certDb 38714 38715 38717 r38714 (OptReplay.join certDb 38715 38716 38717 r38715 r38716)) (OptReplay.join certDb 38717 38718 38720 r38717 (OptReplay.join certDb 38718 38719 38720 r38718 r38719))) (OptReplay.join certDb 38720 38723 38727 (OptReplay.join certDb 38720 38721 38723 r38720 (OptReplay.join certDb 38721 38722 38723 r38721 r38722)) (OptReplay.join certDb 38723 38725 38727 (OptReplay.join certDb 38723 38724 38725 r38723 r38724) (OptReplay.join certDb 38725 38726 38727 r38725 r38726)))))) (OptReplay.join certDb 38727 38752 38777 (OptReplay.join certDb 38727 38739 38752 (OptReplay.join certDb 38727 38733 38739 (OptReplay.join certDb 38727 38730 38733 (OptReplay.join certDb 38727 38728 38730 r38727 (OptReplay.join certDb 38728 38729 38730 r38728 r38729)) (OptReplay.join certDb 38730 38731 38733 r38730 (OptReplay.join certDb 38731 38732 38733 r38731 r38732))) (OptReplay.join certDb 38733 38736 38739 (OptReplay.join certDb 38733 38734 38736 r38733 (OptReplay.join certDb 38734 38735 38736 r38734 r38735)) (OptReplay.join certDb 38736 38737 38739 r38736 (OptReplay.join certDb 38737 38738 38739 r38737 r38738)))) (OptReplay.join certDb 38739 38745 38752 (OptReplay.join certDb 38739 38742 38745 (OptReplay.join certDb 38739 38740 38742 r38739 (OptReplay.join certDb 38740 38741 38742 r38740 r38741)) (OptReplay.join certDb 38742 38743 38745 r38742 (OptReplay.join certDb 38743 38744 38745 r38743 r38744))) (OptReplay.join certDb 38745 38748 38752 (OptReplay.join certDb 38745 38746 38748 r38745 (OptReplay.join certDb 38746 38747 38748 r38746 r38747)) (OptReplay.join certDb 38748 38750 38752 (OptReplay.join certDb 38748 38749 38750 r38748 r38749) (OptReplay.join certDb 38750 38751 38752 r38750 r38751))))) (OptReplay.join certDb 38752 38764 38777 (OptReplay.join certDb 38752 38758 38764 (OptReplay.join certDb 38752 38755 38758 (OptReplay.join certDb 38752 38753 38755 r38752 (OptReplay.join certDb 38753 38754 38755 r38753 r38754)) (OptReplay.join certDb 38755 38756 38758 r38755 (OptReplay.join certDb 38756 38757 38758 r38756 r38757))) (OptReplay.join certDb 38758 38761 38764 (OptReplay.join certDb 38758 38759 38761 r38758 (OptReplay.join certDb 38759 38760 38761 r38759 r38760)) (OptReplay.join certDb 38761 38762 38764 r38761 (OptReplay.join certDb 38762 38763 38764 r38762 r38763)))) (OptReplay.join certDb 38764 38770 38777 (OptReplay.join certDb 38764 38767 38770 (OptReplay.join certDb 38764 38765 38767 r38764 (OptReplay.join certDb 38765 38766 38767 r38765 r38766)) (OptReplay.join certDb 38767 38768 38770 r38767 (OptReplay.join certDb 38768 38769 38770 r38768 r38769))) (OptReplay.join certDb 38770 38773 38777 (OptReplay.join certDb 38770 38771 38773 r38770 (OptReplay.join certDb 38771 38772 38773 r38771 r38772)) (OptReplay.join certDb 38773 38775 38777 (OptReplay.join certDb 38773 38774 38775 r38773 r38774) (OptReplay.join certDb 38775 38776 38777 r38775 r38776))))))) (OptReplay.join certDb 38777 38827 38877 (OptReplay.join certDb 38777 38802 38827 (OptReplay.join certDb 38777 38789 38802 (OptReplay.join certDb 38777 38783 38789 (OptReplay.join certDb 38777 38780 38783 (OptReplay.join certDb 38777 38778 38780 r38777 (OptReplay.join certDb 38778 38779 38780 r38778 r38779)) (OptReplay.join certDb 38780 38781 38783 r38780 (OptReplay.join certDb 38781 38782 38783 r38781 r38782))) (OptReplay.join certDb 38783 38786 38789 (OptReplay.join certDb 38783 38784 38786 r38783 (OptReplay.join certDb 38784 38785 38786 r38784 r38785)) (OptReplay.join certDb 38786 38787 38789 r38786 (OptReplay.join certDb 38787 38788 38789 r38787 r38788)))) (OptReplay.join certDb 38789 38795 38802 (OptReplay.join certDb 38789 38792 38795 (OptReplay.join certDb 38789 38790 38792 r38789 (OptReplay.join certDb 38790 38791 38792 r38790 r38791)) (OptReplay.join certDb 38792 38793 38795 r38792 (OptReplay.join certDb 38793 38794 38795 r38793 r38794))) (OptReplay.join certDb 38795 38798 38802 (OptReplay.join certDb 38795 38796 38798 r38795 (OptReplay.join certDb 38796 38797 38798 r38796 r38797)) (OptReplay.join certDb 38798 38800 38802 (OptReplay.join certDb 38798 38799 38800 r38798 r38799) (OptReplay.join certDb 38800 38801 38802 r38800 r38801))))) (OptReplay.join certDb 38802 38814 38827 (OptReplay.join certDb 38802 38808 38814 (OptReplay.join certDb 38802 38805 38808 (OptReplay.join certDb 38802 38803 38805 r38802 (OptReplay.join certDb 38803 38804 38805 r38803 r38804)) (OptReplay.join certDb 38805 38806 38808 r38805 (OptReplay.join certDb 38806 38807 38808 r38806 r38807))) (OptReplay.join certDb 38808 38811 38814 (OptReplay.join certDb 38808 38809 38811 r38808 (OptReplay.join certDb 38809 38810 38811 r38809 r38810)) (OptReplay.join certDb 38811 38812 38814 r38811 (OptReplay.join certDb 38812 38813 38814 r38812 r38813)))) (OptReplay.join certDb 38814 38820 38827 (OptReplay.join certDb 38814 38817 38820 (OptReplay.join certDb 38814 38815 38817 r38814 (OptReplay.join certDb 38815 38816 38817 r38815 r38816)) (OptReplay.join certDb 38817 38818 38820 r38817 (OptReplay.join certDb 38818 38819 38820 r38818 r38819))) (OptReplay.join certDb 38820 38823 38827 (OptReplay.join certDb 38820 38821 38823 r38820 (OptReplay.join certDb 38821 38822 38823 r38821 r38822)) (OptReplay.join certDb 38823 38825 38827 (OptReplay.join certDb 38823 38824 38825 r38823 r38824) (OptReplay.join certDb 38825 38826 38827 r38825 r38826)))))) (OptReplay.join certDb 38827 38852 38877 (OptReplay.join certDb 38827 38839 38852 (OptReplay.join certDb 38827 38833 38839 (OptReplay.join certDb 38827 38830 38833 (OptReplay.join certDb 38827 38828 38830 r38827 (OptReplay.join certDb 38828 38829 38830 r38828 r38829)) (OptReplay.join certDb 38830 38831 38833 r38830 (OptReplay.join certDb 38831 38832 38833 r38831 r38832))) (OptReplay.join certDb 38833 38836 38839 (OptReplay.join certDb 38833 38834 38836 r38833 (OptReplay.join certDb 38834 38835 38836 r38834 r38835)) (OptReplay.join certDb 38836 38837 38839 r38836 (OptReplay.join certDb 38837 38838 38839 r38837 r38838)))) (OptReplay.join certDb 38839 38845 38852 (OptReplay.join certDb 38839 38842 38845 (OptReplay.join certDb 38839 38840 38842 r38839 (OptReplay.join certDb 38840 38841 38842 r38840 r38841)) (OptReplay.join certDb 38842 38843 38845 r38842 (OptReplay.join certDb 38843 38844 38845 r38843 r38844))) (OptReplay.join certDb 38845 38848 38852 (OptReplay.join certDb 38845 38846 38848 r38845 (OptReplay.join certDb 38846 38847 38848 r38846 r38847)) (OptReplay.join certDb 38848 38850 38852 (OptReplay.join certDb 38848 38849 38850 r38848 r38849) (OptReplay.join certDb 38850 38851 38852 r38850 r38851))))) (OptReplay.join certDb 38852 38864 38877 (OptReplay.join certDb 38852 38858 38864 (OptReplay.join certDb 38852 38855 38858 (OptReplay.join certDb 38852 38853 38855 r38852 (OptReplay.join certDb 38853 38854 38855 r38853 r38854)) (OptReplay.join certDb 38855 38856 38858 r38855 (OptReplay.join certDb 38856 38857 38858 r38856 r38857))) (OptReplay.join certDb 38858 38861 38864 (OptReplay.join certDb 38858 38859 38861 r38858 (OptReplay.join certDb 38859 38860 38861 r38859 r38860)) (OptReplay.join certDb 38861 38862 38864 r38861 (OptReplay.join certDb 38862 38863 38864 r38862 r38863)))) (OptReplay.join certDb 38864 38870 38877 (OptReplay.join certDb 38864 38867 38870 (OptReplay.join certDb 38864 38865 38867 r38864 (OptReplay.join certDb 38865 38866 38867 r38865 r38866)) (OptReplay.join certDb 38867 38868 38870 r38867 (OptReplay.join certDb 38868 38869 38870 r38868 r38869))) (OptReplay.join certDb 38870 38873 38877 (OptReplay.join certDb 38870 38871 38873 r38870 (OptReplay.join certDb 38871 38872 38873 r38871 r38872)) (OptReplay.join certDb 38873 38875 38877 (OptReplay.join certDb 38873 38874 38875 r38873 r38874) (OptReplay.join certDb 38875 38876 38877 r38875 r38876))))))))) (OptReplay.join certDb 38877 39077 39277 (OptReplay.join certDb 38877 38977 39077 (OptReplay.join certDb 38877 38927 38977 (OptReplay.join certDb 38877 38902 38927 (OptReplay.join certDb 38877 38889 38902 (OptReplay.join certDb 38877 38883 38889 (OptReplay.join certDb 38877 38880 38883 (OptReplay.join certDb 38877 38878 38880 r38877 (OptReplay.join certDb 38878 38879 38880 r38878 r38879)) (OptReplay.join certDb 38880 38881 38883 r38880 (OptReplay.join certDb 38881 38882 38883 r38881 r38882))) (OptReplay.join certDb 38883 38886 38889 (OptReplay.join certDb 38883 38884 38886 r38883 (OptReplay.join certDb 38884 38885 38886 r38884 r38885)) (OptReplay.join certDb 38886 38887 38889 r38886 (OptReplay.join certDb 38887 38888 38889 r38887 r38888)))) (OptReplay.join certDb 38889 38895 38902 (OptReplay.join certDb 38889 38892 38895 (OptReplay.join certDb 38889 38890 38892 r38889 (OptReplay.join certDb 38890 38891 38892 r38890 r38891)) (OptReplay.join certDb 38892 38893 38895 r38892 (OptReplay.join certDb 38893 38894 38895 r38893 r38894))) (OptReplay.join certDb 38895 38898 38902 (OptReplay.join certDb 38895 38896 38898 r38895 (OptReplay.join certDb 38896 38897 38898 r38896 r38897)) (OptReplay.join certDb 38898 38900 38902 (OptReplay.join certDb 38898 38899 38900 r38898 r38899) (OptReplay.join certDb 38900 38901 38902 r38900 r38901))))) (OptReplay.join certDb 38902 38914 38927 (OptReplay.join certDb 38902 38908 38914 (OptReplay.join certDb 38902 38905 38908 (OptReplay.join certDb 38902 38903 38905 r38902 (OptReplay.join certDb 38903 38904 38905 r38903 r38904)) (OptReplay.join certDb 38905 38906 38908 r38905 (OptReplay.join certDb 38906 38907 38908 r38906 r38907))) (OptReplay.join certDb 38908 38911 38914 (OptReplay.join certDb 38908 38909 38911 r38908 (OptReplay.join certDb 38909 38910 38911 r38909 r38910)) (OptReplay.join certDb 38911 38912 38914 r38911 (OptReplay.join certDb 38912 38913 38914 r38912 r38913)))) (OptReplay.join certDb 38914 38920 38927 (OptReplay.join certDb 38914 38917 38920 (OptReplay.join certDb 38914 38915 38917 r38914 (OptReplay.join certDb 38915 38916 38917 r38915 r38916)) (OptReplay.join certDb 38917 38918 38920 r38917 (OptReplay.join certDb 38918 38919 38920 r38918 r38919))) (OptReplay.join certDb 38920 38923 38927 (OptReplay.join certDb 38920 38921 38923 r38920 (OptReplay.join certDb 38921 38922 38923 r38921 r38922)) (OptReplay.join certDb 38923 38925 38927 (OptReplay.join certDb 38923 38924 38925 r38923 r38924) (OptReplay.join certDb 38925 38926 38927 r38925 r38926)))))) (OptReplay.join certDb 38927 38952 38977 (OptReplay.join certDb 38927 38939 38952 (OptReplay.join certDb 38927 38933 38939 (OptReplay.join certDb 38927 38930 38933 (OptReplay.join certDb 38927 38928 38930 r38927 (OptReplay.join certDb 38928 38929 38930 r38928 r38929)) (OptReplay.join certDb 38930 38931 38933 r38930 (OptReplay.join certDb 38931 38932 38933 r38931 r38932))) (OptReplay.join certDb 38933 38936 38939 (OptReplay.join certDb 38933 38934 38936 r38933 (OptReplay.join certDb 38934 38935 38936 r38934 r38935)) (OptReplay.join certDb 38936 38937 38939 r38936 (OptReplay.join certDb 38937 38938 38939 r38937 r38938)))) (OptReplay.join certDb 38939 38945 38952 (OptReplay.join certDb 38939 38942 38945 (OptReplay.join certDb 38939 38940 38942 r38939 (OptReplay.join certDb 38940 38941 38942 r38940 r38941)) (OptReplay.join certDb 38942 38943 38945 r38942 (OptReplay.join certDb 38943 38944 38945 r38943 r38944))) (OptReplay.join certDb 38945 38948 38952 (OptReplay.join certDb 38945 38946 38948 r38945 (OptReplay.join certDb 38946 38947 38948 r38946 r38947)) (OptReplay.join certDb 38948 38950 38952 (OptReplay.join certDb 38948 38949 38950 r38948 r38949) (OptReplay.join certDb 38950 38951 38952 r38950 r38951))))) (OptReplay.join certDb 38952 38964 38977 (OptReplay.join certDb 38952 38958 38964 (OptReplay.join certDb 38952 38955 38958 (OptReplay.join certDb 38952 38953 38955 r38952 (OptReplay.join certDb 38953 38954 38955 r38953 r38954)) (OptReplay.join certDb 38955 38956 38958 r38955 (OptReplay.join certDb 38956 38957 38958 r38956 r38957))) (OptReplay.join certDb 38958 38961 38964 (OptReplay.join certDb 38958 38959 38961 r38958 (OptReplay.join certDb 38959 38960 38961 r38959 r38960)) (OptReplay.join certDb 38961 38962 38964 r38961 (OptReplay.join certDb 38962 38963 38964 r38962 r38963)))) (OptReplay.join certDb 38964 38970 38977 (OptReplay.join certDb 38964 38967 38970 (OptReplay.join certDb 38964 38965 38967 r38964 (OptReplay.join certDb 38965 38966 38967 r38965 r38966)) (OptReplay.join certDb 38967 38968 38970 r38967 (OptReplay.join certDb 38968 38969 38970 r38968 r38969))) (OptReplay.join certDb 38970 38973 38977 (OptReplay.join certDb 38970 38971 38973 r38970 (OptReplay.join certDb 38971 38972 38973 r38971 r38972)) (OptReplay.join certDb 38973 38975 38977 (OptReplay.join certDb 38973 38974 38975 r38973 r38974) (OptReplay.join certDb 38975 38976 38977 r38975 r38976))))))) (OptReplay.join certDb 38977 39027 39077 (OptReplay.join certDb 38977 39002 39027 (OptReplay.join certDb 38977 38989 39002 (OptReplay.join certDb 38977 38983 38989 (OptReplay.join certDb 38977 38980 38983 (OptReplay.join certDb 38977 38978 38980 r38977 (OptReplay.join certDb 38978 38979 38980 r38978 r38979)) (OptReplay.join certDb 38980 38981 38983 r38980 (OptReplay.join certDb 38981 38982 38983 r38981 r38982))) (OptReplay.join certDb 38983 38986 38989 (OptReplay.join certDb 38983 38984 38986 r38983 (OptReplay.join certDb 38984 38985 38986 r38984 r38985)) (OptReplay.join certDb 38986 38987 38989 r38986 (OptReplay.join certDb 38987 38988 38989 r38987 r38988)))) (OptReplay.join certDb 38989 38995 39002 (OptReplay.join certDb 38989 38992 38995 (OptReplay.join certDb 38989 38990 38992 r38989 (OptReplay.join certDb 38990 38991 38992 r38990 r38991)) (OptReplay.join certDb 38992 38993 38995 r38992 (OptReplay.join certDb 38993 38994 38995 r38993 r38994))) (OptReplay.join certDb 38995 38998 39002 (OptReplay.join certDb 38995 38996 38998 r38995 (OptReplay.join certDb 38996 38997 38998 r38996 r38997)) (OptReplay.join certDb 38998 39000 39002 (OptReplay.join certDb 38998 38999 39000 r38998 r38999) (OptReplay.join certDb 39000 39001 39002 r39000 r39001))))) (OptReplay.join certDb 39002 39014 39027 (OptReplay.join certDb 39002 39008 39014 (OptReplay.join certDb 39002 39005 39008 (OptReplay.join certDb 39002 39003 39005 r39002 (OptReplay.join certDb 39003 39004 39005 r39003 r39004)) (OptReplay.join certDb 39005 39006 39008 r39005 (OptReplay.join certDb 39006 39007 39008 r39006 r39007))) (OptReplay.join certDb 39008 39011 39014 (OptReplay.join certDb 39008 39009 39011 r39008 (OptReplay.join certDb 39009 39010 39011 r39009 r39010)) (OptReplay.join certDb 39011 39012 39014 r39011 (OptReplay.join certDb 39012 39013 39014 r39012 r39013)))) (OptReplay.join certDb 39014 39020 39027 (OptReplay.join certDb 39014 39017 39020 (OptReplay.join certDb 39014 39015 39017 r39014 (OptReplay.join certDb 39015 39016 39017 r39015 r39016)) (OptReplay.join certDb 39017 39018 39020 r39017 (OptReplay.join certDb 39018 39019 39020 r39018 r39019))) (OptReplay.join certDb 39020 39023 39027 (OptReplay.join certDb 39020 39021 39023 r39020 (OptReplay.join certDb 39021 39022 39023 r39021 r39022)) (OptReplay.join certDb 39023 39025 39027 (OptReplay.join certDb 39023 39024 39025 r39023 r39024) (OptReplay.join certDb 39025 39026 39027 r39025 r39026)))))) (OptReplay.join certDb 39027 39052 39077 (OptReplay.join certDb 39027 39039 39052 (OptReplay.join certDb 39027 39033 39039 (OptReplay.join certDb 39027 39030 39033 (OptReplay.join certDb 39027 39028 39030 r39027 (OptReplay.join certDb 39028 39029 39030 r39028 r39029)) (OptReplay.join certDb 39030 39031 39033 r39030 (OptReplay.join certDb 39031 39032 39033 r39031 r39032))) (OptReplay.join certDb 39033 39036 39039 (OptReplay.join certDb 39033 39034 39036 r39033 (OptReplay.join certDb 39034 39035 39036 r39034 r39035)) (OptReplay.join certDb 39036 39037 39039 r39036 (OptReplay.join certDb 39037 39038 39039 r39037 r39038)))) (OptReplay.join certDb 39039 39045 39052 (OptReplay.join certDb 39039 39042 39045 (OptReplay.join certDb 39039 39040 39042 r39039 (OptReplay.join certDb 39040 39041 39042 r39040 r39041)) (OptReplay.join certDb 39042 39043 39045 r39042 (OptReplay.join certDb 39043 39044 39045 r39043 r39044))) (OptReplay.join certDb 39045 39048 39052 (OptReplay.join certDb 39045 39046 39048 r39045 (OptReplay.join certDb 39046 39047 39048 r39046 r39047)) (OptReplay.join certDb 39048 39050 39052 (OptReplay.join certDb 39048 39049 39050 r39048 r39049) (OptReplay.join certDb 39050 39051 39052 r39050 r39051))))) (OptReplay.join certDb 39052 39064 39077 (OptReplay.join certDb 39052 39058 39064 (OptReplay.join certDb 39052 39055 39058 (OptReplay.join certDb 39052 39053 39055 r39052 (OptReplay.join certDb 39053 39054 39055 r39053 r39054)) (OptReplay.join certDb 39055 39056 39058 r39055 (OptReplay.join certDb 39056 39057 39058 r39056 r39057))) (OptReplay.join certDb 39058 39061 39064 (OptReplay.join certDb 39058 39059 39061 r39058 (OptReplay.join certDb 39059 39060 39061 r39059 r39060)) (OptReplay.join certDb 39061 39062 39064 r39061 (OptReplay.join certDb 39062 39063 39064 r39062 r39063)))) (OptReplay.join certDb 39064 39070 39077 (OptReplay.join certDb 39064 39067 39070 (OptReplay.join certDb 39064 39065 39067 r39064 (OptReplay.join certDb 39065 39066 39067 r39065 r39066)) (OptReplay.join certDb 39067 39068 39070 r39067 (OptReplay.join certDb 39068 39069 39070 r39068 r39069))) (OptReplay.join certDb 39070 39073 39077 (OptReplay.join certDb 39070 39071 39073 r39070 (OptReplay.join certDb 39071 39072 39073 r39071 r39072)) (OptReplay.join certDb 39073 39075 39077 (OptReplay.join certDb 39073 39074 39075 r39073 r39074) (OptReplay.join certDb 39075 39076 39077 r39075 r39076)))))))) (OptReplay.join certDb 39077 39177 39277 (OptReplay.join certDb 39077 39127 39177 (OptReplay.join certDb 39077 39102 39127 (OptReplay.join certDb 39077 39089 39102 (OptReplay.join certDb 39077 39083 39089 (OptReplay.join certDb 39077 39080 39083 (OptReplay.join certDb 39077 39078 39080 r39077 (OptReplay.join certDb 39078 39079 39080 r39078 r39079)) (OptReplay.join certDb 39080 39081 39083 r39080 (OptReplay.join certDb 39081 39082 39083 r39081 r39082))) (OptReplay.join certDb 39083 39086 39089 (OptReplay.join certDb 39083 39084 39086 r39083 (OptReplay.join certDb 39084 39085 39086 r39084 r39085)) (OptReplay.join certDb 39086 39087 39089 r39086 (OptReplay.join certDb 39087 39088 39089 r39087 r39088)))) (OptReplay.join certDb 39089 39095 39102 (OptReplay.join certDb 39089 39092 39095 (OptReplay.join certDb 39089 39090 39092 r39089 (OptReplay.join certDb 39090 39091 39092 r39090 r39091)) (OptReplay.join certDb 39092 39093 39095 r39092 (OptReplay.join certDb 39093 39094 39095 r39093 r39094))) (OptReplay.join certDb 39095 39098 39102 (OptReplay.join certDb 39095 39096 39098 r39095 (OptReplay.join certDb 39096 39097 39098 r39096 r39097)) (OptReplay.join certDb 39098 39100 39102 (OptReplay.join certDb 39098 39099 39100 r39098 r39099) (OptReplay.join certDb 39100 39101 39102 r39100 r39101))))) (OptReplay.join certDb 39102 39114 39127 (OptReplay.join certDb 39102 39108 39114 (OptReplay.join certDb 39102 39105 39108 (OptReplay.join certDb 39102 39103 39105 r39102 (OptReplay.join certDb 39103 39104 39105 r39103 r39104)) (OptReplay.join certDb 39105 39106 39108 r39105 (OptReplay.join certDb 39106 39107 39108 r39106 r39107))) (OptReplay.join certDb 39108 39111 39114 (OptReplay.join certDb 39108 39109 39111 r39108 (OptReplay.join certDb 39109 39110 39111 r39109 r39110)) (OptReplay.join certDb 39111 39112 39114 r39111 (OptReplay.join certDb 39112 39113 39114 r39112 r39113)))) (OptReplay.join certDb 39114 39120 39127 (OptReplay.join certDb 39114 39117 39120 (OptReplay.join certDb 39114 39115 39117 r39114 (OptReplay.join certDb 39115 39116 39117 r39115 r39116)) (OptReplay.join certDb 39117 39118 39120 r39117 (OptReplay.join certDb 39118 39119 39120 r39118 r39119))) (OptReplay.join certDb 39120 39123 39127 (OptReplay.join certDb 39120 39121 39123 r39120 (OptReplay.join certDb 39121 39122 39123 r39121 r39122)) (OptReplay.join certDb 39123 39125 39127 (OptReplay.join certDb 39123 39124 39125 r39123 r39124) (OptReplay.join certDb 39125 39126 39127 r39125 r39126)))))) (OptReplay.join certDb 39127 39152 39177 (OptReplay.join certDb 39127 39139 39152 (OptReplay.join certDb 39127 39133 39139 (OptReplay.join certDb 39127 39130 39133 (OptReplay.join certDb 39127 39128 39130 r39127 (OptReplay.join certDb 39128 39129 39130 r39128 r39129)) (OptReplay.join certDb 39130 39131 39133 r39130 (OptReplay.join certDb 39131 39132 39133 r39131 r39132))) (OptReplay.join certDb 39133 39136 39139 (OptReplay.join certDb 39133 39134 39136 r39133 (OptReplay.join certDb 39134 39135 39136 r39134 r39135)) (OptReplay.join certDb 39136 39137 39139 r39136 (OptReplay.join certDb 39137 39138 39139 r39137 r39138)))) (OptReplay.join certDb 39139 39145 39152 (OptReplay.join certDb 39139 39142 39145 (OptReplay.join certDb 39139 39140 39142 r39139 (OptReplay.join certDb 39140 39141 39142 r39140 r39141)) (OptReplay.join certDb 39142 39143 39145 r39142 (OptReplay.join certDb 39143 39144 39145 r39143 r39144))) (OptReplay.join certDb 39145 39148 39152 (OptReplay.join certDb 39145 39146 39148 r39145 (OptReplay.join certDb 39146 39147 39148 r39146 r39147)) (OptReplay.join certDb 39148 39150 39152 (OptReplay.join certDb 39148 39149 39150 r39148 r39149) (OptReplay.join certDb 39150 39151 39152 r39150 r39151))))) (OptReplay.join certDb 39152 39164 39177 (OptReplay.join certDb 39152 39158 39164 (OptReplay.join certDb 39152 39155 39158 (OptReplay.join certDb 39152 39153 39155 r39152 (OptReplay.join certDb 39153 39154 39155 r39153 r39154)) (OptReplay.join certDb 39155 39156 39158 r39155 (OptReplay.join certDb 39156 39157 39158 r39156 r39157))) (OptReplay.join certDb 39158 39161 39164 (OptReplay.join certDb 39158 39159 39161 r39158 (OptReplay.join certDb 39159 39160 39161 r39159 r39160)) (OptReplay.join certDb 39161 39162 39164 r39161 (OptReplay.join certDb 39162 39163 39164 r39162 r39163)))) (OptReplay.join certDb 39164 39170 39177 (OptReplay.join certDb 39164 39167 39170 (OptReplay.join certDb 39164 39165 39167 r39164 (OptReplay.join certDb 39165 39166 39167 r39165 r39166)) (OptReplay.join certDb 39167 39168 39170 r39167 (OptReplay.join certDb 39168 39169 39170 r39168 r39169))) (OptReplay.join certDb 39170 39173 39177 (OptReplay.join certDb 39170 39171 39173 r39170 (OptReplay.join certDb 39171 39172 39173 r39171 r39172)) (OptReplay.join certDb 39173 39175 39177 (OptReplay.join certDb 39173 39174 39175 r39173 r39174) (OptReplay.join certDb 39175 39176 39177 r39175 r39176))))))) (OptReplay.join certDb 39177 39227 39277 (OptReplay.join certDb 39177 39202 39227 (OptReplay.join certDb 39177 39189 39202 (OptReplay.join certDb 39177 39183 39189 (OptReplay.join certDb 39177 39180 39183 (OptReplay.join certDb 39177 39178 39180 r39177 (OptReplay.join certDb 39178 39179 39180 r39178 r39179)) (OptReplay.join certDb 39180 39181 39183 r39180 (OptReplay.join certDb 39181 39182 39183 r39181 r39182))) (OptReplay.join certDb 39183 39186 39189 (OptReplay.join certDb 39183 39184 39186 r39183 (OptReplay.join certDb 39184 39185 39186 r39184 r39185)) (OptReplay.join certDb 39186 39187 39189 r39186 (OptReplay.join certDb 39187 39188 39189 r39187 r39188)))) (OptReplay.join certDb 39189 39195 39202 (OptReplay.join certDb 39189 39192 39195 (OptReplay.join certDb 39189 39190 39192 r39189 (OptReplay.join certDb 39190 39191 39192 r39190 r39191)) (OptReplay.join certDb 39192 39193 39195 r39192 (OptReplay.join certDb 39193 39194 39195 r39193 r39194))) (OptReplay.join certDb 39195 39198 39202 (OptReplay.join certDb 39195 39196 39198 r39195 (OptReplay.join certDb 39196 39197 39198 r39196 r39197)) (OptReplay.join certDb 39198 39200 39202 (OptReplay.join certDb 39198 39199 39200 r39198 r39199) (OptReplay.join certDb 39200 39201 39202 r39200 r39201))))) (OptReplay.join certDb 39202 39214 39227 (OptReplay.join certDb 39202 39208 39214 (OptReplay.join certDb 39202 39205 39208 (OptReplay.join certDb 39202 39203 39205 r39202 (OptReplay.join certDb 39203 39204 39205 r39203 r39204)) (OptReplay.join certDb 39205 39206 39208 r39205 (OptReplay.join certDb 39206 39207 39208 r39206 r39207))) (OptReplay.join certDb 39208 39211 39214 (OptReplay.join certDb 39208 39209 39211 r39208 (OptReplay.join certDb 39209 39210 39211 r39209 r39210)) (OptReplay.join certDb 39211 39212 39214 r39211 (OptReplay.join certDb 39212 39213 39214 r39212 r39213)))) (OptReplay.join certDb 39214 39220 39227 (OptReplay.join certDb 39214 39217 39220 (OptReplay.join certDb 39214 39215 39217 r39214 (OptReplay.join certDb 39215 39216 39217 r39215 r39216)) (OptReplay.join certDb 39217 39218 39220 r39217 (OptReplay.join certDb 39218 39219 39220 r39218 r39219))) (OptReplay.join certDb 39220 39223 39227 (OptReplay.join certDb 39220 39221 39223 r39220 (OptReplay.join certDb 39221 39222 39223 r39221 r39222)) (OptReplay.join certDb 39223 39225 39227 (OptReplay.join certDb 39223 39224 39225 r39223 r39224) (OptReplay.join certDb 39225 39226 39227 r39225 r39226)))))) (OptReplay.join certDb 39227 39252 39277 (OptReplay.join certDb 39227 39239 39252 (OptReplay.join certDb 39227 39233 39239 (OptReplay.join certDb 39227 39230 39233 (OptReplay.join certDb 39227 39228 39230 r39227 (OptReplay.join certDb 39228 39229 39230 r39228 r39229)) (OptReplay.join certDb 39230 39231 39233 r39230 (OptReplay.join certDb 39231 39232 39233 r39231 r39232))) (OptReplay.join certDb 39233 39236 39239 (OptReplay.join certDb 39233 39234 39236 r39233 (OptReplay.join certDb 39234 39235 39236 r39234 r39235)) (OptReplay.join certDb 39236 39237 39239 r39236 (OptReplay.join certDb 39237 39238 39239 r39237 r39238)))) (OptReplay.join certDb 39239 39245 39252 (OptReplay.join certDb 39239 39242 39245 (OptReplay.join certDb 39239 39240 39242 r39239 (OptReplay.join certDb 39240 39241 39242 r39240 r39241)) (OptReplay.join certDb 39242 39243 39245 r39242 (OptReplay.join certDb 39243 39244 39245 r39243 r39244))) (OptReplay.join certDb 39245 39248 39252 (OptReplay.join certDb 39245 39246 39248 r39245 (OptReplay.join certDb 39246 39247 39248 r39246 r39247)) (OptReplay.join certDb 39248 39250 39252 (OptReplay.join certDb 39248 39249 39250 r39248 r39249) (OptReplay.join certDb 39250 39251 39252 r39250 r39251))))) (OptReplay.join certDb 39252 39264 39277 (OptReplay.join certDb 39252 39258 39264 (OptReplay.join certDb 39252 39255 39258 (OptReplay.join certDb 39252 39253 39255 r39252 (OptReplay.join certDb 39253 39254 39255 r39253 r39254)) (OptReplay.join certDb 39255 39256 39258 r39255 (OptReplay.join certDb 39256 39257 39258 r39256 r39257))) (OptReplay.join certDb 39258 39261 39264 (OptReplay.join certDb 39258 39259 39261 r39258 (OptReplay.join certDb 39259 39260 39261 r39259 r39260)) (OptReplay.join certDb 39261 39262 39264 r39261 (OptReplay.join certDb 39262 39263 39264 r39262 r39263)))) (OptReplay.join certDb 39264 39270 39277 (OptReplay.join certDb 39264 39267 39270 (OptReplay.join certDb 39264 39265 39267 r39264 (OptReplay.join certDb 39265 39266 39267 r39265 r39266)) (OptReplay.join certDb 39267 39268 39270 r39267 (OptReplay.join certDb 39268 39269 39270 r39268 r39269))) (OptReplay.join certDb 39270 39273 39277 (OptReplay.join certDb 39270 39271 39273 r39270 (OptReplay.join certDb 39271 39272 39273 r39271 r39272)) (OptReplay.join certDb 39273 39275 39277 (OptReplay.join certDb 39273 39274 39275 r39273 r39274) (OptReplay.join certDb 39275 39276 39277 r39275 r39276)))))))))) (OptReplay.join certDb 39277 39677 40077 (OptReplay.join certDb 39277 39477 39677 (OptReplay.join certDb 39277 39377 39477 (OptReplay.join certDb 39277 39327 39377 (OptReplay.join certDb 39277 39302 39327 (OptReplay.join certDb 39277 39289 39302 (OptReplay.join certDb 39277 39283 39289 (OptReplay.join certDb 39277 39280 39283 (OptReplay.join certDb 39277 39278 39280 r39277 (OptReplay.join certDb 39278 39279 39280 r39278 r39279)) (OptReplay.join certDb 39280 39281 39283 r39280 (OptReplay.join certDb 39281 39282 39283 r39281 r39282))) (OptReplay.join certDb 39283 39286 39289 (OptReplay.join certDb 39283 39284 39286 r39283 (OptReplay.join certDb 39284 39285 39286 r39284 r39285)) (OptReplay.join certDb 39286 39287 39289 r39286 (OptReplay.join certDb 39287 39288 39289 r39287 r39288)))) (OptReplay.join certDb 39289 39295 39302 (OptReplay.join certDb 39289 39292 39295 (OptReplay.join certDb 39289 39290 39292 r39289 (OptReplay.join certDb 39290 39291 39292 r39290 r39291)) (OptReplay.join certDb 39292 39293 39295 r39292 (OptReplay.join certDb 39293 39294 39295 r39293 r39294))) (OptReplay.join certDb 39295 39298 39302 (OptReplay.join certDb 39295 39296 39298 r39295 (OptReplay.join certDb 39296 39297 39298 r39296 r39297)) (OptReplay.join certDb 39298 39300 39302 (OptReplay.join certDb 39298 39299 39300 r39298 r39299) (OptReplay.join certDb 39300 39301 39302 r39300 r39301))))) (OptReplay.join certDb 39302 39314 39327 (OptReplay.join certDb 39302 39308 39314 (OptReplay.join certDb 39302 39305 39308 (OptReplay.join certDb 39302 39303 39305 r39302 (OptReplay.join certDb 39303 39304 39305 r39303 r39304)) (OptReplay.join certDb 39305 39306 39308 r39305 (OptReplay.join certDb 39306 39307 39308 r39306 r39307))) (OptReplay.join certDb 39308 39311 39314 (OptReplay.join certDb 39308 39309 39311 r39308 (OptReplay.join certDb 39309 39310 39311 r39309 r39310)) (OptReplay.join certDb 39311 39312 39314 r39311 (OptReplay.join certDb 39312 39313 39314 r39312 r39313)))) (OptReplay.join certDb 39314 39320 39327 (OptReplay.join certDb 39314 39317 39320 (OptReplay.join certDb 39314 39315 39317 r39314 (OptReplay.join certDb 39315 39316 39317 r39315 r39316)) (OptReplay.join certDb 39317 39318 39320 r39317 (OptReplay.join certDb 39318 39319 39320 r39318 r39319))) (OptReplay.join certDb 39320 39323 39327 (OptReplay.join certDb 39320 39321 39323 r39320 (OptReplay.join certDb 39321 39322 39323 r39321 r39322)) (OptReplay.join certDb 39323 39325 39327 (OptReplay.join certDb 39323 39324 39325 r39323 r39324) (OptReplay.join certDb 39325 39326 39327 r39325 r39326)))))) (OptReplay.join certDb 39327 39352 39377 (OptReplay.join certDb 39327 39339 39352 (OptReplay.join certDb 39327 39333 39339 (OptReplay.join certDb 39327 39330 39333 (OptReplay.join certDb 39327 39328 39330 r39327 (OptReplay.join certDb 39328 39329 39330 r39328 r39329)) (OptReplay.join certDb 39330 39331 39333 r39330 (OptReplay.join certDb 39331 39332 39333 r39331 r39332))) (OptReplay.join certDb 39333 39336 39339 (OptReplay.join certDb 39333 39334 39336 r39333 (OptReplay.join certDb 39334 39335 39336 r39334 r39335)) (OptReplay.join certDb 39336 39337 39339 r39336 (OptReplay.join certDb 39337 39338 39339 r39337 r39338)))) (OptReplay.join certDb 39339 39345 39352 (OptReplay.join certDb 39339 39342 39345 (OptReplay.join certDb 39339 39340 39342 r39339 (OptReplay.join certDb 39340 39341 39342 r39340 r39341)) (OptReplay.join certDb 39342 39343 39345 r39342 (OptReplay.join certDb 39343 39344 39345 r39343 r39344))) (OptReplay.join certDb 39345 39348 39352 (OptReplay.join certDb 39345 39346 39348 r39345 (OptReplay.join certDb 39346 39347 39348 r39346 r39347)) (OptReplay.join certDb 39348 39350 39352 (OptReplay.join certDb 39348 39349 39350 r39348 r39349) (OptReplay.join certDb 39350 39351 39352 r39350 r39351))))) (OptReplay.join certDb 39352 39364 39377 (OptReplay.join certDb 39352 39358 39364 (OptReplay.join certDb 39352 39355 39358 (OptReplay.join certDb 39352 39353 39355 r39352 (OptReplay.join certDb 39353 39354 39355 r39353 r39354)) (OptReplay.join certDb 39355 39356 39358 r39355 (OptReplay.join certDb 39356 39357 39358 r39356 r39357))) (OptReplay.join certDb 39358 39361 39364 (OptReplay.join certDb 39358 39359 39361 r39358 (OptReplay.join certDb 39359 39360 39361 r39359 r39360)) (OptReplay.join certDb 39361 39362 39364 r39361 (OptReplay.join certDb 39362 39363 39364 r39362 r39363)))) (OptReplay.join certDb 39364 39370 39377 (OptReplay.join certDb 39364 39367 39370 (OptReplay.join certDb 39364 39365 39367 r39364 (OptReplay.join certDb 39365 39366 39367 r39365 r39366)) (OptReplay.join certDb 39367 39368 39370 r39367 (OptReplay.join certDb 39368 39369 39370 r39368 r39369))) (OptReplay.join certDb 39370 39373 39377 (OptReplay.join certDb 39370 39371 39373 r39370 (OptReplay.join certDb 39371 39372 39373 r39371 r39372)) (OptReplay.join certDb 39373 39375 39377 (OptReplay.join certDb 39373 39374 39375 r39373 r39374) (OptReplay.join certDb 39375 39376 39377 r39375 r39376))))))) (OptReplay.join certDb 39377 39427 39477 (OptReplay.join certDb 39377 39402 39427 (OptReplay.join certDb 39377 39389 39402 (OptReplay.join certDb 39377 39383 39389 (OptReplay.join certDb 39377 39380 39383 (OptReplay.join certDb 39377 39378 39380 r39377 (OptReplay.join certDb 39378 39379 39380 r39378 r39379)) (OptReplay.join certDb 39380 39381 39383 r39380 (OptReplay.join certDb 39381 39382 39383 r39381 r39382))) (OptReplay.join certDb 39383 39386 39389 (OptReplay.join certDb 39383 39384 39386 r39383 (OptReplay.join certDb 39384 39385 39386 r39384 r39385)) (OptReplay.join certDb 39386 39387 39389 r39386 (OptReplay.join certDb 39387 39388 39389 r39387 r39388)))) (OptReplay.join certDb 39389 39395 39402 (OptReplay.join certDb 39389 39392 39395 (OptReplay.join certDb 39389 39390 39392 r39389 (OptReplay.join certDb 39390 39391 39392 r39390 r39391)) (OptReplay.join certDb 39392 39393 39395 r39392 (OptReplay.join certDb 39393 39394 39395 r39393 r39394))) (OptReplay.join certDb 39395 39398 39402 (OptReplay.join certDb 39395 39396 39398 r39395 (OptReplay.join certDb 39396 39397 39398 r39396 r39397)) (OptReplay.join certDb 39398 39400 39402 (OptReplay.join certDb 39398 39399 39400 r39398 r39399) (OptReplay.join certDb 39400 39401 39402 r39400 r39401))))) (OptReplay.join certDb 39402 39414 39427 (OptReplay.join certDb 39402 39408 39414 (OptReplay.join certDb 39402 39405 39408 (OptReplay.join certDb 39402 39403 39405 r39402 (OptReplay.join certDb 39403 39404 39405 r39403 r39404)) (OptReplay.join certDb 39405 39406 39408 r39405 (OptReplay.join certDb 39406 39407 39408 r39406 r39407))) (OptReplay.join certDb 39408 39411 39414 (OptReplay.join certDb 39408 39409 39411 r39408 (OptReplay.join certDb 39409 39410 39411 r39409 r39410)) (OptReplay.join certDb 39411 39412 39414 r39411 (OptReplay.join certDb 39412 39413 39414 r39412 r39413)))) (OptReplay.join certDb 39414 39420 39427 (OptReplay.join certDb 39414 39417 39420 (OptReplay.join certDb 39414 39415 39417 r39414 (OptReplay.join certDb 39415 39416 39417 r39415 r39416)) (OptReplay.join certDb 39417 39418 39420 r39417 (OptReplay.join certDb 39418 39419 39420 r39418 r39419))) (OptReplay.join certDb 39420 39423 39427 (OptReplay.join certDb 39420 39421 39423 r39420 (OptReplay.join certDb 39421 39422 39423 r39421 r39422)) (OptReplay.join certDb 39423 39425 39427 (OptReplay.join certDb 39423 39424 39425 r39423 r39424) (OptReplay.join certDb 39425 39426 39427 r39425 r39426)))))) (OptReplay.join certDb 39427 39452 39477 (OptReplay.join certDb 39427 39439 39452 (OptReplay.join certDb 39427 39433 39439 (OptReplay.join certDb 39427 39430 39433 (OptReplay.join certDb 39427 39428 39430 r39427 (OptReplay.join certDb 39428 39429 39430 r39428 r39429)) (OptReplay.join certDb 39430 39431 39433 r39430 (OptReplay.join certDb 39431 39432 39433 r39431 r39432))) (OptReplay.join certDb 39433 39436 39439 (OptReplay.join certDb 39433 39434 39436 r39433 (OptReplay.join certDb 39434 39435 39436 r39434 r39435)) (OptReplay.join certDb 39436 39437 39439 r39436 (OptReplay.join certDb 39437 39438 39439 r39437 r39438)))) (OptReplay.join certDb 39439 39445 39452 (OptReplay.join certDb 39439 39442 39445 (OptReplay.join certDb 39439 39440 39442 r39439 (OptReplay.join certDb 39440 39441 39442 r39440 r39441)) (OptReplay.join certDb 39442 39443 39445 r39442 (OptReplay.join certDb 39443 39444 39445 r39443 r39444))) (OptReplay.join certDb 39445 39448 39452 (OptReplay.join certDb 39445 39446 39448 r39445 (OptReplay.join certDb 39446 39447 39448 r39446 r39447)) (OptReplay.join certDb 39448 39450 39452 (OptReplay.join certDb 39448 39449 39450 r39448 r39449) (OptReplay.join certDb 39450 39451 39452 r39450 r39451))))) (OptReplay.join certDb 39452 39464 39477 (OptReplay.join certDb 39452 39458 39464 (OptReplay.join certDb 39452 39455 39458 (OptReplay.join certDb 39452 39453 39455 r39452 (OptReplay.join certDb 39453 39454 39455 r39453 r39454)) (OptReplay.join certDb 39455 39456 39458 r39455 (OptReplay.join certDb 39456 39457 39458 r39456 r39457))) (OptReplay.join certDb 39458 39461 39464 (OptReplay.join certDb 39458 39459 39461 r39458 (OptReplay.join certDb 39459 39460 39461 r39459 r39460)) (OptReplay.join certDb 39461 39462 39464 r39461 (OptReplay.join certDb 39462 39463 39464 r39462 r39463)))) (OptReplay.join certDb 39464 39470 39477 (OptReplay.join certDb 39464 39467 39470 (OptReplay.join certDb 39464 39465 39467 r39464 (OptReplay.join certDb 39465 39466 39467 r39465 r39466)) (OptReplay.join certDb 39467 39468 39470 r39467 (OptReplay.join certDb 39468 39469 39470 r39468 r39469))) (OptReplay.join certDb 39470 39473 39477 (OptReplay.join certDb 39470 39471 39473 r39470 (OptReplay.join certDb 39471 39472 39473 r39471 r39472)) (OptReplay.join certDb 39473 39475 39477 (OptReplay.join certDb 39473 39474 39475 r39473 r39474) (OptReplay.join certDb 39475 39476 39477 r39475 r39476)))))))) (OptReplay.join certDb 39477 39577 39677 (OptReplay.join certDb 39477 39527 39577 (OptReplay.join certDb 39477 39502 39527 (OptReplay.join certDb 39477 39489 39502 (OptReplay.join certDb 39477 39483 39489 (OptReplay.join certDb 39477 39480 39483 (OptReplay.join certDb 39477 39478 39480 r39477 (OptReplay.join certDb 39478 39479 39480 r39478 r39479)) (OptReplay.join certDb 39480 39481 39483 r39480 (OptReplay.join certDb 39481 39482 39483 r39481 r39482))) (OptReplay.join certDb 39483 39486 39489 (OptReplay.join certDb 39483 39484 39486 r39483 (OptReplay.join certDb 39484 39485 39486 r39484 r39485)) (OptReplay.join certDb 39486 39487 39489 r39486 (OptReplay.join certDb 39487 39488 39489 r39487 r39488)))) (OptReplay.join certDb 39489 39495 39502 (OptReplay.join certDb 39489 39492 39495 (OptReplay.join certDb 39489 39490 39492 r39489 (OptReplay.join certDb 39490 39491 39492 r39490 r39491)) (OptReplay.join certDb 39492 39493 39495 r39492 (OptReplay.join certDb 39493 39494 39495 r39493 r39494))) (OptReplay.join certDb 39495 39498 39502 (OptReplay.join certDb 39495 39496 39498 r39495 (OptReplay.join certDb 39496 39497 39498 r39496 r39497)) (OptReplay.join certDb 39498 39500 39502 (OptReplay.join certDb 39498 39499 39500 r39498 r39499) (OptReplay.join certDb 39500 39501 39502 r39500 r39501))))) (OptReplay.join certDb 39502 39514 39527 (OptReplay.join certDb 39502 39508 39514 (OptReplay.join certDb 39502 39505 39508 (OptReplay.join certDb 39502 39503 39505 r39502 (OptReplay.join certDb 39503 39504 39505 r39503 r39504)) (OptReplay.join certDb 39505 39506 39508 r39505 (OptReplay.join certDb 39506 39507 39508 r39506 r39507))) (OptReplay.join certDb 39508 39511 39514 (OptReplay.join certDb 39508 39509 39511 r39508 (OptReplay.join certDb 39509 39510 39511 r39509 r39510)) (OptReplay.join certDb 39511 39512 39514 r39511 (OptReplay.join certDb 39512 39513 39514 r39512 r39513)))) (OptReplay.join certDb 39514 39520 39527 (OptReplay.join certDb 39514 39517 39520 (OptReplay.join certDb 39514 39515 39517 r39514 (OptReplay.join certDb 39515 39516 39517 r39515 r39516)) (OptReplay.join certDb 39517 39518 39520 r39517 (OptReplay.join certDb 39518 39519 39520 r39518 r39519))) (OptReplay.join certDb 39520 39523 39527 (OptReplay.join certDb 39520 39521 39523 r39520 (OptReplay.join certDb 39521 39522 39523 r39521 r39522)) (OptReplay.join certDb 39523 39525 39527 (OptReplay.join certDb 39523 39524 39525 r39523 r39524) (OptReplay.join certDb 39525 39526 39527 r39525 r39526)))))) (OptReplay.join certDb 39527 39552 39577 (OptReplay.join certDb 39527 39539 39552 (OptReplay.join certDb 39527 39533 39539 (OptReplay.join certDb 39527 39530 39533 (OptReplay.join certDb 39527 39528 39530 r39527 (OptReplay.join certDb 39528 39529 39530 r39528 r39529)) (OptReplay.join certDb 39530 39531 39533 r39530 (OptReplay.join certDb 39531 39532 39533 r39531 r39532))) (OptReplay.join certDb 39533 39536 39539 (OptReplay.join certDb 39533 39534 39536 r39533 (OptReplay.join certDb 39534 39535 39536 r39534 r39535)) (OptReplay.join certDb 39536 39537 39539 r39536 (OptReplay.join certDb 39537 39538 39539 r39537 r39538)))) (OptReplay.join certDb 39539 39545 39552 (OptReplay.join certDb 39539 39542 39545 (OptReplay.join certDb 39539 39540 39542 r39539 (OptReplay.join certDb 39540 39541 39542 r39540 r39541)) (OptReplay.join certDb 39542 39543 39545 r39542 (OptReplay.join certDb 39543 39544 39545 r39543 r39544))) (OptReplay.join certDb 39545 39548 39552 (OptReplay.join certDb 39545 39546 39548 r39545 (OptReplay.join certDb 39546 39547 39548 r39546 r39547)) (OptReplay.join certDb 39548 39550 39552 (OptReplay.join certDb 39548 39549 39550 r39548 r39549) (OptReplay.join certDb 39550 39551 39552 r39550 r39551))))) (OptReplay.join certDb 39552 39564 39577 (OptReplay.join certDb 39552 39558 39564 (OptReplay.join certDb 39552 39555 39558 (OptReplay.join certDb 39552 39553 39555 r39552 (OptReplay.join certDb 39553 39554 39555 r39553 r39554)) (OptReplay.join certDb 39555 39556 39558 r39555 (OptReplay.join certDb 39556 39557 39558 r39556 r39557))) (OptReplay.join certDb 39558 39561 39564 (OptReplay.join certDb 39558 39559 39561 r39558 (OptReplay.join certDb 39559 39560 39561 r39559 r39560)) (OptReplay.join certDb 39561 39562 39564 r39561 (OptReplay.join certDb 39562 39563 39564 r39562 r39563)))) (OptReplay.join certDb 39564 39570 39577 (OptReplay.join certDb 39564 39567 39570 (OptReplay.join certDb 39564 39565 39567 r39564 (OptReplay.join certDb 39565 39566 39567 r39565 r39566)) (OptReplay.join certDb 39567 39568 39570 r39567 (OptReplay.join certDb 39568 39569 39570 r39568 r39569))) (OptReplay.join certDb 39570 39573 39577 (OptReplay.join certDb 39570 39571 39573 r39570 (OptReplay.join certDb 39571 39572 39573 r39571 r39572)) (OptReplay.join certDb 39573 39575 39577 (OptReplay.join certDb 39573 39574 39575 r39573 r39574) (OptReplay.join certDb 39575 39576 39577 r39575 r39576))))))) (OptReplay.join certDb 39577 39627 39677 (OptReplay.join certDb 39577 39602 39627 (OptReplay.join certDb 39577 39589 39602 (OptReplay.join certDb 39577 39583 39589 (OptReplay.join certDb 39577 39580 39583 (OptReplay.join certDb 39577 39578 39580 r39577 (OptReplay.join certDb 39578 39579 39580 r39578 r39579)) (OptReplay.join certDb 39580 39581 39583 r39580 (OptReplay.join certDb 39581 39582 39583 r39581 r39582))) (OptReplay.join certDb 39583 39586 39589 (OptReplay.join certDb 39583 39584 39586 r39583 (OptReplay.join certDb 39584 39585 39586 r39584 r39585)) (OptReplay.join certDb 39586 39587 39589 r39586 (OptReplay.join certDb 39587 39588 39589 r39587 r39588)))) (OptReplay.join certDb 39589 39595 39602 (OptReplay.join certDb 39589 39592 39595 (OptReplay.join certDb 39589 39590 39592 r39589 (OptReplay.join certDb 39590 39591 39592 r39590 r39591)) (OptReplay.join certDb 39592 39593 39595 r39592 (OptReplay.join certDb 39593 39594 39595 r39593 r39594))) (OptReplay.join certDb 39595 39598 39602 (OptReplay.join certDb 39595 39596 39598 r39595 (OptReplay.join certDb 39596 39597 39598 r39596 r39597)) (OptReplay.join certDb 39598 39600 39602 (OptReplay.join certDb 39598 39599 39600 r39598 r39599) (OptReplay.join certDb 39600 39601 39602 r39600 r39601))))) (OptReplay.join certDb 39602 39614 39627 (OptReplay.join certDb 39602 39608 39614 (OptReplay.join certDb 39602 39605 39608 (OptReplay.join certDb 39602 39603 39605 r39602 (OptReplay.join certDb 39603 39604 39605 r39603 r39604)) (OptReplay.join certDb 39605 39606 39608 r39605 (OptReplay.join certDb 39606 39607 39608 r39606 r39607))) (OptReplay.join certDb 39608 39611 39614 (OptReplay.join certDb 39608 39609 39611 r39608 (OptReplay.join certDb 39609 39610 39611 r39609 r39610)) (OptReplay.join certDb 39611 39612 39614 r39611 (OptReplay.join certDb 39612 39613 39614 r39612 r39613)))) (OptReplay.join certDb 39614 39620 39627 (OptReplay.join certDb 39614 39617 39620 (OptReplay.join certDb 39614 39615 39617 r39614 (OptReplay.join certDb 39615 39616 39617 r39615 r39616)) (OptReplay.join certDb 39617 39618 39620 r39617 (OptReplay.join certDb 39618 39619 39620 r39618 r39619))) (OptReplay.join certDb 39620 39623 39627 (OptReplay.join certDb 39620 39621 39623 r39620 (OptReplay.join certDb 39621 39622 39623 r39621 r39622)) (OptReplay.join certDb 39623 39625 39627 (OptReplay.join certDb 39623 39624 39625 r39623 r39624) (OptReplay.join certDb 39625 39626 39627 r39625 r39626)))))) (OptReplay.join certDb 39627 39652 39677 (OptReplay.join certDb 39627 39639 39652 (OptReplay.join certDb 39627 39633 39639 (OptReplay.join certDb 39627 39630 39633 (OptReplay.join certDb 39627 39628 39630 r39627 (OptReplay.join certDb 39628 39629 39630 r39628 r39629)) (OptReplay.join certDb 39630 39631 39633 r39630 (OptReplay.join certDb 39631 39632 39633 r39631 r39632))) (OptReplay.join certDb 39633 39636 39639 (OptReplay.join certDb 39633 39634 39636 r39633 (OptReplay.join certDb 39634 39635 39636 r39634 r39635)) (OptReplay.join certDb 39636 39637 39639 r39636 (OptReplay.join certDb 39637 39638 39639 r39637 r39638)))) (OptReplay.join certDb 39639 39645 39652 (OptReplay.join certDb 39639 39642 39645 (OptReplay.join certDb 39639 39640 39642 r39639 (OptReplay.join certDb 39640 39641 39642 r39640 r39641)) (OptReplay.join certDb 39642 39643 39645 r39642 (OptReplay.join certDb 39643 39644 39645 r39643 r39644))) (OptReplay.join certDb 39645 39648 39652 (OptReplay.join certDb 39645 39646 39648 r39645 (OptReplay.join certDb 39646 39647 39648 r39646 r39647)) (OptReplay.join certDb 39648 39650 39652 (OptReplay.join certDb 39648 39649 39650 r39648 r39649) (OptReplay.join certDb 39650 39651 39652 r39650 r39651))))) (OptReplay.join certDb 39652 39664 39677 (OptReplay.join certDb 39652 39658 39664 (OptReplay.join certDb 39652 39655 39658 (OptReplay.join certDb 39652 39653 39655 r39652 (OptReplay.join certDb 39653 39654 39655 r39653 r39654)) (OptReplay.join certDb 39655 39656 39658 r39655 (OptReplay.join certDb 39656 39657 39658 r39656 r39657))) (OptReplay.join certDb 39658 39661 39664 (OptReplay.join certDb 39658 39659 39661 r39658 (OptReplay.join certDb 39659 39660 39661 r39659 r39660)) (OptReplay.join certDb 39661 39662 39664 r39661 (OptReplay.join certDb 39662 39663 39664 r39662 r39663)))) (OptReplay.join certDb 39664 39670 39677 (OptReplay.join certDb 39664 39667 39670 (OptReplay.join certDb 39664 39665 39667 r39664 (OptReplay.join certDb 39665 39666 39667 r39665 r39666)) (OptReplay.join certDb 39667 39668 39670 r39667 (OptReplay.join certDb 39668 39669 39670 r39668 r39669))) (OptReplay.join certDb 39670 39673 39677 (OptReplay.join certDb 39670 39671 39673 r39670 (OptReplay.join certDb 39671 39672 39673 r39671 r39672)) (OptReplay.join certDb 39673 39675 39677 (OptReplay.join certDb 39673 39674 39675 r39673 r39674) (OptReplay.join certDb 39675 39676 39677 r39675 r39676))))))))) (OptReplay.join certDb 39677 39877 40077 (OptReplay.join certDb 39677 39777 39877 (OptReplay.join certDb 39677 39727 39777 (OptReplay.join certDb 39677 39702 39727 (OptReplay.join certDb 39677 39689 39702 (OptReplay.join certDb 39677 39683 39689 (OptReplay.join certDb 39677 39680 39683 (OptReplay.join certDb 39677 39678 39680 r39677 (OptReplay.join certDb 39678 39679 39680 r39678 r39679)) (OptReplay.join certDb 39680 39681 39683 r39680 (OptReplay.join certDb 39681 39682 39683 r39681 r39682))) (OptReplay.join certDb 39683 39686 39689 (OptReplay.join certDb 39683 39684 39686 r39683 (OptReplay.join certDb 39684 39685 39686 r39684 r39685)) (OptReplay.join certDb 39686 39687 39689 r39686 (OptReplay.join certDb 39687 39688 39689 r39687 r39688)))) (OptReplay.join certDb 39689 39695 39702 (OptReplay.join certDb 39689 39692 39695 (OptReplay.join certDb 39689 39690 39692 r39689 (OptReplay.join certDb 39690 39691 39692 r39690 r39691)) (OptReplay.join certDb 39692 39693 39695 r39692 (OptReplay.join certDb 39693 39694 39695 r39693 r39694))) (OptReplay.join certDb 39695 39698 39702 (OptReplay.join certDb 39695 39696 39698 r39695 (OptReplay.join certDb 39696 39697 39698 r39696 r39697)) (OptReplay.join certDb 39698 39700 39702 (OptReplay.join certDb 39698 39699 39700 r39698 r39699) (OptReplay.join certDb 39700 39701 39702 r39700 r39701))))) (OptReplay.join certDb 39702 39714 39727 (OptReplay.join certDb 39702 39708 39714 (OptReplay.join certDb 39702 39705 39708 (OptReplay.join certDb 39702 39703 39705 r39702 (OptReplay.join certDb 39703 39704 39705 r39703 r39704)) (OptReplay.join certDb 39705 39706 39708 r39705 (OptReplay.join certDb 39706 39707 39708 r39706 r39707))) (OptReplay.join certDb 39708 39711 39714 (OptReplay.join certDb 39708 39709 39711 r39708 (OptReplay.join certDb 39709 39710 39711 r39709 r39710)) (OptReplay.join certDb 39711 39712 39714 r39711 (OptReplay.join certDb 39712 39713 39714 r39712 r39713)))) (OptReplay.join certDb 39714 39720 39727 (OptReplay.join certDb 39714 39717 39720 (OptReplay.join certDb 39714 39715 39717 r39714 (OptReplay.join certDb 39715 39716 39717 r39715 r39716)) (OptReplay.join certDb 39717 39718 39720 r39717 (OptReplay.join certDb 39718 39719 39720 r39718 r39719))) (OptReplay.join certDb 39720 39723 39727 (OptReplay.join certDb 39720 39721 39723 r39720 (OptReplay.join certDb 39721 39722 39723 r39721 r39722)) (OptReplay.join certDb 39723 39725 39727 (OptReplay.join certDb 39723 39724 39725 r39723 r39724) (OptReplay.join certDb 39725 39726 39727 r39725 r39726)))))) (OptReplay.join certDb 39727 39752 39777 (OptReplay.join certDb 39727 39739 39752 (OptReplay.join certDb 39727 39733 39739 (OptReplay.join certDb 39727 39730 39733 (OptReplay.join certDb 39727 39728 39730 r39727 (OptReplay.join certDb 39728 39729 39730 r39728 r39729)) (OptReplay.join certDb 39730 39731 39733 r39730 (OptReplay.join certDb 39731 39732 39733 r39731 r39732))) (OptReplay.join certDb 39733 39736 39739 (OptReplay.join certDb 39733 39734 39736 r39733 (OptReplay.join certDb 39734 39735 39736 r39734 r39735)) (OptReplay.join certDb 39736 39737 39739 r39736 (OptReplay.join certDb 39737 39738 39739 r39737 r39738)))) (OptReplay.join certDb 39739 39745 39752 (OptReplay.join certDb 39739 39742 39745 (OptReplay.join certDb 39739 39740 39742 r39739 (OptReplay.join certDb 39740 39741 39742 r39740 r39741)) (OptReplay.join certDb 39742 39743 39745 r39742 (OptReplay.join certDb 39743 39744 39745 r39743 r39744))) (OptReplay.join certDb 39745 39748 39752 (OptReplay.join certDb 39745 39746 39748 r39745 (OptReplay.join certDb 39746 39747 39748 r39746 r39747)) (OptReplay.join certDb 39748 39750 39752 (OptReplay.join certDb 39748 39749 39750 r39748 r39749) (OptReplay.join certDb 39750 39751 39752 r39750 r39751))))) (OptReplay.join certDb 39752 39764 39777 (OptReplay.join certDb 39752 39758 39764 (OptReplay.join certDb 39752 39755 39758 (OptReplay.join certDb 39752 39753 39755 r39752 (OptReplay.join certDb 39753 39754 39755 r39753 r39754)) (OptReplay.join certDb 39755 39756 39758 r39755 (OptReplay.join certDb 39756 39757 39758 r39756 r39757))) (OptReplay.join certDb 39758 39761 39764 (OptReplay.join certDb 39758 39759 39761 r39758 (OptReplay.join certDb 39759 39760 39761 r39759 r39760)) (OptReplay.join certDb 39761 39762 39764 r39761 (OptReplay.join certDb 39762 39763 39764 r39762 r39763)))) (OptReplay.join certDb 39764 39770 39777 (OptReplay.join certDb 39764 39767 39770 (OptReplay.join certDb 39764 39765 39767 r39764 (OptReplay.join certDb 39765 39766 39767 r39765 r39766)) (OptReplay.join certDb 39767 39768 39770 r39767 (OptReplay.join certDb 39768 39769 39770 r39768 r39769))) (OptReplay.join certDb 39770 39773 39777 (OptReplay.join certDb 39770 39771 39773 r39770 (OptReplay.join certDb 39771 39772 39773 r39771 r39772)) (OptReplay.join certDb 39773 39775 39777 (OptReplay.join certDb 39773 39774 39775 r39773 r39774) (OptReplay.join certDb 39775 39776 39777 r39775 r39776))))))) (OptReplay.join certDb 39777 39827 39877 (OptReplay.join certDb 39777 39802 39827 (OptReplay.join certDb 39777 39789 39802 (OptReplay.join certDb 39777 39783 39789 (OptReplay.join certDb 39777 39780 39783 (OptReplay.join certDb 39777 39778 39780 r39777 (OptReplay.join certDb 39778 39779 39780 r39778 r39779)) (OptReplay.join certDb 39780 39781 39783 r39780 (OptReplay.join certDb 39781 39782 39783 r39781 r39782))) (OptReplay.join certDb 39783 39786 39789 (OptReplay.join certDb 39783 39784 39786 r39783 (OptReplay.join certDb 39784 39785 39786 r39784 r39785)) (OptReplay.join certDb 39786 39787 39789 r39786 (OptReplay.join certDb 39787 39788 39789 r39787 r39788)))) (OptReplay.join certDb 39789 39795 39802 (OptReplay.join certDb 39789 39792 39795 (OptReplay.join certDb 39789 39790 39792 r39789 (OptReplay.join certDb 39790 39791 39792 r39790 r39791)) (OptReplay.join certDb 39792 39793 39795 r39792 (OptReplay.join certDb 39793 39794 39795 r39793 r39794))) (OptReplay.join certDb 39795 39798 39802 (OptReplay.join certDb 39795 39796 39798 r39795 (OptReplay.join certDb 39796 39797 39798 r39796 r39797)) (OptReplay.join certDb 39798 39800 39802 (OptReplay.join certDb 39798 39799 39800 r39798 r39799) (OptReplay.join certDb 39800 39801 39802 r39800 r39801))))) (OptReplay.join certDb 39802 39814 39827 (OptReplay.join certDb 39802 39808 39814 (OptReplay.join certDb 39802 39805 39808 (OptReplay.join certDb 39802 39803 39805 r39802 (OptReplay.join certDb 39803 39804 39805 r39803 r39804)) (OptReplay.join certDb 39805 39806 39808 r39805 (OptReplay.join certDb 39806 39807 39808 r39806 r39807))) (OptReplay.join certDb 39808 39811 39814 (OptReplay.join certDb 39808 39809 39811 r39808 (OptReplay.join certDb 39809 39810 39811 r39809 r39810)) (OptReplay.join certDb 39811 39812 39814 r39811 (OptReplay.join certDb 39812 39813 39814 r39812 r39813)))) (OptReplay.join certDb 39814 39820 39827 (OptReplay.join certDb 39814 39817 39820 (OptReplay.join certDb 39814 39815 39817 r39814 (OptReplay.join certDb 39815 39816 39817 r39815 r39816)) (OptReplay.join certDb 39817 39818 39820 r39817 (OptReplay.join certDb 39818 39819 39820 r39818 r39819))) (OptReplay.join certDb 39820 39823 39827 (OptReplay.join certDb 39820 39821 39823 r39820 (OptReplay.join certDb 39821 39822 39823 r39821 r39822)) (OptReplay.join certDb 39823 39825 39827 (OptReplay.join certDb 39823 39824 39825 r39823 r39824) (OptReplay.join certDb 39825 39826 39827 r39825 r39826)))))) (OptReplay.join certDb 39827 39852 39877 (OptReplay.join certDb 39827 39839 39852 (OptReplay.join certDb 39827 39833 39839 (OptReplay.join certDb 39827 39830 39833 (OptReplay.join certDb 39827 39828 39830 r39827 (OptReplay.join certDb 39828 39829 39830 r39828 r39829)) (OptReplay.join certDb 39830 39831 39833 r39830 (OptReplay.join certDb 39831 39832 39833 r39831 r39832))) (OptReplay.join certDb 39833 39836 39839 (OptReplay.join certDb 39833 39834 39836 r39833 (OptReplay.join certDb 39834 39835 39836 r39834 r39835)) (OptReplay.join certDb 39836 39837 39839 r39836 (OptReplay.join certDb 39837 39838 39839 r39837 r39838)))) (OptReplay.join certDb 39839 39845 39852 (OptReplay.join certDb 39839 39842 39845 (OptReplay.join certDb 39839 39840 39842 r39839 (OptReplay.join certDb 39840 39841 39842 r39840 r39841)) (OptReplay.join certDb 39842 39843 39845 r39842 (OptReplay.join certDb 39843 39844 39845 r39843 r39844))) (OptReplay.join certDb 39845 39848 39852 (OptReplay.join certDb 39845 39846 39848 r39845 (OptReplay.join certDb 39846 39847 39848 r39846 r39847)) (OptReplay.join certDb 39848 39850 39852 (OptReplay.join certDb 39848 39849 39850 r39848 r39849) (OptReplay.join certDb 39850 39851 39852 r39850 r39851))))) (OptReplay.join certDb 39852 39864 39877 (OptReplay.join certDb 39852 39858 39864 (OptReplay.join certDb 39852 39855 39858 (OptReplay.join certDb 39852 39853 39855 r39852 (OptReplay.join certDb 39853 39854 39855 r39853 r39854)) (OptReplay.join certDb 39855 39856 39858 r39855 (OptReplay.join certDb 39856 39857 39858 r39856 r39857))) (OptReplay.join certDb 39858 39861 39864 (OptReplay.join certDb 39858 39859 39861 r39858 (OptReplay.join certDb 39859 39860 39861 r39859 r39860)) (OptReplay.join certDb 39861 39862 39864 r39861 (OptReplay.join certDb 39862 39863 39864 r39862 r39863)))) (OptReplay.join certDb 39864 39870 39877 (OptReplay.join certDb 39864 39867 39870 (OptReplay.join certDb 39864 39865 39867 r39864 (OptReplay.join certDb 39865 39866 39867 r39865 r39866)) (OptReplay.join certDb 39867 39868 39870 r39867 (OptReplay.join certDb 39868 39869 39870 r39868 r39869))) (OptReplay.join certDb 39870 39873 39877 (OptReplay.join certDb 39870 39871 39873 r39870 (OptReplay.join certDb 39871 39872 39873 r39871 r39872)) (OptReplay.join certDb 39873 39875 39877 (OptReplay.join certDb 39873 39874 39875 r39873 r39874) (OptReplay.join certDb 39875 39876 39877 r39875 r39876)))))))) (OptReplay.join certDb 39877 39977 40077 (OptReplay.join certDb 39877 39927 39977 (OptReplay.join certDb 39877 39902 39927 (OptReplay.join certDb 39877 39889 39902 (OptReplay.join certDb 39877 39883 39889 (OptReplay.join certDb 39877 39880 39883 (OptReplay.join certDb 39877 39878 39880 r39877 (OptReplay.join certDb 39878 39879 39880 r39878 r39879)) (OptReplay.join certDb 39880 39881 39883 r39880 (OptReplay.join certDb 39881 39882 39883 r39881 r39882))) (OptReplay.join certDb 39883 39886 39889 (OptReplay.join certDb 39883 39884 39886 r39883 (OptReplay.join certDb 39884 39885 39886 r39884 r39885)) (OptReplay.join certDb 39886 39887 39889 r39886 (OptReplay.join certDb 39887 39888 39889 r39887 r39888)))) (OptReplay.join certDb 39889 39895 39902 (OptReplay.join certDb 39889 39892 39895 (OptReplay.join certDb 39889 39890 39892 r39889 (OptReplay.join certDb 39890 39891 39892 r39890 r39891)) (OptReplay.join certDb 39892 39893 39895 r39892 (OptReplay.join certDb 39893 39894 39895 r39893 r39894))) (OptReplay.join certDb 39895 39898 39902 (OptReplay.join certDb 39895 39896 39898 r39895 (OptReplay.join certDb 39896 39897 39898 r39896 r39897)) (OptReplay.join certDb 39898 39900 39902 (OptReplay.join certDb 39898 39899 39900 r39898 r39899) (OptReplay.join certDb 39900 39901 39902 r39900 r39901))))) (OptReplay.join certDb 39902 39914 39927 (OptReplay.join certDb 39902 39908 39914 (OptReplay.join certDb 39902 39905 39908 (OptReplay.join certDb 39902 39903 39905 r39902 (OptReplay.join certDb 39903 39904 39905 r39903 r39904)) (OptReplay.join certDb 39905 39906 39908 r39905 (OptReplay.join certDb 39906 39907 39908 r39906 r39907))) (OptReplay.join certDb 39908 39911 39914 (OptReplay.join certDb 39908 39909 39911 r39908 (OptReplay.join certDb 39909 39910 39911 r39909 r39910)) (OptReplay.join certDb 39911 39912 39914 r39911 (OptReplay.join certDb 39912 39913 39914 r39912 r39913)))) (OptReplay.join certDb 39914 39920 39927 (OptReplay.join certDb 39914 39917 39920 (OptReplay.join certDb 39914 39915 39917 r39914 (OptReplay.join certDb 39915 39916 39917 r39915 r39916)) (OptReplay.join certDb 39917 39918 39920 r39917 (OptReplay.join certDb 39918 39919 39920 r39918 r39919))) (OptReplay.join certDb 39920 39923 39927 (OptReplay.join certDb 39920 39921 39923 r39920 (OptReplay.join certDb 39921 39922 39923 r39921 r39922)) (OptReplay.join certDb 39923 39925 39927 (OptReplay.join certDb 39923 39924 39925 r39923 r39924) (OptReplay.join certDb 39925 39926 39927 r39925 r39926)))))) (OptReplay.join certDb 39927 39952 39977 (OptReplay.join certDb 39927 39939 39952 (OptReplay.join certDb 39927 39933 39939 (OptReplay.join certDb 39927 39930 39933 (OptReplay.join certDb 39927 39928 39930 r39927 (OptReplay.join certDb 39928 39929 39930 r39928 r39929)) (OptReplay.join certDb 39930 39931 39933 r39930 (OptReplay.join certDb 39931 39932 39933 r39931 r39932))) (OptReplay.join certDb 39933 39936 39939 (OptReplay.join certDb 39933 39934 39936 r39933 (OptReplay.join certDb 39934 39935 39936 r39934 r39935)) (OptReplay.join certDb 39936 39937 39939 r39936 (OptReplay.join certDb 39937 39938 39939 r39937 r39938)))) (OptReplay.join certDb 39939 39945 39952 (OptReplay.join certDb 39939 39942 39945 (OptReplay.join certDb 39939 39940 39942 r39939 (OptReplay.join certDb 39940 39941 39942 r39940 r39941)) (OptReplay.join certDb 39942 39943 39945 r39942 (OptReplay.join certDb 39943 39944 39945 r39943 r39944))) (OptReplay.join certDb 39945 39948 39952 (OptReplay.join certDb 39945 39946 39948 r39945 (OptReplay.join certDb 39946 39947 39948 r39946 r39947)) (OptReplay.join certDb 39948 39950 39952 (OptReplay.join certDb 39948 39949 39950 r39948 r39949) (OptReplay.join certDb 39950 39951 39952 r39950 r39951))))) (OptReplay.join certDb 39952 39964 39977 (OptReplay.join certDb 39952 39958 39964 (OptReplay.join certDb 39952 39955 39958 (OptReplay.join certDb 39952 39953 39955 r39952 (OptReplay.join certDb 39953 39954 39955 r39953 r39954)) (OptReplay.join certDb 39955 39956 39958 r39955 (OptReplay.join certDb 39956 39957 39958 r39956 r39957))) (OptReplay.join certDb 39958 39961 39964 (OptReplay.join certDb 39958 39959 39961 r39958 (OptReplay.join certDb 39959 39960 39961 r39959 r39960)) (OptReplay.join certDb 39961 39962 39964 r39961 (OptReplay.join certDb 39962 39963 39964 r39962 r39963)))) (OptReplay.join certDb 39964 39970 39977 (OptReplay.join certDb 39964 39967 39970 (OptReplay.join certDb 39964 39965 39967 r39964 (OptReplay.join certDb 39965 39966 39967 r39965 r39966)) (OptReplay.join certDb 39967 39968 39970 r39967 (OptReplay.join certDb 39968 39969 39970 r39968 r39969))) (OptReplay.join certDb 39970 39973 39977 (OptReplay.join certDb 39970 39971 39973 r39970 (OptReplay.join certDb 39971 39972 39973 r39971 r39972)) (OptReplay.join certDb 39973 39975 39977 (OptReplay.join certDb 39973 39974 39975 r39973 r39974) (OptReplay.join certDb 39975 39976 39977 r39975 r39976))))))) (OptReplay.join certDb 39977 40027 40077 (OptReplay.join certDb 39977 40002 40027 (OptReplay.join certDb 39977 39989 40002 (OptReplay.join certDb 39977 39983 39989 (OptReplay.join certDb 39977 39980 39983 (OptReplay.join certDb 39977 39978 39980 r39977 (OptReplay.join certDb 39978 39979 39980 r39978 r39979)) (OptReplay.join certDb 39980 39981 39983 r39980 (OptReplay.join certDb 39981 39982 39983 r39981 r39982))) (OptReplay.join certDb 39983 39986 39989 (OptReplay.join certDb 39983 39984 39986 r39983 (OptReplay.join certDb 39984 39985 39986 r39984 r39985)) (OptReplay.join certDb 39986 39987 39989 r39986 (OptReplay.join certDb 39987 39988 39989 r39987 r39988)))) (OptReplay.join certDb 39989 39995 40002 (OptReplay.join certDb 39989 39992 39995 (OptReplay.join certDb 39989 39990 39992 r39989 (OptReplay.join certDb 39990 39991 39992 r39990 r39991)) (OptReplay.join certDb 39992 39993 39995 r39992 (OptReplay.join certDb 39993 39994 39995 r39993 r39994))) (OptReplay.join certDb 39995 39998 40002 (OptReplay.join certDb 39995 39996 39998 r39995 (OptReplay.join certDb 39996 39997 39998 r39996 r39997)) (OptReplay.join certDb 39998 40000 40002 (OptReplay.join certDb 39998 39999 40000 r39998 r39999) (OptReplay.join certDb 40000 40001 40002 r40000 r40001))))) (OptReplay.join certDb 40002 40014 40027 (OptReplay.join certDb 40002 40008 40014 (OptReplay.join certDb 40002 40005 40008 (OptReplay.join certDb 40002 40003 40005 r40002 (OptReplay.join certDb 40003 40004 40005 r40003 r40004)) (OptReplay.join certDb 40005 40006 40008 r40005 (OptReplay.join certDb 40006 40007 40008 r40006 r40007))) (OptReplay.join certDb 40008 40011 40014 (OptReplay.join certDb 40008 40009 40011 r40008 (OptReplay.join certDb 40009 40010 40011 r40009 r40010)) (OptReplay.join certDb 40011 40012 40014 r40011 (OptReplay.join certDb 40012 40013 40014 r40012 r40013)))) (OptReplay.join certDb 40014 40020 40027 (OptReplay.join certDb 40014 40017 40020 (OptReplay.join certDb 40014 40015 40017 r40014 (OptReplay.join certDb 40015 40016 40017 r40015 r40016)) (OptReplay.join certDb 40017 40018 40020 r40017 (OptReplay.join certDb 40018 40019 40020 r40018 r40019))) (OptReplay.join certDb 40020 40023 40027 (OptReplay.join certDb 40020 40021 40023 r40020 (OptReplay.join certDb 40021 40022 40023 r40021 r40022)) (OptReplay.join certDb 40023 40025 40027 (OptReplay.join certDb 40023 40024 40025 r40023 r40024) (OptReplay.join certDb 40025 40026 40027 r40025 r40026)))))) (OptReplay.join certDb 40027 40052 40077 (OptReplay.join certDb 40027 40039 40052 (OptReplay.join certDb 40027 40033 40039 (OptReplay.join certDb 40027 40030 40033 (OptReplay.join certDb 40027 40028 40030 r40027 (OptReplay.join certDb 40028 40029 40030 r40028 r40029)) (OptReplay.join certDb 40030 40031 40033 r40030 (OptReplay.join certDb 40031 40032 40033 r40031 r40032))) (OptReplay.join certDb 40033 40036 40039 (OptReplay.join certDb 40033 40034 40036 r40033 (OptReplay.join certDb 40034 40035 40036 r40034 r40035)) (OptReplay.join certDb 40036 40037 40039 r40036 (OptReplay.join certDb 40037 40038 40039 r40037 r40038)))) (OptReplay.join certDb 40039 40045 40052 (OptReplay.join certDb 40039 40042 40045 (OptReplay.join certDb 40039 40040 40042 r40039 (OptReplay.join certDb 40040 40041 40042 r40040 r40041)) (OptReplay.join certDb 40042 40043 40045 r40042 (OptReplay.join certDb 40043 40044 40045 r40043 r40044))) (OptReplay.join certDb 40045 40048 40052 (OptReplay.join certDb 40045 40046 40048 r40045 (OptReplay.join certDb 40046 40047 40048 r40046 r40047)) (OptReplay.join certDb 40048 40050 40052 (OptReplay.join certDb 40048 40049 40050 r40048 r40049) (OptReplay.join certDb 40050 40051 40052 r40050 r40051))))) (OptReplay.join certDb 40052 40064 40077 (OptReplay.join certDb 40052 40058 40064 (OptReplay.join certDb 40052 40055 40058 (OptReplay.join certDb 40052 40053 40055 r40052 (OptReplay.join certDb 40053 40054 40055 r40053 r40054)) (OptReplay.join certDb 40055 40056 40058 r40055 (OptReplay.join certDb 40056 40057 40058 r40056 r40057))) (OptReplay.join certDb 40058 40061 40064 (OptReplay.join certDb 40058 40059 40061 r40058 (OptReplay.join certDb 40059 40060 40061 r40059 r40060)) (OptReplay.join certDb 40061 40062 40064 r40061 (OptReplay.join certDb 40062 40063 40064 r40062 r40063)))) (OptReplay.join certDb 40064 40070 40077 (OptReplay.join certDb 40064 40067 40070 (OptReplay.join certDb 40064 40065 40067 r40064 (OptReplay.join certDb 40065 40066 40067 r40065 r40066)) (OptReplay.join certDb 40067 40068 40070 r40067 (OptReplay.join certDb 40068 40069 40070 r40068 r40069))) (OptReplay.join certDb 40070 40073 40077 (OptReplay.join certDb 40070 40071 40073 r40070 (OptReplay.join certDb 40071 40072 40073 r40071 r40072)) (OptReplay.join certDb 40073 40075 40077 (OptReplay.join certDb 40073 40074 40075 r40073 r40074) (OptReplay.join certDb 40075 40076 40077 r40075 r40076))))))))))))

example : OptReplay.Span certDb 36877 40077 := @solution

#print axioms solution
