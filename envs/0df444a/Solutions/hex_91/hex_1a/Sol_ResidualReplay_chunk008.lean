-- Prove2me | solution 1 for ResidualReplay.chunk008
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T17:11:39.181975+00:00
-- url     : https://prove2.me/submissions/6b30cfcc-8668-47ce-8988-e8baea43cba6

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r45837 : OptReplay.Span certDb 45837 45838 :=
  OptReplay.advanceRup certDb 45837 [(36811,197), (5829,221), (35426,189), (41540,165), (7387,512)] (by decide +kernel)
private theorem r45838 : OptReplay.Span certDb 45838 45839 :=
  OptReplay.advanceRup certDb 45838 [(1261,110), (1106,103), (1246,62), (6714,95), (38550,87), (39295,119), (37014,512)] (by decide +kernel)
private theorem r45839 : OptReplay.Span certDb 45839 45840 :=
  OptReplay.advanceRup certDb 45839 [(1106,103), (1108,71), (6714,95), (38550,87), (39295,119), (37018,512)] (by decide +kernel)
private theorem r45840 : OptReplay.Span certDb 45840 45841 :=
  OptReplay.advanceRup certDb 45840 [(1255,220), (7300,38), (934,157), (6051,181), (44940,31), (8886,54), (34330,512)] (by decide +kernel)
private theorem r45841 : OptReplay.Span certDb 45841 45842 :=
  OptReplay.advanceRup certDb 45841 [(5620,207), (1249,78), (987,191), (817,231), (5573,239), (819,223), (39196,174), (6193,151), (45836,228), (36811,197), (45837,237), (1261,110), (1108,71), (1109,47), (45838,188), (45839,63), (45840,94), (41549,39), (6716,23), (6473,119), (24024,127), (1234,148), (42523,512)] (by decide +kernel)
private theorem r45842 : OptReplay.Span certDb 45842 45843 :=
  OptReplay.advanceRup certDb 45842 [(5573,239), (39196,174), (6193,151), (5620,207), (819,223), (817,231), (987,191), (1249,78), (45841,213), (1252,86), (38832,118), (37002,512)] (by decide +kernel)
private theorem r45843 : OptReplay.Span certDb 45843 45844 :=
  OptReplay.advanceRup certDb 45843 [(987,191), (817,231), (5573,239), (819,223), (5620,207), (39196,174), (6193,151), (45836,228), (45842,204), (45832,220), (45834,213), (899,157), (5963,189), (5656,245), (1252,86), (38832,118), (1246,62), (43580,512)] (by decide +kernel)
private theorem r45844 : OptReplay.Span certDb 45844 45845 :=
  OptReplay.advanceRup certDb 45844 [(1086,55), (37002,79), (1087,23), (34619,95), (1234,148), (1255,220), (37417,181), (44941,31), (43539,157), (8886,512)] (by decide +kernel)
private theorem r45845 : OptReplay.Span certDb 45845 45846 :=
  OptReplay.advanceRup certDb 45845 [(929,157), (37417,181), (44941,31), (39297,237), (7282,14), (8886,54), (1261,110), (34737,512)] (by decide +kernel)
private theorem r45846 : OptReplay.Span certDb 45846 45847 :=
  OptReplay.advanceRup certDb 45846 [(41269,174), (45845,94), (37251,188), (36056,148), (6062,512)] (by decide +kernel)
private theorem r45847 : OptReplay.Span certDb 45847 45848 :=
  OptReplay.advanceRup certDb 45847 [(1252,86), (45844,119), (35429,230), (36480,253), (45846,78), (1145,95), (35813,23), (1169,47), (1167,71), (44621,63), (44941,31), (33443,39), (32410,237), (43695,127), (8889,172), (17250,512)] (by decide +kernel)
private theorem r45848 : OptReplay.Span certDb 45848 45849 :=
  OptReplay.advanceRup certDb 45848 [(1252,86), (41269,174), (45847,221), (1255,94), (41548,164), (1145,79), (44899,512)] (by decide +kernel)
private theorem r45849 : OptReplay.Span certDb 45849 45850 :=
  OptReplay.advanceRup certDb 45849 [(1252,86), (45848,205), (1249,78), (1145,95), (35813,23), (1168,55), (1255,220), (44941,31), (44621,63), (7288,512)] (by decide +kernel)
private theorem r45850 : OptReplay.Span certDb 45850 45851 :=
  OptReplay.advanceRup certDb 45850 [(35813,23), (1168,55), (44621,63), (7288,512)] (by decide +kernel)
private theorem r45851 : OptReplay.Span certDb 45851 45852 :=
  OptReplay.advanceRup certDb 45851 [(1234,148), (37437,39), (6058,165), (1240,512)] (by decide +kernel)
private theorem r45852 : OptReplay.Span certDb 45852 45853 :=
  OptReplay.advanceRup certDb 45852 [(1246,188), (40054,237), (45840,111), (1261,512)] (by decide +kernel)
private theorem r45853 : OptReplay.Span certDb 45853 45854 :=
  OptReplay.advanceRup certDb 45853 [(45849,212), (786,253), (832,245), (1249,78), (35429,230), (44941,31), (45850,87), (45851,22), (41483,119), (7330,126), (24109,38), (41848,71), (45852,62), (35145,140), (1114,111), (936,157), (1261,236), (5829,229), (35426,189), (45835,512)] (by decide +kernel)
private theorem r45854 : OptReplay.Span certDb 45854 45855 :=
  OptReplay.advanceRup certDb 45854 [(1249,78), (45843,167), (44961,255), (40803,158), (45849,212), (35429,230), (832,245), (45853,94), (1145,87), (32530,15), (41549,39), (45851,22), (1240,164), (41483,119), (935,141), (8883,512)] (by decide +kernel)
private theorem r45855 : OptReplay.Span certDb 45855 45856 :=
  OptReplay.advanceRup certDb 45855 [(45843,167), (1249,78), (45854,221), (1255,94), (41540,165), (41549,39), (1240,512)] (by decide +kernel)
private theorem r45856 : OptReplay.Span certDb 45856 45857 :=
  OptReplay.advanceRup certDb 45856 [(44961,255), (40803,158), (45843,167), (45849,212), (45855,204), (926,221), (41548,164), (5684,245), (41541,512)] (by decide +kernel)
private theorem r45857 : OptReplay.Span certDb 45857 45858 :=
  OptReplay.advanceRup certDb 45857 [(41269,174), (41568,39), (41565,512)] (by decide +kernel)
private theorem r45858 : OptReplay.Span certDb 45858 45859 :=
  OptReplay.advanceRup certDb 45858 [(958,181), (6117,189), (5969,229), (1246,62), (1258,102), (34982,71), (36313,7), (44239,23), (1234,148), (7272,86), (6120,157), (5862,237), (35947,14), (37949,31), (8886,54), (1261,110), (34737,512)] (by decide +kernel)
private theorem r45859 : OptReplay.Span certDb 45859 45860 :=
  OptReplay.advanceRup certDb 45859 [(3332,263), (3308,343), (7458,512)] (by decide +kernel)
private theorem r45860 : OptReplay.Span certDb 45860 45861 :=
  OptReplay.advanceRup certDb 45860 [(3249,367), (34753,512)] (by decide +kernel)
private theorem r45861 : OptReplay.Span certDb 45861 45862 :=
  OptReplay.advanceRup certDb 45861 [(41374,39), (37117,63), (35034,512)] (by decide +kernel)
private theorem r45862 : OptReplay.Span certDb 45862 45863 :=
  OptReplay.advanceRup certDb 45862 [(782,237), (5462,149), (14014,512)] (by decide +kernel)
private theorem r45863 : OptReplay.Span certDb 45863 45864 :=
  OptReplay.advanceRup certDb 45863 [(45862,253), (14006,412), (35907,477), (38172,509), (40120,405), (7572,468), (7369,148), (45016,165), (35115,220), (6053,512)] (by decide +kernel)
private theorem r45864 : OptReplay.Span certDb 45864 45865 :=
  OptReplay.advanceRup certDb 45864 [(7419,468), (41778,405), (258,453), (14004,512)] (by decide +kernel)
private theorem r45865 : OptReplay.Span certDb 45865 45866 :=
  OptReplay.advanceRup certDb 45865 [(7390,428), (14002,420), (31435,512)] (by decide +kernel)
private theorem r45866 : OptReplay.Span certDb 45866 45867 :=
  OptReplay.advanceRup certDb 45866 [(14006,412), (1950,501), (40120,405), (45863,189), (7369,148), (7397,236), (5836,512)] (by decide +kernel)
private theorem r45867 : OptReplay.Span certDb 45867 45868 :=
  OptReplay.advanceRup certDb 45867 [(45866,252), (781,237), (5434,165), (786,221), (5435,149), (7369,404), (14014,500), (45496,445), (36060,453), (14047,512)] (by decide +kernel)
private theorem r45868 : OptReplay.Span certDb 45868 45869 :=
  OptReplay.advanceRup certDb 45868 [(41280,158), (5934,231), (918,207), (5801,239), (38554,246), (1249,78), (1261,110), (42189,71), (1109,47), (44838,23), (44452,7), (8889,126), (7272,86), (43695,512)] (by decide +kernel)
private theorem r45869 : OptReplay.Span certDb 45869 45870 :=
  OptReplay.advanceRup certDb 45869 [(921,223), (45843,247), (5391,255), (7425,512)] (by decide +kernel)
private theorem r45870 : OptReplay.Span certDb 45870 45871 :=
  OptReplay.advanceRup certDb 45870 [(41285,198), (45869,167), (42774,143), (41267,230), (7367,238), (41292,174), (5790,512)] (by decide +kernel)
private theorem r45871 : OptReplay.Span certDb 45871 45872 :=
  OptReplay.advanceRup certDb 45871 [(1255,94), (1152,63), (38304,7), (41374,103), (38354,15), (1151,71), (29542,110), (35415,206), (23639,79), (35810,23), (7272,86), (42970,47), (38624,512)] (by decide +kernel)
private theorem r45872 : OptReplay.Span certDb 45872 45873 :=
  OptReplay.advanceRup certDb 45872 [(963,181), (35760,221), (41285,198), (41280,158), (45869,167), (1240,38), (45871,222), (42160,174), (45868,512)] (by decide +kernel)
private theorem r45873 : OptReplay.Span certDb 45873 45874 :=
  OptReplay.advanceRup certDb 45873 [(695,303), (3277,383), (14055,512)] (by decide +kernel)
private theorem r45874 : OptReplay.Span certDb 45874 45875 :=
  OptReplay.advanceRup certDb 45874 [(858,175), (5571,167), (41292,512)] (by decide +kernel)
private theorem r45875 : OptReplay.Span certDb 45875 45876 :=
  OptReplay.advanceRup certDb 45875 [(804,249), (7405,184), (5898,233), (6078,129), (7435,366), (41299,262), (383,383), (4192,303), (14055,512)] (by decide +kernel)
private theorem r45876 : OptReplay.Span certDb 45876 45877 :=
  OptReplay.advanceRup certDb 45876 [(6075,177), (35183,153), (14064,310), (7377,286), (450,375), (40673,512)] (by decide +kernel)
private theorem r45877 : OptReplay.Span certDb 45877 45878 :=
  OptReplay.advanceRup certDb 45877 [(5883,225), (5900,145), (45876,185), (804,249), (846,241), (7382,160), (14064,310), (7371,152), (3280,383), (4557,263), (8622,129), (13998,512)] (by decide +kernel)
private theorem r45878 : OptReplay.Span certDb 45878 45879 :=
  OptReplay.advanceRup certDb 45878 [(35985,257), (36555,361), (804,249), (45875,312), (443,297), (444,281), (38941,337), (7391,302), (45876,185), (7393,232), (45877,176), (6079,161), (6080,153), (39802,137), (7377,286), (4562,271), (4561,295), (41297,512)] (by decide +kernel)
private theorem r45879 : OptReplay.Span certDb 45879 45880 :=
  OptReplay.advanceRup certDb 45879 [(35985,257), (36555,361), (938,193), (45878,168), (5899,233), (6076,185), (973,129), (6081,161), (971,177), (6082,153), (7410,224), (7435,366), (7405,312), (41299,262), (7371,144), (19460,271), (443,297), (554,295), (8648,137), (41297,512)] (by decide +kernel)
private theorem r45880 : OptReplay.Span certDb 45880 45881 :=
  OptReplay.advanceRup certDb 45880 [(815,143), (45874,512)] (by decide +kernel)
private theorem r45881 : OptReplay.Span certDb 45881 45882 :=
  OptReplay.advanceRup certDb 45881 [(7405,318), (4186,263), (510,303), (37136,383), (14055,512)] (by decide +kernel)
private theorem r45882 : OptReplay.Span certDb 45882 45883 :=
  OptReplay.advanceRup certDb 45882 [(504,327), (937,201), (804,249), (938,193), (45880,239), (43577,191), (33863,223), (40725,215), (36555,361), (30923,345), (35985,257), (45881,312), (38941,337), (714,289), (3676,353), (41290,278), (19459,302), (511,319), (27535,335), (14050,166), (5623,175), (817,231), (5625,159), (45879,512)] (by decide +kernel)
private theorem r45883 : OptReplay.Span certDb 45883 45884 :=
  OptReplay.advanceRup certDb 45883 [(41932,335), (25226,345), (434,361), (444,281), (5898,185), (5900,145), (5899,169), (45882,305), (447,375), (937,201), (846,241), (45880,239), (43577,191), (33863,223), (4187,311), (4190,295), (4191,287), (41271,176), (6079,161), (6080,153), (39802,137), (7377,158), (5626,151), (890,231), (978,143), (14015,272), (41268,352), (14028,264), (3684,512)] (by decide +kernel)
private theorem r45884 : OptReplay.Span certDb 45884 45885 :=
  OptReplay.advanceRup certDb 45884 [(25226,345), (443,297), (504,327), (5899,169), (5900,145), (5898,185), (938,193), (43577,191), (33863,223), (40725,215), (19460,271), (45883,303), (19459,279), (7391,174), (5623,167), (5624,151), (14050,288), (7370,272), (3729,257), (5059,337), (41290,512)] (by decide +kernel)
private theorem r45885 : OptReplay.Span certDb 45885 45886 :=
  OptReplay.advanceRup certDb 45885 [(5898,185), (5900,145), (5899,169), (45882,305), (447,375), (937,201), (846,241), (43577,191), (33863,223), (40725,215), (443,297), (25226,345), (45884,318), (511,279), (4184,295), (510,303), (4175,351), (4183,311), (4185,287), (25776,335), (7391,174), (41271,176), (38605,143), (5624,151), (5588,231), (6079,161), (6080,153), (7370,272), (41268,352), (14028,264), (3684,512)] (by decide +kernel)
private theorem r45886 : OptReplay.Span certDb 45886 45887 :=
  OptReplay.advanceRup certDb 45886 [(5899,169), (5900,145), (5898,185), (937,201), (804,249), (45880,239), (43577,191), (33863,223), (40725,215), (447,375), (45882,305), (45885,313), (7405,318), (45881,360), (4184,295), (510,303), (4175,351), (4183,311), (4185,287), (35131,265), (435,297), (26665,345), (25776,335), (7391,174), (41271,176), (38605,143), (6080,153), (14028,512)] (by decide +kernel)
private theorem r45887 : OptReplay.Span certDb 45887 45888 :=
  OptReplay.advanceRup certDb 45887 [(510,303), (511,279), (45880,239), (43577,191), (40725,215), (5624,151), (5588,231), (7370,272), (7431,352), (40663,337), (34914,257), (433,361), (41290,326), (14055,382), (26725,512)] (by decide +kernel)
private theorem r45888 : OptReplay.Span certDb 45888 45889 :=
  OptReplay.advanceRup certDb 45888 [(45880,239), (43577,191), (40725,215), (7405,318), (511,279), (510,303), (45887,175), (7391,296), (441,337), (445,257), (435,361), (41290,326), (14055,382), (26725,512)] (by decide +kernel)
private theorem r45889 : OptReplay.Span certDb 45889 45890 :=
  OptReplay.advanceRup certDb 45889 [(443,297), (511,279), (510,303), (7391,174), (5624,151), (5588,231), (7370,272), (7431,352), (3678,512)] (by decide +kernel)
private theorem r45890 : OptReplay.Span certDb 45890 45891 :=
  OptReplay.advanceRup certDb 45890 [(25226,345), (43577,191), (33863,223), (5623,167), (5624,151), (5588,231), (7431,352), (3678,273), (3677,289), (7370,278), (14050,326), (509,512)] (by decide +kernel)
private theorem r45891 : OptReplay.Span certDb 45891 45892 :=
  OptReplay.advanceRup certDb 45891 [(5899,169), (5883,225), (5900,145), (5898,185), (937,201), (804,249), (938,193), (45880,239), (45886,359), (45888,312), (443,297), (434,361), (45889,319), (45890,175), (43521,254), (7391,302), (760,231), (5323,199), (27535,335), (7431,352), (14073,320), (3673,512)] (by decide +kernel)
private theorem r45892 : OptReplay.Span certDb 45892 45893 :=
  OptReplay.advanceRup certDb 45892 [(4249,311), (26668,375), (4253,295), (7486,512)] (by decide +kernel)
private theorem r45893 : OptReplay.Span certDb 45893 45894 :=
  OptReplay.advanceRup certDb 45893 [(35391,329), (7489,336), (41281,280), (5050,321), (39430,361), (14073,512)] (by decide +kernel)
private theorem r45894 : OptReplay.Span certDb 45894 45895 :=
  OptReplay.advanceRup certDb 45894 [(7431,352), (715,281), (4727,257), (4696,345), (34693,361), (41496,512)] (by decide +kernel)
private theorem r45895 : OptReplay.Span certDb 45895 45896 :=
  OptReplay.advanceRup certDb 45895 [(45880,239), (43577,191), (43521,254), (44229,143), (41292,166), (760,231), (5337,159), (5323,199), (7431,352), (45894,305), (41281,280), (45893,296), (25293,273), (5281,265), (4109,369), (543,361), (7461,512)] (by decide +kernel)
private theorem r45896 : OptReplay.Span certDb 45896 45897 :=
  OptReplay.advanceRup certDb 45896 [(27535,335), (512,271), (45892,279), (45895,174), (5325,255), (7443,382), (26669,375), (40672,287), (25941,351), (7469,512)] (by decide +kernel)
private theorem r45897 : OptReplay.Span certDb 45897 45898 :=
  OptReplay.advanceRup certDb 45897 [(26669,375), (5883,225), (5900,145), (5898,185), (938,193), (846,241), (947,137), (6080,177), (7382,160), (44702,129), (41299,262), (3261,271), (38709,327), (7360,264), (14050,344), (43761,512)] (by decide +kernel)
private theorem r45898 : OptReplay.Span certDb 45898 45899 :=
  OptReplay.advanceRup certDb 45898 [(45891,377), (5883,225), (5900,145), (5898,185), (937,201), (804,249), (846,241), (43577,191), (33863,223), (40725,215), (45895,174), (38605,143), (5623,167), (5325,255), (5624,151), (5588,231), (7443,382), (7370,272), (7431,352), (26669,375), (716,305), (4732,257), (4731,289), (4111,369), (45897,153), (7371,176), (41282,286), (6079,161), (3254,311), (41278,512)] (by decide +kernel)
private theorem r45899 : OptReplay.Span certDb 45899 45900 :=
  OptReplay.advanceRup certDb 45899 [(44103,152), (4696,305), (6080,177), (41271,512)] (by decide +kernel)
private theorem r45900 : OptReplay.Span certDb 45900 45901 :=
  OptReplay.advanceRup certDb 45900 [(505,327), (804,249), (938,193), (43577,191), (33863,223), (40725,215), (43521,174), (40422,167), (7443,382), (5588,231), (3248,287), (3247,311), (7431,352), (45899,345), (14050,288), (714,305), (35212,257), (41271,176), (41282,152), (6080,512)] (by decide +kernel)
private theorem r45901 : OptReplay.Span certDb 45901 45902 :=
  OptReplay.advanceRup certDb 45901 [(938,193), (505,327), (45900,254), (760,231), (5325,175), (5323,199), (7431,352), (7391,296), (7409,320), (4721,512)] (by decide +kernel)
private theorem r45902 : OptReplay.Span certDb 45902 45903 :=
  OptReplay.advanceRup certDb 45902 [(760,231), (5325,175), (5323,199), (7431,352), (7391,296), (7409,320), (4721,512)] (by decide +kernel)
private theorem r45903 : OptReplay.Span certDb 45903 45904 :=
  OptReplay.advanceRup certDb 45903 [(45891,377), (5899,169), (5883,225), (5900,145), (5898,185), (937,201), (804,249), (938,193), (45896,303), (45901,335), (45898,278), (509,327), (45902,255), (7443,382), (23663,287), (3240,351), (40809,271), (7469,512)] (by decide +kernel)
private theorem r45904 : OptReplay.Span certDb 45904 45905 :=
  OptReplay.advanceRup certDb 45904 [(511,279), (25949,351), (38466,287), (26669,375), (26725,327), (40809,271), (45859,295), (7469,334), (38702,512)] (by decide +kernel)
private theorem r45905 : OptReplay.Span certDb 45905 45906 :=
  OptReplay.advanceRup certDb 45905 [(45891,377), (5899,169), (5883,225), (804,249), (938,193), (45903,318), (510,303), (45904,383), (7443,254), (45902,326), (588,351), (505,335), (37982,295), (23538,271), (7469,286), (18937,512)] (by decide +kernel)
private theorem r45906 : OptReplay.Span certDb 45906 45907 :=
  OptReplay.advanceRup certDb 45906 [(45891,377), (5899,169), (5883,225), (5898,185), (804,249), (938,193), (45880,239), (43577,191), (45905,313), (7405,318), (510,303), (45904,383), (7443,254), (14055,360), (760,231), (5325,175), (5323,199), (7431,352), (7391,296), (489,369), (37730,289), (19867,337), (7511,344), (36677,321), (7409,326), (588,351), (505,335), (37982,295), (23538,271), (7469,286), (18937,512)] (by decide +kernel)
private theorem r45907 : OptReplay.Span certDb 45907 45908 :=
  OptReplay.advanceRup certDb 45907 [(937,201), (545,265), (44873,257), (26478,305), (36677,345), (14028,152), (41271,176), (6080,512)] (by decide +kernel)
private theorem r45908 : OptReplay.Span certDb 45908 45909 :=
  OptReplay.advanceRup certDb 45908 [(504,327), (447,375), (804,249), (938,193), (45880,239), (43577,191), (33863,223), (40725,215), (511,279), (4184,295), (510,303), (4175,351), (4183,311), (4185,287), (45904,383), (25776,335), (7443,254), (41495,143), (5325,175), (5323,199), (7391,296), (7409,320), (45907,361), (45881,312), (34562,257), (33575,329), (40822,289), (621,345), (692,273), (4721,353), (34474,265), (41290,336), (7462,280), (26489,368), (39917,512)] (by decide +kernel)
private theorem r45909 : OptReplay.Span certDb 45909 45910 :=
  OptReplay.advanceRup certDb 45909 [(34562,257), (41290,336), (41281,280), (5050,512)] (by decide +kernel)
private theorem r45910 : OptReplay.Span certDb 45910 45911 :=
  OptReplay.advanceRup certDb 45910 [(7360,264), (41932,335), (447,375), (7469,350), (4176,295), (41268,352), (41297,296), (35379,337), (39277,512)] (by decide +kernel)
private theorem r45911 : OptReplay.Span certDb 45911 45912 :=
  OptReplay.advanceRup certDb 45911 [(19460,271), (43577,191), (7405,312), (504,327), (937,201), (938,193), (846,241), (33863,223), (40725,215), (41495,143), (760,231), (5325,175), (5326,159), (5323,199), (7409,320), (34562,257), (26477,305), (45909,278), (4197,263), (19459,302), (4249,311), (41299,128), (41271,176), (41590,137), (6079,161), (6080,153), (45910,286), (4195,512)] (by decide +kernel)
private theorem r45912 : OptReplay.Span certDb 45912 45913 :=
  OptReplay.advanceRup certDb 45912 [(804,249), (5898,185), (5900,145), (5899,169), (45891,377), (45906,358), (45908,319), (45911,255), (7443,382), (383,263), (37136,512)] (by decide +kernel)
private theorem r45913 : OptReplay.Span certDb 45913 45914 :=
  OptReplay.advanceRup certDb 45913 [(21481,311), (37136,383), (7443,248), (799,225), (5500,177), (808,129), (798,241), (7382,160), (41271,304), (7371,152), (41299,256), (8538,137), (25752,265), (7360,512)] (by decide +kernel)
private theorem r45914 : OptReplay.Span certDb 45914 45915 :=
  OptReplay.advanceRup certDb 45914 [(45913,262), (383,383), (4197,279), (35439,310), (7443,248), (7370,272), (799,225), (5500,177), (798,241), (5499,193), (7382,160), (7371,152), (8538,137), (7360,264), (5286,289), (44100,512)] (by decide +kernel)
private theorem r45915 : OptReplay.Span certDb 45915 45916 :=
  OptReplay.advanceRup certDb 45915 [(383,263), (37136,512)] (by decide +kernel)
private theorem r45916 : OptReplay.Span certDb 45916 45917 :=
  OptReplay.advanceRup certDb 45916 [(19460,271), (45915,383), (7443,248), (800,185), (5501,145), (7405,312), (45914,512)] (by decide +kernel)
private theorem r45917 : OptReplay.Span certDb 45917 45918 :=
  OptReplay.advanceRup certDb 45917 [(799,225), (5500,177), (798,241), (800,185), (5499,193), (5501,145), (7382,160), (7371,152), (7405,312), (8538,137), (25226,345), (7360,264), (14050,288), (3728,512)] (by decide +kernel)
private theorem r45918 : OptReplay.Span certDb 45918 45919 :=
  OptReplay.advanceRup certDb 45918 [(434,361), (7360,264), (14015,272), (3730,512)] (by decide +kernel)
private theorem r45919 : OptReplay.Span certDb 45919 45920 :=
  OptReplay.advanceRup certDb 45919 [(25226,345), (45918,136), (36417,193), (14050,288), (26706,272), (3625,369), (5059,337), (16730,512)] (by decide +kernel)
private theorem r45920 : OptReplay.Span certDb 45920 45921 :=
  OptReplay.advanceRup certDb 45920 [(25226,345), (45919,240), (853,137), (5719,193), (7360,264), (14050,288), (3728,512)] (by decide +kernel)
private theorem r45921 : OptReplay.Span certDb 45921 45922 :=
  OptReplay.advanceRup certDb 45921 [(45920,161), (40766,169), (7383,192), (40340,512)] (by decide +kernel)
private theorem r45922 : OptReplay.Span certDb 45922 45923 :=
  OptReplay.advanceRup certDb 45922 [(849,241), (39802,137), (45918,512)] (by decide +kernel)
private theorem r45923 : OptReplay.Span certDb 45923 45924 :=
  OptReplay.advanceRup certDb 45923 [(45921,153), (45922,177), (7371,144), (974,129), (5889,225), (7350,512)] (by decide +kernel)
private theorem r45924 : OptReplay.Span certDb 45924 45925 :=
  OptReplay.advanceRup certDb 45924 [(504,327), (19460,271), (45916,376), (45917,249), (45915,383), (447,375), (7405,312), (25226,345), (7427,350), (4174,343), (45923,512)] (by decide +kernel)
private theorem r45925 : OptReplay.Span certDb 45925 45926 :=
  OptReplay.advanceRup certDb 45925 [(25226,345), (14028,264), (7350,224), (3728,289), (5891,161), (7381,512)] (by decide +kernel)
private theorem r45926 : OptReplay.Span certDb 45926 45927 :=
  OptReplay.advanceRup certDb 45926 [(39271,129), (5713,241), (5907,201), (5910,177), (41932,335), (447,375), (25226,345), (45918,136), (7427,350), (4176,295), (4177,287), (45925,152), (8628,161), (5892,225), (7382,512)] (by decide +kernel)
private theorem r45927 : OptReplay.Span certDb 45927 45928 :=
  OptReplay.advanceRup certDb 45927 [(45915,383), (43813,257), (35131,361), (41299,262), (14055,302), (4192,512)] (by decide +kernel)
private theorem r45928 : OptReplay.Span certDb 45928 45929 :=
  OptReplay.advanceRup certDb 45928 [(5713,241), (5910,177), (5892,225), (8628,161), (7382,512)] (by decide +kernel)
private theorem r45929 : OptReplay.Span certDb 45929 45930 :=
  OptReplay.advanceRup certDb 45929 [(19460,271), (41932,335), (14028,344), (32449,257), (30923,305), (26664,281), (41299,262), (41287,278), (4197,512)] (by decide +kernel)
private theorem r45930 : OptReplay.Span certDb 45930 45931 :=
  OptReplay.advanceRup certDb 45930 [(19460,271), (45915,383), (504,327), (45912,217), (45880,239), (43577,191), (33863,223), (40725,215), (43521,174), (40422,167), (38605,143), (5624,151), (45916,376), (45917,249), (45924,184), (5910,177), (884,169), (5907,201), (885,145), (39271,129), (45926,313), (45927,265), (7360,136), (45928,153), (45929,286), (553,311), (4191,303), (41271,304), (14055,360), (36555,512)] (by decide +kernel)
private theorem r45931 : OptReplay.Span certDb 45931 45932 :=
  OptReplay.advanceRup certDb 45931 [(553,311), (4177,351), (41271,304), (7427,344), (31210,512)] (by decide +kernel)
private theorem r45932 : OptReplay.Span certDb 45932 45933 :=
  OptReplay.advanceRup certDb 45932 [(36677,361), (45579,273), (31210,305), (38819,353), (41268,512)] (by decide +kernel)
private theorem r45933 : OptReplay.Span certDb 45933 45934 :=
  OptReplay.advanceRup certDb 45933 [(504,327), (28492,257), (41299,262), (4197,279), (4192,303), (41290,336), (7391,296), (43454,512)] (by decide +kernel)
private theorem r45934 : OptReplay.Span certDb 45934 45935 :=
  OptReplay.advanceRup certDb 45934 [(41932,335), (504,327), (447,375), (800,249), (5910,177), (882,193), (884,169), (5907,201), (5713,241), (885,145), (39271,129), (7409,320), (45931,287), (7469,350), (4176,295), (45933,265), (7360,136), (45928,153), (7350,224), (7377,280), (14028,344), (5891,161), (45932,512)] (by decide +kernel)
private theorem r45935 : OptReplay.Span certDb 45935 45936 :=
  OptReplay.advanceRup certDb 45935 [(4187,311), (4192,263), (41271,304), (41299,256), (25752,512)] (by decide +kernel)
private theorem r45936 : OptReplay.Span certDb 45936 45937 :=
  OptReplay.advanceRup certDb 45936 [(19460,271), (878,225), (5499,249), (969,145), (5712,241), (5909,177), (970,129), (7382,160), (7350,152), (39429,169), (36417,137), (7360,264), (45935,303), (19459,279), (7391,296), (38845,305), (5281,281), (41281,512)] (by decide +kernel)
private theorem r45937 : OptReplay.Span certDb 45937 45938 :=
  OptReplay.advanceRup certDb 45937 [(34474,297), (34562,257), (504,327), (19459,279), (7391,168), (5926,145), (45909,304), (41290,336), (23737,512)] (by decide +kernel)
private theorem r45938 : OptReplay.Span certDb 45938 45939 :=
  OptReplay.advanceRup certDb 45938 [(4187,311), (34474,297), (45935,128), (41271,304), (34385,201), (23737,337), (14064,512)] (by decide +kernel)
private theorem r45939 : OptReplay.Span certDb 45939 45940 :=
  OptReplay.advanceRup certDb 45939 [(34562,257), (7383,160), (19460,271), (41932,335), (45937,302), (4192,263), (45938,176), (41299,128), (36878,512)] (by decide +kernel)
private theorem r45940 : OptReplay.Span certDb 45940 45941 :=
  OptReplay.advanceRup certDb 45940 [(504,327), (41271,310), (45909,278), (4188,512)] (by decide +kernel)
private theorem r45941 : OptReplay.Span certDb 45941 45942 :=
  OptReplay.advanceRup certDb 45941 [(504,327), (45912,217), (43577,191), (33863,223), (40725,215), (19460,271), (45930,254), (41495,143), (760,231), (5325,175), (5326,159), (5323,199), (45934,185), (7405,312), (45936,193), (7409,320), (34562,257), (45939,265), (7360,136), (887,145), (39802,177), (45940,304), (621,345), (38844,512)] (by decide +kernel)
private theorem r45942 : OptReplay.Span certDb 45942 45943 :=
  OptReplay.advanceRup certDb 45942 [(28574,337), (28468,257), (41290,144), (41299,128), (974,512)] (by decide +kernel)
private theorem r45943 : OptReplay.Span certDb 45943 45944 :=
  OptReplay.advanceRup certDb 45943 [(36878,177), (974,145), (808,249), (35992,225), (41271,304), (7443,376), (43956,512)] (by decide +kernel)
private theorem r45944 : OptReplay.Span certDb 45944 45945 :=
  OptReplay.advanceRup certDb 45944 [(43577,191), (33863,223), (45912,217), (45941,318), (4175,351), (7427,344), (4183,311), (511,279), (4186,263), (45915,383), (504,327), (447,375), (40725,215), (45942,321), (7409,198), (5621,151), (5323,255), (888,231), (45943,129), (41299,256), (32449,377), (7443,248), (34231,336), (5501,145), (662,273), (7370,512)] (by decide +kernel)
private theorem r45945 : OptReplay.Span certDb 45945 45946 :=
  OptReplay.advanceRup certDb 45945 [(45912,217), (43577,191), (33863,223), (40725,215), (447,375), (45915,383), (45941,318), (4186,263), (4184,295), (4175,351), (4183,311), (25776,335), (7427,344), (45944,192), (879,201), (5499,249), (5909,177), (970,129), (41271,304), (41299,256), (30923,377), (7443,254), (760,231), (5325,175), (5326,159), (40457,353), (40462,281), (13998,512)] (by decide +kernel)
private theorem r45946 : OptReplay.Span certDb 45946 45947 :=
  OptReplay.advanceRup certDb 45946 [(41271,304), (25752,265), (40457,334), (7360,270), (507,512)] (by decide +kernel)
private theorem r45947 : OptReplay.Span certDb 45947 45948 :=
  OptReplay.advanceRup certDb 45947 [(43577,191), (40725,215), (41495,143), (760,231), (5325,175), (7431,352), (34914,377), (45946,310), (45731,319), (44107,279), (18956,335), (7405,312), (45895,512)] (by decide +kernel)
private theorem r45948 : OptReplay.Span certDb 45948 45949 :=
  OptReplay.advanceRup certDb 45948 [(45880,239), (43577,191), (33863,223), (40725,215), (43521,174), (40422,167), (38605,143), (5624,151), (5588,231), (43773,377), (43813,265), (7443,382), (43759,512)] (by decide +kernel)
private theorem r45949 : OptReplay.Span certDb 45949 45950 :=
  OptReplay.advanceRup certDb 45949 [(43577,191), (755,279), (40745,335), (34704,319), (45895,313), (7405,512)] (by decide +kernel)
private theorem r45950 : OptReplay.Span certDb 45950 45951 :=
  OptReplay.advanceRup certDb 45950 [(45880,239), (40725,215), (45948,254), (41495,143), (760,231), (5325,175), (5323,199), (45947,262), (7431,352), (34914,377), (578,321), (45946,310), (45949,271), (7360,264), (38966,361), (738,297), (14073,334), (7391,302), (27535,512)] (by decide +kernel)
private theorem r45951 : OptReplay.Span certDb 45951 45952 :=
  OptReplay.advanceRup certDb 45951 [(27535,303), (4225,319), (4232,279), (7391,296), (7405,312), (38845,305), (5281,281), (41281,512)] (by decide +kernel)
private theorem r45952 : OptReplay.Span certDb 45952 45953 :=
  OptReplay.advanceRup certDb 45952 [(545,361), (40797,321), (14073,512)] (by decide +kernel)
private theorem r45953 : OptReplay.Span certDb 45953 45954 :=
  OptReplay.advanceRup certDb 45953 [(43577,191), (510,319), (7405,312), (45896,512)] (by decide +kernel)
private theorem r45954 : OptReplay.Span certDb 45954 45955 :=
  OptReplay.advanceRup certDb 45954 [(40797,321), (45952,334), (43360,305), (45951,311), (41271,512)] (by decide +kernel)
private theorem r45955 : OptReplay.Span certDb 45955 45956 :=
  OptReplay.advanceRup certDb 45955 [(760,231), (7431,352), (5323,199), (5326,159), (5325,175), (40725,215), (41495,143), (45880,239), (43577,191), (45953,303), (7391,296), (45954,265), (7360,270), (43846,310), (45949,512)] (by decide +kernel)
private theorem r45956 : OptReplay.Span certDb 45956 45957 :=
  OptReplay.advanceRup certDb 45956 [(7391,296), (443,313), (7405,318), (14055,382), (45904,512)] (by decide +kernel)
private theorem r45957 : OptReplay.Span certDb 45957 45958 :=
  OptReplay.advanceRup certDb 45957 [(45880,239), (43577,191), (760,231), (5325,175), (5323,199), (7431,352), (45955,376), (433,361), (45956,302), (510,319), (27535,335), (7405,312), (14073,320), (3673,512)] (by decide +kernel)
private theorem r45958 : OptReplay.Span certDb 45958 45959 :=
  OptReplay.advanceRup certDb 45958 [(43519,158), (40094,198), (43521,174), (5624,151), (45880,239), (43577,191), (33863,223), (34843,7), (35810,78), (36784,87), (41549,95), (39458,31), (19053,237), (1255,220), (1261,110), (5962,157), (5960,181), (23555,55), (8886,512)] (by decide +kernel)
private theorem r45959 : OptReplay.Span certDb 45959 45960 :=
  OptReplay.advanceRup certDb 45959 [(43521,174), (5588,231), (5624,151), (40725,215), (40422,167), (45880,239), (43577,191), (33863,223), (1234,22), (45958,39), (1240,164), (831,245), (902,181), (5969,205), (5961,221), (5434,253), (1255,94), (36034,87), (36059,111), (1261,236), (5838,189), (5846,141), (43520,512)] (by decide +kernel)
private theorem r45960 : OptReplay.Span certDb 45960 45961 :=
  OptReplay.advanceRup certDb 45960 [(43521,174), (5624,151), (43577,191), (40725,215), (36811,197), (45959,148), (5970,205), (5976,165), (5977,157), (963,181), (5836,237), (5435,253), (36954,188), (45872,512)] (by decide +kernel)
private theorem r45961 : OptReplay.Span certDb 45961 45962 :=
  OptReplay.advanceRup certDb 45961 [(34016,253), (5980,189), (7397,512)] (by decide +kernel)
private theorem r45962 : OptReplay.Span certDb 45962 45963 :=
  OptReplay.advanceRup certDb 45962 [(45961,205), (7396,180), (830,245), (5445,253), (7424,220), (36412,512)] (by decide +kernel)
private theorem r45963 : OptReplay.Span certDb 45963 45964 :=
  OptReplay.advanceRup certDb 45963 [(866,205), (5842,181), (7396,512)] (by decide +kernel)
private theorem r45964 : OptReplay.Span certDb 45964 45965 :=
  OptReplay.advanceRup certDb 45964 [(45963,237), (45962,164), (831,245), (902,181), (5990,189), (7396,204), (5964,221), (41537,95), (1255,512)] (by decide +kernel)
private theorem r45965 : OptReplay.Span certDb 45965 45966 :=
  OptReplay.advanceRup certDb 45965 [(43521,174), (5624,151), (45880,239), (43577,191), (33863,223), (40725,215), (45960,213), (1252,86), (45964,149), (1234,22), (35813,79), (36034,95), (35088,62), (44239,512)] (by decide +kernel)
private theorem r45966 : OptReplay.Span certDb 45966 45967 :=
  OptReplay.advanceRup certDb 45966 [(45538,119), (36034,95), (35088,62), (44231,512)] (by decide +kernel)
private theorem r45967 : OptReplay.Span certDb 45967 45968 :=
  OptReplay.advanceRup certDb 45967 [(43577,191), (33863,223), (40725,215), (1252,86), (43521,174), (5588,231), (45965,229), (1258,102), (45966,23), (38423,14), (40688,95), (1255,220), (5624,151), (1234,148), (40422,167), (45880,239), (38858,253), (44752,79), (37313,111), (37432,181), (1261,236), (7396,204), (5854,512)] (by decide +kernel)
private theorem r45968 : OptReplay.Span certDb 45968 45969 :=
  OptReplay.advanceRup certDb 45968 [(43521,174), (5588,231), (45965,229), (1258,102), (43577,191), (40725,215), (1252,86), (20463,7), (37949,31), (34439,71), (45966,23), (38423,14), (40688,95), (45967,63), (7300,38), (39655,512)] (by decide +kernel)
private theorem r45969 : OptReplay.Span certDb 45969 45970 :=
  OptReplay.advanceRup certDb 45969 [(1255,220), (926,205), (927,197), (35760,149), (7413,236), (1234,22), (5849,189), (1246,62), (41797,119), (44231,512)] (by decide +kernel)
private theorem r45970 : OptReplay.Span certDb 45970 45971 :=
  OptReplay.advanceRup certDb 45970 [(832,245), (935,141), (44853,512)] (by decide +kernel)
private theorem r45971 : OptReplay.Span certDb 45971 45972 :=
  OptReplay.advanceRup certDb 45971 [(45711,421), (3036,437), (37478,485), (40162,429), (7400,432), (7430,480), (7390,424), (34740,448), (38689,512)] (by decide +kernel)
private theorem r45972 : OptReplay.Span certDb 45972 45973 :=
  OptReplay.advanceRup certDb 45972 [(7350,152), (36417,137), (45971,405), (7369,400), (45457,441), (7404,444), (39810,500), (44781,429), (45460,437), (7390,424), (7400,432), (3149,449), (34740,512)] (by decide +kernel)
private theorem r45973 : OptReplay.Span certDb 45973 45974 :=
  OptReplay.advanceRup certDb 45973 [(7350,152), (36417,137), (45972,393), (7359,396), (38374,485), (43546,429), (40161,405), (3037,437), (38382,509), (7430,480), (7369,400), (7400,432), (7442,504), (1690,512)] (by decide +kernel)
private theorem r45974 : OptReplay.Span certDb 45974 45975 :=
  OptReplay.advanceRup certDb 45974 [(39771,445), (43546,429), (43561,477), (7404,440), (7390,424), (7426,472), (37477,512)] (by decide +kernel)
private theorem r45975 : OptReplay.Span certDb 45975 45976 :=
  OptReplay.advanceRup certDb 45975 [(7350,152), (36417,137), (45973,389), (7346,384), (45974,397), (7359,392), (39767,441), (358,425), (27380,401), (7404,444), (7390,428), (7369,404), (325,421), (24192,509), (23369,512)] (by decide +kernel)
private theorem r45976 : OptReplay.Span certDb 45976 45977 :=
  OptReplay.advanceRup certDb 45976 [(39767,441), (41718,512)] (by decide +kernel)
private theorem r45977 : OptReplay.Span certDb 45977 45978 :=
  OptReplay.advanceRup certDb 45977 [(7415,456), (45976,393), (7359,396), (39771,445), (7404,440), (45454,405), (7369,400), (19094,496), (2152,425), (39764,452), (7390,428), (41730,512)] (by decide +kernel)
private theorem r45978 : OptReplay.Span certDb 45978 45979 :=
  OptReplay.advanceRup certDb 45978 [(1258,102), (45969,94), (7350,152), (36417,137), (41797,119), (1114,111), (35024,127), (1261,236), (36035,205), (44856,253), (39628,156), (44817,149), (35051,133), (45970,221), (16486,244), (5689,189), (837,181), (839,141), (45975,461), (7415,456), (45977,385), (7346,388), (44830,429), (36510,405), (7390,424), (7369,400), (295,433), (3083,441), (7400,436), (7404,444), (45458,393), (3162,397), (7359,512)] (by decide +kernel)
private theorem r45979 : OptReplay.Span certDb 45979 45980 :=
  OptReplay.advanceRup certDb 45979 [(44830,429), (36510,405), (7390,424), (7369,400), (3073,449), (295,433), (2143,497), (7400,436), (7438,500), (1415,509), (18977,453), (39207,397), (7442,504), (7359,392), (38880,512)] (by decide +kernel)
private theorem r45980 : OptReplay.Span certDb 45980 45981 :=
  OptReplay.advanceRup certDb 45980 [(7390,424), (35701,505), (23296,496), (34897,481), (295,433), (7442,508), (7430,484), (7400,436), (35383,493), (41593,512)] (by decide +kernel)
private theorem r45981 : OptReplay.Span certDb 45981 45982 :=
  OptReplay.advanceRup certDb 45981 [(45980,428), (37763,437), (28004,509), (7400,432), (7442,504), (39227,512)] (by decide +kernel)
private theorem r45982 : OptReplay.Span certDb 45982 45983 :=
  OptReplay.advanceRup certDb 45982 [(7415,456), (45979,389), (7346,384), (45976,393), (7359,396), (45981,512)] (by decide +kernel)
private theorem r45983 : OptReplay.Span certDb 45983 45984 :=
  OptReplay.advanceRup certDb 45983 [(44160,481), (26702,512)] (by decide +kernel)
private theorem r45984 : OptReplay.Span certDb 45984 45985 :=
  OptReplay.advanceRup certDb 45984 [(39771,445), (43546,429), (43561,477), (40161,405), (43562,493), (7390,424), (7426,472), (7369,400), (7563,508), (45983,512)] (by decide +kernel)
private theorem r45985 : OptReplay.Span certDb 45985 45986 :=
  OptReplay.advanceRup certDb 45985 [(45984,397), (7359,392), (358,425), (27380,401), (45976,457), (34670,497), (7390,428), (7369,404), (7438,500), (1949,512)] (by decide +kernel)
private theorem r45986 : OptReplay.Span certDb 45986 45987 :=
  OptReplay.advanceRup certDb 45986 [(28038,509), (260,469), (18629,444), (25292,477), (44781,501), (7572,512)] (by decide +kernel)
private theorem r45987 : OptReplay.Span certDb 45987 45988 :=
  OptReplay.advanceRup certDb 45987 [(7438,496), (37934,509), (7442,504), (32768,405), (1637,401), (7369,512)] (by decide +kernel)
private theorem r45988 : OptReplay.Span certDb 45988 45989 :=
  OptReplay.advanceRup certDb 45988 [(7369,404), (7527,448), (41778,469), (42776,493), (44724,512)] (by decide +kernel)
private theorem r45989 : OptReplay.Span certDb 45989 45990 :=
  OptReplay.advanceRup certDb 45989 [(45986,429), (45987,500), (7442,504), (32717,444), (34723,465), (45988,400), (1752,393), (7359,396), (3162,437), (38374,485), (7400,432), (7430,480), (1690,512)] (by decide +kernel)
private theorem r45990 : OptReplay.Span certDb 45990 45991 :=
  OptReplay.advanceRup certDb 45990 [(45982,460), (45985,385), (7346,388), (45986,429), (7390,424), (45987,500), (45989,508), (20,477), (35093,493), (38382,397), (42928,453), (1401,437), (7426,472), (7359,392), (44722,449), (7400,432), (36799,512)] (by decide +kernel)
private theorem r45991 : OptReplay.Span certDb 45991 45992 :=
  OptReplay.advanceRup certDb 45991 [(40725,215), (40422,167), (43521,174), (5588,231), (45965,229), (1258,102), (43577,191), (33863,223), (5624,151), (45968,212), (45969,94), (41374,39), (1240,164), (43519,158), (7350,152), (7382,160), (36417,137), (39429,169), (45880,239), (36034,87), (45978,63), (1246,188), (42465,205), (40582,197), (933,221), (5461,253), (5689,245), (1005,181), (6129,149), (7413,236), (39628,156), (41773,133), (8612,141), (45990,512)] (by decide +kernel)
private theorem r45992 : OptReplay.Span certDb 45992 45993 :=
  OptReplay.advanceRup certDb 45992 [(43521,174), (5588,231), (5624,151), (40725,215), (40422,167), (45880,239), (43577,191), (33863,223), (45965,229), (1258,102), (45968,212), (45969,94), (41374,39), (1240,164), (45991,23), (1234,148), (39615,31), (40008,127), (24062,119), (43650,141), (836,245), (45556,15), (8883,512)] (by decide +kernel)
private theorem r45993 : OptReplay.Span certDb 45993 45994 :=
  OptReplay.advanceRup certDb 45993 [(1008,189), (42167,205), (17266,221), (32860,512)] (by decide +kernel)
private theorem r45994 : OptReplay.Span certDb 45994 45995 :=
  OptReplay.advanceRup certDb 45994 [(45993,165), (7386,180), (979,205), (1019,157), (40354,512)] (by decide +kernel)
private theorem r45995 : OptReplay.Span certDb 45995 45996 :=
  OptReplay.advanceRup certDb 45995 [(45994,149), (7365,236), (869,205), (873,189), (40343,156), (1246,62), (5858,221), (44853,95), (1255,512)] (by decide +kernel)
private theorem r45996 : OptReplay.Span certDb 45996 45997 :=
  OptReplay.advanceRup certDb 45996 [(1258,102), (45994,149), (1234,22), (45995,140), (1025,165), (875,237), (1240,38), (1261,110), (37699,512)] (by decide +kernel)
private theorem r45997 : OptReplay.Span certDb 45997 45998 :=
  OptReplay.advanceRup certDb 45997 [(43577,191), (33863,223), (45880,239), (43519,158), (40725,215), (40422,167), (43521,174), (5624,151), (5588,231), (45996,228), (1025,165), (981,205), (1240,38), (36947,87), (45958,213), (1252,512)] (by decide +kernel)
private theorem r45998 : OptReplay.Span certDb 45998 45999 :=
  OptReplay.advanceRup certDb 45998 [(43577,191), (33863,223), (45880,239), (43519,158), (40725,215), (40422,167), (43521,174), (5624,151), (5588,231), (45996,228), (1234,22), (45997,141), (7365,236), (867,197), (5835,213), (40610,181), (39812,512)] (by decide +kernel)
private theorem r45999 : OptReplay.Span certDb 45999 46000 :=
  OptReplay.advanceRup certDb 45999 [(1252,86), (45538,119), (36784,39), (35088,62), (36034,95), (42046,512)] (by decide +kernel)
private theorem r46000 : OptReplay.Span certDb 46000 46001 :=
  OptReplay.advanceRup certDb 46000 [(45998,148), (43577,191), (33863,223), (45880,239), (43519,158), (40725,215), (40422,167), (43521,174), (5624,151), (5588,231), (45996,228), (45999,212), (6130,165), (45958,39), (1240,512)] (by decide +kernel)
private theorem r46001 : OptReplay.Span certDb 46001 46002 :=
  OptReplay.advanceRup certDb 46001 [(34380,189), (5867,237), (41429,78), (1246,62), (1261,110), (45839,512)] (by decide +kernel)
private theorem r46002 : OptReplay.Span certDb 46002 46003 :=
  OptReplay.advanceRup certDb 46002 [(37117,95), (43521,174), (5624,151), (40725,215), (40422,167), (45880,239), (43577,191), (33863,223), (45839,79), (6480,119), (37432,181), (43539,157), (8883,14), (35775,31), (34737,55), (8886,512)] (by decide +kernel)
private theorem r46003 : OptReplay.Span certDb 46003 46004 :=
  OptReplay.advanceRup certDb 46003 [(40725,215), (43577,191), (45880,239), (45998,148), (33863,223), (43519,158), (40422,167), (43521,174), (5624,151), (5588,231), (45996,228), (43566,220), (46001,213), (1252,86), (46000,23), (40094,198), (37117,95), (46002,111), (1261,236), (19180,38), (40610,181), (5844,157), (45685,7), (38623,55), (45684,31), (8886,512)] (by decide +kernel)
private theorem r46004 : OptReplay.Span certDb 46004 46005 :=
  OptReplay.advanceRup certDb 46004 [(38382,397), (37934,500), (1401,437), (19,485), (7359,392), (7400,432), (42620,417), (34740,448), (33818,504), (14045,496), (41427,512)] (by decide +kernel)
private theorem r46005 : OptReplay.Span certDb 46005 46006 :=
  OptReplay.advanceRup certDb 46005 [(36417,137), (7359,392), (42620,417), (40763,457), (1638,497), (1751,409), (40736,476), (23832,437), (23834,493), (2735,469), (19786,485), (14045,512)] (by decide +kernel)
private theorem r46006 : OptReplay.Span certDb 46006 46007 :=
  OptReplay.advanceRup certDb 46006 [(59,489), (67,441), (36417,137), (46004,509), (32717,444), (46005,396), (43561,477), (40161,405), (43562,493), (290,413), (3162,437), (38374,485), (21492,453), (38494,469), (40549,491), (40544,459), (7400,432), (36387,115), (7520,362), (22389,507), (295,457), (345,417), (7342,370), (475,355), (7508,330), (24310,392), (45206,282), (4401,512)] (by decide +kernel)
private theorem r46007 : OptReplay.Span certDb 46007 46008 :=
  OptReplay.advanceRup certDb 46007 [(7438,496), (23507,469), (7572,476), (1638,393), (43561,397), (7359,512)] (by decide +kernel)
private theorem r46008 : OptReplay.Span certDb 46008 46009 :=
  OptReplay.advanceRup certDb 46008 [(7382,160), (36417,137), (46004,509), (7442,504), (46007,500), (46006,428), (43546,397), (37379,437), (18629,444), (1904,485), (7359,392), (42620,417), (1638,497), (14045,512)] (by decide +kernel)
private theorem r46009 : OptReplay.Span certDb 46009 46010 :=
  OptReplay.advanceRup certDb 46009 [(1622,497), (40763,393), (7438,500), (7359,396), (36499,512)] (by decide +kernel)
private theorem r46010 : OptReplay.Span certDb 46010 46011 :=
  OptReplay.advanceRup certDb 46010 [(7382,160), (36417,137), (46008,461), (7415,456), (295,433), (7400,436), (46009,505), (7442,508), (37934,500), (1415,512)] (by decide +kernel)
private theorem r46011 : OptReplay.Span certDb 46011 46012 :=
  OptReplay.advanceRup certDb 46011 [(35,413), (38361,477), (38382,397), (7543,512)] (by decide +kernel)
private theorem r46012 : OptReplay.Span certDb 46012 46013 :=
  OptReplay.advanceRup certDb 46012 [(46011,509), (44830,429), (36510,405), (45723,451), (45711,421), (7359,392), (1624,497), (163,489), (40738,409), (7438,500), (31284,445), (41729,492), (14030,432), (85,485), (40406,413), (1873,469), (45549,459), (3087,417), (7548,436), (7543,476), (45542,115), (1248,74), (22764,491), (7342,370), (45550,59), (7567,482), (7520,362), (38969,291), (42083,419), (7478,512)] (by decide +kernel)
private theorem r46013 : OptReplay.Span certDb 46013 46014 :=
  OptReplay.advanceRup certDb 46013 [(45459,445), (41723,493), (41729,512)] (by decide +kernel)
private theorem r46014 : OptReplay.Span certDb 46014 46015 :=
  OptReplay.advanceRup certDb 46014 [(46012,396), (46013,512)] (by decide +kernel)
private theorem r46015 : OptReplay.Span certDb 46015 46016 :=
  OptReplay.advanceRup certDb 46015 [(7415,456), (46011,509), (7442,504), (46014,512)] (by decide +kernel)
private theorem r46016 : OptReplay.Span certDb 46016 46017 :=
  OptReplay.advanceRup certDb 46016 [(45723,451), (45711,421), (43546,429), (43561,477), (40161,405), (43562,493), (290,413), (38374,485), (3037,437), (21492,453), (41729,444), (7400,432), (7554,500), (40549,491), (40544,459), (296,409), (34694,489), (38494,469), (7567,482), (7520,362), (36387,115), (40574,411), (7342,370), (7476,282), (3977,323), (38969,291), (4025,347), (44588,315), (7482,512)] (by decide +kernel)
private theorem r46017 : OptReplay.Span certDb 46017 46018 :=
  OptReplay.advanceRup certDb 46017 [(3977,323), (38969,291), (475,355), (7319,66), (7478,418), (7336,98), (17714,512)] (by decide +kernel)
private theorem r46018 : OptReplay.Span certDb 46018 46019 :=
  OptReplay.advanceRup certDb 46018 [(1242,42), (7488,298), (4062,307), (41978,355), (13967,34), (7336,98), (35316,91), (23571,512)] (by decide +kernel)
private theorem r46019 : OptReplay.Span certDb 46019 46020 :=
  OptReplay.advanceRup certDb 46019 [(27415,467), (28426,419), (45077,474), (38531,90), (41450,34), (38532,42), (35316,512)] (by decide +kernel)
private theorem r46020 : OptReplay.Span certDb 46020 46021 :=
  OptReplay.advanceRup certDb 46020 [(37377,405), (31982,469), (46017,363), (7520,490), (46019,427), (1242,42), (7488,298), (46018,114), (25944,83), (41978,355), (31300,75), (25661,403), (24895,443), (1251,466), (7336,98), (20282,18), (25092,512)] (by decide +kernel)
private theorem r46021 : OptReplay.Span certDb 46021 46022 :=
  OptReplay.advanceRup certDb 46021 [(163,489), (45723,451), (45711,421), (7400,432), (3087,417), (14045,484), (31982,469), (1908,429), (46020,371), (7522,498), (7342,114), (22634,474), (27373,459), (103,467), (24194,512)] (by decide +kernel)
private theorem r46022 : OptReplay.Span certDb 46022 46023 :=
  OptReplay.advanceRup certDb 46022 [(22389,507), (32612,355), (21388,512)] (by decide +kernel)
private theorem r46023 : OptReplay.Span certDb 46023 46024 :=
  OptReplay.advanceRup certDb 46023 [(40738,409), (163,489), (45723,451), (45711,421), (46021,436), (321,429), (180,485), (3036,405), (18977,453), (93,469), (44732,75), (7324,330), (38519,323), (7319,66), (17712,59), (7315,314), (36522,370), (22772,283), (46022,458), (38386,403), (27373,115), (21381,466), (46018,426), (27415,512)] (by decide +kernel)
private theorem r46024 : OptReplay.Span certDb 46024 46025 :=
  OptReplay.advanceRup certDb 46024 [(181,485), (288,437), (14045,416), (7400,432), (3087,512)] (by decide +kernel)
private theorem r46025 : OptReplay.Span certDb 46025 46026 :=
  OptReplay.advanceRup certDb 46025 [(46023,476), (23832,437), (2735,469), (1924,429), (19786,485), (7400,432), (14045,416), (3087,512)] (by decide +kernel)
private theorem r46026 : OptReplay.Span certDb 46026 46027 :=
  OptReplay.advanceRup certDb 46026 [(46025,492), (2264,485), (1880,437), (14045,416), (7400,432), (3087,512)] (by decide +kernel)
private theorem r46027 : OptReplay.Span certDb 46027 46028 :=
  OptReplay.advanceRup certDb 46027 [(46026,445), (23079,493), (41729,512)] (by decide +kernel)
private theorem r46028 : OptReplay.Span certDb 46028 46029 :=
  OptReplay.advanceRup certDb 46028 [(21378,258), (46016,397), (7359,392), (1712,465), (1682,481), (1624,497), (7438,500), (46024,413), (46027,512)] (by decide +kernel)
private theorem r46029 : OptReplay.Span certDb 46029 46030 :=
  OptReplay.advanceRup certDb 46029 [(46028,508), (38382,397), (37934,500), (44148,405), (24313,437), (19,485), (7359,392), (7400,432), (1624,497), (3087,417), (14045,512)] (by decide +kernel)
private theorem r46030 : OptReplay.Span certDb 46030 46031 :=
  OptReplay.advanceRup certDb 46030 [(45711,421), (21449,477), (38382,397), (44148,405), (24313,437), (19,485), (14016,408), (1753,417), (1642,497), (14045,512)] (by decide +kernel)
private theorem r46031 : OptReplay.Span certDb 46031 46032 :=
  OptReplay.advanceRup certDb 46031 [(14045,416), (1753,409), (40736,476), (1924,429), (1927,405), (38501,453), (34369,444), (22329,493), (37861,91), (23544,67), (24534,59), (24634,34), (44776,19), (7319,322), (7286,274), (690,512)] (by decide +kernel)
private theorem r46032 : OptReplay.Span certDb 46032 46033 :=
  OptReplay.advanceRup certDb 46032 [(649,339), (690,275), (569,355), (527,363), (44646,347), (31839,314), (32916,370), (40831,490), (7516,474), (40835,458), (31772,512)] (by decide +kernel)
private theorem r46033 : OptReplay.Span certDb 46033 46034 :=
  OptReplay.advanceRup certDb 46033 [(24641,35), (1123,107), (1239,418), (1260,490), (17715,483), (28426,427), (1257,98), (46018,114), (6618,512)] (by decide +kernel)
private theorem r46034 : OptReplay.Span certDb 46034 46035 :=
  OptReplay.advanceRup certDb 46034 [(36417,137), (46030,509), (45723,451), (45711,421), (21378,258), (46031,436), (37379,429), (3036,405), (23832,477), (18977,453), (288,413), (93,469), (32717,444), (32654,493), (14016,408), (44732,75), (369,401), (248,473), (60,481), (38863,448), (1659,489), (1723,465), (7324,330), (23255,432), (46032,323), (7319,66), (17712,59), (7315,314), (36522,370), (46033,19), (1233,402), (7286,274), (38386,459), (3604,379), (5165,299), (23238,339), (26734,512)] (by decide +kernel)
private theorem r46035 : OptReplay.Span certDb 46035 46036 :=
  OptReplay.advanceRup certDb 46035 [(36417,137), (46030,509), (45723,451), (45711,421), (21378,258), (46034,484), (180,437), (181,413), (1908,429), (37495,444), (45717,469), (1891,477), (85,493), (7400,432), (14016,408), (2971,465), (35094,489), (1753,417), (46020,371), (7522,498), (7342,114), (22634,474), (27373,459), (24194,466), (103,512)] (by decide +kernel)
private theorem r46036 : OptReplay.Span certDb 46036 46037 :=
  OptReplay.advanceRup certDb 46036 [(23832,437), (1924,429), (1927,405), (38501,453), (34369,444), (22329,493), (37861,91), (23544,67), (24534,59), (45754,19), (7319,322), (7286,274), (690,512)] (by decide +kernel)
private theorem r46037 : OptReplay.Span certDb 46037 46038 :=
  OptReplay.advanceRup certDb 46037 [(41729,444), (45723,451), (40736,396), (290,413), (40549,491), (40544,459), (1260,106), (7567,482), (40574,411), (1236,26), (7476,282), (18505,99), (573,355), (7336,512)] (by decide +kernel)
private theorem r46038 : OptReplay.Span certDb 46038 46039 :=
  OptReplay.advanceRup certDb 46038 [(1753,417), (1642,497), (46035,396), (14045,484), (38374,512)] (by decide +kernel)
private theorem r46039 : OptReplay.Span certDb 46039 46040 :=
  OptReplay.advanceRup certDb 46039 [(40736,396), (43546,429), (43562,493), (46037,512)] (by decide +kernel)
private theorem r46040 : OptReplay.Span certDb 46040 46041 :=
  OptReplay.advanceRup certDb 46040 [(1642,497), (46038,436), (46035,396), (3037,512)] (by decide +kernel)
private theorem r46041 : OptReplay.Span certDb 46041 46042 :=
  OptReplay.advanceRup certDb 46041 [(21378,258), (36417,137), (46036,477), (46039,408), (46040,393), (7359,396), (7526,416), (3037,437), (31174,464), (1736,449), (7400,432), (24844,512)] (by decide +kernel)
private theorem r46042 : OptReplay.Span certDb 46042 46043 :=
  OptReplay.advanceRup certDb 46042 [(22389,507), (7508,330), (34849,379), (45495,283), (46022,371), (21388,354), (24101,346), (17734,298), (4656,512)] (by decide +kernel)
private theorem r46043 : OptReplay.Span certDb 46043 46044 :=
  OptReplay.advanceRup certDb 46043 [(45711,421), (21378,258), (7382,160), (36417,137), (46029,457), (46041,501), (7438,496), (37934,509), (39810,445), (23507,469), (54,481), (56,465), (37932,405), (18629,429), (37495,485), (36431,413), (7572,476), (7558,432), (1634,409), (46042,458), (22438,443), (37535,427), (1245,58), (1242,42), (31660,123), (22347,11), (21322,82), (23629,512)] (by decide +kernel)
private theorem r46044 : OptReplay.Span certDb 46044 46045 :=
  OptReplay.advanceRup certDb 46044 [(7350,152), (7382,160), (36417,137), (21378,258), (7346,388), (45723,451), (46010,425), (46015,460), (46043,505), (7442,508), (42714,378), (38382,397), (37934,500), (44148,405), (21284,499), (24313,437), (7359,392), (7400,432), (33818,449), (32255,497), (7502,322), (7522,370), (3489,512)] (by decide +kernel)
private theorem r46045 : OptReplay.Span certDb 46045 46046 :=
  OptReplay.advanceRup certDb 46045 [(24397,409), (35701,425), (66,465), (7400,436), (7558,456), (41582,397), (33731,449), (7359,392), (28493,512)] (by decide +kernel)
private theorem r46046 : OptReplay.Span certDb 46046 46047 :=
  OptReplay.advanceRup certDb 46046 [(23832,437), (34369,444), (1891,485), (14045,512)] (by decide +kernel)
private theorem r46047 : OptReplay.Span certDb 46047 46048 :=
  OptReplay.advanceRup certDb 46047 [(24397,409), (46045,432), (1748,401), (39227,457), (1635,497), (27460,417), (7438,500), (46046,477), (14016,396), (38374,485), (3037,437), (14045,512)] (by decide +kernel)
private theorem r46048 : OptReplay.Span certDb 46048 46049 :=
  OptReplay.advanceRup certDb 46048 [(45711,421), (7382,160), (36417,137), (46047,505), (7442,508), (21449,477), (38382,397), (44148,405), (24313,437), (7359,392), (7400,432), (371,409), (32260,457), (40736,512)] (by decide +kernel)
private theorem r46049 : OptReplay.Span certDb 46049 46050 :=
  OptReplay.advanceRup certDb 46049 [(7382,160), (36417,137), (46048,461), (7415,456), (46011,509), (46013,397), (7442,504), (7359,392), (33731,449), (28493,512)] (by decide +kernel)
private theorem r46050 : OptReplay.Span certDb 46050 46051 :=
  OptReplay.advanceRup certDb 46050 [(7415,456), (24397,409), (33731,449), (39227,433), (34995,489), (28493,393), (7400,436), (14071,484), (7359,396), (2581,405), (31181,413), (37763,429), (2267,493), (13993,416), (43724,477), (41570,473), (16664,512)] (by decide +kernel)
private theorem r46051 : OptReplay.Span certDb 46051 46052 :=
  OptReplay.advanceRup certDb 46051 [(7415,456), (13993,416), (41570,473), (16664,408), (23297,496), (2144,512)] (by decide +kernel)
private theorem r46052 : OptReplay.Span certDb 46052 46053 :=
  OptReplay.advanceRup certDb 46052 [(46050,505), (7415,456), (40127,405), (31434,413), (28004,429), (40558,477), (46051,392), (371,409), (32260,433), (34004,449), (163,489), (14030,444), (7400,436), (14071,484), (1462,453), (40733,512)] (by decide +kernel)
private theorem r46053 : OptReplay.Span certDb 46053 46054 :=
  OptReplay.advanceRup certDb 46053 [(7415,456), (46050,505), (7442,508), (46052,397), (7359,392), (362,417), (32260,433), (34004,449), (163,489), (36066,496), (7400,436), (14071,484), (2124,465), (27583,413), (41592,429), (19,501), (20469,477), (14079,512)] (by decide +kernel)
private theorem r46054 : OptReplay.Span certDb 46054 46055 :=
  OptReplay.advanceRup certDb 46054 [(362,417), (32260,433), (36066,496), (7400,436), (46045,505), (2124,465), (23455,508), (39225,477), (1401,501), (14079,512)] (by decide +kernel)
private theorem r46055 : OptReplay.Span certDb 46055 46056 :=
  OptReplay.advanceRup certDb 46055 [(46054,393), (7359,396), (43546,429), (13993,416), (3088,433), (7400,436), (41582,408), (23297,496), (2144,512)] (by decide +kernel)
private theorem r46056 : OptReplay.Span certDb 46056 46057 :=
  OptReplay.advanceRup certDb 46056 [(290,413), (43546,429), (40161,405), (43561,477), (34599,401), (33529,449), (27460,505), (7442,508), (1461,485), (44827,469), (45487,445), (7533,452), (7548,436), (25905,501), (7438,496), (14079,464), (39032,488), (34461,512)] (by decide +kernel)
private theorem r46057 : OptReplay.Span certDb 46057 46058 :=
  OptReplay.advanceRup certDb 46057 [(43546,429), (43561,477), (40161,405), (46056,417), (13993,392), (34670,497), (7438,500), (1901,485), (24905,452), (14045,436), (25905,512)] (by decide +kernel)
private theorem r46058 : OptReplay.Span certDb 46058 46059 :=
  OptReplay.advanceRup certDb 46058 [(7350,152), (7382,160), (36417,137), (39429,169), (46049,389), (46053,460), (46055,457), (46057,397), (7359,392), (371,409), (34670,497), (40736,476), (7438,500), (34369,444), (27224,469), (26505,512)] (by decide +kernel)
private theorem r46059 : OptReplay.Span certDb 46059 46060 :=
  OptReplay.advanceRup certDb 46059 [(36417,137), (21378,258), (46036,477), (14016,408), (180,485), (1415,509), (7442,504), (46034,424), (1751,512)] (by decide +kernel)
private theorem r46060 : OptReplay.Span certDb 46060 46061 :=
  OptReplay.advanceRup certDb 46060 [(36870,506), (19984,467), (38362,427), (1251,82), (40608,512)] (by decide +kernel)
private theorem r46061 : OptReplay.Span certDb 46061 46062 :=
  OptReplay.advanceRup certDb 46061 [(7508,330), (36522,315), (24082,339), (24966,299), (45509,512)] (by decide +kernel)
private theorem r46062 : OptReplay.Span certDb 46062 46063 :=
  OptReplay.advanceRup certDb 46062 [(502,369), (7522,498), (46061,458), (46060,512)] (by decide +kernel)
private theorem r46063 : OptReplay.Span certDb 46063 46064 :=
  OptReplay.advanceRup certDb 46063 [(45723,451), (45711,421), (21378,258), (45235,305), (7382,160), (36417,137), (7438,500), (46036,477), (14016,408), (46059,437), (7400,432), (32145,504), (2971,465), (35094,489), (46030,509), (1753,417), (1751,425), (46031,484), (37377,405), (181,413), (1908,429), (85,493), (31982,469), (46062,370), (7548,444), (46020,512)] (by decide +kernel)
private theorem r46064 : OptReplay.Span certDb 46064 46065 :=
  OptReplay.advanceRup certDb 46064 [(45711,421), (1638,425), (54,481), (56,465), (1642,409), (46042,458), (40736,476), (38361,509), (46036,501), (39810,445), (23507,469), (18629,429), (37535,427), (22473,75), (1242,42), (7488,298), (7324,330), (22347,11), (528,363), (28555,267), (7278,512)] (by decide +kernel)
private theorem r46065 : OptReplay.Span certDb 46065 46066 :=
  OptReplay.advanceRup certDb 46065 [(45711,421), (21378,258), (45235,305), (7382,160), (36417,137), (7359,392), (46063,496), (46064,505), (7442,508), (42714,378), (16942,507), (21449,477), (44148,405), (24313,437), (34781,283), (24480,355), (14016,408), (7400,432), (24042,449), (27310,512)] (by decide +kernel)
private theorem r46066 : OptReplay.Span certDb 46066 46067 :=
  OptReplay.advanceRup certDb 46066 [(45711,421), (21378,258), (7382,160), (46065,396), (43561,477), (38374,485), (3037,437), (38382,509), (7400,432), (7554,500), (7442,504), (46039,408), (1634,497), (346,401), (1662,489), (14045,416), (7538,392), (1753,512)] (by decide +kernel)
private theorem r46067 : OptReplay.Span certDb 46067 46068 :=
  OptReplay.advanceRup certDb 46067 [(38374,485), (3037,437), (7400,432), (14045,416), (3087,512)] (by decide +kernel)
private theorem r46068 : OptReplay.Span certDb 46068 46069 :=
  OptReplay.advanceRup certDb 46068 [(7336,98), (21388,282), (751,267), (22772,315), (7278,10), (7315,58), (44217,115), (41855,82), (41936,27), (25150,19), (38742,512)] (by decide +kernel)
private theorem r46069 : OptReplay.Span certDb 46069 46070 :=
  OptReplay.advanceRup certDb 46069 [(46067,397), (46024,413), (40738,409), (163,489), (45723,451), (45711,421), (7400,432), (3087,417), (14045,484), (37377,405), (1908,429), (37495,444), (45717,469), (85,493), (46020,371), (7522,498), (46060,459), (22389,507), (46068,354), (569,323), (572,291), (7319,66), (7478,418), (35353,427), (38358,475), (17714,99), (1242,42), (1254,90), (22634,115), (19818,74), (28816,512)] (by decide +kernel)
private theorem r46070 : OptReplay.Span certDb 46070 46071 :=
  OptReplay.advanceRup certDb 46070 [(46067,397), (46024,413), (40738,409), (163,489), (45711,421), (46069,436), (37379,429), (180,485), (3036,405), (18977,453), (93,469), (32654,493), (32717,444), (44732,75), (7324,330), (38519,323), (7319,66), (17712,59), (7315,314), (36522,370), (22772,283), (46033,19), (46022,458), (1233,402), (38386,512)] (by decide +kernel)
private theorem r46071 : OptReplay.Span certDb 46071 46072 :=
  OptReplay.advanceRup certDb 46071 [(46070,508), (44148,405), (24313,437), (19,485), (7400,432), (14045,416), (3087,512)] (by decide +kernel)
private theorem r46072 : OptReplay.Span certDb 46072 46073 :=
  OptReplay.advanceRup certDb 46072 [(40763,425), (1624,497), (1712,465), (1682,481), (7438,500), (46036,477), (46071,512)] (by decide +kernel)
private theorem r46073 : OptReplay.Span certDb 46073 46074 :=
  OptReplay.advanceRup certDb 46073 [(21378,258), (40738,409), (46072,505), (7442,508), (7528,480), (37934,500), (44148,405), (24313,437), (19,485), (40737,512)] (by decide +kernel)
private theorem r46074 : OptReplay.Span certDb 46074 46075 :=
  OptReplay.advanceRup certDb 46074 [(45723,451), (45711,421), (21378,258), (502,369), (45235,305), (7382,160), (36417,137), (46066,456), (46073,393), (7359,396), (43546,429), (40161,405), (290,413), (38374,485), (3037,437), (7548,444), (7400,432), (7554,500), (40544,459), (45462,449), (295,425), (41588,473), (296,409), (275,465), (34694,489), (16954,481), (22389,507), (7502,322), (46068,354), (569,512)] (by decide +kernel)
private theorem r46075 : OptReplay.Span certDb 46075 46076 :=
  OptReplay.advanceRup certDb 46075 [(41299,262), (43577,191), (40725,215), (40422,167), (39429,169), (7350,152), (7382,160), (36417,137), (33863,223), (45880,239), (43521,174), (5624,151), (43773,377), (7443,382), (392,287), (45860,335), (36020,343), (45992,172), (46000,23), (43519,158), (5588,231), (45996,228), (45998,148), (43566,220), (7370,272), (38605,143), (43759,264), (7405,312), (40113,297), (44602,329), (43761,345), (7431,352), (23595,281), (502,369), (32241,336), (5286,289), (692,321), (45235,305), (544,361), (38709,327), (46001,213), (1252,86), (46003,63), (1246,188), (36489,253), (35421,237), (39656,30), (6173,205), (1008,165), (5988,157), (36905,197), (1004,181), (5991,133), (1261,110), (33939,7), (37949,103), (44935,38), (38621,55), (39450,79), (42013,71), (46058,385), (21378,258), (7346,388), (46044,118), (45711,421), (45723,451), (40767,15), (46074,461), (7415,456), (44830,429), (46011,509), (46013,397), (36510,405), (7442,504), (7359,392), (40763,425), (1624,497), (1712,465), (1682,481), (163,489), (40738,409), (7438,500), (31284,445), (41729,492), (14030,432), (85,485), (40406,413), (1873,469), (45549,459), (3087,417), (7543,476), (7548,436), (45542,115), (22389,507), (1248,74), (22764,491), (34849,379), (45550,59), (7567,482), (7520,362), (7315,314), (42083,419), (22772,283), (31825,291), (7478,512)] (by decide +kernel)
private theorem r46076 : OptReplay.Span certDb 46076 46077 :=
  OptReplay.advanceRup certDb 46076 [(163,489), (44830,429), (46011,509), (7442,504), (14054,440), (1729,512)] (by decide +kernel)
private theorem r46077 : OptReplay.Span certDb 46077 46078 :=
  OptReplay.advanceRup certDb 46077 [(40738,409), (163,489), (46076,389), (7346,384), (32260,433), (41718,440), (7400,436), (20185,449), (1729,505), (14071,484), (7442,508), (1469,405), (1465,445), (14030,512)] (by decide +kernel)
private theorem r46078 : OptReplay.Span certDb 46078 46079 :=
  OptReplay.advanceRup certDb 46078 [(362,417), (32260,433), (41718,440), (7400,436), (36066,496), (1729,505), (2124,465), (7442,508), (1401,501), (37934,389), (14079,476), (39225,512)] (by decide +kernel)
private theorem r46079 : OptReplay.Span certDb 46079 46080 :=
  OptReplay.advanceRup certDb 46079 [(40738,409), (7442,508), (36926,440), (7528,480), (37934,500), (23608,497), (1415,437), (19196,433), (7400,512)] (by decide +kernel)
private theorem r46080 : OptReplay.Span certDb 46080 46081 :=
  OptReplay.advanceRup certDb 46080 [(1415,437), (19,485), (7400,432), (14045,416), (3087,512)] (by decide +kernel)
private theorem r46081 : OptReplay.Span certDb 46081 46082 :=
  OptReplay.advanceRup certDb 46081 [(163,489), (46077,460), (46078,385), (21378,258), (7346,388), (46079,504), (40763,425), (1624,497), (1729,441), (7438,500), (46024,413), (46067,397), (7404,444), (46036,477), (46080,509), (14054,428), (37379,437), (39024,493), (46021,512)] (by decide +kernel)
private theorem r46082 : OptReplay.Span certDb 46082 46083 :=
  OptReplay.advanceRup certDb 46082 [(45723,451), (295,425), (275,465), (34694,489), (34728,449), (7526,416), (7527,400), (7502,322), (36659,441), (123,497), (690,275), (7404,444), (14054,428), (7438,500), (7286,18), (352,397), (25396,493), (44143,413), (25292,477), (44830,460), (1904,485), (38418,34), (24641,512)] (by decide +kernel)
private theorem r46083 : OptReplay.Span certDb 46083 46084 :=
  OptReplay.advanceRup certDb 46083 [(876,237), (46082,433), (7400,436), (37476,429), (44094,404), (36510,460), (3036,512)] (by decide +kernel)
private theorem r46084 : OptReplay.Span certDb 46084 46085 :=
  OptReplay.advanceRup certDb 46084 [(45723,451), (21378,258), (46083,508), (16942,507), (37934,500), (1415,437), (7400,432), (295,425), (41588,473), (296,409), (34728,449), (16954,481), (7502,322), (34849,379), (690,275), (569,355), (38519,331), (29148,267), (7286,18), (7336,98), (7324,74), (7278,10), (6942,512)] (by decide +kernel)
private theorem r46085 : OptReplay.Span certDb 46085 46086 :=
  OptReplay.advanceRup certDb 46085 [(1043,133), (7346,388), (46084,505), (7442,508), (37934,500), (1415,437), (7400,432), (41588,473), (296,409), (16954,481), (7528,512)] (by decide +kernel)
private theorem r46086 : OptReplay.Span certDb 46086 46087 :=
  OptReplay.advanceRup certDb 46086 [(40493,83), (31300,115), (40527,3), (23249,67), (7342,370), (16543,338), (414,512)] (by decide +kernel)
private theorem r46087 : OptReplay.Span certDb 46087 46088 :=
  OptReplay.advanceRup certDb 46087 [(46086,75), (7324,330), (31687,291), (3481,371), (565,355), (607,347), (32089,266), (26742,282), (674,512)] (by decide +kernel)
private theorem r46088 : OptReplay.Span certDb 46088 46089 :=
  OptReplay.advanceRup certDb 46088 [(115,481), (19,485), (16942,507), (23190,35), (46087,274), (3597,299), (34797,267), (7450,290), (39785,106), (32416,114), (22665,512)] (by decide +kernel)
private theorem r46089 : OptReplay.Span certDb 46089 46090 :=
  OptReplay.advanceRup certDb 46089 [(45723,451), (45711,421), (7442,508), (42714,378), (16942,507), (28000,429), (26100,469), (38361,477), (35093,493), (37934,500), (44148,405), (39782,444), (1415,437), (19,485), (7400,432), (295,425), (3088,417), (296,409), (275,465), (33524,449), (14045,496), (7502,322), (115,481), (23745,473), (25639,259), (18291,489), (46088,19), (1233,402), (7286,274), (3597,299), (24629,339), (34797,267), (7488,426), (45509,458), (23496,363), (32679,491), (7520,512)] (by decide +kernel)
private theorem r46090 : OptReplay.Span certDb 46090 46091 :=
  OptReplay.advanceRup certDb 46090 [(37934,500), (1415,512)] (by decide +kernel)
private theorem r46091 : OptReplay.Span certDb 46091 46092 :=
  OptReplay.advanceRup certDb 46091 [(46089,504), (39227,433), (7400,436), (37476,429), (46090,509), (44094,404), (36510,460), (3036,512)] (by decide +kernel)
private theorem r46092 : OptReplay.Span certDb 46092 46093 :=
  OptReplay.advanceRup certDb 46092 [(724,283), (28333,91), (43175,354), (35825,379), (41787,331), (13946,98), (7324,74), (34291,42), (27424,512)] (by decide +kernel)
private theorem r46093 : OptReplay.Span certDb 46093 46094 :=
  OptReplay.advanceRup certDb 46093 [(24397,409), (724,283), (486,371), (7476,410), (7342,114), (44764,27), (46092,506), (21868,467), (22389,458), (22399,402), (28597,418), (34245,491), (1251,82), (31299,58), (2047,499), (40637,512)] (by decide +kernel)
private theorem r46094 : OptReplay.Span certDb 46094 46095 :=
  OptReplay.advanceRup certDb 46094 [(22389,458), (34245,115), (24647,499), (1263,512)] (by decide +kernel)
private theorem r46095 : OptReplay.Span certDb 46095 46096 :=
  OptReplay.advanceRup certDb 46095 [(35701,425), (7286,18), (31510,107), (1260,490), (46094,507), (28333,91), (42777,83), (1251,466), (27415,427), (7488,298), (26881,266), (23638,355), (36068,371), (23106,283), (43175,512)] (by decide +kernel)
private theorem r46096 : OptReplay.Span certDb 46096 46097 :=
  OptReplay.advanceRup certDb 46096 [(43694,86), (876,237), (45662,127), (1037,157), (7442,504), (35701,425), (24397,409), (33731,449), (39227,433), (34995,489), (7400,436), (21379,306), (23455,461), (44094,404), (14071,484), (41586,421), (41778,469), (2581,397), (43684,501), (324,445), (2266,493), (342,413), (18944,453), (7543,476), (7438,496), (7404,440), (1630,417), (46095,274), (724,283), (46093,258), (43780,426), (37827,355), (38362,507), (43175,512)] (by decide +kernel)
private theorem r46097 : OptReplay.Span certDb 46097 46098 :=
  OptReplay.advanceRup certDb 46097 [(43780,426), (40519,267), (27415,467), (7278,10), (1251,82), (28439,67), (44216,19), (7319,322), (7286,274), (690,512)] (by decide +kernel)
private theorem r46098 : OptReplay.Span certDb 46098 46099 :=
  OptReplay.advanceRup certDb 46098 [(651,339), (724,283), (43175,354), (35825,379), (29321,291), (42186,267), (24878,323), (7478,418), (7502,450), (34957,512)] (by decide +kernel)
private theorem r46099 : OptReplay.Span certDb 46099 46100 :=
  OptReplay.advanceRup certDb 46099 [(43201,107), (38696,512)] (by decide +kernel)
private theorem r46100 : OptReplay.Span certDb 46100 46101 :=
  OptReplay.advanceRup certDb 46100 [(16942,507), (35701,425), (24397,409), (61,481), (33731,449), (23744,417), (46097,259), (46098,275), (7286,18), (23190,35), (46099,11), (7278,266), (13942,298), (36068,371), (23106,283), (23638,355), (43175,512)] (by decide +kernel)
private theorem r46101 : OptReplay.Span certDb 46101 46102 :=
  OptReplay.advanceRup certDb 46101 [(14079,464), (281,425), (278,449), (34461,489), (16709,512)] (by decide +kernel)
private theorem r46102 : OptReplay.Span certDb 46102 46103 :=
  OptReplay.advanceRup certDb 46102 [(27583,413), (41592,429), (41778,469), (44147,460), (45575,420), (324,445), (2326,493), (1482,477), (1401,501), (7404,440), (7438,496), (46101,504), (39227,433), (46100,307), (21379,512)] (by decide +kernel)
private theorem r46103 : OptReplay.Span certDb 46103 46104 :=
  OptReplay.advanceRup certDb 46103 [(24397,409), (33731,449), (39227,433), (34995,489), (14030,444), (1494,469), (1409,501), (1465,485), (36430,461), (14071,512)] (by decide +kernel)
private theorem r46104 : OptReplay.Span certDb 46104 46105 :=
  OptReplay.advanceRup certDb 46104 [(1409,501), (45487,461), (7438,496), (14079,464), (278,449), (34461,489), (14071,512)] (by decide +kernel)
private theorem r46105 : OptReplay.Span certDb 46105 46106 :=
  OptReplay.advanceRup certDb 46105 [(46103,505), (27583,413), (41592,429), (41721,493), (18479,396), (38608,477), (41745,485), (46104,445), (7404,440), (24418,496), (46101,500), (1401,461), (36907,409), (36415,433), (14030,512)] (by decide +kernel)
private theorem r46106 : OptReplay.Span certDb 46106 46107 :=
  OptReplay.advanceRup certDb 46106 [(46102,405), (46105,453), (40733,445), (7533,468), (44827,461), (27,477), (1497,421), (40578,493), (44109,512)] (by decide +kernel)
private theorem r46107 : OptReplay.Span certDb 46107 46108 :=
  OptReplay.advanceRup certDb 46107 [(22432,477), (14079,500), (21,469), (19,485), (7533,452), (14045,496), (42928,461), (1405,445), (36415,441), (7404,512)] (by decide +kernel)
private theorem r46108 : OptReplay.Span certDb 46108 46109 :=
  OptReplay.advanceRup certDb 46108 [(41778,469), (16942,507), (7562,428), (27726,493), (36415,484), (33874,421), (1417,501), (33496,499), (1529,413), (28342,74), (1463,453), (22427,476), (28333,91), (27344,451), (1263,114), (26022,83), (7502,322), (34247,443), (1251,466), (1245,58), (27415,427), (28349,19), (7488,298), (7286,274), (3597,512)] (by decide +kernel)
private theorem r46109 : OptReplay.Span certDb 46109 46110 :=
  OptReplay.advanceRup certDb 46109 [(33524,449), (275,465), (39227,505), (295,425), (7404,440), (24418,496), (23728,489), (46108,460), (28038,429), (38172,413), (16709,492), (41935,501), (27298,477), (14079,512)] (by decide +kernel)
private theorem r46110 : OptReplay.Span certDb 46110 46111 :=
  OptReplay.advanceRup certDb 46110 [(1037,157), (876,237), (1043,133), (502,369), (45235,305), (46081,393), (46085,384), (46091,389), (46096,508), (46106,437), (7400,432), (39227,505), (3088,417), (275,465), (42714,378), (46107,404), (46109,444), (41578,477), (1411,501), (14079,512)] (by decide +kernel)
private theorem r46111 : OptReplay.Span certDb 46111 46112 :=
  OptReplay.advanceRup certDb 46111 [(41578,477), (324,437), (1411,501), (14016,408), (7400,432), (7438,496), (2160,512)] (by decide +kernel)
private theorem r46112 : OptReplay.Span certDb 46112 46113 :=
  OptReplay.advanceRup certDb 46112 [(28038,429), (36417,137), (36358,397), (46111,445), (7404,440), (42328,409), (7539,472), (40736,476), (44822,465), (41711,505), (37477,425), (34369,501), (34305,493), (7558,432), (16709,488), (7438,496), (23727,512)] (by decide +kernel)
private theorem r46113 : OptReplay.Span certDb 46113 46114 :=
  OptReplay.advanceRup certDb 46113 [(38172,413), (28038,429), (44827,469), (7404,440), (39782,389), (7548,436), (36916,421), (42328,409), (7533,452), (1401,501), (39225,477), (40784,493), (36565,449), (41714,505), (7438,496), (46101,512)] (by decide +kernel)
private theorem r46114 : OptReplay.Span certDb 46114 46115 :=
  OptReplay.advanceRup certDb 46114 [(44827,469), (46113,444), (41578,477), (45487,397), (36430,500), (43613,485), (14016,408), (1401,437), (7400,432), (2160,497), (2972,465), (32146,472), (38516,488), (38841,512)] (by decide +kernel)
private theorem r46115 : OptReplay.Span certDb 46115 46116 :=
  OptReplay.advanceRup certDb 46115 [(28038,429), (7350,152), (7382,160), (36417,137), (39429,169), (46114,404), (36358,397), (46112,392), (46111,445), (371,409), (34670,497), (40736,476), (7438,500), (34369,512)] (by decide +kernel)
private theorem r46116 : OptReplay.Span certDb 46116 46117 :=
  OptReplay.advanceRup certDb 46116 [(38382,397), (38361,477), (14016,408), (37934,500), (46030,505), (32145,512)] (by decide +kernel)
private theorem r46117 : OptReplay.Span certDb 46117 46118 :=
  OptReplay.advanceRup certDb 46117 [(38382,397), (38361,477), (14016,408), (346,401), (37934,500), (21284,499), (19,485), (46090,437), (45723,451), (14045,416), (7522,370), (46116,393), (7538,488), (34685,449), (1662,505), (7502,322), (42714,378), (3489,512)] (by decide +kernel)
private theorem r46118 : OptReplay.Span certDb 46118 46119 :=
  OptReplay.advanceRup certDb 46118 [(46032,331), (3489,371), (7508,458), (7342,114), (27373,512)] (by decide +kernel)
private theorem r46119 : OptReplay.Span certDb 46119 46120 :=
  OptReplay.advanceRup certDb 46119 [(7350,152), (7382,160), (36417,137), (46115,385), (21378,258), (7346,388), (45723,451), (38382,397), (38361,477), (35093,493), (37934,500), (46090,437), (14016,408), (7400,432), (46117,496), (115,481), (1634,505), (2117,473), (42714,378), (18291,489), (427,299), (424,339), (7305,42), (46118,323), (7319,66), (44209,11), (7278,266), (35766,371), (24540,275), (23461,306), (27312,512)] (by decide +kernel)
private theorem r46120 : OptReplay.Span certDb 46120 46121 :=
  OptReplay.advanceRup certDb 46120 [(21378,258), (54,481), (25749,489), (41923,441), (7566,448), (14054,428), (352,397), (37379,437), (46064,393), (7400,432), (34728,512)] (by decide +kernel)
private theorem r46121 : OptReplay.Span certDb 46121 46122 :=
  OptReplay.advanceRup certDb 46121 [(68,441), (1662,489), (346,401), (7538,392), (14054,428), (1753,417), (37379,437), (1904,485), (14045,512)] (by decide +kernel)
private theorem r46122 : OptReplay.Span certDb 46122 46123 :=
  OptReplay.advanceRup certDb 46122 [(1037,157), (876,237), (1043,133), (39429,169), (7350,152), (7382,160), (21378,258), (7346,388), (46120,497), (7438,500), (46036,477), (46039,408), (68,441), (7404,444), (46121,433), (7400,436), (44094,404), (3036,512)] (by decide +kernel)
private theorem r46123 : OptReplay.Span certDb 46123 46124 :=
  OptReplay.advanceRup certDb 46123 [(46046,477), (40736,396), (38374,485), (3037,437), (14045,512)] (by decide +kernel)
private theorem r46124 : OptReplay.Span certDb 46124 46125 :=
  OptReplay.advanceRup certDb 46124 [(41299,262), (43577,191), (40725,215), (40422,167), (39429,169), (7350,152), (7382,160), (36417,137), (33863,223), (45880,239), (43521,174), (5624,151), (43773,377), (7443,382), (392,287), (45860,335), (36020,343), (45992,172), (7370,272), (38605,143), (5588,231), (43759,264), (7405,312), (40113,297), (44602,329), (43761,345), (7431,352), (23595,281), (502,369), (32241,336), (5286,289), (692,321), (45235,305), (544,361), (38709,327), (43519,158), (45996,228), (45998,148), (43566,220), (46000,23), (46075,140), (1043,133), (876,237), (1037,157), (1025,165), (981,205), (8641,189), (21793,213), (8643,181), (43694,86), (8521,253), (8640,197), (1261,110), (1240,38), (1246,62), (45839,79), (6480,119), (44270,47), (44452,7), (28772,71), (36429,95), (38623,55), (37699,103), (40358,30), (35775,15), (46110,457), (7415,460), (46119,509), (7442,504), (46122,384), (66,465), (35701,425), (24397,409), (7558,432), (1635,497), (1748,401), (7438,500), (27460,417), (46123,389), (23455,437), (43655,485), (14045,512)] (by decide +kernel)
private theorem r46125 : OptReplay.Span certDb 46125 46126 :=
  OptReplay.advanceRup certDb 46125 [(23369,405), (25282,468), (7534,412), (31992,477), (260,429), (38364,493), (38494,397), (24943,512)] (by decide +kernel)
private theorem r46126 : OptReplay.Span certDb 46126 46127 :=
  OptReplay.advanceRup certDb 46126 [(45496,421), (28038,429), (1412,397), (7532,512)] (by decide +kernel)
private theorem r46127 : OptReplay.Span certDb 46127 46128 :=
  OptReplay.advanceRup certDb 46127 [(46126,509), (43655,485), (46125,512)] (by decide +kernel)
private theorem r46128 : OptReplay.Span certDb 46128 46129 :=
  OptReplay.advanceRup certDb 46128 [(24397,409), (46127,501), (20104,477), (39811,429), (40736,396), (39214,473), (40161,405), (41573,489), (45487,509), (14054,512)] (by decide +kernel)
private theorem r46129 : OptReplay.Span certDb 46129 46130 :=
  OptReplay.advanceRup certDb 46129 [(39810,500), (45723,451), (43546,429), (43561,477), (43562,493), (40550,499), (40544,459), (40549,491), (46039,259), (7522,370), (7508,330), (1260,106), (7567,482), (32584,267), (40574,411), (7278,10), (7476,282), (43201,19), (45531,275), (7286,512)] (by decide +kernel)
private theorem r46130 : OptReplay.Span certDb 46130 46131 :=
  OptReplay.advanceRup certDb 46130 [(36417,137), (24397,409), (24071,441), (1748,401), (7404,444), (27460,417), (46128,388), (46129,397), (7359,392), (14016,476), (38893,448), (25292,429), (2455,489), (14054,508), (38361,512)] (by decide +kernel)
private theorem r46131 : OptReplay.Span certDb 46131 46132 :=
  OptReplay.advanceRup certDb 46131 [(36417,137), (38382,397), (38361,477), (7359,392), (40736,408), (371,512)] (by decide +kernel)
private theorem r46132 : OptReplay.Span certDb 46132 46133 :=
  OptReplay.advanceRup certDb 46132 [(7359,392), (7532,420), (371,409), (34930,441), (36867,404), (14016,476), (7404,444), (23624,512)] (by decide +kernel)
private theorem r46133 : OptReplay.Span certDb 46133 46134 :=
  OptReplay.advanceRup certDb 46133 [(36417,137), (46130,505), (7442,508), (44827,469), (28038,429), (46131,389), (46132,396), (43561,477), (40161,405), (7533,452), (45487,445), (42928,501), (7404,440), (14079,464), (2963,512)] (by decide +kernel)
private theorem r46134 : OptReplay.Span certDb 46134 46135 :=
  OptReplay.advanceRup certDb 46134 [(37379,429), (40161,405), (41582,408), (45487,445), (42328,441), (7404,512)] (by decide +kernel)
private theorem r46135 : OptReplay.Span certDb 46135 46136 :=
  OptReplay.advanceRup certDb 46135 [(36417,137), (7400,436), (46045,505), (7442,508), (46131,389), (39225,477), (46134,397), (7359,392), (40736,408), (371,512)] (by decide +kernel)
private theorem r46136 : OptReplay.Span certDb 46136 46137 :=
  OptReplay.advanceRup certDb 46136 [(36417,137), (46135,432), (46133,496), (34670,393), (2160,409), (1635,505), (7359,396), (7539,472), (7442,508), (43546,429), (38382,389), (118,417), (13993,512)] (by decide +kernel)
private theorem r46137 : OptReplay.Span certDb 46137 46138 :=
  OptReplay.advanceRup certDb 46137 [(45711,421), (43546,429), (43561,477), (38382,509), (3037,437), (38374,485), (7442,504), (7400,432), (7554,500), (46039,408), (68,441), (1662,489), (14054,512)] (by decide +kernel)
private theorem r46138 : OptReplay.Span certDb 46138 46139 :=
  OptReplay.advanceRup certDb 46138 [(45711,421), (68,441), (1662,489), (7404,444), (14054,428), (39810,500), (25396,493), (37457,469), (40786,453), (40162,405), (44143,413), (25292,477), (1904,485), (37843,106), (38418,34), (22665,115), (24641,19), (19885,99), (7342,370), (7286,274), (7336,354), (4026,347), (22544,512)] (by decide +kernel)
private theorem r46139 : OptReplay.Span certDb 46139 46140 :=
  OptReplay.advanceRup certDb 46139 [(45711,421), (38893,448), (46138,409), (14016,476), (46036,501), (39810,445), (23507,469), (7404,440), (18629,429), (3138,425), (1713,465), (1683,481), (46042,458), (22473,75), (37535,427), (7324,330), (1242,42), (7488,298), (22347,11), (673,267), (7278,512)] (by decide +kernel)
private theorem r46140 : OptReplay.Span certDb 46140 46141 :=
  OptReplay.advanceRup certDb 46140 [(7442,504), (46139,433), (7400,436), (39218,464), (3036,405), (1723,409), (14030,444), (14016,476), (39810,500), (46036,512)] (by decide +kernel)
private theorem r46141 : OptReplay.Span certDb 46141 46142 :=
  OptReplay.advanceRup certDb 46141 [(31772,491), (18475,419), (7520,362), (7478,290), (38969,512)] (by decide +kernel)
private theorem r46142 : OptReplay.Span certDb 46142 46143 :=
  OptReplay.advanceRup certDb 46142 [(16942,507), (44153,91), (1254,474), (46141,459), (7508,330), (32612,355), (46032,323), (7336,98), (7319,66), (41855,82), (28439,512)] (by decide +kernel)
private theorem r46143 : OptReplay.Span certDb 46143 46144 :=
  OptReplay.advanceRup certDb 46143 [(36417,137), (7415,460), (46136,385), (21378,258), (7346,388), (45723,451), (46137,397), (7359,392), (46140,508), (46090,437), (38361,477), (35093,493), (37934,500), (7400,432), (40736,408), (21284,499), (2159,497), (32145,504), (248,473), (1751,425), (38863,448), (1667,489), (1723,465), (1753,417), (2665,481), (7522,370), (46142,11), (7278,266), (477,363), (42645,347), (751,283), (41928,330), (23660,299), (4029,339), (7520,490), (7516,474), (21391,458), (31772,512)] (by decide +kernel)
private theorem r46144 : OptReplay.Span certDb 46144 46145 :=
  OptReplay.advanceRup certDb 46144 [(21378,258), (16942,507), (46090,437), (38382,397), (37934,500), (7400,432), (7359,392), (21284,499), (295,425), (41588,473), (296,409), (275,465), (34694,489), (46079,504), (3087,417), (1624,497), (7522,370), (1682,481), (20217,347), (7516,474), (46141,459), (32612,355), (46022,282), (7336,98), (751,267), (31351,275), (7278,10), (7286,18), (41855,82), (28108,512)] (by decide +kernel)
private theorem r46145 : OptReplay.Span certDb 46145 46146 :=
  OptReplay.advanceRup certDb 46145 [(7442,504), (7346,388), (45711,421), (163,489), (46077,460), (1729,441), (46016,397), (7404,444), (14054,428), (39810,500), (25396,493), (37457,469), (40786,453), (40162,405), (44143,413), (25292,477), (1904,485), (37843,106), (38418,34), (22665,115), (24641,19), (19885,99), (7342,370), (7286,274), (7336,354), (4026,347), (22544,512)] (by decide +kernel)
private theorem r46146 : OptReplay.Span certDb 46146 46147 :=
  OptReplay.advanceRup certDb 46146 [(21378,258), (7346,388), (46144,509), (46145,393), (7359,396), (46013,460), (46016,512)] (by decide +kernel)
private theorem r46147 : OptReplay.Span certDb 46147 46148 :=
  OptReplay.advanceRup certDb 46147 [(33731,449), (39227,433), (28493,393), (46045,461), (7359,396), (46053,388), (46013,512)] (by decide +kernel)
private theorem r46148 : OptReplay.Span certDb 46148 46149 :=
  OptReplay.advanceRup certDb 46148 [(38382,389), (46052,460), (46055,512)] (by decide +kernel)
private theorem r46149 : OptReplay.Span certDb 46149 46150 :=
  OptReplay.advanceRup certDb 46149 [(7431,352), (7370,272), (23595,281), (43577,191), (39429,169), (7350,152), (7382,160), (36417,137), (33863,223), (45880,239), (43773,377), (40725,215), (1234,148), (836,213), (828,237), (5410,253), (5696,205), (5700,189), (838,181), (5703,165), (840,141), (1252,86), (1261,110), (1246,62), (1240,38), (45839,79), (6480,119), (44270,47), (28772,71), (37117,95), (38623,55), (37699,103), (40358,30), (43539,157), (35775,15), (39600,220), (1258,228), (40739,133), (5677,197), (46143,456), (46146,384), (46147,505), (7442,508), (46148,397), (7359,392), (46077,460), (46078,512)] (by decide +kernel)
private theorem r46150 : OptReplay.Span certDb 46150 46151 :=
  OptReplay.advanceRup certDb 46150 [(5662,213), (45999,512)] (by decide +kernel)
private theorem r46151 : OptReplay.Span certDb 46151 46152 :=
  OptReplay.advanceRup certDb 46151 [(1252,86), (45966,512)] (by decide +kernel)
private theorem r46152 : OptReplay.Span certDb 46152 46153 :=
  OptReplay.advanceRup certDb 46152 [(45945,359), (45912,217), (45880,239), (43577,191), (33863,223), (40725,215), (879,201), (882,185), (878,225), (5499,249), (969,145), (5712,241), (5909,177), (970,129), (7382,160), (7350,152), (39429,169), (36417,137), (45950,257), (41299,262), (45957,255), (43521,174), (40422,167), (38605,143), (5624,151), (5588,231), (43773,377), (7443,382), (45953,303), (26669,375), (3260,279), (45904,319), (43759,264), (392,287), (3257,295), (45860,335), (3261,271), (36020,343), (38709,327), (7370,272), (7405,312), (43761,345), (544,361), (692,321), (45235,305), (502,369), (5286,289), (44602,329), (40113,297), (45992,172), (46124,244), (46149,22), (46150,229), (1258,102), (46151,212), (5691,165), (5688,189), (1240,38), (1246,62), (35810,78), (6878,512)] (by decide +kernel)
private theorem r46153 : OptReplay.Span certDb 46153 46154 :=
  OptReplay.advanceRup certDb 46153 [(962,181), (959,205), (45880,239), (43577,191), (33863,223), (40725,215), (40354,156), (37095,141), (6057,221), (6127,189), (1255,94), (1246,62), (36034,87), (1152,39), (38808,15), (7006,7), (41797,119), (1114,111), (44861,151), (26757,102), (24308,55), (28826,79), (8883,244), (1261,236), (41285,198), (8894,174), (39194,164), (5691,512)] (by decide +kernel)
private theorem r46154 : OptReplay.Span certDb 46154 46155 :=
  OptReplay.advanceRup certDb 46154 [(45880,239), (46153,228), (5662,245), (5975,157), (5835,237), (46000,254), (1261,110), (5326,159), (40357,31), (1237,512)] (by decide +kernel)
private theorem r46155 : OptReplay.Span certDb 46155 46156 :=
  OptReplay.advanceRup certDb 46155 [(1252,86), (45538,119), (46151,103), (35813,79), (38794,127), (35467,111), (43495,512)] (by decide +kernel)
private theorem r46156 : OptReplay.Span certDb 46156 46157 :=
  OptReplay.advanceRup certDb 46156 [(7321,70), (1170,87), (35810,39), (26757,63), (24876,47), (41509,95), (34277,31), (44191,220), (32452,512)] (by decide +kernel)
private theorem r46157 : OptReplay.Span certDb 46157 46158 :=
  OptReplay.advanceRup certDb 46157 [(45880,239), (1261,236), (40725,215), (43577,191), (46155,212), (33863,223), (7321,70), (1170,87), (46156,118), (41483,231), (42893,63), (41504,189), (1246,512)] (by decide +kernel)
private theorem r46158 : OptReplay.Span certDb 46158 46159 :=
  OptReplay.advanceRup certDb 46158 [(5326,255), (890,231), (45965,229), (1258,512)] (by decide +kernel)
private theorem r46159 : OptReplay.Span certDb 46159 46160 :=
  OptReplay.advanceRup certDb 46159 [(45880,239), (1261,236), (40725,215), (43577,191), (46155,212), (46154,173), (33863,223), (46157,78), (46158,159), (41280,150), (39483,175), (23605,231), (35424,63), (41506,189), (1246,512)] (by decide +kernel)
private theorem r46160 : OptReplay.Span certDb 46160 46161 :=
  OptReplay.advanceRup certDb 46160 [(40725,215), (43577,191), (46155,212), (45880,239), (33863,223), (35424,63), (1246,188), (35896,512)] (by decide +kernel)
private theorem r46161 : OptReplay.Span certDb 46161 46162 :=
  OptReplay.advanceRup certDb 46161 [(39442,87), (5861,205), (5643,245), (5849,221), (5866,181), (1255,94), (33195,54), (39440,157), (42093,31), (1237,512)] (by decide +kernel)
private theorem r46162 : OptReplay.Span certDb 46162 46163 :=
  OptReplay.advanceRup certDb 46162 [(45880,239), (1261,236), (40725,215), (43577,191), (46155,212), (46154,173), (33863,223), (41280,150), (39483,175), (826,143), (41292,166), (1243,46), (46160,79), (46161,189), (1246,62), (39588,31), (44239,94), (35364,512)] (by decide +kernel)
private theorem r46163 : OptReplay.Span certDb 46163 46164 :=
  OptReplay.advanceRup certDb 46163 [(817,167), (40096,512)] (by decide +kernel)
private theorem r46164 : OptReplay.Span certDb 46164 46165 :=
  OptReplay.advanceRup certDb 46164 [(43577,191), (1114,63), (1246,188), (40357,31), (35467,87), (40725,215), (46155,212), (46154,173), (46163,231), (45880,239), (33863,223), (7389,198), (5621,151), (5323,255), (41280,158), (46158,102), (37699,39), (44587,55), (1240,164), (33431,149), (33513,205), (933,221), (36059,512)] (by decide +kernel)
private theorem r46165 : OptReplay.Span certDb 46165 46166 :=
  OptReplay.advanceRup certDb 46165 [(40725,215), (43577,191), (46155,212), (46154,173), (45880,239), (33863,223), (40357,31), (1079,119), (1114,63), (1246,188), (46164,166), (5623,175), (5625,159), (45817,150), (1243,46), (1237,156), (35896,79), (34825,39), (24876,102), (39439,94), (35910,512)] (by decide +kernel)
private theorem r46166 : OptReplay.Span certDb 46166 46167 :=
  OptReplay.advanceRup certDb 46166 [(25994,351), (4226,295), (25776,512)] (by decide +kernel)
private theorem r46167 : OptReplay.Span certDb 46167 46168 :=
  OptReplay.advanceRup certDb 46167 [(4732,273), (38966,361), (14015,512)] (by decide +kernel)
private theorem r46168 : OptReplay.Span certDb 46168 46169 :=
  OptReplay.advanceRup certDb 46168 [(3758,311), (3744,351), (41271,304), (7427,344), (30923,512)] (by decide +kernel)
private theorem r46169 : OptReplay.Span certDb 46169 46170 :=
  OptReplay.advanceRup certDb 46169 [(1261,236), (873,173), (5861,205), (5849,221), (5866,181), (41506,102), (1243,46), (1255,94), (37779,55), (24027,79), (33195,512)] (by decide +kernel)
private theorem r46170 : OptReplay.Span certDb 46170 46171 :=
  OptReplay.advanceRup certDb 46170 [(45880,239), (1261,236), (43577,191), (5326,159), (41280,150), (40725,215), (41495,143), (5325,175), (41292,166), (46163,231), (33863,223), (1246,62), (40740,221), (1255,94), (40008,127), (37117,87), (26696,71), (38808,15), (32550,31), (35918,102), (39480,79), (37031,119), (7281,512)] (by decide +kernel)
private theorem r46171 : OptReplay.Span certDb 46171 46172 :=
  OptReplay.advanceRup certDb 46171 [(43577,191), (5326,159), (41280,150), (5325,175), (46163,231), (45880,239), (33863,223), (40725,215), (1261,236), (46170,188), (873,173), (871,197), (874,149), (782,253), (41506,102), (46169,213), (1243,46), (7354,132), (44785,31), (1252,86), (37779,55), (5840,229), (1237,156), (7288,62), (1169,79), (42775,205), (35002,512)] (by decide +kernel)
private theorem r46172 : OptReplay.Span certDb 46172 46173 :=
  OptReplay.advanceRup certDb 46172 [(43577,191), (41280,150), (45880,239), (33863,223), (40725,215), (37699,39), (1106,79), (44587,55), (44557,119), (37795,31), (35910,95), (33272,62), (1255,220), (35916,512)] (by decide +kernel)
private theorem r46173 : OptReplay.Span certDb 46173 46174 :=
  OptReplay.advanceRup certDb 46173 [(40777,47), (1237,156), (1243,172), (5988,512)] (by decide +kernel)
private theorem r46174 : OptReplay.Span certDb 46174 46175 :=
  OptReplay.advanceRup certDb 46174 [(43577,191), (41280,150), (46163,231), (45880,239), (40725,215), (46172,103), (1258,228), (46173,30), (33939,7), (38621,55), (39468,157), (41478,221), (36972,172), (42018,38), (32869,78), (39450,512)] (by decide +kernel)
private theorem r46175 : OptReplay.Span certDb 46175 46176 :=
  OptReplay.advanceRup certDb 46175 [(43577,191), (41280,150), (46163,231), (45880,239), (33863,223), (40725,215), (35916,221), (35917,95), (1255,512)] (by decide +kernel)
private theorem r46176 : OptReplay.Span certDb 46176 46177 :=
  OptReplay.advanceRup certDb 46176 [(38501,477), (262,469), (7426,472), (7572,500), (39226,433), (1954,437), (7400,512)] (by decide +kernel)
private theorem r46177 : OptReplay.Span certDb 46177 46178 :=
  OptReplay.advanceRup certDb 46177 [(28000,429), (46090,437), (41716,453), (38361,477), (7390,424), (7400,432), (7408,448), (7426,472), (41431,512)] (by decide +kernel)
private theorem r46178 : OptReplay.Span certDb 46178 46179 :=
  OptReplay.advanceRup certDb 46178 [(345,417), (67,441), (24310,392), (1705,473), (1638,497), (7426,476), (7438,500), (46046,512)] (by decide +kernel)
private theorem r46179 : OptReplay.Span certDb 46179 46180 :=
  OptReplay.advanceRup certDb 46179 [(43577,191), (1246,188), (41280,150), (934,157), (40464,31), (1237,512)] (by decide +kernel)
private theorem r46180 : OptReplay.Span certDb 46180 46181 :=
  OptReplay.advanceRup certDb 46180 [(43577,191), (33863,223), (1025,173), (5846,237), (45965,254), (37053,167), (5323,199), (7389,512)] (by decide +kernel)
private theorem r46181 : OptReplay.Span certDb 46181 46182 :=
  OptReplay.advanceRup certDb 46181 [(1109,47), (1243,174), (1106,103), (1255,94), (35417,23), (37786,39), (1145,87), (6714,63), (40008,127), (42483,512)] (by decide +kernel)
private theorem r46182 : OptReplay.Span certDb 46182 46183 :=
  OptReplay.advanceRup certDb 46182 [(7366,140), (1025,173), (902,181), (36954,188), (5846,237), (5434,253), (1264,246), (46180,207), (1249,78), (44848,110), (1109,47), (1243,174), (46181,222), (36328,239), (5606,191), (37315,95), (39829,126), (36206,7), (36319,31), (41567,150), (1237,158), (5610,512)] (by decide +kernel)
private theorem r46183 : OptReplay.Span certDb 46183 46184 :=
  OptReplay.advanceRup certDb 46183 [(39628,228), (5846,512)] (by decide +kernel)
private theorem r46184 : OptReplay.Span certDb 46184 46185 :=
  OptReplay.advanceRup certDb 46184 [(511,319), (26668,375), (509,327), (7405,312), (7439,368), (7409,320), (4156,265), (34562,257), (7360,270), (41299,262), (755,512)] (by decide +kernel)
private theorem r46185 : OptReplay.Span certDb 46185 46186 :=
  OptReplay.advanceRup certDb 46185 [(1148,31), (1237,156), (39711,39), (1240,164), (32527,127), (44886,62), (39720,512)] (by decide +kernel)
private theorem r46186 : OptReplay.Span certDb 46186 46187 :=
  OptReplay.advanceRup certDb 46186 [(40102,119), (41280,158), (1246,62), (36435,215), (28826,103), (7153,15), (41285,198), (1258,230), (8883,238), (856,512)] (by decide +kernel)
private theorem r46187 : OptReplay.Span certDb 46187 46188 :=
  OptReplay.advanceRup certDb 46187 [(1234,22), (40102,119), (46186,190), (43577,207), (33357,239), (8883,14), (6883,103), (7153,63), (38397,47), (33242,512)] (by decide +kernel)
private theorem r46188 : OptReplay.Span certDb 46188 46189 :=
  OptReplay.advanceRup certDb 46188 [(33575,321), (33560,353), (26472,512)] (by decide +kernel)
private theorem r46189 : OptReplay.Span certDb 46189 46190 :=
  OptReplay.advanceRup certDb 46189 [(444,281), (4232,279), (4216,343), (41281,304), (7420,336), (38941,512)] (by decide +kernel)
private theorem r46190 : OptReplay.Span certDb 46190 46191 :=
  OptReplay.advanceRup certDb 46190 [(35131,265), (36555,305), (7360,270), (41271,310), (44102,359), (3836,375), (18949,512)] (by decide +kernel)
private theorem r46191 : OptReplay.Span certDb 46191 46192 :=
  OptReplay.advanceRup certDb 46191 [(45904,367), (3330,311), (45534,271), (7435,360), (41271,304), (7360,264), (43962,512)] (by decide +kernel)
private theorem r46192 : OptReplay.Span certDb 46192 46193 :=
  OptReplay.advanceRup certDb 46192 [(7346,384), (41715,448), (38852,512)] (by decide +kernel)
private theorem r46193 : OptReplay.Span certDb 46193 46194 :=
  OptReplay.advanceRup certDb 46193 [(183,485), (38501,477), (7430,480), (7572,500), (115,433), (1954,437), (7400,512)] (by decide +kernel)
private theorem r46194 : OptReplay.Span certDb 46194 46195 :=
  OptReplay.advanceRup certDb 46194 [(200,481), (38852,393), (7430,484), (7359,396), (38374,512)] (by decide +kernel)
private theorem r46195 : OptReplay.Span certDb 46195 46196 :=
  OptReplay.advanceRup certDb 46195 [(1956,397), (1954,437), (7359,392), (7400,432), (40732,512)] (by decide +kernel)
private theorem r46196 : OptReplay.Span certDb 46196 46197 :=
  OptReplay.advanceRup certDb 46196 [(41736,444), (1494,512)] (by decide +kernel)
private theorem r46197 : OptReplay.Span certDb 46197 46198 :=
  OptReplay.advanceRup certDb 46197 [(36330,477), (41778,405), (44012,508), (43921,396), (46196,512)] (by decide +kernel)
private theorem r46198 : OptReplay.Span certDb 46198 46199 :=
  OptReplay.advanceRup certDb 46198 [(41778,405), (7404,440), (36866,412), (34930,393), (2910,397), (7359,512)] (by decide +kernel)
private theorem r46199 : OptReplay.Span certDb 46199 46200 :=
  OptReplay.advanceRup certDb 46199 [(142,493), (36692,501), (2904,413), (7434,488), (7438,496), (7376,408), (31827,512)] (by decide +kernel)
private theorem r46200 : OptReplay.Span certDb 46200 46201 :=
  OptReplay.advanceRup certDb 46200 [(38704,433), (19136,512)] (by decide +kernel)
private theorem r46201 : OptReplay.Span certDb 46201 46202 :=
  OptReplay.advanceRup certDb 46201 [(7387,164), (44857,191), (1246,62), (5599,159), (5589,207), (822,215), (814,239), (1252,86), (37117,95), (8882,14), (45066,31), (1237,156), (43535,149), (37140,205), (35951,237), (1249,78), (45838,512)] (by decide +kernel)
private theorem r46202 : OptReplay.Span certDb 46202 46203 :=
  OptReplay.advanceRup certDb 46202 [(46201,212), (44857,191), (1246,62), (5599,159), (5589,207), (817,167), (814,239), (1261,110), (45838,79), (44270,47), (35773,245), (37281,31), (7365,148), (1237,156), (43539,512)] (by decide +kernel)
private theorem r46203 : OptReplay.Span certDb 46203 46204 :=
  OptReplay.advanceRup certDb 46203 [(1050,127), (44270,47), (17617,512)] (by decide +kernel)
private theorem r46204 : OptReplay.Span certDb 46204 46205 :=
  OptReplay.advanceRup certDb 46204 [(43677,156), (43535,149), (44820,205), (814,239), (44857,191), (1246,62), (45839,111), (962,173), (5834,229), (5426,253), (44752,15), (35935,94), (39839,46), (6856,103), (25142,118), (41631,512)] (by decide +kernel)
private theorem r46205 : OptReplay.Span certDb 46205 46206 :=
  OptReplay.advanceRup certDb 46205 [(7387,164), (43535,149), (44857,191), (1246,62), (5599,159), (5589,207), (760,255), (822,215), (814,239), (831,229), (33855,253), (5655,173), (44752,15), (33626,94), (39839,46), (41760,512)] (by decide +kernel)
private theorem r46206 : OptReplay.Span certDb 46206 46207 :=
  OptReplay.advanceRup certDb 46206 [(36811,213), (33008,237), (897,205), (7396,172), (7365,148), (32860,512)] (by decide +kernel)
private theorem r46207 : OptReplay.Span certDb 46207 46208 :=
  OptReplay.advanceRup certDb 46207 [(7386,164), (872,237), (960,213), (45994,173), (43535,157), (1261,110), (7396,204), (37194,512)] (by decide +kernel)
private theorem r46208 : OptReplay.Span certDb 46208 46209 :=
  OptReplay.advanceRup certDb 46208 [(44857,191), (1246,62), (5589,207), (814,239), (46206,229), (7386,164), (46207,149), (7365,236), (7374,156), (45689,212), (40729,253), (868,205), (5865,173), (1249,78), (44752,15), (45839,111), (35935,94), (39839,46), (6856,103), (25142,118), (41631,512)] (by decide +kernel)
private theorem r46209 : OptReplay.Span certDb 46209 46210 :=
  OptReplay.advanceRup certDb 46209 [(7365,236), (40721,512)] (by decide +kernel)
private theorem r46210 : OptReplay.Span certDb 46210 46211 :=
  OptReplay.advanceRup certDb 46210 [(46209,148), (993,133), (6197,165), (7353,172), (6195,512)] (by decide +kernel)
private theorem r46211 : OptReplay.Span certDb 46211 46212 :=
  OptReplay.advanceRup certDb 46211 [(46208,180), (46210,512)] (by decide +kernel)
private theorem r46212 : OptReplay.Span certDb 46212 46213 :=
  OptReplay.advanceRup certDb 46212 [(830,229), (5692,205), (838,149), (5648,237), (835,213), (837,165), (45667,512)] (by decide +kernel)
private theorem r46213 : OptReplay.Span certDb 46213 46214 :=
  OptReplay.advanceRup certDb 46213 [(1152,95), (8882,14), (45066,31), (6324,127), (1090,119), (39336,87), (7330,512)] (by decide +kernel)
private theorem r46214 : OptReplay.Span certDb 46214 46215 :=
  OptReplay.advanceRup certDb 46214 [(5589,207), (44857,191), (1246,62), (46211,244), (46212,181), (5599,159), (817,167), (822,215), (814,239), (7374,156), (46213,39), (1240,164), (900,229), (5687,213), (5649,237), (5693,205), (1252,86), (36833,512)] (by decide +kernel)
private theorem r46215 : OptReplay.Span certDb 46215 46216 :=
  OptReplay.advanceRup certDb 46215 [(44857,191), (1246,62), (5589,207), (814,239), (46211,244), (46214,148), (828,237), (5694,205), (1261,110), (1249,78), (45839,512)] (by decide +kernel)
private theorem r46216 : OptReplay.Span certDb 46216 46217 :=
  OptReplay.advanceRup certDb 46216 [(46215,197), (7387,164), (46201,212), (46202,236), (43677,156), (44857,191), (1246,62), (5599,159), (5589,207), (817,167), (837,181), (5684,205), (35773,78), (46205,512)] (by decide +kernel)
private theorem r46217 : OptReplay.Span certDb 46217 46218 :=
  OptReplay.advanceRup certDb 46217 [(46013,460), (43561,512)] (by decide +kernel)
private theorem r46218 : OptReplay.Span certDb 46218 46219 :=
  OptReplay.advanceRup certDb 46218 [(183,485), (38501,477), (262,469), (7430,480), (7426,472), (7572,500), (46195,512)] (by decide +kernel)
private theorem r46219 : OptReplay.Span certDb 46219 46220 :=
  OptReplay.advanceRup certDb 46219 [(25292,429), (2735,469), (2264,493), (19786,512)] (by decide +kernel)
private theorem r46220 : OptReplay.Span certDb 46220 46221 :=
  OptReplay.advanceRup certDb 46220 [(46215,197), (7387,164), (46201,212), (46202,236), (46204,181), (43677,156), (43535,149), (44857,191), (1246,62), (817,167), (5592,199), (7389,222), (760,255), (822,215), (814,239), (5974,173), (784,253), (44752,15), (35935,94), (35024,127), (41760,47), (39829,512)] (by decide +kernel)
private theorem r46221 : OptReplay.Span certDb 46221 46222 :=
  OptReplay.advanceRup certDb 46221 [(957,197), (40583,165), (7387,512)] (by decide +kernel)
private theorem r46222 : OptReplay.Span certDb 46222 46223 :=
  OptReplay.advanceRup certDb 46222 [(2628,465), (45013,496), (2084,512)] (by decide +kernel)
private theorem r46223 : OptReplay.Span certDb 46223 46224 :=
  OptReplay.advanceRup certDb 46223 [(44857,191), (1246,62), (5599,159), (5589,207), (822,215), (814,239), (7387,164), (1025,173), (839,245), (1032,133), (7424,252), (7354,148), (39211,157), (876,237), (1237,30), (1261,110), (45838,79), (34111,55), (44270,47), (1249,204), (41098,180), (8530,512)] (by decide +kernel)
private theorem r46224 : OptReplay.Span certDb 46224 46225 :=
  OptReplay.advanceRup certDb 46224 [(872,237), (840,245), (1037,157), (1261,110), (7424,252), (45839,79), (5471,173), (1249,204), (37238,512)] (by decide +kernel)
private theorem r46225 : OptReplay.Span certDb 46225 46226 :=
  OptReplay.advanceRup certDb 46225 [(33,509), (1905,485), (38350,469), (7430,480), (7419,464), (2628,512)] (by decide +kernel)
private theorem r46226 : OptReplay.Span certDb 46226 46227 :=
  OptReplay.advanceRup certDb 46226 [(200,481), (278,465), (7430,484), (7419,468), (45717,512)] (by decide +kernel)
private theorem r46227 : OptReplay.Span certDb 46227 46228 :=
  OptReplay.advanceRup certDb 46227 [(1009,149), (982,205), (44682,197), (1039,133), (1249,78), (7354,212), (44163,237), (34053,165), (1261,110), (1240,38), (1108,71), (37786,95), (16480,512)] (by decide +kernel)
private theorem r46228 : OptReplay.Span certDb 46228 46229 :=
  OptReplay.advanceRup certDb 46228 [(224,477), (44143,429), (368,397), (40406,493), (7426,472), (20414,485), (7434,488), (24943,469), (7430,480), (2395,465), (7419,512)] (by decide +kernel)
private theorem r46229 : OptReplay.Span certDb 46229 46230 :=
  OptReplay.advanceRup certDb 46229 [(6539,119), (44654,512)] (by decide +kernel)
private theorem r46230 : OptReplay.Span certDb 46230 46231 :=
  OptReplay.advanceRup certDb 46230 [(31211,505), (246,441), (7434,492), (7559,424), (41935,501), (2817,465), (14079,512)] (by decide +kernel)
private theorem r46231 : OptReplay.Span certDb 46231 46232 :=
  OptReplay.advanceRup certDb 46231 [(7408,448), (41717,512)] (by decide +kernel)
private theorem r46232 : OptReplay.Span certDb 46232 46233 :=
  OptReplay.advanceRup certDb 46232 [(41716,509), (46218,512)] (by decide +kernel)
private theorem r46233 : OptReplay.Span certDb 46233 46234 :=
  OptReplay.advanceRup certDb 46233 [(787,253), (873,173), (5849,213), (5852,205), (1252,86), (1249,78), (33537,127), (1169,47), (39829,512)] (by decide +kernel)
private theorem r46234 : OptReplay.Span certDb 46234 46235 :=
  OptReplay.advanceRup certDb 46234 [(2432,489), (2962,409), (7434,492), (7376,412), (40406,512)] (by decide +kernel)
private theorem r46235 : OptReplay.Span certDb 46235 46236 :=
  OptReplay.advanceRup certDb 46235 [(46013,460), (1942,501), (23507,512)] (by decide +kernel)
private theorem r46236 : OptReplay.Span certDb 46236 46237 :=
  OptReplay.advanceRup certDb 46236 [(41778,405), (46199,445), (2910,413), (36330,477), (258,461), (31450,493), (20273,421), (36866,508), (38838,500), (21,512)] (by decide +kernel)
private theorem r46237 : OptReplay.Span certDb 46237 46238 :=
  OptReplay.advanceRup certDb 46237 [(7434,488), (35117,441), (46200,497), (7438,500), (33507,409), (27224,477), (21,509), (39206,421), (7376,412), (7555,444), (25337,512)] (by decide +kernel)
private theorem r46238 : OptReplay.Span certDb 46238 46239 :=
  OptReplay.advanceRup certDb 46238 [(44216,83), (46099,34), (43201,107), (41855,99), (37540,512)] (by decide +kernel)
private theorem r46239 : OptReplay.Span certDb 46239 46240 :=
  OptReplay.advanceRup certDb 46239 [(1242,426), (22411,91), (38362,507), (25963,419), (27671,512)] (by decide +kernel)
private theorem r46240 : OptReplay.Span certDb 46240 46241 :=
  OptReplay.advanceRup certDb 46240 [(44219,98), (1191,75), (44209,67), (1221,3), (45099,123), (6623,115), (7324,330), (7319,322), (7345,378), (7342,370), (3481,512)] (by decide +kernel)
private theorem r46241 : OptReplay.Span certDb 46241 46242 :=
  OptReplay.advanceRup certDb 46241 [(1072,83), (1066,107), (1074,59), (6355,35), (27817,91), (1061,99), (41473,75), (41411,19), (21950,512)] (by decide +kernel)
private theorem r46242 : OptReplay.Span certDb 46242 46243 :=
  OptReplay.advanceRup certDb 46242 [(33818,504), (2455,385), (35658,465), (34694,457), (1667,409), (168,425), (27843,481), (21378,258), (46042,512)] (by decide +kernel)
private theorem r46243 : OptReplay.Span certDb 46243 46244 :=
  OptReplay.advanceRup certDb 46243 [(200,385), (196,457), (21378,258), (7508,330), (653,339), (44120,307), (5165,299), (33509,512)] (by decide +kernel)
private theorem r46244 : OptReplay.Span certDb 46244 46245 :=
  OptReplay.advanceRup certDb 46244 [(24540,267), (690,323), (7278,10), (7319,66), (22347,43), (38357,107), (43194,35), (28439,83), (1242,426), (40774,27), (1239,418), (45404,512)] (by decide +kernel)
private theorem r46245 : OptReplay.Span certDb 46245 46246 :=
  OptReplay.advanceRup certDb 46245 [(22347,43), (20255,75), (44216,83), (25387,51), (7306,512)] (by decide +kernel)
private theorem r46246 : OptReplay.Span certDb 46246 46247 :=
  OptReplay.advanceRup certDb 46246 [(751,283), (7319,66), (43463,123), (7345,378), (424,339), (27314,512)] (by decide +kernel)
private theorem r46247 : OptReplay.Span certDb 46247 46248 :=
  OptReplay.advanceRup certDb 46247 [(27828,491), (24256,443), (38358,419), (28486,451), (1998,411), (27878,27), (1236,512)] (by decide +kernel)
private theorem r46248 : OptReplay.Span certDb 46248 46249 :=
  OptReplay.advanceRup certDb 46248 [(36555,377), (44661,512)] (by decide +kernel)
private theorem r46249 : OptReplay.Span certDb 46249 46250 :=
  OptReplay.advanceRup certDb 46249 [(2681,393), (201,433), (7460,266), (21379,306), (5271,259), (21378,384), (34717,424), (357,512)] (by decide +kernel)
private theorem r46250 : OptReplay.Span certDb 46250 46251 :=
  OptReplay.advanceRup certDb 46250 [(40784,509), (102,419), (1239,34), (28486,451), (27850,395), (26495,474), (21381,402), (2013,411), (25628,459), (21385,426), (2008,443), (99,491), (40349,413), (23508,429), (1236,26), (19603,59), (1245,444), (27328,501), (23575,461), (24597,477), (46247,75), (1248,512)] (by decide +kernel)
private theorem r46251 : OptReplay.Span certDb 46251 46252 :=
  OptReplay.advanceRup certDb 46251 [(7572,500), (27333,445), (27863,59), (1245,512)] (by decide +kernel)
private theorem r46252 : OptReplay.Span certDb 46252 46253 :=
  OptReplay.advanceRup certDb 46252 [(46251,476), (1245,58), (27863,501), (42026,75), (1248,460), (38609,405), (26412,485), (35907,413), (26761,429), (1236,26), (19603,512)] (by decide +kernel)
private theorem r46253 : OptReplay.Span certDb 46253 46254 :=
  OptReplay.advanceRup certDb 46253 [(102,419), (1239,34), (28486,451), (21381,402), (22942,443), (27850,395), (28547,411), (99,491), (25628,459), (40784,509), (46250,469), (1251,82), (46251,476), (46252,444), (224,413), (25396,429), (41945,512)] (by decide +kernel)
private theorem r46254 : OptReplay.Span certDb 46254 46255 :=
  OptReplay.advanceRup certDb 46254 [(35316,35), (21945,512)] (by decide +kernel)
private theorem r46255 : OptReplay.Span certDb 46255 46256 :=
  OptReplay.advanceRup certDb 46255 [(13952,30), (7333,94), (6500,512)] (by decide +kernel)
private theorem r46256 : OptReplay.Span certDb 46256 46257 :=
  OptReplay.advanceRup certDb 46256 [(708,291), (27308,322), (20117,379), (25619,512)] (by decide +kernel)
private theorem r46257 : OptReplay.Span certDb 46257 46258 :=
  OptReplay.advanceRup certDb 46257 [(38056,310), (22897,382), (3294,512)] (by decide +kernel)
private theorem r46258 : OptReplay.Span certDb 46258 46259 :=
  OptReplay.advanceRup certDb 46258 [(38692,327), (583,343), (7458,262), (4766,295), (3288,383), (7296,38), (7345,126), (44451,7), (35810,23), (41949,111), (37475,87), (42014,71), (7272,512)] (by decide +kernel)
private theorem r46259 : OptReplay.Span certDb 46259 46260 :=
  OptReplay.advanceRup certDb 46259 [(35810,23), (44451,7), (44903,30), (37475,87), (39869,119), (39544,512)] (by decide +kernel)
private theorem r46260 : OptReplay.Span certDb 46260 46261 :=
  OptReplay.advanceRup certDb 46260 [(35316,91), (23571,512)] (by decide +kernel)
private theorem r46261 : OptReplay.Span certDb 46261 46262 :=
  OptReplay.advanceRup certDb 46261 [(708,291), (4876,267), (7450,512)] (by decide +kernel)
private theorem r46262 : OptReplay.Span certDb 46262 46263 :=
  OptReplay.advanceRup certDb 46262 [(7450,290), (41788,512)] (by decide +kernel)
private theorem r46263 : OptReplay.Span certDb 46263 46264 :=
  OptReplay.advanceRup certDb 46263 [(4232,367), (682,327), (13985,512)] (by decide +kernel)
private theorem r46264 : OptReplay.Span certDb 46264 46265 :=
  OptReplay.advanceRup certDb 46264 [(34305,509), (36408,405), (40172,421), (22347,500), (34369,461), (85,485), (1248,458), (45549,512)] (by decide +kernel)
private theorem r46265 : OptReplay.Span certDb 46265 46266 :=
  OptReplay.advanceRup certDb 46265 [(46264,428), (40787,421), (24232,512)] (by decide +kernel)
private theorem r46266 : OptReplay.Span certDb 46266 46267 :=
  OptReplay.advanceRup certDb 46266 [(1181,51), (44216,19), (7287,58), (7052,91), (1178,75), (28439,67), (42666,115), (38742,445), (46265,477), (1254,474), (35385,437), (24,509), (39024,461), (41948,412), (38307,500), (1248,458), (23261,507), (20274,421), (18475,419), (1239,512)] (by decide +kernel)
private theorem r46267 : OptReplay.Span certDb 46267 46268 :=
  OptReplay.advanceRup certDb 46267 [(22347,500), (7555,452), (32579,512)] (by decide +kernel)
private theorem r46268 : OptReplay.Span certDb 46268 46269 :=
  OptReplay.advanceRup certDb 46268 [(44216,19), (28439,67), (42666,115), (38742,445), (1181,51), (7287,58), (7052,91), (44219,98), (46260,35), (1178,75), (46265,477), (46266,429), (1254,474), (46267,420), (20274,501), (40172,404), (2326,437), (7572,508), (27771,412), (1446,512)] (by decide +kernel)
private theorem r46269 : OptReplay.Span certDb 46269 46270 :=
  OptReplay.advanceRup certDb 46269 [(7478,416), (19549,457), (22543,488), (24147,512)] (by decide +kernel)
private theorem r46270 : OptReplay.Span certDb 46270 46271 :=
  OptReplay.advanceRup certDb 46270 [(2415,481), (2444,457), (14123,512)] (by decide +kernel)
private theorem r46271 : OptReplay.Span certDb 46271 46272 :=
  OptReplay.advanceRup certDb 46271 [(27777,266), (535,512)] (by decide +kernel)
private theorem r46272 : OptReplay.Span certDb 46272 46273 :=
  OptReplay.advanceRup certDb 46272 [(3529,259), (46271,512)] (by decide +kernel)
private theorem r46273 : OptReplay.Span certDb 46273 46274 :=
  OptReplay.advanceRup certDb 46273 [(27415,427), (34512,442), (7488,424), (162,457), (14123,480), (23609,400), (2417,385), (2413,417), (2402,465), (7478,418), (14087,402), (2939,512)] (by decide +kernel)
private theorem r46274 : OptReplay.Span certDb 46274 46275 :=
  OptReplay.advanceRup certDb 46274 [(21385,458), (7488,424), (23706,483), (2401,481), (7518,512)] (by decide +kernel)
private theorem r46275 : OptReplay.Span certDb 46275 46276 :=
  OptReplay.advanceRup certDb 46275 [(24629,339), (7510,464), (3597,299), (3560,347), (690,259), (21381,402), (7520,488), (7450,266), (20117,315), (23676,331), (488,371), (23434,449), (28579,473), (7516,474), (234,443), (46274,426), (38362,507), (14127,496), (25749,505), (23533,425), (2064,441), (16812,512)] (by decide +kernel)
private theorem r46276 : OptReplay.Span certDb 46276 46277 :=
  OptReplay.advanceRup certDb 46276 [(21381,402), (45529,395), (7520,488), (24629,339), (7510,464), (46275,290), (5238,307), (23805,267), (21379,432), (7460,392), (35658,512)] (by decide +kernel)
private theorem r46277 : OptReplay.Span certDb 46277 46278 :=
  OptReplay.advanceRup certDb 46277 [(2432,393), (7460,266), (43646,433), (27312,307), (21379,512)] (by decide +kernel)
private theorem r46278 : OptReplay.Span certDb 46278 46279 :=
  OptReplay.advanceRup certDb 46278 [(7520,488), (34957,451), (38359,402), (46276,323), (45529,395), (7504,330), (7502,448), (46277,465), (7510,338), (647,299), (651,307), (3573,267), (21379,432), (7460,392), (2425,473), (168,425), (18291,497), (7488,426), (38926,506), (38362,512)] (by decide +kernel)
private theorem r46279 : OptReplay.Span certDb 46279 46280 :=
  OptReplay.advanceRup certDb 46279 [(21381,402), (45529,395), (7504,330), (7502,448), (46277,465), (7510,338), (647,299), (651,307), (25298,347), (653,259), (26709,371), (3573,267), (21379,432), (7460,392), (31144,505), (33818,512)] (by decide +kernel)
private theorem r46280 : OptReplay.Span certDb 46280 46281 :=
  OptReplay.advanceRup certDb 46280 [(43429,307), (7460,392), (21379,432), (24030,512)] (by decide +kernel)
private theorem r46281 : OptReplay.Span certDb 46281 46282 :=
  OptReplay.advanceRup certDb 46281 [(28597,507), (7520,488), (21381,402), (45529,395), (46279,322), (690,259), (24629,339), (3560,347), (3597,299), (7510,464), (46280,266), (488,371), (28708,306), (23805,291), (23815,331), (42324,441), (23434,449), (28579,473), (14127,496), (34461,385), (45409,512)] (by decide +kernel)
private theorem r46282 : OptReplay.Span certDb 46282 46283 :=
  OptReplay.advanceRup certDb 46282 [(22749,395), (676,305), (690,259), (24629,339), (3560,347), (3597,299), (7510,464), (46280,266), (2401,425), (2395,473), (488,371), (23805,291), (23326,384), (39047,496), (42324,441), (19056,512)] (by decide +kernel)
private theorem r46283 : OptReplay.Span certDb 46283 46284 :=
  OptReplay.advanceRup certDb 46283 [(22749,395), (3568,347), (488,371), (24540,259), (673,299), (39047,496), (23326,384), (34461,512)] (by decide +kernel)
private theorem r46284 : OptReplay.Span certDb 46284 46285 :=
  OptReplay.advanceRup certDb 46284 [(27843,505), (22749,395), (676,305), (46277,449), (2401,425), (2395,473), (46283,267), (7460,392), (2414,417), (35658,433), (42078,440), (7478,290), (21379,306), (2064,497), (31822,347), (486,371), (39047,512)] (by decide +kernel)
private theorem r46285 : OptReplay.Span certDb 46285 46286 :=
  OptReplay.advanceRup certDb 46285 [(7520,488), (676,305), (24982,297), (24149,337), (45072,345), (46278,419), (46281,450), (22749,395), (28486,483), (7518,480), (27843,505), (46282,323), (7504,330), (46284,465), (7510,338), (651,307), (3573,267), (21379,432), (7460,392), (34794,472), (40732,512)] (by decide +kernel)
private theorem r46286 : OptReplay.Span certDb 46286 46287 :=
  OptReplay.advanceRup certDb 46286 [(22634,501), (1260,492), (37928,51), (1101,19), (38485,91), (26022,75), (41926,3), (1254,476), (1248,460), (34305,509), (38609,405), (20104,445), (26429,469), (39024,429), (35907,413), (17797,421), (45533,59), (1242,42), (46264,11), (42121,99), (1239,34), (37819,66), (42335,512)] (by decide +kernel)
private theorem r46287 : OptReplay.Span certDb 46287 46288 :=
  OptReplay.advanceRup certDb 46287 [(35316,91), (1220,3), (23571,99), (32747,75), (6355,123), (1254,476), (37200,26), (45698,512)] (by decide +kernel)
private theorem r46288 : OptReplay.Span certDb 46288 46289 :=
  OptReplay.advanceRup certDb 46288 [(45711,389), (34305,509), (25673,405), (40787,429), (24320,437), (25424,461), (25132,445), (40173,468), (36866,412), (24593,485), (1248,74), (1189,51), (32774,58), (33915,98), (34528,512)] (by decide +kernel)
private theorem r46289 : OptReplay.Span certDb 46289 46290 :=
  OptReplay.advanceRup certDb 46289 [(27415,427), (27317,451), (28552,394), (41460,482), (35166,475), (19967,459), (34512,442), (22942,499), (38363,411), (45776,114), (46286,83), (1260,492), (46287,35), (1239,420), (46288,477), (1254,90), (1099,11), (19539,51), (32485,75), (43593,99), (1248,460), (23437,59), (20280,469), (18061,512)] (by decide +kernel)
private theorem r46290 : OptReplay.Span certDb 46290 46291 :=
  OptReplay.advanceRup certDb 46290 [(27415,427), (27317,451), (28552,394), (41460,482), (35166,475), (38363,411), (45776,114), (22634,501), (1260,492), (19967,459), (34512,442), (46289,18), (31447,35), (32744,75), (1239,420), (1248,460), (23356,59), (23575,445), (139,453), (25424,477), (8897,66), (40693,27), (1254,90), (36959,512)] (by decide +kernel)
private theorem r46291 : OptReplay.Span certDb 46291 46292 :=
  OptReplay.advanceRup certDb 46291 [(34512,442), (22942,499), (19967,459), (27415,427), (27317,451), (28552,394), (41460,482), (35166,475), (38363,411), (1260,492), (45776,114), (22634,501), (46290,43), (1242,428), (35385,437), (24,509), (39024,461), (1248,74), (36403,412), (34462,420), (40787,477), (26329,468), (1254,90), (17820,99), (34446,50), (19539,512)] (by decide +kernel)
private theorem r46292 : OptReplay.Span certDb 46292 46293 :=
  OptReplay.advanceRup certDb 46292 [(25633,35), (21514,50), (1239,420), (19539,493), (40157,405), (350,397), (7542,512)] (by decide +kernel)
private theorem r46293 : OptReplay.Span certDb 46293 46294 :=
  OptReplay.advanceRup certDb 46293 [(27415,427), (1242,428), (46291,106), (34512,442), (22942,499), (19967,459), (27317,451), (28552,394), (41460,482), (35166,475), (38363,411), (36817,99), (22634,501), (46292,91), (1254,476), (20079,453), (40787,421), (24511,404), (1239,34), (23545,67), (18012,445), (6590,75), (34404,59), (8897,512)] (by decide +kernel)
private theorem r46294 : OptReplay.Span certDb 46294 46295 :=
  OptReplay.advanceRup certDb 46294 [(22942,499), (19967,459), (27415,427), (1254,476), (45651,34), (27224,469), (20,509), (1924,389), (26533,461), (45657,405), (26505,445), (1248,74), (38332,412), (45528,18), (36076,512)] (by decide +kernel)
private theorem r46295 : OptReplay.Span certDb 46295 46296 :=
  OptReplay.advanceRup certDb 46295 [(45500,51), (6797,75), (34009,445), (41816,512)] (by decide +kernel)
private theorem r46296 : OptReplay.Span certDb 46296 46297 :=
  OptReplay.advanceRup certDb 46296 [(46291,106), (34512,442), (22942,499), (19967,459), (27415,427), (27317,451), (28552,394), (41460,482), (35166,475), (38363,411), (1242,428), (46293,115), (23355,500), (46294,90), (20467,123), (26203,11), (22832,19), (38400,99), (46295,35), (1239,420), (7297,50), (41450,445), (1885,493), (18272,74), (6818,59), (24901,512)] (by decide +kernel)
private theorem r46297 : OptReplay.Span certDb 46297 46298 :=
  OptReplay.advanceRup certDb 46297 [(25714,493), (42080,34), (1214,51), (35316,91), (23571,99), (1254,476), (22567,512)] (by decide +kernel)
private theorem r46298 : OptReplay.Span certDb 46298 46299 :=
  OptReplay.advanceRup certDb 46298 [(27415,427), (27317,451), (28552,394), (41460,482), (38363,411), (34512,442), (35166,475), (19967,459), (22942,499), (46291,106), (46296,42), (1120,75), (1066,123), (1124,59), (1126,11), (1248,460), (36713,3), (46297,501), (1263,114), (6600,35), (38425,26), (1239,420), (32445,91), (45711,389), (31435,429), (1254,476), (18281,413), (33491,508), (24320,437), (25132,445), (7548,404), (19935,512)] (by decide +kernel)
private theorem r46299 : OptReplay.Span certDb 46299 46300 :=
  OptReplay.advanceRup certDb 46299 [(27317,451), (19346,425), (41754,259), (7488,298), (42358,371), (423,339), (14097,392), (14087,384), (2455,512)] (by decide +kernel)
private theorem r46300 : OptReplay.Span certDb 46300 46301 :=
  OptReplay.advanceRup certDb 46300 [(35117,441), (23590,424), (46200,385), (36794,433), (21379,306), (651,339), (31791,259), (14087,512)] (by decide +kernel)
private theorem r46301 : OptReplay.Span certDb 46301 46302 :=
  OptReplay.advanceRup certDb 46301 [(27317,451), (46300,497), (19346,425), (46299,266), (7488,298), (673,512)] (by decide +kernel)
private theorem r46302 : OptReplay.Span certDb 46302 46303 :=
  OptReplay.advanceRup certDb 46302 [(46301,464), (2432,393), (2063,497), (43646,433), (18582,425), (21379,306), (7488,298), (671,512)] (by decide +kernel)
private theorem r46303 : OptReplay.Span certDb 46303 46304 :=
  OptReplay.advanceRup certDb 46303 [(27317,451), (7520,488), (7504,330), (7502,448), (46302,512)] (by decide +kernel)
private theorem r46304 : OptReplay.Span certDb 46304 46305 :=
  OptReplay.advanceRup certDb 46304 [(27317,451), (23434,330), (46302,512)] (by decide +kernel)
private theorem r46305 : OptReplay.Span certDb 46305 46306 :=
  OptReplay.advanceRup certDb 46305 [(24314,371), (14097,266), (28708,306), (23815,512)] (by decide +kernel)
private theorem r46306 : OptReplay.Span certDb 46306 46307 :=
  OptReplay.advanceRup certDb 46306 [(27415,427), (27317,451), (7520,488), (46303,322), (690,259), (24629,339), (3560,347), (3597,299), (7488,424), (168,393), (59,505), (46304,449), (23533,497), (46305,331), (24119,291), (46273,512)] (by decide +kernel)
private theorem r46307 : OptReplay.Span certDb 46307 46308 :=
  OptReplay.advanceRup certDb 46307 [(676,305), (24982,297), (24149,337), (46285,466), (34512,442), (46306,402), (2939,419), (46298,512)] (by decide +kernel)
private theorem r46308 : OptReplay.Span certDb 46308 46309 :=
  OptReplay.advanceRup certDb 46308 [(34512,442), (46298,418), (2939,512)] (by decide +kernel)
private theorem r46309 : OptReplay.Span certDb 46309 46310 :=
  OptReplay.advanceRup certDb 46309 [(38644,291), (43324,512)] (by decide +kernel)
private theorem r46310 : OptReplay.Span certDb 46310 46311 :=
  OptReplay.advanceRup certDb 46310 [(35658,393), (7460,394), (43646,449), (22749,451), (7502,512)] (by decide +kernel)
private theorem r46311 : OptReplay.Span certDb 46311 46312 :=
  OptReplay.advanceRup certDb 46311 [(676,305), (24982,297), (24149,337), (7520,488), (46307,354), (24480,259), (3555,267), (35825,307), (29086,323), (21379,432), (46309,339), (46310,465), (7510,466), (27415,427), (46308,403), (27317,451), (14087,384), (7502,448), (38704,497), (46299,512)] (by decide +kernel)
private theorem r46312 : OptReplay.Span certDb 46312 46313 :=
  OptReplay.advanceRup certDb 46312 [(40164,417), (35117,441), (40561,401), (418,283), (27415,427), (21868,507), (29419,321), (24982,297), (24149,337), (45072,345), (38033,289), (582,353), (753,273), (446,377), (754,265), (33530,505), (200,481), (2455,393), (45526,331), (45522,291), (45524,419), (7478,512)] (by decide +kernel)
private theorem r46313 : OptReplay.Span certDb 46313 46314 :=
  OptReplay.advanceRup certDb 46313 [(27415,427), (27317,451), (29419,321), (29086,323), (7502,448), (676,305), (21379,432), (24480,259), (24982,297), (24149,337), (45072,345), (753,273), (32086,409), (46312,385), (19329,392), (19286,473), (34694,457), (14087,402), (168,425), (19967,459), (2357,475), (7488,298), (32587,330), (7516,346), (3557,512)] (by decide +kernel)
private theorem r46314 : OptReplay.Span certDb 46314 46315 :=
  OptReplay.advanceRup certDb 46314 [(27415,427), (27317,451), (29419,321), (29086,323), (7502,448), (676,305), (21379,432), (24480,259), (21868,507), (24982,297), (24149,337), (753,273), (446,377), (754,265), (46313,489), (14116,440), (19457,504), (26740,385), (67,425), (23725,457), (14087,402), (7488,298), (19967,459), (3542,331), (32587,512)] (by decide +kernel)
private theorem r46315 : OptReplay.Span certDb 46315 46316 :=
  OptReplay.advanceRup certDb 46315 [(27415,427), (27317,451), (21868,507), (29419,321), (754,265), (446,377), (753,273), (582,353), (38033,289), (46311,490), (676,305), (24982,297), (3555,267), (3549,315), (35825,307), (46309,339), (29086,323), (21379,432), (7502,448), (46314,464), (43646,392), (33818,504), (32468,512)] (by decide +kernel)
private theorem r46316 : OptReplay.Span certDb 46316 46317 :=
  OptReplay.advanceRup certDb 46316 [(279,425), (43646,392), (7488,298), (33818,504), (427,259), (3597,323), (32468,314), (7504,330), (32331,512)] (by decide +kernel)
private theorem r46317 : OptReplay.Span certDb 46317 46318 :=
  OptReplay.advanceRup certDb 46317 [(708,291), (20117,512)] (by decide +kernel)
private theorem r46318 : OptReplay.Span certDb 46318 46319 :=
  OptReplay.advanceRup certDb 46318 [(277,401), (27415,427), (21868,507), (2960,393), (2959,417), (19378,496), (40314,489), (2125,441), (14116,512)] (by decide +kernel)
private theorem r46319 : OptReplay.Span certDb 46319 46320 :=
  OptReplay.advanceRup certDb 46319 [(27415,427), (21868,507), (46316,433), (21379,306), (46317,315), (46318,425), (7488,298), (723,291), (24283,347), (24152,512)] (by decide +kernel)
private theorem r46320 : OptReplay.Span certDb 46320 46321 :=
  OptReplay.advanceRup certDb 46320 [(2401,481), (2419,473), (7518,482), (7516,474), (2334,512)] (by decide +kernel)
private theorem r46321 : OptReplay.Span certDb 46321 46322 :=
  OptReplay.advanceRup certDb 46321 [(27415,427), (27317,451), (21868,507), (46319,449), (7502,322), (3560,347), (3597,299), (7488,424), (276,457), (279,433), (21379,306), (46317,315), (46320,489), (7566,480), (14116,440), (2089,497), (2646,417), (2811,473), (38890,482), (7516,474), (2334,512)] (by decide +kernel)
private theorem r46322 : OptReplay.Span certDb 46322 46323 :=
  OptReplay.advanceRup certDb 46322 [(337,417), (690,259), (27415,427), (27317,451), (2098,497), (34882,433), (45013,385), (21379,306), (14087,402), (38890,482), (2340,512)] (by decide +kernel)
private theorem r46323 : OptReplay.Span certDb 46323 46324 :=
  OptReplay.advanceRup certDb 46323 [(27415,427), (21868,507), (32466,505), (27317,451), (7502,322), (14116,440), (23626,409), (46322,481), (7566,456), (7528,384), (45026,512)] (by decide +kernel)
private theorem r46324 : OptReplay.Span certDb 46324 46325 :=
  OptReplay.advanceRup certDb 46324 [(3597,299), (690,259), (724,283), (29858,266), (5238,291), (23815,331), (7478,418), (14096,394), (33475,512)] (by decide +kernel)
private theorem r46325 : OptReplay.Span certDb 46325 46326 :=
  OptReplay.advanceRup certDb 46325 [(38363,411), (1120,75), (1066,123), (1124,59), (1126,11), (1248,460), (36713,3), (46297,501), (1263,114), (32756,19), (6600,35), (38425,26), (36817,99), (45574,420), (1233,404), (32445,91), (45711,389), (40157,429), (41778,469), (32768,508), (1254,476), (21950,493), (19786,485), (39225,437), (27737,512)] (by decide +kernel)
private theorem r46326 : OptReplay.Span certDb 46326 46327 :=
  OptReplay.advanceRup certDb 46326 [(45574,420), (1233,404), (40157,512)] (by decide +kernel)
private theorem r46327 : OptReplay.Span certDb 46327 46328 :=
  OptReplay.advanceRup certDb 46327 [(40157,405), (33874,485), (22835,99), (341,437), (41438,51), (8893,512)] (by decide +kernel)
private theorem r46328 : OptReplay.Span certDb 46328 46329 :=
  OptReplay.advanceRup certDb 46328 [(38363,411), (148,459), (99,499), (46325,43), (1242,428), (46326,18), (26675,59), (46327,421), (1239,34), (31447,115), (6805,91), (23355,500), (44774,512)] (by decide +kernel)
private theorem r46329 : OptReplay.Span certDb 46329 46330 :=
  OptReplay.advanceRup certDb 46329 [(36599,95), (1090,15), (7333,350), (35947,103), (7278,270), (7336,358), (45048,310), (44102,512)] (by decide +kernel)
private theorem r46330 : OptReplay.Span certDb 46330 46331 :=
  OptReplay.advanceRup certDb 46330 [(3771,359), (3803,303), (3805,287), (29135,512)] (by decide +kernel)
private theorem r46331 : OptReplay.Span certDb 46331 46332 :=
  OptReplay.advanceRup certDb 46331 [(3597,299), (3560,347), (690,259), (44451,7), (7267,262), (46329,119), (7342,374), (46330,351), (7333,94), (41374,103), (38291,47), (7336,358), (7305,302), (24336,512)] (by decide +kernel)
private theorem r46332 : OptReplay.Span certDb 46332 46333 :=
  OptReplay.advanceRup certDb 46332 [(3560,347), (46330,351), (392,383), (3766,367), (7333,94), (43595,271), (7339,110), (26750,15), (7278,512)] (by decide +kernel)
private theorem r46333 : OptReplay.Span certDb 46333 46334 :=
  OptReplay.advanceRup certDb 46333 [(46331,39), (3597,299), (690,259), (7450,290), (5242,283), (39539,31), (7342,374), (7291,286), (46332,263), (7267,6), (23486,15), (20463,103), (26561,47), (7278,270), (7336,358), (7305,302), (4562,512)] (by decide +kernel)
private theorem r46334 : OptReplay.Span certDb 46334 46335 :=
  OptReplay.advanceRup certDb 46334 [(27415,427), (38293,271), (4789,303), (4756,343), (45693,512)] (by decide +kernel)
private theorem r46335 : OptReplay.Span certDb 46335 46336 :=
  OptReplay.advanceRup certDb 46335 [(3597,299), (690,259), (7450,290), (5242,283), (3560,347), (46331,39), (46333,118), (34619,95), (38393,7), (7333,350), (7267,262), (46330,375), (46334,287), (7291,30), (25151,70), (6505,103), (6538,63), (7336,358), (7315,318), (4517,512)] (by decide +kernel)
private theorem r46336 : OptReplay.Span certDb 46336 46337 :=
  OptReplay.advanceRup certDb 46336 [(4509,359), (41997,271), (7336,102), (7278,14), (29161,512)] (by decide +kernel)
private theorem r46337 : OptReplay.Span certDb 46337 46338 :=
  OptReplay.advanceRup certDb 46337 [(7291,30), (33613,295), (6477,111), (42171,367), (7339,512)] (by decide +kernel)
private theorem r46338 : OptReplay.Span certDb 46338 46339 :=
  OptReplay.advanceRup certDb 46338 [(46336,351), (7333,94), (33943,311), (46337,286), (23559,63), (4961,319), (7315,512)] (by decide +kernel)
private theorem r46339 : OptReplay.Span certDb 46339 46340 :=
  OptReplay.advanceRup certDb 46339 [(46338,119), (7342,374), (32340,334), (3776,359), (3747,367), (3820,287), (7336,102), (7339,110), (7291,30), (37795,512)] (by decide +kernel)
private theorem r46340 : OptReplay.Span certDb 46340 46341 :=
  OptReplay.advanceRup certDb 46340 [(23567,358), (26876,318), (454,351), (34120,303), (3775,287), (7333,94), (7305,46), (7291,30), (7014,512)] (by decide +kernel)
private theorem r46341 : OptReplay.Span certDb 46341 46342 :=
  OptReplay.advanceRup certDb 46341 [(45746,71), (1135,103), (38003,55), (7321,110), (38487,512)] (by decide +kernel)
private theorem r46342 : OptReplay.Span certDb 46342 46343 :=
  OptReplay.advanceRup certDb 46342 [(27415,427), (1242,428), (46326,18), (33436,74), (41803,83), (3597,299), (690,259), (7450,290), (5242,283), (3560,347), (46335,87), (7328,342), (46339,263), (7267,6), (23486,15), (7278,270), (46340,375), (7342,118), (46341,31), (37031,63), (7291,286), (7282,94), (7315,318), (4957,303), (6531,47), (7305,512)] (by decide +kernel)
private theorem r46343 : OptReplay.Span certDb 46343 46344 :=
  OptReplay.advanceRup certDb 46343 [(40102,23), (32530,15), (24027,103), (41631,47), (7278,270), (7336,358), (7305,302), (4562,512)] (by decide +kernel)
private theorem r46344 : OptReplay.Span certDb 46344 46345 :=
  OptReplay.advanceRup certDb 46344 [(46343,95), (7333,350), (4751,303), (593,271), (7305,46), (7278,14), (38397,512)] (by decide +kernel)
private theorem r46345 : OptReplay.Span certDb 46345 46346 :=
  OptReplay.advanceRup certDb 46345 [(46344,287), (7291,30), (1148,95), (1135,103), (29335,15), (23797,111), (7333,350), (7336,358), (7278,270), (7339,366), (19460,318), (4175,512)] (by decide +kernel)
private theorem r46346 : OptReplay.Span certDb 46346 46347 :=
  OptReplay.advanceRup certDb 46346 [(37514,87), (7328,342), (46345,119), (7342,374), (17282,15), (46340,271), (7278,512)] (by decide +kernel)
private theorem r46347 : OptReplay.Span certDb 46347 46348 :=
  OptReplay.advanceRup certDb 46347 [(32530,95), (38397,47), (7333,350), (7305,302), (3803,512)] (by decide +kernel)
private theorem r46348 : OptReplay.Span certDb 46348 46349 :=
  OptReplay.advanceRup certDb 46348 [(3597,299), (3560,347), (46347,15), (7278,270), (36509,334), (729,303), (33499,287), (44712,343), (3779,359), (7328,86), (29135,512)] (by decide +kernel)
private theorem r46349 : OptReplay.Span certDb 46349 46350 :=
  OptReplay.advanceRup certDb 46349 [(27415,427), (1242,428), (148,459), (2334,475), (2340,403), (46326,18), (31447,115), (23355,500), (45512,405), (33436,74), (41803,83), (41463,122), (45653,11), (43463,67), (40811,3), (99,499), (40685,27), (3597,299), (690,259), (7450,290), (5242,283), (3560,347), (1254,476), (18221,445), (22764,437), (45517,59), (21392,50), (1141,99), (46342,78), (46346,7), (7267,262), (46348,375), (7342,118), (40102,23), (37002,87), (7272,70), (7328,342), (1147,95), (46336,351), (7333,512)] (by decide +kernel)
private theorem r46350 : OptReplay.Span certDb 46350 46351 :=
  OptReplay.advanceRup certDb 46350 [(7267,262), (7272,70), (44870,63), (42189,39), (7315,318), (45451,512)] (by decide +kernel)
private theorem r46351 : OptReplay.Span certDb 46351 46352 :=
  OptReplay.advanceRup certDb 46351 [(1109,111), (1185,55), (38397,15), (7339,366), (7312,310), (7278,270), (4222,512)] (by decide +kernel)
private theorem r46352 : OptReplay.Span certDb 46352 46353 :=
  OptReplay.advanceRup certDb 46352 [(40102,23), (37002,87), (7328,342), (46350,6), (46351,47), (7305,302), (632,311), (7312,54), (33606,31), (1129,103), (24178,15), (7291,286), (7336,358), (4562,271), (7278,512)] (by decide +kernel)
private theorem r46353 : OptReplay.Span certDb 46353 46354 :=
  OptReplay.advanceRup certDb 46353 [(24342,263), (632,311), (7267,6), (7312,54), (23486,15), (46341,31), (1081,103), (7278,270), (7291,286), (7336,358), (4562,512)] (by decide +kernel)
private theorem r46354 : OptReplay.Span certDb 46354 46355 :=
  OptReplay.advanceRup certDb 46354 [(1081,103), (37852,7), (23493,111), (7336,358), (7267,262), (42073,512)] (by decide +kernel)
private theorem r46355 : OptReplay.Span certDb 46355 46356 :=
  OptReplay.advanceRup certDb 46355 [(46336,351), (33943,512)] (by decide +kernel)
private theorem r46356 : OptReplay.Span certDb 46356 46357 :=
  OptReplay.advanceRup certDb 46356 [(7328,342), (46353,303), (7305,46), (46354,55), (7312,310), (46355,263), (7267,6), (23486,15), (46341,31), (6531,95), (7282,512)] (by decide +kernel)
private theorem r46357 : OptReplay.Span certDb 46357 46358 :=
  OptReplay.advanceRup certDb 46357 [(7336,358), (22384,15), (44102,271), (7278,512)] (by decide +kernel)
private theorem r46358 : OptReplay.Span certDb 46358 46359 :=
  OptReplay.advanceRup certDb 46358 [(46352,79), (46356,86), (1086,55), (38393,7), (7312,310), (7267,262), (46357,102), (37949,31), (44557,111), (40667,47), (7291,286), (7339,366), (7305,302), (4255,512)] (by decide +kernel)
private theorem r46359 : OptReplay.Span certDb 46359 46360 :=
  OptReplay.advanceRup certDb 46359 [(23548,267), (36509,271), (32340,343), (46330,351), (7278,14), (7469,286), (35378,319), (23026,367), (25334,7), (3845,311), (7315,62), (7339,110), (7312,54), (1201,39), (39402,512)] (by decide +kernel)
private theorem r46360 : OptReplay.Span certDb 46360 46361 :=
  OptReplay.advanceRup certDb 46360 [(3597,299), (690,259), (23548,267), (7450,290), (5242,283), (46359,263), (7267,6), (33939,31), (26561,47), (25334,15), (20463,103), (7291,286), (7305,302), (7278,270), (7336,358), (4562,512)] (by decide +kernel)
private theorem r46361 : OptReplay.Span certDb 46361 46362 :=
  OptReplay.advanceRup certDb 46361 [(99,499), (2340,403), (27415,427), (1242,428), (46326,18), (33436,74), (40685,27), (41803,83), (3597,299), (690,259), (23548,267), (7450,290), (5242,283), (3560,347), (24076,330), (2334,475), (1239,34), (31447,115), (40811,3), (41463,122), (23355,500), (45653,11), (46349,90), (41890,99), (41452,51), (44814,335), (26507,59), (46358,119), (7342,374), (46360,87), (7328,342), (32340,263), (7267,6), (17282,15), (7278,270), (32522,367), (23567,358), (26876,318), (7339,110), (3775,287), (44540,31), (7291,512)] (by decide +kernel)
private theorem r46362 : OptReplay.Span certDb 46362 46363 :=
  OptReplay.advanceRup certDb 46362 [(2340,403), (2334,475), (99,499), (27415,427), (1242,428), (46326,18), (33436,74), (40685,27), (46361,420), (40157,405), (341,437), (40787,477), (325,445), (1254,90), (26507,59), (7037,51), (21392,512)] (by decide +kernel)
private theorem r46363 : OptReplay.Span certDb 46363 46364 :=
  OptReplay.advanceRup certDb 46363 [(35316,35), (1239,420), (32485,115), (1178,83), (27345,59), (6389,123), (23355,500), (25708,445), (24894,512)] (by decide +kernel)
private theorem r46364 : OptReplay.Span certDb 46364 46365 :=
  OptReplay.advanceRup certDb 46364 [(1236,412), (35316,35), (1239,420), (45711,389), (32391,98), (46099,11), (46363,75), (1248,460), (31435,429), (17998,83), (38172,509), (288,437), (40120,405), (24112,445), (24164,501), (21392,58), (36667,114), (23437,512)] (by decide +kernel)
private theorem r46365 : OptReplay.Span certDb 46365 46366 :=
  OptReplay.advanceRup certDb 46365 [(35316,35), (1239,420), (1236,412), (46364,19), (1233,404), (41778,469), (40120,461), (18030,512)] (by decide +kernel)
private theorem r46366 : OptReplay.Span certDb 46366 46367 :=
  OptReplay.advanceRup certDb 46366 [(34252,14), (24881,279), (17282,7), (7267,262), (32340,334), (3776,359), (3751,367), (3818,295), (44712,271), (628,311), (7336,102), (7339,110), (28359,23), (13942,46), (7312,54), (37779,512)] (by decide +kernel)
private theorem r46367 : OptReplay.Span certDb 46367 46368 :=
  OptReplay.advanceRup certDb 46367 [(4221,319), (4182,359), (7315,62), (7336,102), (31853,512)] (by decide +kernel)
private theorem r46368 : OptReplay.Span certDb 46368 46369 :=
  OptReplay.advanceRup certDb 46368 [(635,279), (46367,367), (7339,110), (28359,23), (37347,71), (7272,512)] (by decide +kernel)
private theorem r46369 : OptReplay.Span certDb 46369 46370 :=
  OptReplay.advanceRup certDb 46369 [(635,279), (7278,270), (13954,366), (34710,512)] (by decide +kernel)
private theorem r46370 : OptReplay.Span certDb 46370 46371 :=
  OptReplay.advanceRup certDb 46370 [(46369,14), (17282,7), (46368,512)] (by decide +kernel)
private theorem r46371 : OptReplay.Span certDb 46371 46372 :=
  OptReplay.advanceRup certDb 46371 [(36206,94), (38304,39), (17282,15), (7339,110), (13954,278), (38370,295), (633,311), (37082,46), (16593,102), (6705,512)] (by decide +kernel)
private theorem r46372 : OptReplay.Span certDb 46372 46373 :=
  OptReplay.advanceRup certDb 46372 [(46366,375), (46370,263), (7267,6), (36206,94), (17282,15), (7278,270), (46371,366), (507,335), (4222,311), (3246,383), (24172,79), (7312,54), (13981,46), (37881,23), (7014,31), (24965,103), (13940,512)] (by decide +kernel)
private theorem r46373 : OptReplay.Span certDb 46373 46374 :=
  OptReplay.advanceRup certDb 46373 [(4222,311), (3246,383), (7312,54), (43594,512)] (by decide +kernel)
private theorem r46374 : OptReplay.Span certDb 46374 46375 :=
  OptReplay.advanceRup certDb 46374 [(46373,367), (7312,54), (45084,318), (37852,47), (43594,382), (23689,335), (13981,512)] (by decide +kernel)
private theorem r46375 : OptReplay.Span certDb 46375 46376 :=
  OptReplay.advanceRup certDb 46375 [(46373,367), (7339,110), (44557,103), (7336,358), (46374,310), (3269,383), (43594,55), (13940,30), (38487,512)] (by decide +kernel)
private theorem r46376 : OptReplay.Span certDb 46376 46377 :=
  OptReplay.advanceRup certDb 46376 [(7267,6), (46375,271), (7278,14), (1080,111), (29161,103), (25129,55), (7339,366), (7336,358), (7312,310), (21481,512)] (by decide +kernel)
private theorem r46377 : OptReplay.Span certDb 46377 46378 :=
  OptReplay.advanceRup certDb 46377 [(7328,342), (46372,118), (46376,262), (46355,311), (7312,54), (1081,103), (46354,47), (7336,358), (13981,334), (4523,512)] (by decide +kernel)
private theorem r46378 : OptReplay.Span certDb 46378 46379 :=
  OptReplay.advanceRup certDb 46378 [(1086,55), (38393,7), (7312,310), (46357,102), (40762,271), (4963,295), (40667,47), (13942,512)] (by decide +kernel)
private theorem r46379 : OptReplay.Span certDb 46379 46380 :=
  OptReplay.advanceRup certDb 46379 [(635,279), (40762,271), (4956,319), (4527,359), (4963,295), (7315,62), (7336,102), (13942,46), (45066,31), (37778,55), (13959,512)] (by decide +kernel)
private theorem r46380 : OptReplay.Span certDb 46380 46381 :=
  OptReplay.advanceRup certDb 46380 [(5793,239), (5953,199), (14073,512)] (by decide +kernel)
private theorem r46381 : OptReplay.Span certDb 46381 46382 :=
  OptReplay.advanceRup certDb 46381 [(45640,191), (1012,185), (1021,145), (984,201), (912,225), (7404,188), (7370,150), (7431,230), (46380,159), (1237,156), (934,221), (792,253), (1255,222), (43638,167), (30901,239), (1240,164), (8889,172), (1008,512)] (by decide +kernel)
private theorem r46382 : OptReplay.Span certDb 46382 46383 :=
  OptReplay.advanceRup certDb 46382 [(1261,236), (17617,205), (1249,206), (33770,247), (41831,167), (1264,244), (1240,164), (17620,512)] (by decide +kernel)
private theorem r46383 : OptReplay.Span certDb 46383 46384 :=
  OptReplay.advanceRup certDb 46383 [(46382,238), (35883,207), (865,143), (5793,159), (1249,204), (35637,512)] (by decide +kernel)
private theorem r46384 : OptReplay.Span certDb 46384 46385 :=
  OptReplay.advanceRup certDb 46384 [(35883,207), (865,143), (861,199), (35772,175), (1249,204), (7409,192), (19049,237), (35637,158), (33774,512)] (by decide +kernel)
private theorem r46385 : OptReplay.Span certDb 46385 46386 :=
  OptReplay.advanceRup certDb 46385 [(24342,303), (635,279), (631,327), (46378,119), (46369,14), (25334,7), (40688,95), (38791,71), (46379,311), (7312,54), (41271,176), (36157,127), (27462,23), (1168,79), (22385,102), (1132,39), (29251,31), (1172,47), (34861,62), (34737,111), (45640,191), (7339,366), (4216,335), (4182,359), (46381,153), (7376,156), (43539,149), (1234,150), (46383,231), (7431,224), (844,241), (7438,244), (46384,239), (1261,236), (5640,221), (30903,223), (1255,512)] (by decide +kernel)
private theorem r46386 : OptReplay.Span certDb 46386 46387 :=
  OptReplay.advanceRup certDb 46386 [(1172,47), (20463,7), (44587,111), (23465,382), (7339,366), (3257,295), (3261,271), (13942,512)] (by decide +kernel)
private theorem r46387 : OptReplay.Span certDb 46387 46388 :=
  OptReplay.advanceRup certDb 46387 [(46386,103), (22385,15), (23600,63), (42154,319), (7315,512)] (by decide +kernel)
private theorem r46388 : OptReplay.Span certDb 46388 46389 :=
  OptReplay.advanceRup certDb 46388 [(45030,295), (45591,279), (3330,319), (13959,512)] (by decide +kernel)
private theorem r46389 : OptReplay.Span certDb 46389 46390 :=
  OptReplay.advanceRup certDb 46389 [(34439,71), (7279,114), (35316,35), (46387,55), (7312,310), (46388,383), (25950,94), (40688,15), (37117,63), (42154,319), (7315,512)] (by decide +kernel)
private theorem r46390 : OptReplay.Span certDb 46390 46391 :=
  OptReplay.advanceRup certDb 46390 [(23244,75), (43593,99), (35316,35), (34439,71), (46389,118), (37002,79), (34619,95), (1087,23), (1086,55), (38393,7), (1048,127), (32667,62), (19266,102), (18587,14), (7312,310), (6565,47), (1090,39), (45030,295), (13942,270), (42164,319), (755,279), (31940,512)] (by decide +kernel)
private theorem r46391 : OptReplay.Span certDb 46391 46392 :=
  OptReplay.advanceRup certDb 46391 [(1086,55), (46357,311), (7312,512)] (by decide +kernel)
private theorem r46392 : OptReplay.Span certDb 46392 46393 :=
  OptReplay.advanceRup certDb 46392 [(43593,99), (7279,114), (35316,35), (46385,343), (46390,30), (33939,7), (33537,127), (37949,103), (7336,358), (554,295), (383,383), (46391,119), (37951,38), (25950,94), (42192,23), (38354,15), (40021,270), (42154,319), (755,279), (729,303), (44102,311), (35099,512)] (by decide +kernel)
private theorem r46393 : OptReplay.Span certDb 46393 46394 :=
  OptReplay.advanceRup certDb 46393 [(46254,83), (27307,59), (44179,123), (1166,11), (35316,35), (1239,420), (1233,404), (7279,114), (43593,99), (23244,75), (41778,469), (35687,397), (22634,501), (44648,3), (34789,460), (27876,445), (37582,413), (46377,86), (46392,263), (7267,6), (38393,119), (33939,31), (25334,15), (20463,103), (44419,63), (7336,358), (13940,382), (7315,318), (45915,367), (3279,279), (13954,512)] (by decide +kernel)
private theorem r46394 : OptReplay.Span certDb 46394 46395 :=
  OptReplay.advanceRup certDb 46394 [(35316,35), (1239,420), (46365,26), (27307,59), (46393,18), (23782,115), (40685,75), (7047,67), (23355,500), (41445,444), (45496,512)] (by decide +kernel)
private theorem r46395 : OptReplay.Span certDb 46395 46396 :=
  OptReplay.advanceRup certDb 46395 [(2340,403), (2334,475), (148,459), (99,499), (27415,427), (46394,50), (43107,83), (1189,75), (7057,27), (19539,493), (43000,123), (1248,460), (1236,412), (40344,469), (38172,509), (27306,512)] (by decide +kernel)
private theorem r46396 : OptReplay.Span certDb 46396 46397 :=
  OptReplay.advanceRup certDb 46396 [(37514,79), (33939,31), (25334,15), (20463,103), (7278,270), (7336,358), (13940,382), (43938,335), (382,287), (39423,351), (16572,512)] (by decide +kernel)
private theorem r46397 : OptReplay.Span certDb 46397 46398 :=
  OptReplay.advanceRup certDb 46397 [(7336,358), (13940,382), (37823,279), (45915,367), (382,287), (3267,335), (384,351), (7339,110), (7333,94), (25742,15), (13954,118), (16572,78), (6473,512)] (by decide +kernel)
private theorem r46398 : OptReplay.Span certDb 46398 46399 :=
  OptReplay.advanceRup certDb 46398 [(1106,111), (6884,23), (7339,366), (24027,95), (38967,351), (7333,512)] (by decide +kernel)
private theorem r46399 : OptReplay.Span certDb 46399 46400 :=
  OptReplay.advanceRup certDb 46399 [(27225,39), (7278,270), (46398,79), (24374,94), (36313,63), (42560,55), (7315,318), (38488,111), (39237,351), (23657,358), (7339,366), (40775,287), (507,335), (16572,512)] (by decide +kernel)
private theorem r46400 : OptReplay.Span certDb 46400 46401 :=
  OptReplay.advanceRup certDb 46400 [(46396,87), (46397,102), (46399,14), (17282,118), (29161,512)] (by decide +kernel)
private theorem r46401 : OptReplay.Span certDb 46401 46402 :=
  OptReplay.advanceRup certDb 46401 [(38003,55), (46341,78), (38487,111), (1148,95), (7339,366), (7333,350), (38967,512)] (by decide +kernel)
private theorem r46402 : OptReplay.Span certDb 46402 46403 :=
  OptReplay.advanceRup certDb 46402 [(35907,413), (7267,6), (45746,71), (46396,87), (7328,342), (46400,30), (34831,39), (1059,127), (29335,15), (1135,103), (1225,23), (7278,270), (46401,119), (36206,94), (7281,110), (1148,79), (7014,47), (32550,63), (33395,205), (7315,318), (1249,206), (39237,351), (42427,311), (32930,221), (41271,176), (39740,149), (1234,150), (45814,215), (35876,239), (32868,159), (1252,212), (42526,175), (1243,172), (17251,231), (1258,228), (41279,254), (36811,197), (5975,157), (42978,223), (7408,192), (7376,152), (7427,216), (6092,512)] (by decide +kernel)
private theorem r46403 : OptReplay.Span certDb 46403 46404 :=
  OptReplay.advanceRup certDb 46403 [(33939,87), (1135,103), (7328,342), (7336,358), (46370,118), (42073,110), (38003,55), (38487,512)] (by decide +kernel)
private theorem r46404 : OptReplay.Span certDb 46404 46405 :=
  OptReplay.advanceRup certDb 46404 [(44557,103), (6477,95), (7336,358), (7333,350), (4509,512)] (by decide +kernel)
private theorem r46405 : OptReplay.Span certDb 46405 46406 :=
  OptReplay.advanceRup certDb 46405 [(34710,271), (4221,319), (7278,14), (7315,62), (45066,512)] (by decide +kernel)
private theorem r46406 : OptReplay.Span certDb 46406 46407 :=
  OptReplay.advanceRup certDb 46406 [(46405,367), (7339,110), (34709,318), (46404,119), (39237,351), (46370,86), (46369,14), (7333,94), (40688,512)] (by decide +kernel)
private theorem r46407 : OptReplay.Span certDb 46407 46408 :=
  OptReplay.advanceRup certDb 46407 [(690,259), (23548,267), (7450,290), (43585,79), (31981,15), (26628,63), (40359,38), (7278,270), (7315,318), (46329,119), (34280,335), (32341,512)] (by decide +kernel)
private theorem r46408 : OptReplay.Span certDb 46408 46409 :=
  OptReplay.advanceRup certDb 46408 [(23548,267), (46403,7), (46406,343), (7328,86), (33537,127), (37949,103), (7336,358), (383,383), (46407,111), (7339,366), (32130,15), (4186,319), (7278,270), (19460,512)] (by decide +kernel)
private theorem r46409 : OptReplay.Span certDb 46409 46410 :=
  OptReplay.advanceRup certDb 46409 [(7278,270), (755,279), (507,335), (32341,319), (7315,62), (13959,54), (41802,118), (1086,512)] (by decide +kernel)
private theorem r46410 : OptReplay.Span certDb 46410 46411 :=
  OptReplay.advanceRup certDb 46410 [(40688,95), (755,279), (3261,383), (31940,119), (13990,512)] (by decide +kernel)
private theorem r46411 : OptReplay.Span certDb 46411 46412 :=
  OptReplay.advanceRup certDb 46411 [(7328,86), (34439,71), (13990,382), (46387,55), (46388,512)] (by decide +kernel)
private theorem r46412 : OptReplay.Span certDb 46412 46413 :=
  OptReplay.advanceRup certDb 46412 [(7328,86), (46409,14), (25334,7), (40688,95), (7333,350), (43837,310), (46411,118), (1086,55), (1090,39), (43600,47), (45030,295), (13942,270), (42344,319), (46410,512)] (by decide +kernel)
private theorem r46413 : OptReplay.Span certDb 46413 46414 :=
  OptReplay.advanceRup certDb 46413 [(31981,382), (26750,95), (41805,351), (7333,512)] (by decide +kernel)
private theorem r46414 : OptReplay.Span certDb 46414 46415 :=
  OptReplay.advanceRup certDb 46414 [(7328,86), (46412,367), (7339,110), (35467,23), (41949,127), (46413,15), (7278,270), (38423,103), (755,279), (7273,6), (13954,118), (38393,512)] (by decide +kernel)
private theorem r46415 : OptReplay.Span certDb 46415 46416 :=
  OptReplay.advanceRup certDb 46415 [(36020,383), (7278,270), (46369,118), (44712,335), (41997,351), (34710,367), (43595,287), (7333,94), (16572,78), (7339,110), (6473,512)] (by decide +kernel)
private theorem r46416 : OptReplay.Span certDb 46416 46417 :=
  OptReplay.advanceRup certDb 46416 [(7339,110), (34709,318), (26750,95), (39237,351), (7333,512)] (by decide +kernel)
private theorem r46417 : OptReplay.Span certDb 46417 46418 :=
  OptReplay.advanceRup certDb 46417 [(690,259), (23548,267), (7450,290), (5242,283), (1206,59), (1181,83), (1214,35), (1189,75), (1239,420), (7298,66), (1248,460), (25424,493), (34323,508), (222,453), (37808,3), (44209,11), (7217,19), (21828,123), (38061,99), (46402,262), (46408,31), (46414,342), (46415,14), (46416,366), (46367,86), (25334,7), (40688,95), (46379,311), (7333,350), (34919,512)] (by decide +kernel)
private theorem r46418 : OptReplay.Span certDb 46418 46419 :=
  OptReplay.advanceRup certDb 46418 [(35907,413), (1236,26), (40774,11), (27415,427), (21911,445), (34865,19), (45574,420), (1233,404), (46326,429), (24343,469), (20265,512)] (by decide +kernel)
private theorem r46419 : OptReplay.Span certDb 46419 46420 :=
  OptReplay.advanceRup certDb 46419 [(46414,342), (635,279), (46415,14), (46416,366), (34710,271), (4221,319), (7315,62), (13959,54), (38808,95), (1200,47), (25129,7), (7333,350), (13942,294), (4754,512)] (by decide +kernel)
private theorem r46420 : OptReplay.Span certDb 46420 46421 :=
  OptReplay.advanceRup certDb 46420 [(46405,367), (7339,110), (34709,318), (46416,15), (39237,351), (46369,118), (7333,94), (6477,512)] (by decide +kernel)
private theorem r46421 : OptReplay.Span certDb 46421 46422 :=
  OptReplay.advanceRup certDb 46421 [(7339,110), (13954,118), (1086,55), (6477,95), (7312,310), (7333,350), (40019,512)] (by decide +kernel)
private theorem r46422 : OptReplay.Span certDb 46422 46423 :=
  OptReplay.advanceRup certDb 46422 [(33939,7), (37949,103), (33537,127), (7278,270), (755,279), (46421,366), (3261,383), (507,335), (32341,319), (7315,62), (32550,95), (26628,111), (20453,79), (45453,47), (45684,39), (19334,512)] (by decide +kernel)
private theorem r46423 : OptReplay.Span certDb 46423 46424 :=
  OptReplay.advanceRup certDb 46423 [(32611,19), (46419,30), (46420,343), (7328,86), (33939,7), (33537,127), (37949,103), (46422,14), (45066,63), (32130,110), (31019,47), (46413,366), (41372,512)] (by decide +kernel)
private theorem r46424 : OptReplay.Span certDb 46424 46425 :=
  OptReplay.advanceRup certDb 46424 [(33939,87), (34831,39), (29335,15), (1225,23), (7328,342), (7278,270), (46401,119), (36206,94), (7281,110), (32787,54), (34252,375), (33425,47), (32550,63), (37082,279), (7315,318), (13954,366), (45731,311), (46166,335), (13981,512)] (by decide +kernel)
private theorem r46425 : OptReplay.Span certDb 46425 46426 :=
  OptReplay.advanceRup certDb 46425 [(7278,270), (46399,103), (13940,382), (41434,335), (384,351), (39095,287), (37787,279), (3246,367), (7333,94), (16572,78), (7339,110), (13954,118), (6473,512)] (by decide +kernel)
private theorem r46426 : OptReplay.Span certDb 46426 46427 :=
  OptReplay.advanceRup certDb 46426 [(46425,14), (25334,87), (17282,118), (26555,95), (29161,103), (7333,350), (13940,382), (384,512)] (by decide +kernel)
private theorem r46427 : OptReplay.Span certDb 46427 46428 :=
  OptReplay.advanceRup certDb 46427 [(27415,427), (1248,460), (35907,413), (17762,501), (1236,26), (1263,114), (40774,11), (44179,123), (46418,98), (38657,83), (6621,59), (38658,35), (32611,19), (38629,3), (38424,66), (1239,420), (20076,493), (34323,508), (46423,263), (7267,6), (46424,31), (46426,343), (7328,86), (25334,15), (37514,79), (20463,103), (44419,63), (7278,270), (13940,382), (7315,318), (38466,287), (25949,351), (41461,335), (16572,512)] (by decide +kernel)
private theorem r46428 : OptReplay.Span certDb 46428 46429 :=
  OptReplay.advanceRup certDb 46428 [(46427,74), (1191,11), (1178,83), (41472,35), (1239,420), (45711,389), (40787,429), (24320,437), (25132,445), (24221,501), (1263,114), (32744,19), (1233,404), (41778,469), (34449,413), (20265,98), (39229,512)] (by decide +kernel)
private theorem r46429 : OptReplay.Span certDb 46429 46430 :=
  OptReplay.advanceRup certDb 46429 [(27415,427), (27317,451), (7502,322), (3597,299), (7488,424), (46321,465), (3560,347), (46323,488), (21868,507), (32466,505), (23533,497), (7570,472), (2426,417), (30569,409), (162,457), (168,393), (166,441), (690,259), (99,499), (148,459), (2334,475), (2340,403), (46324,307), (23548,267), (24076,330), (7450,290), (7460,394), (24314,371), (5242,283), (38363,411), (32123,442), (33475,419), (46328,107), (46362,42), (46395,91), (1254,476), (46417,51), (46428,512)] (by decide +kernel)
private theorem r46430 : OptReplay.Span certDb 46430 46431 :=
  OptReplay.advanceRup certDb 46430 [(46321,465), (27415,427), (27317,451), (21868,507), (7502,322), (3560,347), (3597,299), (7488,424), (32466,505), (46323,488), (23533,497), (7570,472), (2426,417), (46429,483), (7518,480), (38890,307), (33520,385), (19106,433), (21379,512)] (by decide +kernel)
private theorem r46431 : OptReplay.Span certDb 46431 46432 :=
  OptReplay.advanceRup certDb 46431 [(32466,505), (41431,473), (19457,441), (34794,489), (14116,512)] (by decide +kernel)
private theorem r46432 : OptReplay.Span certDb 46432 46433 :=
  OptReplay.advanceRup certDb 46432 [(1191,11), (1178,83), (41472,35), (1239,420), (45711,389), (40787,429), (24320,437), (25132,445), (24221,501), (1263,114), (32744,19), (1233,404), (41778,469), (34449,413), (20265,98), (39229,512)] (by decide +kernel)
private theorem r46433 : OptReplay.Span certDb 46433 46434 :=
  OptReplay.advanceRup certDb 46433 [(46426,343), (7328,86), (25334,15), (37514,79), (20463,103), (44419,63), (7278,270), (13940,382), (7315,318), (38466,287), (25949,351), (41461,335), (16572,512)] (by decide +kernel)
private theorem r46434 : OptReplay.Span certDb 46434 46435 :=
  OptReplay.advanceRup certDb 46434 [(7267,6), (45746,71), (46433,30), (33939,87), (29335,15), (7328,342), (7278,270), (46401,119), (36206,94), (32550,63), (7315,318), (39237,351), (13969,294), (42421,367), (38370,279), (13954,512)] (by decide +kernel)
private theorem r46435 : OptReplay.Span certDb 46435 46436 :=
  OptReplay.advanceRup certDb 46435 [(46420,343), (7328,86), (33939,7), (33537,127), (37949,103), (46422,14), (40688,95), (32130,110), (45066,63), (7333,350), (31981,382), (7315,318), (25949,512)] (by decide +kernel)
private theorem r46436 : OptReplay.Span certDb 46436 46437 :=
  OptReplay.advanceRup certDb 46436 [(34439,71), (7300,38), (35793,127), (42192,23), (39655,512)] (by decide +kernel)
private theorem r46437 : OptReplay.Span certDb 46437 46438 :=
  OptReplay.advanceRup certDb 46437 [(1090,119), (1132,55), (13990,382), (7312,310), (46388,512)] (by decide +kernel)
private theorem r46438 : OptReplay.Span certDb 46438 46439 :=
  OptReplay.advanceRup certDb 46438 [(7376,152), (1237,158), (44934,215), (7420,208), (6008,169), (7390,172), (869,205), (40343,512)] (by decide +kernel)
private theorem r46439 : OptReplay.Span certDb 46439 46440 :=
  OptReplay.advanceRup certDb 46439 [(45640,191), (1261,236), (19043,229), (7430,224), (46438,156), (43539,149), (17617,205), (1234,150), (1249,206), (33770,247), (31052,221), (1264,244), (1255,222), (30903,512)] (by decide +kernel)
private theorem r46440 : OptReplay.Span certDb 46440 46441 :=
  OptReplay.advanceRup certDb 46440 [(45640,191), (43539,149), (1234,150), (46383,231), (7431,224), (46384,512)] (by decide +kernel)
private theorem r46441 : OptReplay.Span certDb 46441 46442 :=
  OptReplay.advanceRup certDb 46441 [(5793,231), (46384,512)] (by decide +kernel)
private theorem r46442 : OptReplay.Span certDb 46442 46443 :=
  OptReplay.advanceRup certDb 46442 [(46441,151), (7370,144), (1040,137), (6026,161), (5740,241), (7360,142), (41268,230), (34884,512)] (by decide +kernel)
private theorem r46443 : OptReplay.Span certDb 46443 46444 :=
  OptReplay.advanceRup certDb 46443 [(25334,7), (7273,102), (40688,95), (46436,62), (34439,71), (383,359), (391,303), (3300,271), (41805,366), (24330,310), (377,375), (3299,279), (25949,319), (3239,295), (45477,327), (46388,54), (31940,119), (32569,23), (1200,47), (34737,111), (1168,79), (45640,191), (46439,238), (46440,157), (7376,152), (1237,158), (46442,225), (7431,230), (890,207), (34017,247), (5793,151), (5790,175), (1249,204), (45870,214), (44246,512)] (by decide +kernel)
private theorem r46444 : OptReplay.Span certDb 46444 46445 :=
  OptReplay.advanceRup certDb 46444 [(40688,95), (46436,62), (25334,7), (34439,71), (7273,102), (46437,39), (46443,383), (31981,111), (13990,118), (31333,55), (1087,23), (37002,79), (43600,47), (35357,247), (35354,245), (7438,240), (43580,156), (36683,221), (1255,222), (42895,255), (34922,215), (7443,248), (7420,208), (798,512)] (by decide +kernel)
private theorem r46445 : OptReplay.Span certDb 46445 46446 :=
  OptReplay.advanceRup certDb 46445 [(36157,55), (31850,382), (7312,310), (46388,512)] (by decide +kernel)
private theorem r46446 : OptReplay.Span certDb 46446 46447 :=
  OptReplay.advanceRup certDb 46446 [(46445,127), (40688,95), (46444,351), (7333,512)] (by decide +kernel)
private theorem r46447 : OptReplay.Span certDb 46447 46448 :=
  OptReplay.advanceRup certDb 46447 [(7328,86), (46446,15), (7278,270), (46409,367), (755,279), (7339,110), (13954,118), (32667,62), (6480,512)] (by decide +kernel)
private theorem r46448 : OptReplay.Span certDb 46448 46449 :=
  OptReplay.advanceRup certDb 46448 [(45640,191), (43539,149), (46440,239), (1234,150), (1261,236), (17617,205), (1249,206), (33770,247), (31052,221), (1264,244), (1255,222), (30903,512)] (by decide +kernel)
private theorem r46449 : OptReplay.Span certDb 46449 46450 :=
  OptReplay.advanceRup certDb 46449 [(1255,222), (30901,239), (918,207), (33762,205), (1249,512)] (by decide +kernel)
private theorem r46450 : OptReplay.Span certDb 46450 46451 :=
  OptReplay.advanceRup certDb 46450 [(1237,158), (45640,191), (46449,220), (36480,253), (31056,206), (45485,238), (34999,172), (31052,237), (5820,151), (35742,255), (858,175), (5679,189), (16477,512)] (by decide +kernel)
private theorem r46451 : OptReplay.Span certDb 46451 46452 :=
  OptReplay.advanceRup certDb 46451 [(31056,206), (31052,237), (45880,239), (1261,512)] (by decide +kernel)
private theorem r46452 : OptReplay.Span certDb 46452 46453 :=
  OptReplay.advanceRup certDb 46452 [(24962,79), (1201,39), (1200,47), (34439,71), (23600,102), (36157,127), (46448,157), (7376,152), (1237,158), (46450,245), (1264,246), (46451,221), (1255,222), (36934,204), (5610,151), (30901,239), (45519,189), (7370,144), (7404,184), (1015,512)] (by decide +kernel)
private theorem r46453 : OptReplay.Span certDb 46453 46454 :=
  OptReplay.advanceRup certDb 46453 [(33863,207), (36328,239), (819,167), (820,143), (1249,204), (1261,236), (7381,160), (7360,136), (869,173), (1028,169), (7390,512)] (by decide +kernel)
private theorem r46454 : OptReplay.Span certDb 46454 46455 :=
  OptReplay.advanceRup certDb 46454 [(19043,229), (1258,230), (817,167), (34048,512)] (by decide +kernel)
private theorem r46455 : OptReplay.Span certDb 46455 46456 :=
  OptReplay.advanceRup certDb 46455 [(44780,191), (46453,223), (1255,220), (46454,237), (1261,238), (33580,207), (19250,185), (34017,231), (1249,204), (7404,188), (1258,228), (5963,512)] (by decide +kernel)
private theorem r46456 : OptReplay.Span certDb 46456 46457 :=
  OptReplay.advanceRup certDb 46456 [(1255,220), (33482,205), (834,141), (1249,206), (7359,136), (33742,231), (34438,151), (35742,255), (7431,224), (7370,144), (7443,248), (41673,512)] (by decide +kernel)
private theorem r46457 : OptReplay.Span certDb 46457 46458 :=
  OptReplay.advanceRup certDb 46457 [(46456,222), (42061,207), (1249,204), (34436,149), (34409,151), (1234,512)] (by decide +kernel)
private theorem r46458 : OptReplay.Span certDb 46458 46459 :=
  OptReplay.advanceRup certDb 46458 [(27415,427), (7488,298), (7504,330), (673,267), (7460,394), (2358,475), (1254,476), (7518,482), (158,403), (32123,442), (33475,419), (46328,107), (99,499), (38363,411), (46432,75), (1248,460), (35907,413), (43561,397), (21911,445), (17762,501), (46418,98), (1236,26), (1263,114), (1067,123), (38657,83), (6621,59), (38658,35), (6966,11), (32611,19), (38629,3), (1239,420), (1233,404), (46326,429), (45711,389), (17797,508), (23690,485), (46434,262), (46435,31), (46447,342), (36020,383), (24342,303), (635,279), (631,327), (46415,14), (46416,366), (34710,271), (4221,319), (4182,359), (7315,62), (13959,54), (38808,95), (32569,23), (6563,119), (1200,47), (1201,39), (25129,7), (34737,111), (24962,79), (7333,350), (4754,295), (46452,87), (31853,103), (46455,247), (1264,244), (46457,239), (1261,236), (19043,229), (33772,205), (34524,193), (1258,230), (1249,206), (7409,198), (888,512)] (by decide +kernel)
private theorem r46459 : OptReplay.Span certDb 46459 46460 :=
  OptReplay.advanceRup certDb 46459 [(7328,342), (46367,367), (46416,512)] (by decide +kernel)
private theorem r46460 : OptReplay.Span certDb 46460 46461 :=
  OptReplay.advanceRup certDb 46460 [(635,279), (4509,359), (583,335), (4746,319), (7336,102), (32173,55), (13959,512)] (by decide +kernel)
private theorem r46461 : OptReplay.Span certDb 46461 46462 :=
  OptReplay.advanceRup certDb 46461 [(25949,383), (31981,111), (7339,366), (13987,334), (4203,512)] (by decide +kernel)
private theorem r46462 : OptReplay.Span certDb 46462 46463 :=
  OptReplay.advanceRup certDb 46462 [(46461,319), (13959,278), (3806,375), (3299,383), (22527,335), (31981,111), (13987,512)] (by decide +kernel)
private theorem r46463 : OptReplay.Span certDb 46463 46464 :=
  OptReplay.advanceRup certDb 46463 [(46462,358), (383,383), (4517,319), (31981,111), (13959,278), (7339,366), (4197,512)] (by decide +kernel)
private theorem r46464 : OptReplay.Span certDb 46464 46465 :=
  OptReplay.advanceRup certDb 46464 [(35907,413), (46459,86), (34439,71), (40688,95), (7333,350), (46436,62), (46460,343), (46463,54), (6563,119), (1201,39), (36157,127), (13990,382), (46443,512)] (by decide +kernel)
private theorem r46465 : OptReplay.Span certDb 46465 46466 :=
  OptReplay.advanceRup certDb 46465 [(46464,15), (7278,270), (46415,343), (755,279), (7328,86), (46409,367), (7339,110), (13954,118), (32667,62), (6480,512)] (by decide +kernel)
private theorem r46466 : OptReplay.Span certDb 46466 46467 :=
  OptReplay.advanceRup certDb 46466 [(729,303), (44102,311), (28691,335), (7496,512)] (by decide +kernel)
private theorem r46467 : OptReplay.Span certDb 46467 46468 :=
  OptReplay.advanceRup certDb 46467 [(46465,30), (46420,343), (7328,86), (33939,7), (33537,127), (37949,103), (7336,358), (383,383), (46466,271), (7278,14), (32130,110), (31981,512)] (by decide +kernel)
private theorem r46468 : OptReplay.Span certDb 46468 46469 :=
  OptReplay.advanceRup certDb 46468 [(27415,427), (7488,298), (7504,330), (673,267), (7460,394), (2358,475), (1254,476), (7518,482), (158,403), (32123,442), (33475,419), (46328,107), (46458,50), (1206,59), (1181,83), (1214,35), (1189,75), (7298,66), (1239,420), (1248,460), (37808,3), (44209,11), (7217,19), (40787,429), (225,397), (25424,493), (17797,508), (24343,469), (21828,123), (38061,99), (19786,485), (46434,262), (46467,512)] (by decide +kernel)
private theorem r46469 : OptReplay.Span certDb 46469 46470 :=
  OptReplay.advanceRup certDb 46469 [(38791,71), (40688,95), (7319,326), (7333,350), (31869,375), (39045,287), (34504,31), (7291,512)] (by decide +kernel)
private theorem r46470 : OptReplay.Span certDb 46470 46471 :=
  OptReplay.advanceRup certDb 46470 [(46469,87), (7328,342), (46367,367), (46339,78), (7339,110), (43588,512)] (by decide +kernel)
private theorem r46471 : OptReplay.Span certDb 46471 46472 :=
  OptReplay.advanceRup certDb 46471 [(36020,383), (631,327), (41997,351), (34710,367), (43595,287), (7319,70), (7333,94), (7339,110), (7291,30), (6718,512)] (by decide +kernel)
private theorem r46472 : OptReplay.Span certDb 46472 46473 :=
  OptReplay.advanceRup certDb 46472 [(46470,15), (7278,270), (739,295), (46471,343), (7328,86), (27365,287), (46466,359), (7291,30), (7336,102), (33939,7), (37949,512)] (by decide +kernel)
private theorem r46473 : OptReplay.Span certDb 46473 46474 :=
  OptReplay.advanceRup certDb 46473 [(33939,31), (38393,119), (20463,103), (44419,63), (7291,286), (7342,374), (7315,318), (43589,512)] (by decide +kernel)
private theorem r46474 : OptReplay.Span certDb 46474 46475 :=
  OptReplay.advanceRup certDb 46474 [(42777,83), (7278,270), (46473,87), (7328,342), (584,351), (40454,287), (7333,94), (7291,30), (32550,63), (1135,103), (46401,119), (41801,375), (7342,512)] (by decide +kernel)
private theorem r46475 : OptReplay.Span certDb 46475 46476 :=
  OptReplay.advanceRup certDb 46475 [(46474,14), (29335,31), (25742,111), (26555,95), (7291,286), (7339,366), (7333,350), (3746,375), (36223,512)] (by decide +kernel)
private theorem r46476 : OptReplay.Span certDb 46476 46477 :=
  OptReplay.advanceRup certDb 46476 [(27415,427), (7518,482), (7488,298), (7504,330), (673,267), (7460,394), (2358,475), (158,403), (32123,442), (33475,419), (46328,107), (99,499), (38363,411), (1254,476), (46468,43), (1242,428), (46326,18), (40787,421), (33436,74), (40685,27), (42777,83), (1239,34), (1236,412), (31447,115), (40811,3), (41463,122), (224,445), (23355,500), (43463,67), (45653,11), (45512,405), (45517,59), (22764,437), (21392,50), (1141,99), (46472,263), (7267,6), (45746,71), (7319,326), (46475,512)] (by decide +kernel)
private theorem r46477 : OptReplay.Span certDb 46477 46478 :=
  OptReplay.advanceRup certDb 46477 [(29335,31), (25742,111), (25129,55), (7291,286), (7339,366), (7312,310), (38454,512)] (by decide +kernel)
private theorem r46478 : OptReplay.Span certDb 46478 46479 :=
  OptReplay.advanceRup certDb 46478 [(45746,71), (41452,51), (46365,43), (33436,74), (26507,59), (38743,83), (1158,67), (7319,326), (46477,15), (7278,270), (46473,87), (7328,342), (4954,295), (40454,287), (32406,367), (7291,30), (7339,110), (34831,39), (1135,103), (42031,79), (44430,94), (6755,63), (6477,119), (41801,375), (7342,512)] (by decide +kernel)
private theorem r46479 : OptReplay.Span certDb 46479 46480 :=
  OptReplay.advanceRup certDb 46479 [(45446,3), (46478,114), (41439,51), (25633,35), (46365,43), (7268,512)] (by decide +kernel)
private theorem r46480 : OptReplay.Span certDb 46480 46481 :=
  OptReplay.advanceRup certDb 46480 [(44216,83), (41855,99), (44255,512)] (by decide +kernel)
private theorem r46481 : OptReplay.Span certDb 46481 46482 :=
  OptReplay.advanceRup certDb 46481 [(44179,123), (27307,59), (40685,75), (7047,67), (44669,42), (1248,460), (20120,115), (46297,501), (23355,512)] (by decide +kernel)
private theorem r46482 : OptReplay.Span certDb 46482 46483 :=
  OptReplay.advanceRup certDb 46482 [(46481,27), (46480,11), (45446,3), (7267,6), (46479,512)] (by decide +kernel)
private theorem r46483 : OptReplay.Span certDb 46483 46484 :=
  OptReplay.advanceRup certDb 46483 [(45746,71), (46480,11), (33436,74), (44669,122), (38743,83), (1158,67), (6389,99), (7319,326), (631,343), (24431,359), (7328,86), (7336,102), (20463,512)] (by decide +kernel)
private theorem r46484 : OptReplay.Span certDb 46484 46485 :=
  OptReplay.advanceRup certDb 46484 [(32391,98), (46365,50), (1095,115), (41452,512)] (by decide +kernel)
private theorem r46485 : OptReplay.Span certDb 46485 46486 :=
  OptReplay.advanceRup certDb 46485 [(681,295), (631,343), (24431,359), (7328,86), (7336,102), (37949,31), (7291,286), (39045,374), (34707,311), (27365,271), (3766,367), (7312,54), (7278,14), (7339,110), (34737,512)] (by decide +kernel)
private theorem r46486 : OptReplay.Span certDb 46486 46487 :=
  OptReplay.advanceRup certDb 46486 [(7328,86), (34439,30), (38791,15), (37949,103), (7278,270), (7336,358), (46466,512)] (by decide +kernel)
private theorem r46487 : OptReplay.Span certDb 46487 46488 :=
  OptReplay.advanceRup certDb 46487 [(34439,30), (46391,102), (37949,512)] (by decide +kernel)
private theorem r46488 : OptReplay.Span certDb 46488 46489 :=
  OptReplay.advanceRup certDb 46488 [(46480,11), (46481,27), (46482,262), (46484,43), (33436,74), (44669,122), (26507,59), (38743,83), (46483,7), (7037,51), (1158,67), (6389,99), (27817,115), (23355,500), (31038,335), (46485,327), (7319,70), (46486,342), (32340,375), (7342,118), (46487,87), (46355,311), (7312,54), (6486,111), (1081,103), (7339,366), (7336,358), (4182,512)] (by decide +kernel)
private theorem r46489 : OptReplay.Span certDb 46489 46490 :=
  OptReplay.advanceRup certDb 46489 [(41778,469), (40120,461), (18030,512)] (by decide +kernel)
private theorem r46490 : OptReplay.Span certDb 46490 46491 :=
  OptReplay.advanceRup certDb 46490 [(7328,342), (46370,118), (46355,311), (24342,303), (635,279), (46368,15), (7312,54), (7278,270), (1088,39), (739,295), (35099,318), (45451,512)] (by decide +kernel)
private theorem r46491 : OptReplay.Span certDb 46491 46492 :=
  OptReplay.advanceRup certDb 46491 [(46487,71), (1087,23), (1086,55), (46391,102), (7312,310), (37949,31), (38423,14), (44557,111), (7339,366), (42173,350), (46460,343), (46463,512)] (by decide +kernel)
private theorem r46492 : OptReplay.Span certDb 46492 46493 :=
  OptReplay.advanceRup certDb 46492 [(383,359), (45663,110), (46388,30), (7336,102), (37795,512)] (by decide +kernel)
private theorem r46493 : OptReplay.Span certDb 46493 46494 :=
  OptReplay.advanceRup certDb 46493 [(40688,15), (37117,63), (42154,319), (7315,512)] (by decide +kernel)
private theorem r46494 : OptReplay.Span certDb 46494 46495 :=
  OptReplay.advanceRup certDb 46494 [(44651,123), (43593,99), (23244,75), (46490,86), (46491,119), (7279,114), (46486,71), (46493,95), (25950,382), (383,359), (45663,110), (7336,102), (37699,39), (39402,55), (7312,310), (46492,512)] (by decide +kernel)
private theorem r46495 : OptReplay.Span certDb 46495 46496 :=
  OptReplay.advanceRup certDb 46495 [(38791,71), (628,335), (33943,350), (4527,359), (32077,39), (46460,30), (39539,512)] (by decide +kernel)
private theorem r46496 : OptReplay.Span certDb 46496 46497 :=
  OptReplay.advanceRup certDb 46496 [(23244,75), (43593,99), (44651,123), (46490,86), (46491,119), (46494,342), (46369,14), (38791,71), (46495,311), (7312,54), (34919,351), (33951,31), (34122,39), (34737,111), (45451,319), (7339,366), (34281,295), (7487,326), (631,512)] (by decide +kernel)
private theorem r46497 : OptReplay.Span certDb 46497 46498 :=
  OptReplay.advanceRup certDb 46497 [(36206,94), (17282,15), (46369,343), (7328,86), (46493,512)] (by decide +kernel)
private theorem r46498 : OptReplay.Span certDb 46498 46499 :=
  OptReplay.advanceRup certDb 46498 [(44998,215), (35876,151), (857,199), (41285,512)] (by decide +kernel)
private theorem r46499 : OptReplay.Span certDb 46499 46500 :=
  OptReplay.advanceRup certDb 46499 [(1234,148), (41280,158), (40007,512)] (by decide +kernel)
private theorem r46500 : OptReplay.Span certDb 46500 46501 :=
  OptReplay.advanceRup certDb 46500 [(45018,191), (1246,188), (46498,207), (1249,204), (46499,150), (33596,223), (33585,253), (7427,216), (8904,212), (42782,512)] (by decide +kernel)
private theorem r46501 : OptReplay.Span certDb 46501 46502 :=
  OptReplay.advanceRup certDb 46501 [(5500,209), (801,169), (7419,212), (7390,172), (959,512)] (by decide +kernel)
private theorem r46502 : OptReplay.Span certDb 46502 46503 :=
  OptReplay.advanceRup certDb 46502 [(45001,215), (45735,175), (41269,512)] (by decide +kernel)
private theorem r46503 : OptReplay.Span certDb 46503 46504 :=
  OptReplay.advanceRup certDb 46503 [(46501,249), (7443,254), (45001,215), (42978,223), (1252,212), (7427,216), (42782,512)] (by decide +kernel)
private theorem r46504 : OptReplay.Span certDb 46504 46505 :=
  OptReplay.advanceRup certDb 46504 [(40510,191), (42978,223), (39406,157), (41497,158), (7427,216), (34070,231), (7376,152), (5710,241), (6097,161), (41268,512)] (by decide +kernel)
private theorem r46505 : OptReplay.Span certDb 46505 46506 :=
  OptReplay.advanceRup certDb 46505 [(46500,239), (7435,232), (46503,205), (1249,206), (42783,212), (44998,215), (42774,143), (7367,150), (46504,255), (7443,248), (40422,167), (5506,161), (7381,512)] (by decide +kernel)
private theorem r46506 : OptReplay.Span certDb 46506 46507 :=
  OptReplay.advanceRup certDb 46506 [(43593,99), (44651,123), (46496,6), (45746,71), (46497,118), (38393,87), (7328,342), (46355,311), (46336,351), (36020,383), (24342,303), (635,279), (631,327), (7312,54), (41271,176), (37852,47), (25129,15), (38003,31), (38356,39), (38387,127), (1081,103), (1089,23), (7278,270), (32083,295), (7336,358), (37825,367), (43595,287), (44712,335), (32347,375), (7339,110), (37406,94), (6489,63), (38395,79), (46505,246), (34847,213), (1252,214), (7419,208), (822,151), (972,145), (7370,512)] (by decide +kernel)
private theorem r46507 : OptReplay.Span certDb 46507 46508 :=
  OptReplay.advanceRup certDb 46507 [(7328,342), (633,279), (7267,6), (45746,71), (7336,358), (13940,30), (4524,327), (1225,23), (16551,512)] (by decide +kernel)
private theorem r46508 : OptReplay.Span certDb 46508 46509 :=
  OptReplay.advanceRup certDb 46508 [(7267,6), (38393,87), (43594,55), (7312,310), (46507,102), (29161,15), (44557,111), (42067,512)] (by decide +kernel)
private theorem r46509 : OptReplay.Span certDb 46509 46510 :=
  OptReplay.advanceRup certDb 46509 [(39261,279), (38459,287), (45557,327), (13954,366), (38837,512)] (by decide +kernel)
private theorem r46510 : OptReplay.Span certDb 46510 46511 :=
  OptReplay.advanceRup certDb 46510 [(1135,31), (42560,512)] (by decide +kernel)
private theorem r46511 : OptReplay.Span certDb 46511 46512 :=
  OptReplay.advanceRup certDb 46511 [(7267,6), (45746,71), (673,267), (46508,119), (36206,94), (17282,15), (38304,39), (7278,270), (34252,375), (46509,311), (7312,54), (46510,103), (7336,358), (13940,30), (16593,294), (33939,87), (1225,23), (34515,335), (32351,279), (16551,326), (24430,512)] (by decide +kernel)
private theorem r46512 : OptReplay.Span certDb 46512 46513 :=
  OptReplay.advanceRup certDb 46512 [(39423,351), (45002,367), (43938,335), (13954,278), (21497,295), (35644,311), (3279,319), (38787,512)] (by decide +kernel)
private theorem r46513 : OptReplay.Span certDb 46513 46514 :=
  OptReplay.advanceRup certDb 46513 [(36206,94), (17282,15), (7278,270), (46512,359), (7336,102), (20463,87), (46510,55), (7328,342), (7312,310), (4222,367), (628,335), (37787,279), (13954,512)] (by decide +kernel)
private theorem r46514 : OptReplay.Span certDb 46514 46515 :=
  OptReplay.advanceRup certDb 46514 [(3307,319), (3244,367), (7315,62), (45083,111), (7339,512)] (by decide +kernel)
private theorem r46515 : OptReplay.Span certDb 46515 46516 :=
  OptReplay.advanceRup certDb 46515 [(27415,427), (21868,507), (21379,432), (46431,425), (7488,298), (7504,330), (673,267), (24283,347), (41754,259), (33818,393), (22420,481), (19457,441), (19138,384), (34685,417), (25964,459), (7460,394), (7518,482), (38704,497), (33507,409), (38363,411), (32123,442), (33475,419), (158,403), (2358,475), (99,499), (46328,107), (46476,90), (46488,19), (45574,420), (1233,404), (44651,123), (46326,429), (41778,469), (35687,397), (1242,42), (35316,35), (46489,413), (36913,460), (1236,26), (31666,508), (1166,11), (27307,59), (7057,51), (46254,83), (37384,501), (43593,99), (27748,3), (46506,263), (7267,6), (45746,71), (46511,382), (46513,118), (38393,87), (7328,342), (46514,311), (7312,54), (23500,327), (25129,15), (1089,23), (16551,278), (7278,270), (4945,335), (37787,512)] (by decide +kernel)
private theorem r46516 : OptReplay.Span certDb 46516 46517 :=
  OptReplay.advanceRup certDb 46516 [(46430,448), (46321,465), (27415,427), (27317,451), (21868,507), (21379,432), (46431,425), (41754,259), (7488,298), (3597,323), (3612,283), (42358,371), (24283,347), (46515,504), (33530,385), (14087,402), (19967,459), (2357,475), (45080,473), (7516,512)] (by decide +kernel)
private theorem r46517 : OptReplay.Span certDb 46517 46518 :=
  OptReplay.advanceRup certDb 46517 [(196,457), (200,385), (44742,417), (40551,441), (14116,488), (44737,425), (19106,433), (7558,512)] (by decide +kernel)
private theorem r46518 : OptReplay.Span certDb 46518 46519 :=
  OptReplay.advanceRup certDb 46518 [(3597,323), (671,331), (7504,512)] (by decide +kernel)
private theorem r46519 : OptReplay.Span certDb 46519 46520 :=
  OptReplay.advanceRup certDb 46519 [(46321,465), (27415,427), (27317,451), (21868,507), (46430,448), (46516,306), (31791,259), (46517,481), (7518,482), (2334,475), (2340,403), (14087,384), (46518,299), (7488,424), (32188,347), (34023,433), (7516,472), (44744,512)] (by decide +kernel)
private theorem r46520 : OptReplay.Span certDb 46520 46521 :=
  OptReplay.advanceRup certDb 46520 [(27415,427), (27317,451), (676,305), (29419,321), (24982,297), (582,353), (20117,290), (712,283), (23563,267), (46317,307), (711,299), (612,347), (7464,330), (21379,432), (7488,424), (24964,323), (7502,448), (45705,474), (38689,481), (2334,483), (7518,512)] (by decide +kernel)
private theorem r46521 : OptReplay.Span certDb 46521 46522 :=
  OptReplay.advanceRup certDb 46521 [(29419,321), (754,265), (446,377), (753,273), (582,353), (38033,289), (46311,490), (676,305), (24982,297), (24149,337), (45072,345), (21868,507), (27415,427), (27317,451), (46315,355), (46321,465), (46520,315), (46519,338), (24629,323), (651,307), (423,299), (7502,448), (21379,432), (7488,424), (46431,512)] (by decide +kernel)
private theorem r46522 : OptReplay.Span certDb 46522 46523 :=
  OptReplay.advanceRup certDb 46522 [(27317,451), (21385,458), (45705,474), (31772,512)] (by decide +kernel)
private theorem r46523 : OptReplay.Span certDb 46523 46524 :=
  OptReplay.advanceRup certDb 46523 [(37345,395), (676,305), (582,353), (446,377), (754,265), (29419,321), (24629,323), (651,307), (25298,347), (653,259), (26709,371), (43324,290), (423,299), (5039,267), (21379,432), (7460,392), (46522,426), (28426,419), (24030,465), (31144,505), (33818,449), (7502,450), (19407,481), (28486,483), (7518,512)] (by decide +kernel)
private theorem r46524 : OptReplay.Span certDb 46524 46525 :=
  OptReplay.advanceRup certDb 46524 [(280,401), (38517,473), (7538,392), (7516,346), (24030,258), (3558,512)] (by decide +kernel)
private theorem r46525 : OptReplay.Span certDb 46525 46526 :=
  OptReplay.advanceRup certDb 46525 [(28426,419), (37345,395), (45072,345), (28486,483), (2362,475), (7518,480), (115,497), (46524,488), (46284,322), (46282,512)] (by decide +kernel)
private theorem r46526 : OptReplay.Span certDb 46526 46527 :=
  OptReplay.advanceRup certDb 46526 [(690,259), (23548,267), (46280,512)] (by decide +kernel)
private theorem r46527 : OptReplay.Span certDb 46527 46528 :=
  OptReplay.advanceRup certDb 46527 [(7510,464), (676,305), (21379,432), (279,425), (28426,419), (38362,507), (37345,395), (7491,330), (46525,451), (46526,323), (7502,448), (278,385), (43646,392), (42766,417), (23326,258), (2127,497), (7478,290), (3569,347), (3501,371), (23413,512)] (by decide +kernel)
private theorem r46528 : OptReplay.Span certDb 46528 46529 :=
  OptReplay.advanceRup certDb 46528 [(38362,507), (7510,464), (37345,395), (676,305), (21379,432), (46527,298), (3597,323), (42358,371), (24283,347), (7504,330), (673,267), (7460,392), (37919,473), (24035,449), (14127,496), (32255,512)] (by decide +kernel)
private theorem r46529 : OptReplay.Span certDb 46529 46530 :=
  OptReplay.advanceRup certDb 46529 [(28426,419), (38362,507), (37345,395), (27312,267), (7460,392), (24035,449), (7502,450), (2362,475), (7516,472), (14108,440), (19543,512)] (by decide +kernel)
private theorem r46530 : OptReplay.Span certDb 46530 46531 :=
  OptReplay.advanceRup certDb 46530 [(37920,473), (124,497), (14127,512)] (by decide +kernel)
private theorem r46531 : OptReplay.Span certDb 46531 46532 :=
  OptReplay.advanceRup certDb 46531 [(46530,393), (14127,496), (7539,408), (2131,425), (31832,385), (14086,512)] (by decide +kernel)
private theorem r46532 : OptReplay.Span certDb 46532 46533 :=
  OptReplay.advanceRup certDb 46532 [(7510,464), (37345,395), (45072,345), (38362,507), (28426,419), (46528,306), (486,371), (31791,259), (46518,299), (32188,347), (46529,322), (5238,291), (7478,416), (42324,441), (45416,457), (46531,472), (2820,385), (2816,425), (23326,512)] (by decide +kernel)
private theorem r46533 : OptReplay.Span certDb 46533 46534 :=
  OptReplay.advanceRup certDb 46533 [(7518,480), (27317,451), (46518,299), (7488,424), (2643,449), (2089,497), (2646,417), (7502,322), (38890,512)] (by decide +kernel)
private theorem r46534 : OptReplay.Span certDb 46534 46535 :=
  OptReplay.advanceRup certDb 46534 [(27317,451), (21385,458), (148,483), (7518,480), (46533,307), (21379,432), (279,425), (7488,298), (3597,323), (7502,448), (22420,504), (34987,512)] (by decide +kernel)
private theorem r46535 : OptReplay.Span certDb 46535 46536 :=
  OptReplay.advanceRup certDb 46535 [(46528,306), (46532,314), (46317,512)] (by decide +kernel)
private theorem r46536 : OptReplay.Span certDb 46536 46537 :=
  OptReplay.advanceRup certDb 46536 [(676,305), (29419,321), (24982,297), (582,353), (446,377), (754,265), (46523,339), (7510,464), (46534,426), (46535,512)] (by decide +kernel)
private theorem r46537 : OptReplay.Span certDb 46537 46538 :=
  OptReplay.advanceRup certDb 46537 [(362,385), (42766,512)] (by decide +kernel)
private theorem r46538 : OptReplay.Span certDb 46538 46539 :=
  OptReplay.advanceRup certDb 46538 [(46537,417), (24480,259), (24030,298), (7478,290), (3534,347), (32531,512)] (by decide +kernel)
private theorem r46539 : OptReplay.Span certDb 46539 46540 :=
  OptReplay.advanceRup certDb 46539 [(29419,321), (754,265), (446,377), (753,273), (582,353), (38033,289), (45072,345), (24149,337), (24982,297), (676,305), (46311,490), (46521,467), (37345,395), (46536,354), (3555,267), (418,283), (35825,307), (46309,339), (7460,392), (21379,432), (7510,464), (2971,409), (279,425), (275,457), (46538,418), (28426,427), (38359,402), (7488,298), (2366,475), (3542,331), (14096,512)] (by decide +kernel)
private theorem r46540 : OptReplay.Span certDb 46540 46541 :=
  OptReplay.advanceRup certDb 46540 [(22749,451), (45529,403), (21381,512)] (by decide +kernel)
private theorem r46541 : OptReplay.Span certDb 46541 46542 :=
  OptReplay.advanceRup certDb 46541 [(28486,483), (7518,480), (115,497), (40732,473), (39047,512)] (by decide +kernel)
private theorem r46542 : OptReplay.Span certDb 46542 46543 :=
  OptReplay.advanceRup certDb 46542 [(21381,402), (28597,507), (21382,410), (21384,498), (332,443), (36654,512)] (by decide +kernel)
private theorem r46543 : OptReplay.Span certDb 46543 46544 :=
  OptReplay.advanceRup certDb 46543 [(28449,11), (1157,83), (1161,59), (1158,75), (42153,18), (6618,115), (25392,492), (25393,512)] (by decide +kernel)
private theorem r46544 : OptReplay.Span certDb 46544 46545 :=
  OptReplay.advanceRup certDb 46544 [(1236,412), (22835,107), (45711,389), (17980,75), (1248,460), (1950,501), (38172,509), (31587,445), (1263,114), (17922,512)] (by decide +kernel)
private theorem r46545 : OptReplay.Span certDb 46545 46546 :=
  OptReplay.advanceRup certDb 46545 [(1236,412), (1239,420), (22835,107), (7268,42), (46544,469), (1251,82), (19619,74), (41993,512)] (by decide +kernel)
private theorem r46546 : OptReplay.Span certDb 46546 46547 :=
  OptReplay.advanceRup certDb 46546 [(46540,395), (21380,426), (2393,411), (100,499), (37270,459), (1239,420), (22835,107), (46543,67), (46545,10), (46099,19), (41855,82), (1099,115), (37905,75), (32532,43), (20127,512)] (by decide +kernel)
private theorem r46547 : OptReplay.Span certDb 46547 46548 :=
  OptReplay.advanceRup certDb 46547 [(100,499), (46546,26), (44179,123), (27307,59), (21945,83), (1138,75), (6919,67), (41453,114), (32039,512)] (by decide +kernel)
private theorem r46548 : OptReplay.Span certDb 46548 46549 :=
  OptReplay.advanceRup certDb 46548 [(1141,35), (38064,75), (1095,115), (1239,420), (1248,460), (1263,500), (45711,389), (45496,445), (31435,429), (24164,508), (36916,404), (37384,512)] (by decide +kernel)
private theorem r46549 : OptReplay.Span certDb 46549 46550 :=
  OptReplay.advanceRup certDb 46549 [(6922,91), (34405,512)] (by decide +kernel)
private theorem r46550 : OptReplay.Span certDb 46550 46551 :=
  OptReplay.advanceRup certDb 46550 [(1068,123), (38302,107), (1263,500), (22115,11), (46549,59), (38400,18), (7307,42), (45446,91), (32611,512)] (by decide +kernel)
private theorem r46551 : OptReplay.Span certDb 46551 46552 :=
  OptReplay.advanceRup certDb 46551 [(27224,477), (87,397), (8880,512)] (by decide +kernel)
private theorem r46552 : OptReplay.Span certDb 46552 46553 :=
  OptReplay.advanceRup certDb 46552 [(39725,95), (37347,111), (33951,31), (7333,350), (7339,366), (7291,286), (4211,512)] (by decide +kernel)
private theorem r46553 : OptReplay.Span certDb 46553 46554 :=
  OptReplay.advanceRup certDb 46553 [(6727,87), (20440,39), (39402,512)] (by decide +kernel)
private theorem r46554 : OptReplay.Span certDb 46554 46555 :=
  OptReplay.advanceRup certDb 46554 [(45558,126), (42663,512)] (by decide +kernel)
private theorem r46555 : OptReplay.Span certDb 46555 46556 :=
  OptReplay.advanceRup certDb 46555 [(6523,119), (46554,512)] (by decide +kernel)
private theorem r46556 : OptReplay.Span certDb 46556 46557 :=
  OptReplay.advanceRup certDb 46556 [(38791,87), (45516,512)] (by decide +kernel)
private theorem r46557 : OptReplay.Span certDb 46557 46558 :=
  OptReplay.advanceRup certDb 46557 [(26605,278), (4970,512)] (by decide +kernel)
private theorem r46558 : OptReplay.Span certDb 46558 46559 :=
  OptReplay.advanceRup certDb 46558 [(34017,247), (33742,207), (42065,223), (1249,204), (1255,220), (33281,189), (37404,166), (1246,190), (5785,512)] (by decide +kernel)
private theorem r46559 : OptReplay.Span certDb 46559 46560 :=
  OptReplay.advanceRup certDb 46559 [(44284,23), (37361,30), (6718,512)] (by decide +kernel)
private theorem r46560 : OptReplay.Span certDb 46560 46561 :=
  OptReplay.advanceRup certDb 46560 [(25141,119), (38108,127), (45556,512)] (by decide +kernel)
private theorem r46561 : OptReplay.Span certDb 46561 46562 :=
  OptReplay.advanceRup certDb 46561 [(44410,383), (22897,512)] (by decide +kernel)
private theorem r46562 : OptReplay.Span certDb 46562 46563 :=
  OptReplay.advanceRup certDb 46562 [(34737,111), (33951,31), (7339,366), (7291,286), (4177,359), (4211,303), (7336,102), (7305,46), (37778,512)] (by decide +kernel)
private theorem r46563 : OptReplay.Span certDb 46563 46564 :=
  OptReplay.advanceRup certDb 46563 [(46562,15), (7278,270), (38967,367), (46561,327), (7339,110), (7319,70), (46553,512)] (by decide +kernel)
private theorem r46564 : OptReplay.Span certDb 46564 46565 :=
  OptReplay.advanceRup certDb 46564 [(31775,393), (278,385), (7460,264), (43646,433), (21378,256), (25752,305), (21379,512)] (by decide +kernel)
private theorem r46565 : OptReplay.Span certDb 46565 46566 :=
  OptReplay.advanceRup certDb 46565 [(41855,99), (35847,107), (1251,468), (44219,43), (1257,484), (1260,492), (41778,405), (1242,428), (36796,512)] (by decide +kernel)
private theorem r46566 : OptReplay.Span certDb 46566 46567 :=
  OptReplay.advanceRup certDb 46566 [(37780,3), (43352,35), (43598,91), (38415,107), (1100,115), (42092,512)] (by decide +kernel)
private theorem r46567 : OptReplay.Span certDb 46567 46568 :=
  OptReplay.advanceRup certDb 46567 [(34957,451), (7567,458), (32645,506), (38362,427), (40608,499), (1263,500), (45588,443), (38359,402), (37780,3), (44216,19), (2809,475), (34466,75), (28611,444), (38742,26), (1166,91), (34942,43), (44166,123), (1254,476), (34535,512)] (by decide +kernel)
private theorem r46568 : OptReplay.Span certDb 46568 46569 :=
  OptReplay.advanceRup certDb 46568 [(44216,19), (34942,43), (17049,388), (40845,99), (1242,428), (1908,485), (1257,512)] (by decide +kernel)
private theorem r46569 : OptReplay.Span certDb 46569 46570 :=
  OptReplay.advanceRup certDb 46569 [(34957,451), (37780,3), (44216,19), (7567,458), (32645,506), (16942,509), (38362,427), (40608,499), (1263,500), (45588,443), (46567,411), (37560,474), (46568,27), (7287,58), (28428,74), (38742,445), (1121,107), (1191,43), (25828,35), (37905,91), (35790,123), (34476,98), (42035,512)] (by decide +kernel)
private theorem r46570 : OptReplay.Span certDb 46570 46571 :=
  OptReplay.advanceRup certDb 46570 [(32673,428), (1909,485), (35118,512)] (by decide +kernel)
private theorem r46571 : OptReplay.Span certDb 46571 46572 :=
  OptReplay.advanceRup certDb 46571 [(16942,509), (40638,404), (1236,412), (46570,512)] (by decide +kernel)
private theorem r46572 : OptReplay.Span certDb 46572 46573 :=
  OptReplay.advanceRup certDb 46572 [(102,499), (1263,500), (28439,67), (38359,402), (2622,411), (2617,443), (21385,458), (37976,506), (2593,475), (46571,26), (1166,91), (34942,43), (1192,75), (41936,59), (38992,428), (1254,476), (17848,512)] (by decide +kernel)
private theorem r46573 : OptReplay.Span certDb 46573 46574 :=
  OptReplay.advanceRup certDb 46573 [(25129,15), (1135,31), (46510,95), (1129,79), (7282,512)] (by decide +kernel)
private theorem r46574 : OptReplay.Span certDb 46574 46575 :=
  OptReplay.advanceRup certDb 46574 [(13992,374), (7345,382), (3232,512)] (by decide +kernel)
private theorem r46575 : OptReplay.Span certDb 46575 46576 :=
  OptReplay.advanceRup certDb 46575 [(1081,119), (28828,512)] (by decide +kernel)
private theorem r46576 : OptReplay.Span certDb 46576 46577 :=
  OptReplay.advanceRup certDb 46576 [(13992,374), (7345,382), (45006,512)] (by decide +kernel)
private theorem r46577 : OptReplay.Span certDb 46577 46578 :=
  OptReplay.advanceRup certDb 46577 [(7330,94), (45556,15), (1237,156), (39400,512)] (by decide +kernel)
private theorem r46578 : OptReplay.Span certDb 46578 46579 :=
  OptReplay.advanceRup certDb 46578 [(925,223), (42688,512)] (by decide +kernel)
private theorem r46579 : OptReplay.Span certDb 46579 46580 :=
  OptReplay.advanceRup certDb 46579 [(38612,185), (42502,225), (7405,190), (7431,230), (5786,512)] (by decide +kernel)
private theorem r46580 : OptReplay.Span certDb 46580 46581 :=
  OptReplay.advanceRup certDb 46580 [(678,329), (626,345), (23901,297), (31370,305), (7489,512)] (by decide +kernel)
private theorem r46581 : OptReplay.Span certDb 46581 46582 :=
  OptReplay.advanceRup certDb 46581 [(34736,432), (45206,512)] (by decide +kernel)
private theorem r46582 : OptReplay.Span certDb 46582 46583 :=
  OptReplay.advanceRup certDb 46582 [(7478,288), (21400,296), (725,512)] (by decide +kernel)
private theorem r46583 : OptReplay.Span certDb 46583 46584 :=
  OptReplay.advanceRup certDb 46583 [(34519,43), (7033,51), (1070,123), (34464,512)] (by decide +kernel)
private theorem r46584 : OptReplay.Span certDb 46584 46585 :=
  OptReplay.advanceRup certDb 46584 [(38363,395), (28486,451), (2622,419), (28559,474), (21380,426), (42183,512)] (by decide +kernel)
private theorem r46585 : OptReplay.Span certDb 46585 46586 :=
  OptReplay.advanceRup certDb 46585 [(27426,83), (34404,66), (23669,107), (23437,91), (23289,35), (23276,123), (37808,3), (6669,11), (7270,26), (34522,491), (46308,467), (1260,492), (1251,468), (41778,405), (28557,477), (1254,512)] (by decide +kernel)
private theorem r46586 : OptReplay.Span certDb 46586 46587 :=
  OptReplay.advanceRup certDb 46586 [(332,443), (46584,483), (1257,484), (24402,475), (46585,59), (1245,444), (22634,501), (23575,461), (24358,509), (2253,477), (1248,458), (27544,491), (1254,90), (34948,451), (45696,418), (3060,427), (2047,499), (45071,50), (19529,512)] (by decide +kernel)
private theorem r46587 : OptReplay.Span certDb 46587 46588 :=
  OptReplay.advanceRup certDb 46587 [(33856,310), (5093,512)] (by decide +kernel)
private theorem r46588 : OptReplay.Span certDb 46588 46589 :=
  OptReplay.advanceRup certDb 46588 [(3829,375), (36031,512)] (by decide +kernel)
private theorem r46589 : OptReplay.Span certDb 46589 46590 :=
  OptReplay.advanceRup certDb 46589 [(37936,302), (44865,512)] (by decide +kernel)
private theorem r46590 : OptReplay.Span certDb 46590 46591 :=
  OptReplay.advanceRup certDb 46590 [(628,311), (46589,512)] (by decide +kernel)
private theorem r46591 : OptReplay.Span certDb 46591 46592 :=
  OptReplay.advanceRup certDb 46591 [(30312,119), (33939,7), (39539,38), (45684,512)] (by decide +kernel)
private theorem r46592 : OptReplay.Span certDb 46592 46593 :=
  OptReplay.advanceRup certDb 46592 [(244,449), (2397,481), (7502,320), (7518,352), (4108,512)] (by decide +kernel)
private theorem r46593 : OptReplay.Span certDb 46593 46594 :=
  OptReplay.advanceRup certDb 46593 [(24790,257), (36803,305), (40796,321), (21378,384), (21379,432), (7502,448), (38704,512)] (by decide +kernel)
private theorem r46594 : OptReplay.Span certDb 46594 46595 :=
  OptReplay.advanceRup certDb 46594 [(19967,467), (45696,418), (32645,506), (2608,443), (1251,468), (40620,445), (1245,512)] (by decide +kernel)
private theorem r46595 : OptReplay.Span certDb 46595 46596 :=
  OptReplay.advanceRup certDb 46595 [(45529,466), (158,491), (46308,512)] (by decide +kernel)
private theorem r46596 : OptReplay.Span certDb 46596 46597 :=
  OptReplay.advanceRup certDb 46596 [(38363,411), (2930,459), (1236,412), (1248,460), (40120,512)] (by decide +kernel)
private theorem r46597 : OptReplay.Span certDb 46597 46598 :=
  OptReplay.advanceRup certDb 46597 [(40157,421), (41778,469), (25436,445), (28038,509), (31259,499), (8903,512)] (by decide +kernel)
private theorem r46598 : OptReplay.Span certDb 46598 46599 :=
  OptReplay.advanceRup certDb 46598 [(39263,11), (38508,90), (34678,75), (38485,115), (41815,512)] (by decide +kernel)
private theorem r46599 : OptReplay.Span certDb 46599 46600 :=
  OptReplay.advanceRup certDb 46599 [(7269,66), (17080,51), (45049,75), (7306,512)] (by decide +kernel)
private theorem r46600 : OptReplay.Span certDb 46600 46601 :=
  OptReplay.advanceRup certDb 46600 [(36429,39), (5678,189), (779,253), (5673,205), (5682,157), (1240,166), (7397,236), (44790,78), (44799,110), (1145,87), (6473,119), (1109,47), (24024,127), (35054,512)] (by decide +kernel)
private theorem r46601 : OptReplay.Span certDb 46601 46602 :=
  OptReplay.advanceRup certDb 46601 [(7387,188), (7424,252), (782,237), (5468,205), (5441,229), (7413,512)] (by decide +kernel)
private theorem r46602 : OptReplay.Span certDb 46602 46603 :=
  OptReplay.advanceRup certDb 46602 [(795,233), (5487,185), (14062,512)] (by decide +kernel)
private theorem r46603 : OptReplay.Span certDb 46603 46604 :=
  OptReplay.advanceRup certDb 46603 [(36803,265), (7360,270), (4915,273), (42066,311), (7370,278), (38056,512)] (by decide +kernel)
private theorem r46604 : OptReplay.Span certDb 46604 46605 :=
  OptReplay.advanceRup certDb 46604 [(36803,265), (7360,270), (46603,329), (7416,334), (665,303), (5074,319), (7391,296), (7405,312), (4925,512)] (by decide +kernel)
private theorem r46605 : OptReplay.Span certDb 46605 46606 :=
  OptReplay.advanceRup certDb 46605 [(31210,321), (36803,265), (7409,326), (7360,270), (46604,257), (41299,262), (41704,382), (42089,512)] (by decide +kernel)
private theorem r46606 : OptReplay.Span certDb 46606 46607 :=
  OptReplay.advanceRup certDb 46606 [(587,335), (7416,328), (42066,311), (46561,327), (45048,263), (7409,320), (41299,256), (42072,512)] (by decide +kernel)
private theorem r46607 : OptReplay.Span certDb 46607 46608 :=
  OptReplay.advanceRup certDb 46607 [(40725,207), (46605,345), (7427,350), (46606,271), (7360,264), (25752,257), (39847,329), (41299,262), (7416,334), (4767,279), (4765,303), (38692,327), (7370,272), (7409,320), (44630,377), (44112,512)] (by decide +kernel)
private theorem r46608 : OptReplay.Span certDb 46608 46609 :=
  OptReplay.advanceRup certDb 46608 [(29417,329), (28492,257), (28549,377), (7416,334), (41299,262), (44112,273), (4767,279), (7370,512)] (by decide +kernel)
private theorem r46609 : OptReplay.Span certDb 46609 46610 :=
  OptReplay.advanceRup certDb 46609 [(46608,321), (7409,326), (38692,335), (589,295), (34499,287), (7416,328), (17728,262), (44131,303), (677,297), (7391,512)] (by decide +kernel)
private theorem r46610 : OptReplay.Span certDb 46610 46611 :=
  OptReplay.advanceRup certDb 46610 [(41271,310), (7360,264), (46609,351), (7427,344), (24790,257), (40796,321), (37773,352), (41299,262), (7409,326), (42075,343), (33942,375), (45477,383), (7515,512)] (by decide +kernel)
private theorem r46611 : OptReplay.Span certDb 46611 46612 :=
  OptReplay.advanceRup certDb 46611 [(45557,382), (755,279), (729,303), (32220,335), (44966,319), (7370,272), (7391,296), (7416,328), (7405,312), (34719,369), (20216,512)] (by decide +kernel)
private theorem r46612 : OptReplay.Span certDb 46612 46613 :=
  OptReplay.advanceRup certDb 46612 [(45557,382), (46611,263), (41299,256), (43803,279), (7370,272), (4927,313), (4915,329), (7405,318), (7416,334), (5074,512)] (by decide +kernel)
private theorem r46613 : OptReplay.Span certDb 46613 46614 :=
  OptReplay.advanceRup certDb 46613 [(46612,327), (7409,320), (25333,335), (618,329), (7416,512)] (by decide +kernel)
private theorem r46614 : OptReplay.Span certDb 46614 46615 :=
  OptReplay.advanceRup certDb 46614 [(46613,345), (7427,350), (39422,359), (593,287), (587,335), (7431,352), (7416,328), (29729,297), (42069,321), (7391,302), (7409,326), (3292,383), (33780,512)] (by decide +kernel)
private theorem r46615 : OptReplay.Span certDb 46615 46616 :=
  OptReplay.advanceRup certDb 46615 [(1047,127), (34619,87), (43689,207), (35054,46), (1249,78), (41631,512)] (by decide +kernel)
private theorem r46616 : OptReplay.Span certDb 46616 46617 :=
  OptReplay.advanceRup certDb 46616 [(41778,405), (19930,512)] (by decide +kernel)
private theorem r46617 : OptReplay.Span certDb 46617 46618 :=
  OptReplay.advanceRup certDb 46617 [(45856,199), (41285,512)] (by decide +kernel)
private theorem r46618 : OptReplay.Span certDb 46618 46619 :=
  OptReplay.advanceRup certDb 46618 [(5587,215), (5599,151), (34017,239), (5595,191), (5583,223), (46617,512)] (by decide +kernel)
private theorem r46619 : OptReplay.Span certDb 46619 46620 :=
  OptReplay.advanceRup certDb 46619 [(755,279), (42398,327), (41290,512)] (by decide +kernel)
private theorem r46620 : OptReplay.Span certDb 46620 46621 :=
  OptReplay.advanceRup certDb 46620 [(659,305), (4766,351), (4229,367), (7427,344), (7435,360), (37700,265), (40385,281), (31802,512)] (by decide +kernel)
private theorem r46621 : OptReplay.Span certDb 46621 46622 :=
  OptReplay.advanceRup certDb 46621 [(912,225), (1021,145), (984,201), (7410,192), (6092,217), (6201,161), (46620,295), (7381,288), (5067,273), (4899,345), (7370,278), (7427,350), (4767,512)] (by decide +kernel)
private theorem r46622 : OptReplay.Span certDb 46622 46623 :=
  OptReplay.advanceRup certDb 46622 [(912,225), (1021,145), (1012,185), (441,377), (46621,232), (45609,137), (5724,241), (5920,193), (5507,249), (36501,311), (7443,382), (35988,327), (32220,271), (36020,343), (383,359), (7360,264), (7431,352), (736,289), (545,361), (42882,312), (4924,345), (40113,273), (14050,318), (7370,278), (41533,512)] (by decide +kernel)
private theorem r46623 : OptReplay.Span certDb 46623 46624 :=
  OptReplay.advanceRup certDb 46623 [(635,343), (4767,351), (7420,208), (7427,216), (6080,512)] (by decide +kernel)
private theorem r46624 : OptReplay.Span certDb 46624 46625 :=
  OptReplay.advanceRup certDb 46624 [(29729,329), (29773,512)] (by decide +kernel)
private theorem r46625 : OptReplay.Span certDb 46625 46626 :=
  OptReplay.advanceRup certDb 46625 [(912,225), (1021,145), (46623,279), (7370,272), (46624,353), (7431,358), (4523,343), (4512,351), (7420,208), (7427,216), (6080,512)] (by decide +kernel)
private theorem r46626 : OptReplay.Span certDb 46626 46627 :=
  OptReplay.advanceRup certDb 46626 [(547,327), (1021,145), (46622,337), (383,383), (4523,343), (4539,279), (7420,208), (5546,249), (35389,193), (7443,376), (41290,256), (32449,512)] (by decide +kernel)
private theorem r46627 : OptReplay.Span certDb 46627 46628 :=
  OptReplay.advanceRup certDb 46627 [(1012,185), (7420,208), (28691,271), (5546,249), (6146,129), (971,169), (41299,256), (7393,232), (738,265), (45609,137), (7360,512)] (by decide +kernel)
private theorem r46628 : OptReplay.Span certDb 46628 46629 :=
  OptReplay.advanceRup certDb 46628 [(445,377), (41912,249), (7443,512)] (by decide +kernel)
private theorem r46629 : OptReplay.Span certDb 46629 46630 :=
  OptReplay.advanceRup certDb 46629 [(547,327), (1021,145), (46627,342), (3267,383), (4521,295), (4522,279), (46628,257), (41290,192), (41299,128), (38537,512)] (by decide +kernel)
private theorem r46630 : OptReplay.Span certDb 46630 46631 :=
  OptReplay.advanceRup certDb 46630 [(46626,263), (46629,336), (661,257), (441,377), (24306,272), (41299,128), (4906,265), (812,249), (1042,137), (7443,382), (7360,270), (43938,512)] (by decide +kernel)
private theorem r46631 : OptReplay.Span certDb 46631 46632 :=
  OptReplay.advanceRup certDb 46631 [(539,361), (24055,305), (21497,295), (383,263), (45006,375), (45915,367), (41299,128), (7435,232), (6146,209), (5724,241), (37380,161), (41268,352), (7381,288), (29729,344), (4691,512)] (by decide +kernel)
private theorem r46632 : OptReplay.Span certDb 46632 46633 :=
  OptReplay.advanceRup certDb 46632 [(29814,352), (4691,289), (3661,377), (7443,248), (5559,161), (812,129), (7381,294), (41299,262), (554,512)] (by decide +kernel)
private theorem r46633 : OptReplay.Span certDb 46633 46634 :=
  OptReplay.advanceRup certDb 46633 [(1012,185), (7420,208), (46466,271), (5546,249), (971,169), (7360,136), (7393,232), (45609,512)] (by decide +kernel)
private theorem r46634 : OptReplay.Span certDb 46634 46635 :=
  OptReplay.advanceRup certDb 46634 [(1021,145), (24431,327), (46633,342), (4182,367), (635,279), (7435,232), (41290,192), (5920,512)] (by decide +kernel)
private theorem r46635 : OptReplay.Span certDb 46635 46636 :=
  OptReplay.advanceRup certDb 46635 [(45557,311), (33856,295), (36310,375), (41268,512)] (by decide +kernel)
private theorem r46636 : OptReplay.Span certDb 46636 46637 :=
  OptReplay.advanceRup certDb 46636 [(40424,318), (46635,327), (41290,278), (41465,311), (32351,295), (24881,375), (41268,512)] (by decide +kernel)
private theorem r46637 : OptReplay.Span certDb 46637 46638 :=
  OptReplay.advanceRup certDb 46637 [(5920,193), (5724,241), (656,337), (24055,305), (1021,145), (46631,383), (41299,128), (46632,345), (6146,209), (29729,353), (37380,161), (46636,366), (19460,318), (511,279), (43377,512)] (by decide +kernel)
private theorem r46638 : OptReplay.Span certDb 46638 46639 :=
  OptReplay.advanceRup certDb 46638 [(5507,249), (5724,241), (656,337), (24055,305), (46637,256), (445,377), (7443,382), (44711,216), (43822,160), (6097,512)] (by decide +kernel)
private theorem r46639 : OptReplay.Span certDb 46639 46640 :=
  OptReplay.advanceRup certDb 46639 [(677,265), (656,337), (45609,137), (5507,249), (7360,270), (46638,343), (7420,208), (6146,129), (6080,217), (41299,256), (445,377), (32516,345), (7443,382), (7427,350), (39423,512)] (by decide +kernel)
private theorem r46640 : OptReplay.Span certDb 46640 46641 :=
  OptReplay.advanceRup certDb 46640 [(912,225), (984,201), (656,337), (539,361), (46629,335), (46639,233), (7410,192), (7435,366), (38537,129), (6092,217), (6139,209), (41299,256), (7420,342), (32516,345), (4174,351), (7427,512)] (by decide +kernel)
private theorem r46641 : OptReplay.Span certDb 46641 46642 :=
  OptReplay.advanceRup certDb 46641 [(912,225), (1012,185), (984,201), (41269,174), (38605,143), (46640,329), (7416,334), (46629,336), (659,305), (661,257), (441,377), (41299,128), (6146,209), (812,249), (41771,232), (7443,382), (5724,241), (3273,303), (3267,343), (44220,169), (41270,512)] (by decide +kernel)
private theorem r46642 : OptReplay.Span certDb 46642 46643 :=
  OptReplay.advanceRup certDb 46642 [(46630,345), (46622,337), (46625,512)] (by decide +kernel)
private theorem r46643 : OptReplay.Span certDb 46643 46644 :=
  OptReplay.advanceRup certDb 46643 [(41269,174), (38605,143), (984,201), (46641,262), (554,295), (383,383), (46642,335), (7416,328), (656,337), (539,361), (677,265), (46633,342), (46634,256), (635,279), (46628,512)] (by decide +kernel)
private theorem r46644 : OptReplay.Span certDb 46644 46645 :=
  OptReplay.advanceRup certDb 46644 [(677,265), (656,337), (24055,305), (24431,327), (44102,271), (4527,343), (4559,279), (7360,136), (7420,208), (1040,145), (6141,193), (7370,272), (41290,256), (34719,369), (445,377), (20215,512)] (by decide +kernel)
private theorem r46645 : OptReplay.Span certDb 46645 46646 :=
  OptReplay.advanceRup certDb 46645 [(22268,351), (7370,144), (7427,216), (5906,512)] (by decide +kernel)
private theorem r46646 : OptReplay.Span certDb 46646 46647 :=
  OptReplay.advanceRup certDb 46646 [(21481,367), (553,287), (552,295), (677,265), (24055,305), (445,377), (737,289), (32516,345), (20215,368), (7381,160), (34719,273), (46645,278), (698,319), (3281,383), (36789,271), (7443,248), (7360,136), (802,225), (36420,512)] (by decide +kernel)
private theorem r46647 : OptReplay.Span certDb 46647 46648 :=
  OptReplay.advanceRup certDb 46647 [(24055,305), (41271,310), (450,375), (677,265), (656,337), (1042,137), (914,225), (41532,241), (7360,270), (7382,160), (39422,351), (44702,217), (7427,344), (14081,376), (29814,352), (3661,512)] (by decide +kernel)
private theorem r46648 : OptReplay.Span certDb 46648 46649 :=
  OptReplay.advanceRup certDb 46648 [(24055,305), (656,337), (539,361), (41271,310), (46644,263), (21481,367), (7435,232), (46647,129), (41299,256), (445,377), (32516,345), (20215,368), (46646,209), (34719,273), (7420,342), (46645,278), (633,512)] (by decide +kernel)
private theorem r46649 : OptReplay.Span certDb 46649 46650 :=
  OptReplay.advanceRup certDb 46649 [(3281,383), (633,343), (39261,271), (7443,248), (7420,208), (7360,136), (802,225), (36420,512)] (by decide +kernel)
private theorem r46650 : OptReplay.Span certDb 46650 46651 :=
  OptReplay.advanceRup certDb 46650 [(7420,208), (28691,335), (7416,200), (937,217), (5766,241), (14081,512)] (by decide +kernel)
private theorem r46651 : OptReplay.Span certDb 46651 46652 :=
  OptReplay.advanceRup certDb 46651 [(41269,174), (38605,143), (552,295), (450,375), (21481,367), (7381,160), (46649,279), (7468,270), (22268,351), (46650,342), (628,335), (7416,200), (940,217), (5766,241), (14081,512)] (by decide +kernel)
private theorem r46652 : OptReplay.Span certDb 46652 46653 :=
  OptReplay.advanceRup certDb 46652 [(1040,137), (7360,270), (1041,129), (6204,193), (6209,169), (13994,302), (3283,383), (665,335), (37265,327), (7443,248), (7416,200), (14068,232), (5503,512)] (by decide +kernel)
private theorem r46653 : OptReplay.Span certDb 46653 46654 :=
  OptReplay.advanceRup certDb 46653 [(7370,144), (1041,129), (1040,137), (7360,270), (46652,161), (7348,168), (7381,294), (5561,249), (28382,342), (37208,383), (7443,512)] (by decide +kernel)
private theorem r46654 : OptReplay.Span certDb 46654 46655 :=
  OptReplay.advanceRup certDb 46654 [(4538,335), (32351,512)] (by decide +kernel)
private theorem r46655 : OptReplay.Span certDb 46655 46656 :=
  OptReplay.advanceRup certDb 46655 [(41269,174), (38605,143), (7381,294), (4530,343), (7420,208), (46654,271), (7360,136), (1042,129), (947,217), (45827,201), (40765,169), (7416,334), (13994,302), (4535,512)] (by decide +kernel)
private theorem r46656 : OptReplay.Span certDb 46656 46657 :=
  OptReplay.advanceRup certDb 46656 [(46651,311), (46655,160), (41269,174), (38605,143), (7360,136), (1042,129), (45827,201), (1028,169), (7416,334), (13994,302), (29666,287), (4522,343), (4534,319), (3273,383), (45564,249), (7443,512)] (by decide +kernel)
private theorem r46657 : OptReplay.Span certDb 46657 46658 :=
  OptReplay.advanceRup certDb 46657 [(46651,311), (41269,174), (38605,143), (46653,278), (46655,160), (46656,270), (4538,335), (4549,327), (460,375), (7416,200), (6183,193), (940,217), (5766,241), (14068,232), (14081,350), (5503,249), (45824,383), (7443,512)] (by decide +kernel)
private theorem r46658 : OptReplay.Span certDb 46658 46659 :=
  OptReplay.advanceRup certDb 46658 [(511,319), (46656,270), (19460,512)] (by decide +kernel)
private theorem r46659 : OptReplay.Span certDb 46659 46660 :=
  OptReplay.advanceRup certDb 46659 [(41269,174), (38605,143), (445,377), (737,289), (661,337), (738,265), (46651,311), (41271,304), (5315,273), (5313,281), (37446,360), (7462,344), (543,313), (23895,353), (46657,366), (504,327), (45915,383), (7443,248), (812,129), (46658,279), (7370,144), (7458,342), (5561,169), (4180,303), (13994,512)] (by decide +kernel)
private theorem r46660 : OptReplay.Span certDb 46660 46661 :=
  OptReplay.advanceRup certDb 46660 [(1041,145), (1042,137), (812,249), (21481,311), (45915,383), (447,375), (41271,304), (7443,376), (659,337), (36555,361), (30923,345), (32294,273), (7370,278), (4181,343), (511,319), (7420,208), (19460,271), (41747,232), (33729,241), (14015,512)] (by decide +kernel)
private theorem r46661 : OptReplay.Span certDb 46661 46662 :=
  OptReplay.advanceRup certDb 46661 [(41299,128), (1042,137), (41269,174), (38605,143), (441,337), (435,361), (7435,232), (36575,185), (41532,241), (36579,201), (7416,334), (547,327), (28561,375), (43420,278), (4538,271), (7360,264), (14015,272), (40115,512)] (by decide +kernel)
private theorem r46662 : OptReplay.Span certDb 46662 46663 :=
  OptReplay.advanceRup certDb 46662 [(812,249), (7443,382), (382,287), (3271,343), (3281,311), (41271,304), (659,337), (25755,265), (7420,208), (41494,233), (41747,512)] (by decide +kernel)
private theorem r46663 : OptReplay.Span certDb 46663 46664 :=
  OptReplay.advanceRup certDb 46663 [(41269,174), (38605,143), (46643,177), (46648,329), (46659,257), (41299,128), (812,249), (1041,145), (46660,367), (46661,377), (7443,382), (45006,375), (46662,279), (7370,272), (7468,270), (43938,335), (39423,351), (7416,200), (21497,295), (940,217), (36579,184), (7427,344), (36575,233), (33857,161), (32291,352), (7435,360), (7381,288), (37730,512)] (by decide +kernel)
private theorem r46664 : OptReplay.Span certDb 46664 46665 :=
  OptReplay.advanceRup certDb 46664 [(383,383), (7443,248), (5493,241), (802,225), (806,217), (4517,351), (14081,374), (34123,271), (18403,343), (7360,136), (7420,208), (36420,512)] (by decide +kernel)
private theorem r46665 : OptReplay.Span certDb 46665 46666 :=
  OptReplay.advanceRup certDb 46665 [(383,383), (7443,248), (25755,265), (802,225), (46664,319), (34709,343), (46466,271), (7420,208), (7360,136), (36420,512)] (by decide +kernel)
private theorem r46666 : OptReplay.Span certDb 46666 46667 :=
  OptReplay.advanceRup certDb 46666 [(554,295), (7381,160), (24431,327), (635,343), (4539,335), (4555,319), (7420,208), (7416,200), (6133,185), (6183,193), (14050,512)] (by decide +kernel)
private theorem r46667 : OptReplay.Span certDb 46667 46668 :=
  OptReplay.advanceRup certDb 46667 [(555,287), (554,295), (41269,174), (38605,143), (23553,311), (41271,304), (659,337), (725,289), (7381,160), (46665,376), (30923,345), (32294,273), (46666,279), (7475,318), (7370,144), (4517,351), (6100,217), (7427,512)] (by decide +kernel)
private theorem r46668 : OptReplay.Span certDb 46668 46669 :=
  OptReplay.advanceRup certDb 46668 [(41269,174), (38605,143), (46643,177), (46648,329), (46663,262), (554,295), (24431,327), (383,383), (46667,366), (4182,343), (4186,319), (4192,303), (46466,271), (41932,335), (7416,200), (45827,137), (7360,264), (736,289), (7381,160), (6183,193), (6188,185), (6189,169), (14050,344), (41975,377), (36803,305), (7443,248), (41270,208), (5539,512)] (by decide +kernel)
private theorem r46669 : OptReplay.Span certDb 46669 46670 :=
  OptReplay.advanceRup certDb 46669 [(5461,213), (35934,512)] (by decide +kernel)
private theorem r46670 : OptReplay.Span certDb 46670 46671 :=
  OptReplay.advanceRup certDb 46670 [(44857,151), (5631,167), (5595,231), (5576,239), (39623,31), (34439,71), (36034,23), (45861,103), (37117,63), (33498,39), (33287,46), (40777,512)] (by decide +kernel)
private theorem r46671 : OptReplay.Span certDb 46671 46672 :=
  OptReplay.advanceRup certDb 46671 [(44857,151), (5618,215), (923,223), (5576,239), (36480,221), (1255,94), (46560,15), (8883,140), (46669,189), (44689,157), (46670,87), (1252,212), (44856,237), (40583,205), (5434,229), (37064,512)] (by decide +kernel)
private theorem r46672 : OptReplay.Span certDb 46672 46673 :=
  OptReplay.advanceRup certDb 46672 [(46671,253), (774,255), (44857,151), (5618,215), (923,223), (5631,167), (5595,231), (5576,239), (1255,94), (46560,15), (46670,87), (8883,140), (16486,126), (40583,205), (43650,149), (40008,22), (36059,111), (1261,236), (39638,103), (5846,229), (1258,512)] (by decide +kernel)
private theorem r46673 : OptReplay.Span certDb 46673 46674 :=
  OptReplay.advanceRup certDb 46673 [(44857,151), (43577,207), (5595,231), (5576,239), (46672,220), (926,205), (935,141), (39639,156), (6058,149), (5968,229), (1249,78), (8883,14), (1234,22), (1258,102), (6883,512)] (by decide +kernel)
private theorem r46674 : OptReplay.Span certDb 46674 46675 :=
  OptReplay.advanceRup certDb 46674 [(43577,207), (5618,215), (41269,174), (44857,151), (5631,167), (5595,231), (5576,239), (39623,31), (46671,253), (46673,213), (7424,220), (1252,86), (933,189), (46670,95), (46436,62), (38607,79), (1249,204), (42167,173), (5853,237), (7397,512)] (by decide +kernel)
private theorem r46675 : OptReplay.Span certDb 46675 46676 :=
  OptReplay.advanceRup certDb 46675 [(44857,151), (5631,167), (5595,231), (5576,239), (39623,31), (41848,71), (43577,207), (923,223), (46670,95), (36784,23), (34844,79), (1255,220), (1234,148), (1249,204), (32985,111), (5854,237), (33778,512)] (by decide +kernel)
private theorem r46676 : OptReplay.Span certDb 46676 46677 :=
  OptReplay.advanceRup certDb 46676 [(7563,428), (41729,389), (7434,488), (14062,424), (7346,384), (295,457), (36794,497), (345,417), (45730,472), (2427,409), (34023,449), (7438,500), (14045,484), (7376,412), (7408,452), (1907,397), (2540,477), (14016,512)] (by decide +kernel)
private theorem r46677 : OptReplay.Span certDb 46677 46678 :=
  OptReplay.advanceRup certDb 46677 [(7400,432), (2972,465), (38841,512)] (by decide +kernel)
private theorem r46678 : OptReplay.Span certDb 46678 46679 :=
  OptReplay.advanceRup certDb 46678 [(7400,432), (38516,488), (46677,409), (14016,456), (41570,417), (2058,497), (14045,512)] (by decide +kernel)
private theorem r46679 : OptReplay.Span certDb 46679 46680 :=
  OptReplay.advanceRup certDb 46679 [(33524,449), (3088,417), (7551,512)] (by decide +kernel)
private theorem r46680 : OptReplay.Span certDb 46680 46681 :=
  OptReplay.advanceRup certDb 46680 [(32146,496), (2160,512)] (by decide +kernel)
private theorem r46681 : OptReplay.Span certDb 46681 46682 :=
  OptReplay.advanceRup certDb 46681 [(46679,457), (14016,408), (46680,512)] (by decide +kernel)
private theorem r46682 : OptReplay.Span certDb 46682 46683 :=
  OptReplay.advanceRup certDb 46682 [(7400,432), (40256,477), (143,405), (31450,397), (7548,412), (40406,389), (7346,384), (46681,472), (46678,484), (85,501), (2552,469), (7572,512)] (by decide +kernel)
private theorem r46683 : OptReplay.Span certDb 46683 46684 :=
  OptReplay.advanceRup certDb 46683 [(45706,409), (41431,425), (37376,497), (7376,412), (7390,428), (14045,484), (2269,512)] (by decide +kernel)
private theorem r46684 : OptReplay.Span certDb 46684 46685 :=
  OptReplay.advanceRup certDb 46684 [(7400,432), (46676,492), (46682,453), (7408,448), (33818,393), (22420,481), (34685,417), (43646,465), (46683,473), (41940,408), (34794,489), (46680,385), (16702,428), (7346,388), (44719,512)] (by decide +kernel)
private theorem r46685 : OptReplay.Span certDb 46685 46686 :=
  OptReplay.advanceRup certDb 46685 [(371,385), (1751,425), (7346,388), (7390,428), (44719,512)] (by decide +kernel)
private theorem r46686 : OptReplay.Span certDb 46686 46687 :=
  OptReplay.advanceRup certDb 46686 [(7400,432), (46682,453), (7408,448), (34728,392), (46685,409), (7376,412), (40406,389), (7346,384), (33961,500), (1748,401), (27460,417), (1635,497), (85,485), (14045,512)] (by decide +kernel)
private theorem r46687 : OptReplay.Span certDb 46687 46688 :=
  OptReplay.advanceRup certDb 46687 [(7400,432), (46684,504), (46686,493), (7563,428), (41729,389), (7434,488), (7346,384), (25749,497), (34995,457), (41573,472), (1646,449), (1662,409), (37474,417), (7438,500), (14045,484), (7408,452), (7376,412), (1907,397), (2540,477), (14016,512)] (by decide +kernel)
private theorem r46688 : OptReplay.Span certDb 46688 46689 :=
  OptReplay.advanceRup certDb 46688 [(7434,488), (41580,497), (7438,500), (19,485), (14045,416), (34758,457), (23350,401), (345,425), (27460,505), (14062,512)] (by decide +kernel)
private theorem r46689 : OptReplay.Span certDb 46689 46690 :=
  OptReplay.advanceRup certDb 46689 [(7400,432), (46687,508), (39782,389), (7346,384), (46688,492), (40361,501), (31448,453), (33961,449), (7408,512)] (by decide +kernel)
private theorem r46690 : OptReplay.Span certDb 46690 46691 :=
  OptReplay.advanceRup certDb 46690 [(1441,421), (40784,512)] (by decide +kernel)
private theorem r46691 : OptReplay.Span certDb 46691 46692 :=
  OptReplay.advanceRup certDb 46691 [(46690,509), (35385,429), (7390,424), (345,417), (40406,413), (18977,453), (7376,408), (7408,448), (32086,489), (16702,504), (24310,392), (1751,512)] (by decide +kernel)
private theorem r46692 : OptReplay.Span certDb 46692 46693 :=
  OptReplay.advanceRup certDb 46692 [(35385,429), (45804,397), (7390,424), (46690,509), (36408,405), (46691,389), (7346,384), (7532,420), (36866,412), (34023,449), (3121,453), (7408,512)] (by decide +kernel)
private theorem r46693 : OptReplay.Span certDb 46693 46694 :=
  OptReplay.advanceRup certDb 46693 [(23576,477), (93,469), (41729,389), (7563,428), (24190,421), (23455,461), (43684,405), (37763,397), (23572,485), (45499,459), (7555,452), (27586,499), (1248,74), (7522,370), (27951,442), (24895,115), (31307,475), (28080,59), (44212,298), (1254,90), (7315,314), (37905,83), (37210,11), (41977,355), (707,307), (532,363), (38697,267), (7278,512)] (by decide +kernel)
private theorem r46694 : OptReplay.Span certDb 46694 46695 :=
  OptReplay.advanceRup certDb 46694 [(46692,493), (41729,389), (7346,384), (41580,497), (7438,500), (46693,508), (1413,429), (27583,413), (7390,424), (7376,408), (32096,512)] (by decide +kernel)
private theorem r46695 : OptReplay.Span certDb 46695 46696 :=
  OptReplay.advanceRup certDb 46695 [(41729,389), (7434,488), (7346,384), (19136,497), (22862,401), (7546,408), (32096,425), (24397,505), (14062,512)] (by decide +kernel)
private theorem r46696 : OptReplay.Span certDb 46696 46697 :=
  OptReplay.advanceRup certDb 46696 [(46695,492), (46690,509), (35385,429), (36408,405), (7390,424), (45804,397), (7346,384), (7532,420), (36866,412), (35701,505), (23831,501), (16702,488), (7438,496), (34869,512)] (by decide +kernel)
private theorem r46697 : OptReplay.Span certDb 46697 46698 :=
  OptReplay.advanceRup certDb 46697 [(7390,424), (35701,505), (32096,496), (16702,488), (31827,512)] (by decide +kernel)
private theorem r46698 : OptReplay.Span certDb 46698 46699 :=
  OptReplay.advanceRup certDb 46698 [(40406,413), (45711,421), (26412,461), (85,501), (45717,469), (18968,317), (18976,447), (7501,512)] (by decide +kernel)
private theorem r46699 : OptReplay.Span certDb 46699 46700 :=
  OptReplay.advanceRup certDb 46699 [(41271,310), (46689,436), (46694,433), (21379,306), (46695,492), (35385,429), (45804,397), (46690,509), (7390,424), (36408,405), (46696,388), (45711,421), (40406,413), (18977,453), (7376,408), (7408,448), (46697,385), (21378,258), (46698,485), (14006,504), (59,489), (1735,401), (14014,500), (1873,469), (23079,461), (45542,115), (7342,370), (44212,298), (4062,512)] (by decide +kernel)
private theorem r46700 : OptReplay.Span certDb 46700 46701 :=
  OptReplay.advanceRup certDb 46700 [(7346,388), (40406,413), (46698,485), (14006,512)] (by decide +kernel)
private theorem r46701 : OptReplay.Span certDb 46701 46702 :=
  OptReplay.advanceRup certDb 46701 [(35385,429), (45804,397), (46690,509), (7390,424), (36408,405), (67,505), (46700,384), (36508,449), (7408,452), (40256,477), (24329,512)] (by decide +kernel)
private theorem r46702 : OptReplay.Span certDb 46702 46703 :=
  OptReplay.advanceRup certDb 46702 [(7434,488), (166,425), (58,505), (14062,512)] (by decide +kernel)
private theorem r46703 : OptReplay.Span certDb 46703 46704 :=
  OptReplay.advanceRup certDb 46703 [(7342,370), (44212,298), (483,339), (3494,379), (7510,466), (7524,506), (21868,512)] (by decide +kernel)
private theorem r46704 : OptReplay.Span certDb 46704 46705 :=
  OptReplay.advanceRup certDb 46704 [(7328,82), (7510,466), (26022,75), (21868,507), (40526,459), (1248,512)] (by decide +kernel)
private theorem r46705 : OptReplay.Span certDb 46705 46706 :=
  OptReplay.advanceRup certDb 46705 [(23508,469), (46703,114), (22634,474), (31304,58), (46704,338), (650,299), (7305,42), (1206,51), (1074,123), (34528,99), (1257,482), (21720,443), (27426,83), (33875,394), (41942,512)] (by decide +kernel)
private theorem r46706 : OptReplay.Span certDb 46706 46707 :=
  OptReplay.advanceRup certDb 46706 [(22665,107), (1251,466), (25661,403), (21868,507), (1233,18), (7524,378), (25639,259), (31447,35), (423,299), (39785,512)] (by decide +kernel)
private theorem r46707 : OptReplay.Span certDb 46707 46708 :=
  OptReplay.advanceRup certDb 46707 [(23508,469), (7543,412), (22665,107), (22634,474), (31304,58), (46704,338), (46706,82), (41926,3), (26022,75), (27426,98), (1101,19), (1063,123), (31686,67), (36311,35), (1248,458), (34528,43), (1233,402), (37618,512)] (by decide +kernel)
private theorem r46708 : OptReplay.Span certDb 46708 46709 :=
  OptReplay.advanceRup certDb 46708 [(480,347), (414,379), (24093,275), (652,259), (23196,282), (3994,355), (7524,506), (42533,322), (5017,315), (13967,34), (21868,467), (38362,427), (7315,58), (1251,82), (16993,512)] (by decide +kernel)
private theorem r46709 : OptReplay.Span certDb 46709 46710 :=
  OptReplay.advanceRup certDb 46709 [(7400,432), (19457,449), (7408,452), (139,461), (40256,477), (143,405), (31448,509), (31450,397), (7543,412), (40406,389), (7346,384), (34866,425), (34930,393), (2963,465), (36503,481), (7390,428), (2314,421), (42901,500), (36796,485), (23508,469), (46678,473), (46680,409), (46705,307), (46707,115), (7342,370), (44212,298), (46708,339), (7328,82), (7510,466), (21868,507), (7524,378), (40526,459), (412,355), (29138,267), (1248,74), (13967,34), (7278,10), (34681,512)] (by decide +kernel)
private theorem r46710 : OptReplay.Span certDb 46710 46711 :=
  OptReplay.advanceRup certDb 46710 [(46699,440), (46702,492), (46701,437), (7400,432), (40381,401), (46709,504), (40805,497), (23597,417), (7438,500), (14045,484), (85,512)] (by decide +kernel)
private theorem r46711 : OptReplay.Span certDb 46711 46712 :=
  OptReplay.advanceRup certDb 46711 [(58,489), (67,425), (7434,492), (7390,428), (25396,512)] (by decide +kernel)
private theorem r46712 : OptReplay.Span certDb 46712 46713 :=
  OptReplay.advanceRup certDb 46712 [(142,453), (25396,429), (7408,448), (7390,424), (19457,433), (36508,385), (7400,436), (323,413), (2261,485), (14006,512)] (by decide +kernel)
private theorem r46713 : OptReplay.Span certDb 46713 46714 :=
  OptReplay.advanceRup certDb 46713 [(46711,505), (46712,493), (7434,488), (35117,449), (166,425), (7408,452), (7390,428), (221,477), (3114,397), (40786,389), (2568,485), (321,437), (7346,384), (46678,473), (7400,432), (2963,465), (34794,512)] (by decide +kernel)
private theorem r46714 : OptReplay.Span certDb 46714 46715 :=
  OptReplay.advanceRup certDb 46714 [(321,437), (325,421), (7554,500), (1959,397), (7400,432), (221,477), (40786,389), (7346,384), (46678,473), (46681,512)] (by decide +kernel)
private theorem r46715 : OptReplay.Span certDb 46715 46716 :=
  OptReplay.advanceRup certDb 46715 [(321,437), (7400,432), (32,509), (325,421), (7554,500), (1958,405), (46714,453), (7408,448), (45513,413), (32086,409), (7376,512)] (by decide +kernel)
private theorem r46716 : OptReplay.Span certDb 46716 46717 :=
  OptReplay.advanceRup certDb 46716 [(321,437), (46715,484), (2575,389), (2568,453), (1904,501), (7408,448), (33961,512)] (by decide +kernel)
private theorem r46717 : OptReplay.Span certDb 46717 46718 :=
  OptReplay.advanceRup certDb 46717 [(7400,432), (345,417), (45730,472), (36794,497), (41431,449), (7438,500), (14045,484), (7408,452), (1902,512)] (by decide +kernel)
private theorem r46718 : OptReplay.Span certDb 46718 46719 :=
  OptReplay.advanceRup certDb 46718 [(324,405), (43724,477), (323,413), (2573,389), (43642,501), (39818,497), (7438,512)] (by decide +kernel)
private theorem r46719 : OptReplay.Span certDb 46719 46720 :=
  OptReplay.advanceRup certDb 46719 [(36811,197), (46713,441), (7434,488), (46716,429), (7390,424), (46717,436), (323,413), (7376,408), (2427,473), (45730,433), (46718,485), (14006,384), (32096,496), (31827,512)] (by decide +kernel)
private theorem r46720 : OptReplay.Span certDb 46720 46721 :=
  OptReplay.advanceRup certDb 46720 [(24358,509), (323,413), (2261,485), (1880,501), (7376,408), (41591,421), (14006,384), (357,417), (34023,433), (204,481), (16696,512)] (by decide +kernel)
private theorem r46721 : OptReplay.Span certDb 46721 46722 :=
  OptReplay.advanceRup certDb 46721 [(36811,197), (46719,492), (142,453), (25396,429), (7408,448), (7390,424), (46720,437), (7400,432), (34023,385), (7346,388), (40406,413), (2264,485), (14006,512)] (by decide +kernel)
private theorem r46722 : OptReplay.Span certDb 46722 46723 :=
  OptReplay.advanceRup certDb 46722 [(59,489), (35701,385), (7434,492), (7346,388), (142,453), (40406,413), (41723,397), (7408,448), (7376,408), (1735,401), (1751,393), (14014,500), (34728,433), (1880,437), (7400,512)] (by decide +kernel)
private theorem r46723 : OptReplay.Span certDb 46723 46724 :=
  OptReplay.advanceRup certDb 46723 [(36811,197), (1240,38), (34620,7), (41848,71), (7272,22), (35810,78), (786,253), (926,205), (5962,157), (5829,237), (5960,181), (1261,110), (37014,188), (1114,63), (23555,55), (1109,47), (43588,15), (35415,149), (6052,173), (44843,133), (46710,444), (46713,441), (46721,504), (46722,425), (7390,428), (25396,493), (46716,489), (7434,512)] (by decide +kernel)
private theorem r46724 : OptReplay.Span certDb 46724 46725 :=
  OptReplay.advanceRup certDb 46724 [(24397,385), (31211,473), (7346,388), (7426,476), (25292,512)] (by decide +kernel)
private theorem r46725 : OptReplay.Span certDb 46725 46726 :=
  OptReplay.advanceRup certDb 46725 [(7568,460), (24169,512)] (by decide +kernel)
private theorem r46726 : OptReplay.Span certDb 46726 46727 :=
  OptReplay.advanceRup certDb 46726 [(46724,409), (7376,412), (3163,397), (224,477), (7426,472), (14016,456), (39226,512)] (by decide +kernel)
private theorem r46727 : OptReplay.Span certDb 46727 46728 :=
  OptReplay.advanceRup certDb 46727 [(321,437), (2574,485), (3163,397), (224,477), (44143,389), (7426,472), (7346,384), (46678,512)] (by decide +kernel)
private theorem r46728 : OptReplay.Span certDb 46728 46729 :=
  OptReplay.advanceRup certDb 46728 [(25396,493), (321,437), (32,509), (7400,432), (46726,505), (46727,413), (7376,408), (44142,384), (296,457), (42328,441), (23616,488), (46716,512)] (by decide +kernel)
private theorem r46729 : OptReplay.Span certDb 46729 46730 :=
  OptReplay.advanceRup certDb 46729 [(7400,432), (46717,489), (21860,448), (21858,385), (41431,473), (7346,388), (7426,476), (45711,421), (24494,500), (23644,460), (46219,485), (46178,505), (14006,512)] (by decide +kernel)
private theorem r46730 : OptReplay.Span certDb 46730 46731 :=
  OptReplay.advanceRup certDb 46730 [(324,405), (7376,408), (7346,388), (18977,453), (2573,485), (3162,397), (7408,448), (14006,504), (1725,457), (1751,393), (31211,473), (16671,460), (7426,476), (23834,493), (25889,512)] (by decide +kernel)
private theorem r46731 : OptReplay.Span certDb 46731 46732 :=
  OptReplay.advanceRup certDb 46731 [(7376,408), (46729,436), (324,405), (46730,384), (35701,505), (204,481), (32096,496), (23752,441), (31827,489), (38346,473), (25260,457), (7566,448), (7426,476), (46720,493), (43724,512)] (by decide +kernel)
private theorem r46732 : OptReplay.Span certDb 46732 46733 :=
  OptReplay.advanceRup certDb 46732 [(46731,412), (224,477), (323,437), (7426,472), (7400,432), (46717,489), (38515,497), (345,417), (41431,449), (7438,500), (14045,484), (7408,452), (1902,512)] (by decide +kernel)
private theorem r46733 : OptReplay.Span certDb 46733 46734 :=
  OptReplay.advanceRup certDb 46733 [(46728,429), (7390,424), (46732,512)] (by decide +kernel)
private theorem r46734 : OptReplay.Span certDb 46734 46735 :=
  OptReplay.advanceRup certDb 46734 [(295,457), (7426,472), (41431,449), (7408,452), (21860,409), (14016,396), (31450,493), (31434,509), (7563,512)] (by decide +kernel)
private theorem r46735 : OptReplay.Span certDb 46735 46736 :=
  OptReplay.advanceRup certDb 46735 [(7400,432), (46734,476), (35907,461), (29,509), (7562,468), (7563,492), (36330,453), (27224,501), (40406,389), (7408,448), (33961,512)] (by decide +kernel)
private theorem r46736 : OptReplay.Span certDb 46736 46737 :=
  OptReplay.advanceRup certDb 46736 [(5834,181), (36811,197), (46735,436), (27583,509), (342,405), (7563,492), (44119,477), (40406,389), (1884,501), (39817,497), (7438,512)] (by decide +kernel)
private theorem r46737 : OptReplay.Span certDb 46737 46738 :=
  OptReplay.advanceRup certDb 46737 [(39861,493), (41729,389), (7346,384), (39817,497), (32096,512)] (by decide +kernel)
private theorem r46738 : OptReplay.Span certDb 46738 46739 :=
  OptReplay.advanceRup certDb 46738 [(41729,389), (43724,404), (23576,501), (24320,421), (42719,512)] (by decide +kernel)
private theorem r46739 : OptReplay.Span certDb 46739 46740 :=
  OptReplay.advanceRup certDb 46739 [(357,417), (38346,473), (19226,512)] (by decide +kernel)
private theorem r46740 : OptReplay.Span certDb 46740 46741 :=
  OptReplay.advanceRup certDb 46740 [(31211,473), (1749,417), (14047,512)] (by decide +kernel)
private theorem r46741 : OptReplay.Span certDb 46741 46742 :=
  OptReplay.advanceRup certDb 46741 [(36811,197), (46737,476), (46738,492), (46701,441), (40256,453), (46690,509), (36408,405), (46740,505), (46700,384), (32096,496), (46739,512)] (by decide +kernel)
private theorem r46742 : OptReplay.Span certDb 46742 46743 :=
  OptReplay.advanceRup certDb 46742 [(36811,197), (5834,181), (46733,445), (46736,413), (7376,408), (46741,437), (7400,432), (7548,404), (21860,448), (41431,473), (34023,385), (7426,476), (7346,388), (35182,512)] (by decide +kernel)
private theorem r46743 : OptReplay.Span certDb 46743 46744 :=
  OptReplay.advanceRup certDb 46743 [(41729,492), (44719,512)] (by decide +kernel)
private theorem r46744 : OptReplay.Span certDb 46744 46745 :=
  OptReplay.advanceRup certDb 46744 [(46743,389), (7346,384), (35701,505), (35385,437), (40256,453), (22329,501), (46709,441), (46739,497), (7438,512)] (by decide +kernel)
private theorem r46745 : OptReplay.Span certDb 46745 46746 :=
  OptReplay.advanceRup certDb 46745 [(357,417), (7400,432), (34023,449), (41580,497), (7408,452), (7438,500), (14045,484), (31037,512)] (by decide +kernel)
private theorem r46746 : OptReplay.Span certDb 46746 46747 :=
  OptReplay.advanceRup certDb 46746 [(46743,389), (7346,384), (46744,493), (46745,436), (43724,404), (23576,501), (342,413), (3119,453), (7438,496), (7376,408), (23752,441), (46739,512)] (by decide +kernel)
private theorem r46747 : OptReplay.Span certDb 46747 46748 :=
  OptReplay.advanceRup certDb 46747 [(36811,197), (5834,181), (46733,445), (46742,428), (46743,389), (7346,384), (357,417), (46746,477), (39817,497), (23296,457), (32096,409), (7376,412), (14016,396), (2585,485), (37763,437), (14045,512)] (by decide +kernel)
private theorem r46748 : OptReplay.Span certDb 46748 46749 :=
  OptReplay.advanceRup certDb 46748 [(85,493), (1910,397), (14062,504), (14016,456), (39226,512)] (by decide +kernel)
private theorem r46749 : OptReplay.Span certDb 46749 46750 :=
  OptReplay.advanceRup certDb 46749 [(7400,432), (38516,488), (14045,416), (46678,396), (34758,457), (23350,401), (27460,505), (87,493), (14062,512)] (by decide +kernel)
private theorem r46750 : OptReplay.Span certDb 46750 46751 :=
  OptReplay.advanceRup certDb 46750 [(7400,432), (7438,500), (46749,484), (85,493), (14062,504), (24397,409), (7376,412), (46748,512)] (by decide +kernel)
private theorem r46751 : OptReplay.Span certDb 46751 46752 :=
  OptReplay.advanceRup certDb 46751 [(46743,389), (7346,384), (7400,432), (38516,488), (46750,496), (23590,449), (23727,441), (41580,492), (7408,452), (24,509), (46682,512)] (by decide +kernel)
private theorem r46752 : OptReplay.Span certDb 46752 46753 :=
  OptReplay.advanceRup certDb 46752 [(46743,389), (7426,472), (46751,436), (35385,493), (36865,412), (27583,509), (14062,504), (27574,500), (31200,497), (46693,512)] (by decide +kernel)
private theorem r46753 : OptReplay.Span certDb 46753 46754 :=
  OptReplay.advanceRup certDb 46753 [(35385,493), (43724,404), (14062,504), (342,413), (24397,409), (7376,512)] (by decide +kernel)
private theorem r46754 : OptReplay.Span certDb 46754 46755 :=
  OptReplay.advanceRup certDb 46754 [(14062,504), (41580,497), (24397,409), (1748,401), (7438,500), (7376,412), (27460,417), (20,509), (27621,397), (34369,461), (14045,484), (46570,405), (38473,512)] (by decide +kernel)
private theorem r46755 : OptReplay.Span certDb 46755 46756 :=
  OptReplay.advanceRup certDb 46755 [(41271,310), (774,255), (44857,151), (5631,167), (5595,231), (5576,239), (39623,31), (43577,207), (5618,215), (923,223), (46674,165), (1240,38), (34620,7), (41848,71), (46675,87), (1252,212), (7272,22), (42192,126), (39646,103), (1258,228), (36811,197), (46723,221), (1255,94), (7387,188), (46560,15), (1152,63), (38291,47), (33552,55), (42652,111), (8883,140), (1261,236), (33788,205), (43516,149), (44135,253), (33704,173), (44163,157), (5834,181), (34351,133), (46733,445), (46747,425), (7390,428), (46743,389), (7346,384), (46752,476), (46753,437), (7400,432), (46754,492), (40256,453), (22329,501), (7408,448), (33961,512)] (by decide +kernel)
private theorem r46756 : OptReplay.Span certDb 46756 46757 :=
  OptReplay.advanceRup certDb 46756 [(44857,151), (5631,167), (5595,231), (5576,239), (39623,31), (43577,207), (5618,215), (1240,38), (34620,7), (41848,71), (46675,87), (1252,212), (7272,22), (835,181), (832,221), (39858,237), (35810,78), (44838,111), (1261,512)] (by decide +kernel)
private theorem r46757 : OptReplay.Span certDb 46757 46758 :=
  OptReplay.advanceRup certDb 46757 [(5618,215), (923,223), (36480,221), (780,213), (1255,94), (1252,86), (46670,512)] (by decide +kernel)
private theorem r46758 : OptReplay.Span certDb 46758 46759 :=
  OptReplay.advanceRup certDb 46758 [(831,165), (827,237), (5663,213), (5659,221), (37101,149), (899,205), (36356,23), (1234,512)] (by decide +kernel)
private theorem r46759 : OptReplay.Span certDb 46759 46760 :=
  OptReplay.advanceRup certDb 46759 [(774,255), (44857,151), (5631,167), (5595,231), (5576,239), (39623,31), (34620,7), (41848,71), (46675,87), (39646,23), (7272,512)] (by decide +kernel)
private theorem r46760 : OptReplay.Span certDb 46760 46761 :=
  OptReplay.advanceRup certDb 46760 [(46757,253), (774,255), (44857,151), (43577,207), (5631,167), (5595,231), (5576,239), (46758,229), (1258,102), (46759,39), (1240,164), (5697,205), (43535,149), (1249,78), (1234,22), (1106,111), (39638,512)] (by decide +kernel)
private theorem r46761 : OptReplay.Span certDb 46761 46762 :=
  OptReplay.advanceRup certDb 46761 [(46759,39), (774,255), (44857,151), (5631,167), (5595,231), (5576,239), (39623,31), (43577,207), (5618,215), (39638,110), (1107,71), (44587,55), (1106,79), (1114,63), (35467,87), (27738,15), (1249,204), (1252,212), (33411,512)] (by decide +kernel)
private theorem r46762 : OptReplay.Span certDb 46762 46763 :=
  OptReplay.advanceRup certDb 46762 [(44857,151), (5595,231), (46755,244), (46757,253), (46760,157), (46756,164), (831,229), (1258,102), (46761,23), (1234,148), (828,237), (5702,189), (5703,173), (7397,512)] (by decide +kernel)
private theorem r46763 : OptReplay.Span certDb 46763 46764 :=
  OptReplay.advanceRup certDb 46763 [(44557,111), (1081,55), (24062,95), (1261,236), (7288,62), (1255,220), (5854,205), (876,141), (19306,38), (5860,157), (36459,512)] (by decide +kernel)
private theorem r46764 : OptReplay.Span certDb 46764 46765 :=
  OptReplay.advanceRup certDb 46764 [(44857,151), (43577,207), (40106,23), (1234,148), (874,189), (5836,213), (5845,165), (872,197), (19092,38), (7387,220), (36986,87), (1252,512)] (by decide +kernel)
private theorem r46765 : OptReplay.Span certDb 46765 46766 :=
  OptReplay.advanceRup certDb 46765 [(43577,207), (41269,174), (38605,143), (7414,198), (44857,151), (40106,23), (1234,148), (46763,103), (1258,228), (39656,62), (46764,237), (1261,110), (6489,55), (44270,47), (45839,79), (6480,87), (7308,512)] (by decide +kernel)
private theorem r46766 : OptReplay.Span certDb 46766 46767 :=
  OptReplay.advanceRup certDb 46766 [(43577,207), (7416,200), (44188,129), (5576,239), (5595,231), (5631,167), (923,223), (5618,215), (44857,151), (39623,31), (46765,119), (41269,174), (38605,143), (7360,264), (738,257), (4924,313), (37773,352), (496,369), (42882,337), (7420,208), (41290,144), (798,241), (807,169), (5538,185), (5498,233), (6083,217), (46762,512)] (by decide +kernel)
private theorem r46767 : OptReplay.Span certDb 46767 46768 :=
  OptReplay.advanceRup certDb 46767 [(5551,185), (1028,169), (7371,144), (41270,208), (8545,512)] (by decide +kernel)
private theorem r46768 : OptReplay.Span certDb 46768 46769 :=
  OptReplay.advanceRup certDb 46768 [(5529,169), (5517,209), (41270,512)] (by decide +kernel)
private theorem r46769 : OptReplay.Span certDb 46769 46770 :=
  OptReplay.advanceRup certDb 46769 [(43577,207), (46768,225), (5618,215), (41269,174), (38605,143), (7416,200), (46767,137), (7360,264), (4924,313), (37773,352), (42882,337), (7420,208), (46766,192), (36419,144), (969,512)] (by decide +kernel)
private theorem r46770 : OptReplay.Span certDb 46770 46771 :=
  OptReplay.advanceRup certDb 46770 [(5549,169), (5540,209), (41270,512)] (by decide +kernel)
private theorem r46771 : OptReplay.Span certDb 46771 46772 :=
  OptReplay.advanceRup certDb 46771 [(5631,167), (7381,160), (43577,207), (923,223), (7416,200), (46769,345), (46770,193), (14050,184), (5543,209), (1014,169), (41270,512)] (by decide +kernel)
private theorem r46772 : OptReplay.Span certDb 46772 46773 :=
  OptReplay.advanceRup certDb 46772 [(554,295), (5631,167), (7381,160), (774,255), (383,383), (7443,248), (555,287), (24431,327), (5576,239), (5595,231), (923,223), (5618,215), (43577,207), (44857,151), (39623,31), (46668,153), (41269,174), (38605,143), (41271,310), (450,375), (44102,271), (4550,319), (4527,343), (4557,303), (23553,366), (4559,279), (41932,335), (46771,328), (656,337), (677,265), (7420,208), (7360,136), (36419,144), (5517,225), (5540,193), (887,233), (8545,201), (7410,512)] (by decide +kernel)
private theorem r46773 : OptReplay.Span certDb 46773 46774 :=
  OptReplay.advanceRup certDb 46773 [(1020,169), (5545,209), (5506,233), (41269,174), (38605,143), (46466,271), (7420,336), (656,329), (41270,302), (4552,319), (40814,335), (4192,367), (7416,200), (7435,360), (6180,193), (545,265), (39808,137), (7360,512)] (by decide +kernel)
private theorem r46774 : OptReplay.Span certDb 46774 46775 :=
  OptReplay.advanceRup certDb 46774 [(554,295), (5631,167), (7381,160), (774,255), (383,383), (7443,248), (43577,207), (5618,215), (923,223), (5576,239), (46772,176), (5535,217), (5506,233), (851,241), (46773,342), (4182,367), (4509,351), (3776,375), (7435,360), (7427,344), (14081,336), (545,265), (31802,280), (40385,512)] (by decide +kernel)
private theorem r46775 : OptReplay.Span certDb 46775 46776 :=
  OptReplay.advanceRup certDb 46775 [(5535,217), (851,241), (14081,512)] (by decide +kernel)
private theorem r46776 : OptReplay.Span certDb 46776 46777 :=
  OptReplay.advanceRup certDb 46776 [(659,337), (24055,329), (7427,344), (14081,240), (795,233), (5484,193), (44072,256), (14068,352), (23895,512)] (by decide +kernel)
private theorem r46777 : OptReplay.Span certDb 46777 46778 :=
  OptReplay.advanceRup certDb 46777 [(659,337), (24055,329), (383,383), (7443,248), (555,287), (24431,327), (4523,335), (4182,367), (4509,351), (3776,375), (4527,311), (7469,270), (46776,216), (943,193), (5497,233), (14068,352), (7435,360), (28580,344), (23895,257), (19541,512)] (by decide +kernel)
private theorem r46778 : OptReplay.Span certDb 46778 46779 :=
  OptReplay.advanceRup certDb 46778 [(774,255), (383,383), (7443,248), (554,295), (5576,239), (5595,231), (5631,167), (923,223), (5618,215), (43577,207), (44857,151), (39623,31), (46668,153), (41269,174), (38605,143), (7381,160), (46774,304), (659,337), (25755,265), (46777,343), (46466,271), (7420,208), (7360,136), (36419,144), (5517,225), (5540,193), (887,233), (8545,201), (7410,512)] (by decide +kernel)
private theorem r46779 : OptReplay.Span certDb 46779 46780 :=
  OptReplay.advanceRup certDb 46779 [(36419,144), (5517,225), (5540,193), (887,233), (8545,201), (7410,512)] (by decide +kernel)
private theorem r46780 : OptReplay.Span certDb 46780 46781 :=
  OptReplay.advanceRup certDb 46780 [(46773,177), (1028,169), (41271,310), (4557,303), (46779,209), (7420,336), (41270,328), (656,512)] (by decide +kernel)
private theorem r46781 : OptReplay.Span certDb 46781 46782 :=
  OptReplay.advanceRup certDb 46781 [(46466,271), (383,383), (554,295), (450,375), (4557,303), (29896,335), (41268,240), (41270,168), (7416,200), (5481,512)] (by decide +kernel)
private theorem r46782 : OptReplay.Span certDb 46782 46783 :=
  OptReplay.advanceRup certDb 46782 [(41271,176), (31846,351), (41270,168), (7427,216), (5534,512)] (by decide +kernel)
private theorem r46783 : OptReplay.Span certDb 46783 46784 :=
  OptReplay.advanceRup certDb 46783 [(46466,271), (554,295), (46781,311), (41271,176), (46782,302), (4552,319), (40814,335), (3787,375), (7416,200), (41268,240), (21798,512)] (by decide +kernel)
private theorem r46784 : OptReplay.Span certDb 46784 46785 :=
  OptReplay.advanceRup certDb 46784 [(725,305), (554,295), (656,329), (4899,345), (4708,353), (46783,208), (798,241), (804,217), (41268,374), (7427,350), (3771,512)] (by decide +kernel)
private theorem r46785 : OptReplay.Span certDb 46785 46786 :=
  OptReplay.advanceRup certDb 46785 [(554,295), (7449,280), (41268,374), (19162,345), (3771,351), (7427,512)] (by decide +kernel)
private theorem r46786 : OptReplay.Span certDb 46786 46787 :=
  OptReplay.advanceRup certDb 46786 [(450,311), (447,367), (41271,176), (7435,232), (5500,512)] (by decide +kernel)
private theorem r46787 : OptReplay.Span certDb 46787 46788 :=
  OptReplay.advanceRup certDb 46787 [(5538,185), (967,177), (35734,145), (7371,512)] (by decide +kernel)
private theorem r46788 : OptReplay.Span certDb 46788 46789 :=
  OptReplay.advanceRup certDb 46788 [(725,305), (736,265), (737,257), (383,383), (7443,248), (41269,174), (38605,143), (46466,271), (7360,136), (46780,161), (46784,337), (7420,208), (798,241), (804,217), (46785,352), (37730,361), (23594,313), (18310,281), (7471,272), (46786,375), (34231,350), (4512,335), (46787,201), (46624,344), (7416,328), (31125,512)] (by decide +kernel)
private theorem r46789 : OptReplay.Span certDb 46789 46790 :=
  OptReplay.advanceRup certDb 46789 [(737,257), (31125,345), (25254,272), (41933,512)] (by decide +kernel)
private theorem r46790 : OptReplay.Span certDb 46790 46791 :=
  OptReplay.advanceRup certDb 46790 [(941,217), (21798,241), (14081,512)] (by decide +kernel)
private theorem r46791 : OptReplay.Span certDb 46791 46792 :=
  OptReplay.advanceRup certDb 46791 [(46789,329), (7416,200), (5530,217), (5480,241), (14081,512)] (by decide +kernel)
private theorem r46792 : OptReplay.Span certDb 46792 46793 :=
  OptReplay.advanceRup certDb 46792 [(5576,239), (5595,231), (5631,167), (923,223), (5618,215), (43577,207), (44857,151), (39623,31), (774,255), (46668,153), (383,383), (7443,248), (46778,288), (725,305), (46788,342), (4523,335), (4509,351), (3776,375), (4527,311), (41271,176), (46791,336), (656,329), (4899,345), (7416,200), (7427,216), (5530,512)] (by decide +kernel)
private theorem r46793 : OptReplay.Span certDb 46793 46794 :=
  OptReplay.advanceRup certDb 46793 [(5530,249), (6089,145), (6088,161), (7443,382), (45915,367), (3271,279), (32312,295), (7370,272), (7381,288), (5067,512)] (by decide +kernel)
private theorem r46794 : OptReplay.Span certDb 46794 46795 :=
  OptReplay.advanceRup certDb 46794 [(659,305), (46793,177), (41271,310), (41921,249), (3269,383), (7443,512)] (by decide +kernel)
private theorem r46795 : OptReplay.Span certDb 46795 46796 :=
  OptReplay.advanceRup certDb 46795 [(661,257), (41299,128), (659,305), (21481,367), (3269,383), (4506,351), (7443,248), (7427,344), (41895,233), (24306,272), (40385,281), (4906,265), (7435,360), (31802,512)] (by decide +kernel)
private theorem r46796 : OptReplay.Span certDb 46796 46797 :=
  OptReplay.advanceRup certDb 46796 [(661,257), (41299,128), (656,329), (659,305), (46794,217), (46795,311), (41271,176), (40382,161), (36878,233), (37416,240), (5480,249), (5760,193), (7443,382), (45915,367), (32312,295), (23500,327), (7435,360), (14068,352), (7381,288), (37730,512)] (by decide +kernel)
private theorem r46797 : OptReplay.Span certDb 46797 46798 :=
  OptReplay.advanceRup certDb 46797 [(661,257), (41299,128), (659,305), (46796,334), (3267,383), (628,311), (7443,248), (41271,176), (44779,145), (41895,233), (5480,241), (23959,137), (7361,512)] (by decide +kernel)
private theorem r46798 : OptReplay.Span certDb 46798 46799 :=
  OptReplay.advanceRup certDb 46798 [(661,257), (41299,128), (656,329), (659,305), (46797,201), (7416,334), (3267,383), (4522,279), (29843,270), (628,311), (4521,295), (583,351), (7443,248), (507,367), (41271,176), (44779,145), (7370,272), (657,321), (5067,289), (41909,161), (7381,512)] (by decide +kernel)
private theorem r46799 : OptReplay.Span certDb 46799 46800 :=
  OptReplay.advanceRup certDb 46799 [(1033,137), (5535,217), (7362,512)] (by decide +kernel)
private theorem r46800 : OptReplay.Span certDb 46800 46801 :=
  OptReplay.advanceRup certDb 46800 [(659,305), (656,329), (7416,334), (28691,271), (41932,367), (44851,311), (41271,176), (28561,375), (547,327), (661,257), (41299,128), (41269,174), (38605,143), (808,209), (44779,145), (44188,302), (4535,295), (46799,161), (7381,288), (736,265), (5067,273), (4708,353), (5053,321), (7360,136), (41268,240), (41291,192), (21689,512)] (by decide +kernel)
private theorem r46801 : OptReplay.Span certDb 46801 46802 :=
  OptReplay.advanceRup certDb 46801 [(1030,169), (39216,232), (41270,208), (39802,512)] (by decide +kernel)
private theorem r46802 : OptReplay.Span certDb 46802 46803 :=
  OptReplay.advanceRup certDb 46802 [(661,257), (41299,128), (656,329), (659,305), (41269,174), (38605,143), (7416,334), (29666,287), (28691,271), (41932,367), (44851,311), (41271,176), (46800,249), (7443,382), (3262,351), (3273,303), (46801,137), (7360,264), (545,361), (43454,321), (7503,352), (42882,312), (4924,345), (5281,281), (16667,512)] (by decide +kernel)
private theorem r46803 : OptReplay.Span certDb 46803 46804 :=
  OptReplay.advanceRup certDb 46803 [(45915,367), (3273,335), (3283,271), (38539,295), (7360,264), (736,289), (545,361), (7381,160), (7435,232), (5915,512)] (by decide +kernel)
private theorem r46804 : OptReplay.Span certDb 46804 46805 :=
  OptReplay.advanceRup certDb 46804 [(967,209), (23959,137), (983,169), (41270,302), (46803,383), (7443,248), (41895,233), (5480,241), (37388,512)] (by decide +kernel)
private theorem r46805 : OptReplay.Span certDb 46805 46806 :=
  OptReplay.advanceRup certDb 46805 [(553,287), (656,329), (661,257), (659,305), (803,225), (41895,233), (44188,302), (7435,360), (3280,383), (41759,271), (33780,327), (545,265), (31802,280), (7360,136), (40618,353), (34420,193), (14068,512)] (by decide +kernel)
private theorem r46806 : OptReplay.Span certDb 46806 46807 :=
  OptReplay.advanceRup certDb 46806 [(881,233), (41359,512)] (by decide +kernel)
private theorem r46807 : OptReplay.Span certDb 46807 46808 :=
  OptReplay.advanceRup certDb 46807 [(937,209), (45498,240), (41270,168), (5742,512)] (by decide +kernel)
private theorem r46808 : OptReplay.Span certDb 46808 46809 :=
  OptReplay.advanceRup certDb 46808 [(41269,174), (38605,143), (659,305), (661,257), (656,329), (41299,128), (46798,343), (46802,200), (46804,177), (41271,310), (552,295), (21481,367), (46805,249), (7443,382), (3280,303), (3264,351), (46807,217), (7427,344), (24306,272), (40385,281), (4899,289), (4906,265), (31802,361), (7381,160), (7435,232), (17511,512)] (by decide +kernel)
private theorem r46809 : OptReplay.Span certDb 46809 46810 :=
  OptReplay.advanceRup certDb 46809 [(808,249), (937,217), (967,177), (34385,161), (974,145), (7443,382), (41271,310), (7371,184), (3264,351), (43862,257), (39271,233), (37389,240), (7427,344), (41511,360), (5730,225), (43746,512)] (by decide +kernel)
private theorem r46810 : OptReplay.Span certDb 46810 46811 :=
  OptReplay.advanceRup certDb 46810 [(39210,145), (14081,240), (41290,192), (5760,512)] (by decide +kernel)
private theorem r46811 : OptReplay.Span certDb 46811 46812 :=
  OptReplay.advanceRup certDb 46811 [(46810,216), (939,193), (6089,145), (41290,512)] (by decide +kernel)
private theorem r46812 : OptReplay.Span certDb 46812 46813 :=
  OptReplay.advanceRup certDb 46812 [(45006,375), (45915,367), (3267,335), (3269,311), (3271,279), (32312,295), (384,351), (23500,327), (41271,176), (46811,256), (737,289), (7381,160), (5915,233), (40383,512)] (by decide +kernel)
private theorem r46813 : OptReplay.Span certDb 46813 46814 :=
  OptReplay.advanceRup certDb 46813 [(41895,233), (5480,241), (37388,512)] (by decide +kernel)
private theorem r46814 : OptReplay.Span certDb 46814 46815 :=
  OptReplay.advanceRup certDb 46814 [(737,289), (44106,240), (7381,160), (44680,512)] (by decide +kernel)
private theorem r46815 : OptReplay.Span certDb 46815 46816 :=
  OptReplay.advanceRup certDb 46815 [(46809,209), (7420,342), (46812,383), (7443,248), (41895,233), (46813,177), (41271,310), (41921,217), (552,295), (450,375), (633,279), (4524,327), (4506,351), (46814,257), (14081,240), (5479,193), (44680,161), (7383,184), (41290,144), (5488,512)] (by decide +kernel)
private theorem r46816 : OptReplay.Span certDb 46816 46817 :=
  OptReplay.advanceRup certDb 46816 [(44062,345), (4091,369), (7511,512)] (by decide +kernel)
private theorem r46817 : OptReplay.Span certDb 46817 46818 :=
  OptReplay.advanceRup certDb 46817 [(21481,367), (7435,232), (880,169), (5498,209), (13994,302), (7420,342), (632,512)] (by decide +kernel)
private theorem r46818 : OptReplay.Span certDb 46818 46819 :=
  OptReplay.advanceRup certDb 46818 [(46817,311), (41271,176), (967,209), (983,169), (5502,233), (7420,342), (13994,302), (7435,366), (4180,512)] (by decide +kernel)
private theorem r46819 : OptReplay.Span certDb 46819 46820 :=
  OptReplay.advanceRup certDb 46819 [(46815,129), (41299,256), (737,289), (738,265), (46816,361), (46818,249), (7350,224), (7443,382), (877,233), (45915,367), (7435,512)] (by decide +kernel)
private theorem r46820 : OptReplay.Span certDb 46820 46821 :=
  OptReplay.advanceRup certDb 46820 [(552,295), (3280,303), (7381,160), (13994,168), (6014,512)] (by decide +kernel)
private theorem r46821 : OptReplay.Span certDb 46821 46822 :=
  OptReplay.advanceRup certDb 46821 [(7350,224), (907,177), (46820,311), (36699,327), (14068,192), (939,217), (909,161), (40347,209), (17539,137), (7421,240), (7348,168), (5733,512)] (by decide +kernel)
private theorem r46822 : OptReplay.Span certDb 46822 46823 :=
  OptReplay.advanceRup certDb 46822 [(3273,335), (3283,271), (36668,327), (38539,295), (7360,136), (14068,192), (7381,160), (6184,512)] (by decide +kernel)
private theorem r46823 : OptReplay.Span certDb 46823 46824 :=
  OptReplay.advanceRup certDb 46823 [(41269,174), (38605,143), (45006,375), (46821,248), (46822,303), (45810,351), (13994,168), (5481,241), (5531,217), (14081,512)] (by decide +kernel)
private theorem r46824 : OptReplay.Span certDb 46824 46825 :=
  OptReplay.advanceRup certDb 46824 [(7443,248), (807,209), (5520,225), (5549,193), (7420,342), (41304,286), (14068,326), (553,311), (35709,295), (4529,303), (18939,318), (4949,512)] (by decide +kernel)
private theorem r46825 : OptReplay.Span certDb 46825 46826 :=
  OptReplay.advanceRup certDb 46825 [(24430,295), (37265,271), (4525,343), (7381,160), (7360,136), (7420,208), (46779,512)] (by decide +kernel)
private theorem r46826 : OptReplay.Span certDb 46826 46827 :=
  OptReplay.advanceRup certDb 46826 [(41269,174), (38605,143), (46823,383), (7443,248), (46824,169), (13994,302), (46825,327), (14068,192), (40347,209), (7420,342), (4529,287), (4528,295), (41304,224), (7381,160), (909,512)] (by decide +kernel)
private theorem r46827 : OptReplay.Span certDb 46827 46828 :=
  OptReplay.advanceRup certDb 46827 [(45915,383), (4180,343), (4190,295), (512,271), (510,319), (4191,287), (7381,160), (45564,512)] (by decide +kernel)
private theorem r46828 : OptReplay.Span certDb 46828 46829 :=
  OptReplay.advanceRup certDb 46828 [(38605,143), (504,327), (45915,383), (447,375), (7443,248), (46827,303), (13994,168), (19459,279), (5481,241), (5531,217), (7458,342), (14081,350), (4174,512)] (by decide +kernel)
private theorem r46829 : OptReplay.Span certDb 46829 46830 :=
  OptReplay.advanceRup certDb 46829 [(25755,265), (725,289), (24055,329), (41269,174), (38605,143), (41299,256), (5315,273), (5313,281), (37446,360), (18545,369), (543,313), (24301,353), (46828,367), (46826,232), (880,169), (877,225), (881,137), (13994,302), (7360,270), (3283,383), (4562,287), (41304,512)] (by decide +kernel)
private theorem r46830 : OptReplay.Span certDb 46830 46831 :=
  OptReplay.advanceRup certDb 46830 [(808,209), (7420,342), (41269,174), (38605,143), (46825,327), (4528,295), (14068,192), (7381,160), (996,512)] (by decide +kernel)
private theorem r46831 : OptReplay.Span certDb 46831 46832 :=
  OptReplay.advanceRup certDb 46831 [(41895,233), (23607,241), (996,161), (37416,512)] (by decide +kernel)
private theorem r46832 : OptReplay.Span certDb 46832 46833 :=
  OptReplay.advanceRup certDb 46832 [(7443,248), (808,209), (7420,342), (46830,303), (14068,326), (7497,318), (24430,295), (24292,270), (44733,240), (7381,160), (44680,512)] (by decide +kernel)
private theorem r46833 : OptReplay.Span certDb 46833 46834 :=
  OptReplay.advanceRup certDb 46833 [(25755,265), (725,289), (24055,329), (7435,360), (46832,352), (19541,256), (489,369), (4450,273), (24301,512)] (by decide +kernel)
private theorem r46834 : OptReplay.Span certDb 46834 46835 :=
  OptReplay.advanceRup certDb 46834 [(25755,265), (725,289), (41269,174), (38605,143), (7443,248), (808,209), (41895,233), (46813,177), (7420,342), (41921,217), (46831,193), (46833,366), (447,375), (4174,351), (14081,240), (44680,161), (7381,294), (7383,184), (35436,271), (5551,137), (7360,512)] (by decide +kernel)
private theorem r46835 : OptReplay.Span certDb 46835 46836 :=
  OptReplay.advanceRup certDb 46835 [(45915,367), (45006,375), (808,209), (46813,177), (7420,342), (41921,217), (3267,335), (32312,295), (384,351), (7381,160), (14081,240), (44680,512)] (by decide +kernel)
private theorem r46836 : OptReplay.Span certDb 46836 46837 :=
  OptReplay.advanceRup certDb 46836 [(1033,137), (44821,225), (996,193), (34385,209), (43934,145), (7420,342), (43945,311), (3271,279), (23500,327), (7370,272), (41290,256), (5315,512)] (by decide +kernel)
private theorem r46837 : OptReplay.Span certDb 46837 46838 :=
  OptReplay.advanceRup certDb 46837 [(7381,294), (37416,240), (21497,334), (3270,343), (28691,271), (7420,208), (7360,136), (21791,512)] (by decide +kernel)
private theorem r46838 : OptReplay.Span certDb 46838 46839 :=
  OptReplay.advanceRup certDb 46838 [(25755,265), (725,289), (46835,249), (46837,160), (44681,217), (46836,512)] (by decide +kernel)
private theorem r46839 : OptReplay.Span certDb 46839 46840 :=
  OptReplay.advanceRup certDb 46839 [(46668,153), (46808,337), (41269,174), (38605,143), (46819,304), (725,289), (25755,265), (46829,128), (46834,382), (46838,232), (881,137), (7360,270), (43938,335), (21497,295), (7381,160), (5915,177), (17511,512)] (by decide +kernel)
private theorem r46840 : OptReplay.Span certDb 46840 46841 :=
  OptReplay.advanceRup certDb 46840 [(3267,343), (3262,351), (43938,271), (7420,208), (7360,136), (808,249), (974,145), (970,193), (21791,241), (39276,233), (14081,216), (43972,225), (7410,512)] (by decide +kernel)
private theorem r46841 : OptReplay.Span certDb 46841 46842 :=
  OptReplay.advanceRup certDb 46841 [(46840,383), (7443,248), (21488,295), (808,209), (811,169), (7381,160), (7392,176), (46799,512)] (by decide +kernel)
private theorem r46842 : OptReplay.Span certDb 46842 46843 :=
  OptReplay.advanceRup certDb 46842 [(29666,287), (7443,248), (21488,295), (41304,224), (7381,160), (911,177), (5529,169), (5517,209), (7392,512)] (by decide +kernel)
private theorem r46843 : OptReplay.Span certDb 46843 46844 :=
  OptReplay.advanceRup certDb 46843 [(41269,174), (38605,143), (24055,329), (725,289), (25755,265), (7416,334), (547,327), (28561,375), (46841,129), (41299,256), (5315,273), (5313,281), (37446,360), (4091,369), (24301,353), (46842,382), (45915,367), (3267,343), (3273,303), (43938,271), (7420,208), (13994,168), (7360,136), (886,233), (807,249), (14068,192), (7350,224), (6020,512)] (by decide +kernel)
private theorem r46844 : OptReplay.Span certDb 46844 46845 :=
  OptReplay.advanceRup certDb 46844 [(3273,303), (43938,271), (13994,168), (7360,136), (886,512)] (by decide +kernel)
private theorem r46845 : OptReplay.Span certDb 46845 46846 :=
  OptReplay.advanceRup certDb 46845 [(41299,256), (738,265), (737,289), (382,287), (45915,367), (7435,232), (46844,335), (7416,328), (14028,344), (32516,512)] (by decide +kernel)
private theorem r46846 : OptReplay.Span certDb 46846 46847 :=
  OptReplay.advanceRup certDb 46846 [(5500,209), (35739,145), (5506,161), (7420,342), (7370,278), (7381,294), (4530,512)] (by decide +kernel)
private theorem r46847 : OptReplay.Span certDb 46847 46848 :=
  OptReplay.advanceRup certDb 46847 [(46816,361), (738,265), (737,289), (41269,174), (38605,143), (7416,328), (32516,345), (20215,368), (14028,286), (34719,273), (553,311), (41271,176), (46846,233), (7435,366), (4195,279), (4177,351), (7370,144), (7427,216), (5536,512)] (by decide +kernel)
private theorem r46848 : OptReplay.Span certDb 46848 46849 :=
  OptReplay.advanceRup certDb 46848 [(41932,270), (507,512)] (by decide +kernel)
private theorem r46849 : OptReplay.Span certDb 46849 46850 :=
  OptReplay.advanceRup certDb 46849 [(41269,174), (38605,143), (41299,256), (737,289), (46816,361), (46845,383), (7443,248), (46847,334), (21488,295), (7381,160), (46848,367), (7435,232), (35739,145), (800,185), (5506,177), (7371,512)] (by decide +kernel)
private theorem r46850 : OptReplay.Span certDb 46850 46851 :=
  OptReplay.advanceRup certDb 46850 [(28561,375), (46841,512)] (by decide +kernel)
private theorem r46851 : OptReplay.Span certDb 46851 46852 :=
  OptReplay.advanceRup certDb 46851 [(46849,128), (41269,174), (38605,143), (737,289), (738,265), (46850,335), (7416,328), (46847,249), (32516,345), (7443,382), (14028,286), (382,512)] (by decide +kernel)
private theorem r46852 : OptReplay.Span certDb 46852 46853 :=
  OptReplay.advanceRup certDb 46852 [(45915,367), (7416,328), (21497,295), (539,361), (46789,289), (7381,160), (7435,232), (1033,137), (996,193), (17511,176), (5927,145), (7362,216), (6079,209), (7420,342), (3269,311), (3271,279), (23500,327), (41290,512)] (by decide +kernel)
private theorem r46853 : OptReplay.Span certDb 46853 46854 :=
  OptReplay.advanceRup certDb 46853 [(44857,151), (1234,148), (43577,207), (1261,110), (45839,79), (1249,204), (38635,39), (45637,173), (45961,164), (39650,512)] (by decide +kernel)
private theorem r46854 : OptReplay.Span certDb 46854 46855 :=
  OptReplay.advanceRup certDb 46854 [(874,189), (5836,213), (5845,165), (872,197), (876,141), (866,205), (19092,38), (21801,157), (7387,220), (36459,512)] (by decide +kernel)
private theorem r46855 : OptReplay.Span certDb 46855 46856 :=
  OptReplay.advanceRup certDb 46855 [(46765,119), (43577,207), (41269,174), (38605,143), (7414,198), (44857,151), (1234,148), (39656,62), (46854,237), (1261,110), (46853,102), (44587,55), (1106,79), (44270,47), (23547,14), (37699,39), (7308,86), (46560,95), (45638,512)] (by decide +kernel)
private theorem r46856 : OptReplay.Span certDb 46856 46857 :=
  OptReplay.advanceRup certDb 46856 [(36811,197), (836,245), (5976,165), (5970,205), (5836,237), (1249,78), (36947,87), (1261,110), (37014,188), (35415,512)] (by decide +kernel)
private theorem r46857 : OptReplay.Span certDb 46857 46858 :=
  OptReplay.advanceRup certDb 46857 [(46616,469), (24,509), (40256,453), (40173,404), (40231,449), (7408,512)] (by decide +kernel)
private theorem r46858 : OptReplay.Span certDb 46858 46859 :=
  OptReplay.advanceRup certDb 46858 [(7390,428), (46616,469), (40787,421), (46743,389), (7408,448), (7533,404), (33529,385), (27539,484), (14002,396), (39219,509), (27621,501), (7442,504), (7438,496), (1626,512)] (by decide +kernel)
private theorem r46859 : OptReplay.Span certDb 46859 46860 :=
  OptReplay.advanceRup certDb 46859 [(218,461), (38608,509), (39768,397), (7415,456), (7442,504), (14002,384), (39227,433), (23744,441), (24397,409), (36645,497), (7376,412), (14030,404), (7438,500), (46570,512)] (by decide +kernel)
private theorem r46860 : OptReplay.Span certDb 46860 46861 :=
  OptReplay.advanceRup certDb 46860 [(7390,428), (46743,389), (40787,421), (46616,469), (7380,416), (46857,493), (46859,453), (7408,448), (7533,404), (46858,436), (33529,385), (39783,512)] (by decide +kernel)
private theorem r46861 : OptReplay.Span certDb 46861 46862 :=
  OptReplay.advanceRup certDb 46861 [(46743,389), (7555,420), (40157,405), (17124,469), (7533,512)] (by decide +kernel)
private theorem r46862 : OptReplay.Span certDb 46862 46863 :=
  OptReplay.advanceRup certDb 46862 [(1666,489), (1726,449), (14071,512)] (by decide +kernel)
private theorem r46863 : OptReplay.Span certDb 46863 46864 :=
  OptReplay.advanceRup certDb 46863 [(36060,405), (46743,389), (31435,461), (182,485), (1406,509), (7415,456), (7442,504), (40369,481), (46862,409), (14030,432), (16652,384), (39227,512)] (by decide +kernel)
private theorem r46864 : OptReplay.Span certDb 46864 46865 :=
  OptReplay.advanceRup certDb 46864 [(34599,456), (3088,433), (370,409), (14030,512)] (by decide +kernel)
private theorem r46865 : OptReplay.Span certDb 46865 46866 :=
  OptReplay.advanceRup certDb 46865 [(46743,389), (42901,500), (36060,405), (7369,400), (46863,421), (7380,416), (46864,385), (14002,396), (43546,461), (28004,509), (1907,485), (7415,456), (7442,504), (40369,481), (46862,409), (16652,512)] (by decide +kernel)
private theorem r46866 : OptReplay.Span certDb 46866 46867 :=
  OptReplay.advanceRup certDb 46866 [(7390,428), (46860,477), (46865,453), (7408,448), (7555,420), (46861,492), (40157,405), (31435,461), (1885,501), (7369,400), (7415,456), (7438,496), (2139,512)] (by decide +kernel)
private theorem r46867 : OptReplay.Span certDb 46867 46868 :=
  OptReplay.advanceRup certDb 46867 [(7369,400), (3148,417), (3073,457), (1735,505), (7380,420), (7415,460), (7442,508), (36916,512)] (by decide +kernel)
private theorem r46868 : OptReplay.Span certDb 46868 46869 :=
  OptReplay.advanceRup certDb 46868 [(46489,413), (26481,385), (1735,505), (346,433), (21378,258), (42714,378), (14006,484), (21379,306), (427,299), (424,339), (35372,371), (2271,493), (7305,42), (7328,82), (7342,114), (25944,512)] (by decide +kernel)
private theorem r46869 : OptReplay.Span certDb 46869 46870 :=
  OptReplay.advanceRup certDb 46869 [(35687,397), (46489,413), (36913,460), (40157,429), (21378,258), (14006,484), (427,299), (34781,283), (424,339), (24480,355), (35179,501), (23690,477), (7305,42), (7291,26), (7328,82), (34780,99), (46254,91), (25944,115), (40844,11), (27812,512)] (by decide +kernel)
private theorem r46870 : OptReplay.Span certDb 46870 46871 :=
  OptReplay.advanceRup certDb 46870 [(7442,508), (16942,507), (42714,378), (46868,401), (35687,397), (46489,413), (36913,460), (40157,429), (41778,469), (46869,384), (34023,433), (32096,496), (21379,306), (34869,489), (14014,500), (20,477), (37378,437), (89,485), (37384,418), (44154,11), (44156,459), (7278,266), (25638,259), (7508,330), (32575,371), (7267,2), (646,339), (7342,114), (41926,83), (7328,512)] (by decide +kernel)
private theorem r46871 : OptReplay.Span certDb 46871 46872 :=
  OptReplay.advanceRup certDb 46871 [(46868,401), (46489,413), (35687,397), (46870,492), (86,501), (2271,485), (7438,496), (14014,488), (14006,384), (31827,512)] (by decide +kernel)
private theorem r46872 : OptReplay.Span certDb 46872 46873 :=
  OptReplay.advanceRup certDb 46872 [(46868,401), (35687,397), (46489,413), (36913,460), (40157,429), (41778,469), (46871,504), (59,489), (35701,385), (1751,393), (14014,500), (21378,258), (34728,433), (24221,477), (32717,508), (37378,437), (89,485), (23079,493), (37384,418), (21379,306), (16942,507), (44154,11), (44156,459), (7278,266), (7508,330), (5161,512)] (by decide +kernel)
private theorem r46873 : OptReplay.Span certDb 46873 46874 :=
  OptReplay.advanceRup certDb 46873 [(35687,397), (46489,413), (7376,408), (36913,460), (46868,401), (46872,456), (3092,417), (1731,505), (162,489), (3066,441), (24979,473), (19275,385), (14014,500), (45867,484), (89,512)] (by decide +kernel)
private theorem r46874 : OptReplay.Span certDb 46874 46875 :=
  OptReplay.advanceRup certDb 46874 [(36811,197), (7408,448), (46867,404), (46873,421), (7555,476), (7380,416), (3072,457), (1734,505), (7415,460), (7442,508), (21449,512)] (by decide +kernel)
private theorem r46875 : OptReplay.Span certDb 46875 46876 :=
  OptReplay.advanceRup certDb 46875 [(7380,416), (26557,461), (2142,457), (7415,512)] (by decide +kernel)
private theorem r46876 : OptReplay.Span certDb 46876 46877 :=
  OptReplay.advanceRup certDb 46876 [(46874,452), (36060,501), (7438,496), (36018,413), (7376,408), (46875,420), (35687,397), (182,485), (46873,449), (22748,505), (23533,489), (14006,384), (14014,400), (370,512)] (by decide +kernel)
private theorem r46877 : OptReplay.Span certDb 46877 46878 :=
  OptReplay.advanceRup certDb 46877 [(2162,417), (123,433), (2152,441), (7551,472), (14030,408), (2119,512)] (by decide +kernel)
private theorem r46878 : OptReplay.Span certDb 46878 46879 :=
  OptReplay.advanceRup certDb 46878 [(1878,493), (46863,429), (1406,509), (7563,512)] (by decide +kernel)
private theorem r46879 : OptReplay.Span certDb 46879 46880 :=
  OptReplay.advanceRup certDb 46879 [(36811,197), (46866,424), (46874,452), (46876,405), (7369,400), (46867,449), (46877,497), (7438,500), (46878,421), (7380,416), (345,433), (3212,409), (14030,512)] (by decide +kernel)
private theorem r46880 : OptReplay.Span certDb 46880 46881 :=
  OptReplay.advanceRup certDb 46880 [(45496,421), (7380,416), (3212,409), (2467,489), (3148,449), (7376,412), (7408,452), (1905,485), (3013,461), (14071,512)] (by decide +kernel)
private theorem r46881 : OptReplay.Span certDb 46881 46882 :=
  OptReplay.advanceRup certDb 46881 [(46880,501), (7438,496), (2162,417), (1637,505), (7380,420), (7442,508), (23601,512)] (by decide +kernel)
private theorem r46882 : OptReplay.Span certDb 46882 46883 :=
  OptReplay.advanceRup certDb 46882 [(7438,496), (18404,453), (1627,449), (7408,512)] (by decide +kernel)
private theorem r46883 : OptReplay.Span certDb 46883 46884 :=
  OptReplay.advanceRup certDb 46883 [(7369,400), (46881,425), (7390,428), (25396,493), (325,421), (32,509), (7380,416), (7442,504), (46882,500), (1959,397), (14002,384), (362,393), (34599,456), (3088,433), (36067,497), (2446,489), (16669,512)] (by decide +kernel)
private theorem r46884 : OptReplay.Span certDb 46884 46885 :=
  OptReplay.advanceRup certDb 46884 [(7390,428), (32053,385), (325,421), (14002,512)] (by decide +kernel)
private theorem r46885 : OptReplay.Span certDb 46885 46886 :=
  OptReplay.advanceRup certDb 46885 [(325,421), (32,509), (7380,416), (7442,504), (1749,512)] (by decide +kernel)
private theorem r46886 : OptReplay.Span certDb 46886 46887 :=
  OptReplay.advanceRup certDb 46886 [(7380,416), (45575,509), (1749,505), (7442,512)] (by decide +kernel)
private theorem r46887 : OptReplay.Span certDb 46887 46888 :=
  OptReplay.advanceRup certDb 46887 [(46856,149), (36811,197), (1261,110), (45541,87), (44284,71), (1114,63), (27738,15), (44692,188), (35745,78), (35417,165), (6716,95), (1109,47), (1240,38), (1255,220), (36206,7), (44919,245), (786,253), (926,205), (5962,157), (5960,181), (6052,173), (44843,133), (46879,444), (46883,404), (326,413), (35665,397), (36061,453), (7376,408), (7408,448), (46884,424), (46885,429), (46886,420), (45496,501), (2577,485), (46868,401), (7438,496), (14014,488), (59,505), (31827,385), (14006,512)] (by decide +kernel)
private theorem r46888 : OptReplay.Span certDb 46888 46889 :=
  OptReplay.advanceRup certDb 46888 [(22497,413), (45496,501), (34711,453), (25132,477), (45711,389), (7542,404), (24954,508), (36913,460), (41778,469), (324,437), (2577,485), (36967,26), (36970,83), (1251,466), (7328,338), (27415,427), (1242,42), (37087,114), (38424,66), (37086,3), (7267,258), (37144,107), (652,299), (44599,363), (7339,512)] (by decide +kernel)
private theorem r46889 : OptReplay.Span certDb 46889 46890 :=
  OptReplay.advanceRup certDb 46889 [(34711,453), (7408,448), (41738,493), (46888,396), (19952,484), (36904,512)] (by decide +kernel)
private theorem r46890 : OptReplay.Span certDb 46890 46891 :=
  OptReplay.advanceRup certDb 46890 [(35665,405), (7369,400), (2162,497), (41780,412), (7438,500), (1962,512)] (by decide +kernel)
private theorem r46891 : OptReplay.Span certDb 46891 46892 :=
  OptReplay.advanceRup certDb 46891 [(326,405), (3117,453), (7369,400), (7408,448), (3148,512)] (by decide +kernel)
private theorem r46892 : OptReplay.Span certDb 46892 46893 :=
  OptReplay.advanceRup certDb 46892 [(46889,421), (7380,416), (46890,397), (7532,388), (46891,413), (7376,408), (46886,405), (3212,401), (7369,512)] (by decide +kernel)
private theorem r46893 : OptReplay.Span certDb 46893 46894 :=
  OptReplay.advanceRup certDb 46893 [(46892,428), (325,421), (32,509), (46885,409), (7380,416), (7442,504), (7376,412), (357,385), (1691,481), (2574,485), (44143,389), (16652,512)] (by decide +kernel)
private theorem r46894 : OptReplay.Span certDb 46894 46895 :=
  OptReplay.advanceRup certDb 46894 [(496,369), (40519,267), (40518,339), (45056,355), (7278,10), (7328,82), (32278,282), (28439,67), (44662,323), (7319,512)] (by decide +kernel)
private theorem r46895 : OptReplay.Span certDb 46895 46896 :=
  OptReplay.advanceRup certDb 46895 [(32,509), (7442,504), (321,437), (325,421), (25396,493), (496,369), (626,281), (40796,321), (326,405), (224,477), (2574,485), (3163,397), (44143,389), (7369,400), (7542,500), (14002,384), (43732,441), (41758,449), (46127,461), (38350,469), (34599,456), (3088,433), (36067,497), (370,409), (27696,465), (34717,481), (2446,489), (40521,507), (21379,306), (46894,259), (7267,2), (37808,67), (7319,322), (39043,363), (7339,106), (7520,490), (38302,99), (35800,123), (41898,19), (39038,403), (1233,512)] (by decide +kernel)
private theorem r46896 : OptReplay.Span certDb 46896 46897 :=
  OptReplay.advanceRup certDb 46896 [(46893,425), (7390,428), (325,421), (32,509), (7380,416), (7442,504), (46895,413), (7376,408), (24397,385), (1639,497), (14002,396), (7438,500), (1959,512)] (by decide +kernel)
private theorem r46897 : OptReplay.Span certDb 46897 46898 :=
  OptReplay.advanceRup certDb 46897 [(7380,416), (7390,428), (46860,477), (7555,452), (42901,500), (36060,405), (7369,400), (46864,385), (21378,258), (14002,396), (40275,493), (43546,461), (28004,509), (37763,437), (39205,74), (25932,485), (2908,469), (27586,499), (37760,51), (37756,419), (1239,34), (8893,98), (1138,27), (34682,83), (6941,11), (43591,91), (1139,67), (44770,512)] (by decide +kernel)
private theorem r46898 : OptReplay.Span certDb 46898 46899 :=
  OptReplay.advanceRup certDb 46898 [(345,433), (7442,504), (1749,409), (1636,497), (7376,412), (14030,404), (7438,500), (46570,512)] (by decide +kernel)
private theorem r46899 : OptReplay.Span certDb 46899 46900 :=
  OptReplay.advanceRup certDb 46899 [(345,433), (7369,400), (14030,408), (3212,512)] (by decide +kernel)
private theorem r46900 : OptReplay.Span certDb 46900 46901 :=
  OptReplay.advanceRup certDb 46900 [(7380,416), (46897,424), (46898,508), (46899,404), (45575,428), (1529,413), (28038,461), (7376,408), (7415,456), (3092,512)] (by decide +kernel)
private theorem r46901 : OptReplay.Span certDb 46901 46902 :=
  OptReplay.advanceRup certDb 46901 [(357,385), (46899,404), (46489,413), (7376,408), (1749,505), (42714,378), (14006,484), (46869,492), (2271,512)] (by decide +kernel)
private theorem r46902 : OptReplay.Span certDb 46902 46903 :=
  OptReplay.advanceRup certDb 46902 [(46489,413), (14006,484), (46869,492), (2271,512)] (by decide +kernel)
private theorem r46903 : OptReplay.Span certDb 46903 46904 :=
  OptReplay.advanceRup certDb 46903 [(35687,397), (46489,413), (36913,460), (40157,429), (41778,469), (7442,508), (42714,378), (16942,507), (46902,384), (32096,496), (38346,473), (2160,433), (14047,452), (21379,306), (1464,485), (38608,477), (36060,501), (31448,493), (3122,437), (19386,35), (35160,59), (1245,442), (7315,314), (27770,90), (31654,114), (709,283), (24893,27), (7291,512)] (by decide +kernel)
private theorem r46904 : OptReplay.Span certDb 46904 46905 :=
  OptReplay.advanceRup certDb 46904 [(41778,469), (35687,397), (46489,413), (40157,429), (7376,408), (36913,460), (46903,504), (59,489), (1751,393), (46740,452), (1731,457), (60,481), (7566,448), (34728,433), (36060,501), (182,485), (222,477), (143,493), (3122,437), (21379,306), (19386,35), (7572,508), (35160,59), (16942,507), (1245,442), (7315,314), (27770,90), (31654,114), (709,283), (24893,27), (7291,512)] (by decide +kernel)
private theorem r46905 : OptReplay.Span certDb 46905 46906 :=
  OptReplay.advanceRup certDb 46905 [(45711,389), (46901,417), (46904,405), (7369,400), (46867,449), (7408,452), (46877,497), (182,485), (7438,500), (1406,509), (7442,504), (43732,441), (1752,393), (1750,409), (24310,433), (14030,512)] (by decide +kernel)
private theorem r46906 : OptReplay.Span certDb 46906 46907 :=
  OptReplay.advanceRup certDb 46906 [(23348,409), (45601,385), (14030,432), (7526,392), (36560,449), (38893,512)] (by decide +kernel)
private theorem r46907 : OptReplay.Span certDb 46907 46908 :=
  OptReplay.advanceRup certDb 46907 [(40157,405), (46864,385), (33874,485), (45711,389), (14030,432), (201,481), (36560,449), (16652,508), (7408,452), (1513,512)] (by decide +kernel)
private theorem r46908 : OptReplay.Span certDb 46908 46909 :=
  OptReplay.advanceRup certDb 46908 [(483,339), (38774,323), (4062,299), (7510,466), (7502,450), (21391,458), (267,512)] (by decide +kernel)
private theorem r46909 : OptReplay.Span certDb 46909 46910 :=
  OptReplay.advanceRup certDb 46909 [(40157,405), (46906,416), (46864,385), (21378,258), (46907,408), (1641,497), (1722,465), (346,433), (3077,449), (7438,500), (21379,306), (7408,452), (1878,493), (46908,371), (7522,498), (7342,114), (22665,107), (22634,474), (1260,490), (27828,512)] (by decide +kernel)
private theorem r46910 : OptReplay.Span certDb 46910 46911 :=
  OptReplay.advanceRup certDb 46910 [(496,369), (40796,321), (774,255), (7443,382), (43938,271), (45006,375), (5576,239), (44857,151), (45915,367), (7435,232), (547,327), (17709,311), (41271,176), (5618,215), (3267,343), (7420,208), (39802,137), (14015,272), (3272,319), (3273,303), (382,287), (5595,231), (5631,167), (923,223), (39623,31), (46765,119), (43577,207), (46855,22), (45999,212), (46761,103), (36811,197), (46856,149), (46887,236), (5835,173), (827,245), (866,205), (781,253), (5829,221), (5834,181), (34351,133), (46674,165), (1249,78), (36947,87), (1255,94), (7387,188), (1240,38), (1147,71), (35424,63), (46560,15), (38291,47), (37786,111), (37959,7), (5839,157), (46896,445), (46900,420), (46905,425), (7390,428), (31435,461), (33874,485), (40157,405), (7415,456), (7369,400), (46909,505), (7442,508), (1513,453), (27948,512)] (by decide +kernel)
private theorem r46911 : OptReplay.Span certDb 46911 46912 :=
  OptReplay.advanceRup certDb 46911 [(5576,239), (5595,231), (5631,167), (923,223), (5618,215), (44857,151), (39623,31), (46765,119), (46759,39), (46761,23), (1240,164), (1234,148), (46674,244), (5702,189), (5703,173), (46757,253), (828,237), (7397,512)] (by decide +kernel)
private theorem r46912 : OptReplay.Span certDb 46912 46913 :=
  OptReplay.advanceRup certDb 46912 [(5595,231), (46911,103), (1258,228), (5576,239), (5631,167), (923,223), (5618,215), (44857,151), (39623,31), (46765,119), (46760,157), (831,165), (46756,512)] (by decide +kernel)
private theorem r46913 : OptReplay.Span certDb 46913 46914 :=
  OptReplay.advanceRup certDb 46913 [(7416,334), (28561,375), (45999,212), (7381,294), (552,311), (21488,382), (3282,303), (3270,343), (34515,271), (41271,176), (7420,208), (44188,249), (46801,137), (970,193), (973,169), (35992,225), (39271,185), (46887,512)] (by decide +kernel)
private theorem r46914 : OptReplay.Span certDb 46914 46915 :=
  OptReplay.advanceRup certDb 46914 [(7416,334), (547,327), (46913,160), (1033,137), (996,193), (44021,249), (17511,176), (7362,216), (41290,278), (7443,382), (6079,209), (3271,343), (7420,512)] (by decide +kernel)
private theorem r46915 : OptReplay.Span certDb 46915 46916 :=
  OptReplay.advanceRup certDb 46915 [(677,329), (736,289), (545,361), (7416,334), (46848,367), (7435,232), (46914,144), (41913,249), (974,209), (7443,382), (7420,342), (3267,512)] (by decide +kernel)
private theorem r46916 : OptReplay.Span certDb 46916 46917 :=
  OptReplay.advanceRup certDb 46916 [(46852,334), (3267,512)] (by decide +kernel)
private theorem r46917 : OptReplay.Span certDb 46917 46918 :=
  OptReplay.advanceRup certDb 46917 [(974,209), (1044,137), (7420,342), (7362,216), (46916,383), (7443,248), (41921,176), (44779,512)] (by decide +kernel)
private theorem r46918 : OptReplay.Span certDb 46918 46919 :=
  OptReplay.advanceRup certDb 46918 [(547,327), (4522,279), (41290,512)] (by decide +kernel)
private theorem r46919 : OptReplay.Span certDb 46919 46920 :=
  OptReplay.advanceRup certDb 46919 [(808,209), (811,169), (7392,176), (46799,161), (7420,342), (41269,174), (38605,143), (7362,216), (7360,270), (41930,193), (46918,335), (7416,328), (46789,289), (7381,294), (24430,327), (23656,279), (41290,512)] (by decide +kernel)
private theorem r46920 : OptReplay.Span certDb 46920 46921 :=
  OptReplay.advanceRup certDb 46920 [(41930,193), (23757,233), (39808,512)] (by decide +kernel)
private theorem r46921 : OptReplay.Span certDb 46921 46922 :=
  OptReplay.advanceRup certDb 46921 [(7416,328), (539,361), (46789,289), (7435,366), (7381,294), (32381,512)] (by decide +kernel)
private theorem r46922 : OptReplay.Span certDb 46922 46923 :=
  OptReplay.advanceRup certDb 46922 [(46917,145), (808,209), (811,169), (7420,342), (7392,176), (46916,383), (46799,161), (46919,136), (46920,217), (36878,233), (46921,334), (28561,375), (583,351), (14081,512)] (by decide +kernel)
private theorem r46923 : OptReplay.Span certDb 46923 46924 :=
  OptReplay.advanceRup certDb 46923 [(41269,174), (38605,143), (46915,265), (46922,249), (7443,382), (45006,375), (46852,334), (46840,512)] (by decide +kernel)
private theorem r46924 : OptReplay.Span certDb 46924 46925 :=
  OptReplay.advanceRup certDb 46924 [(46917,145), (46923,286), (553,311), (382,383), (29666,335), (41271,176), (7443,248), (7416,328), (808,209), (677,265), (7420,342), (46919,136), (4508,351), (3775,375), (46920,217), (14081,512)] (by decide +kernel)
private theorem r46925 : OptReplay.Span certDb 46925 46926 :=
  OptReplay.advanceRup certDb 46925 [(808,209), (795,233), (23607,193), (21792,512)] (by decide +kernel)
private theorem r46926 : OptReplay.Span certDb 46926 46927 :=
  OptReplay.advanceRup certDb 46926 [(41552,169), (46925,249), (7443,382), (46852,334), (28685,294), (46916,343), (552,311), (7420,208), (41271,176), (849,512)] (by decide +kernel)
private theorem r46927 : OptReplay.Span certDb 46927 46928 :=
  OptReplay.advanceRup certDb 46927 [(43577,207), (5576,239), (5595,231), (5631,167), (923,223), (5618,215), (44857,151), (39623,31), (46911,103), (1258,228), (46855,22), (46765,119), (46912,245), (46674,165), (1240,38), (35810,78), (45999,212), (774,255), (46668,153), (46792,263), (46808,337), (46839,201), (46843,305), (46849,128), (46851,257), (46926,241), (46924,236), (5829,221), (5834,181), (44838,111), (866,205), (7366,140), (46917,145), (41269,174), (38605,143), (7443,382), (45006,375), (46852,334), (3273,303), (3262,351), (3272,319), (28685,294), (46916,343), (547,327), (46840,264), (43938,271), (14081,216), (552,311), (7420,208), (677,329), (736,289), (545,361), (41271,176), (970,193), (973,169), (6142,185), (5994,225), (6079,161), (46801,137), (45120,272), (14050,344), (502,369), (32241,313), (46910,512)] (by decide +kernel)
private theorem r46928 : OptReplay.Span certDb 46928 46929 :=
  OptReplay.advanceRup certDb 46928 [(808,209), (7420,342), (28561,375), (583,351), (46918,192), (14081,216), (41930,512)] (by decide +kernel)
private theorem r46929 : OptReplay.Span certDb 46929 46930 :=
  OptReplay.advanceRup certDb 46929 [(46917,145), (808,209), (811,169), (7420,342), (7392,176), (46916,383), (46928,335), (7416,328), (677,265), (46922,286), (46919,136), (4508,351), (3775,375), (46920,217), (14081,512)] (by decide +kernel)
private theorem r46930 : OptReplay.Span certDb 46930 46931 :=
  OptReplay.advanceRup certDb 46930 [(5576,239), (5595,231), (5631,167), (923,223), (5618,215), (44857,151), (39623,31), (46765,119), (46912,245), (46674,165), (46911,103), (1258,228), (46855,22), (45999,212), (36811,197), (43577,207), (774,255), (46668,153), (46792,263), (46808,337), (46839,201), (46843,305), (46849,128), (46851,257), (46926,241), (46924,236), (5829,221), (7387,188), (46929,249), (5839,157), (46927,512)] (by decide +kernel)
private theorem r46931 : OptReplay.Span certDb 46931 46932 :=
  OptReplay.advanceRup certDb 46931 [(7362,136), (36876,233), (39216,177), (7435,366), (41271,310), (21481,512)] (by decide +kernel)
private theorem r46932 : OptReplay.Span certDb 46932 46933 :=
  OptReplay.advanceRup certDb 46932 [(29814,352), (3661,512)] (by decide +kernel)
private theorem r46933 : OptReplay.Span certDb 46933 46934 :=
  OptReplay.advanceRup certDb 46933 [(4529,303), (4531,279), (35709,295), (37994,327), (43373,512)] (by decide +kernel)
private theorem r46934 : OptReplay.Span certDb 46934 46935 :=
  OptReplay.advanceRup certDb 46934 [(504,327), (40775,271), (7360,136), (1044,145), (23604,193), (41290,512)] (by decide +kernel)
private theorem r46935 : OptReplay.Span certDb 46935 46936 :=
  OptReplay.advanceRup certDb 46935 [(46933,374), (3775,512)] (by decide +kernel)
private theorem r46936 : OptReplay.Span certDb 46936 46937 :=
  OptReplay.advanceRup certDb 46936 [(4531,279), (46934,367), (7435,232), (46935,512)] (by decide +kernel)
private theorem r46937 : OptReplay.Span certDb 46937 46938 :=
  OptReplay.advanceRup certDb 46937 [(435,361), (441,337), (445,257), (41269,174), (38605,143), (7416,328), (677,265), (46932,345), (29729,353), (14028,286), (553,311), (46936,343), (41271,176), (7420,208), (7496,302), (6142,185), (41590,137), (4562,271), (7360,512)] (by decide +kernel)
private theorem r46938 : OptReplay.Span certDb 46938 46939 :=
  OptReplay.advanceRup certDb 46938 [(7420,208), (28691,271), (6078,185), (41590,137), (7360,512)] (by decide +kernel)
private theorem r46939 : OptReplay.Span certDb 46939 46940 :=
  OptReplay.advanceRup certDb 46939 [(547,327), (441,337), (445,257), (4521,295), (4522,279), (43373,352), (3681,289), (7381,160), (996,193), (5927,145), (46918,512)] (by decide +kernel)
private theorem r46940 : OptReplay.Span certDb 46940 46941 :=
  OptReplay.advanceRup certDb 46940 [(445,257), (41299,128), (435,361), (441,337), (41269,174), (38605,143), (46931,216), (46937,334), (547,327), (28561,375), (46848,367), (7435,232), (46939,343), (7420,208), (7458,278), (46938,264), (970,193), (6078,185), (4534,319), (736,289), (41975,345), (14050,512)] (by decide +kernel)
private theorem r46941 : OptReplay.Span certDb 46941 46942 :=
  OptReplay.advanceRup certDb 46941 [(445,257), (41299,128), (435,361), (441,337), (28561,375), (46848,367), (7435,232), (33729,209), (46939,343), (7420,512)] (by decide +kernel)
private theorem r46942 : OptReplay.Span certDb 46942 46943 :=
  OptReplay.advanceRup certDb 46942 [(445,257), (41299,128), (435,361), (441,337), (41269,174), (38605,143), (46940,240), (41552,169), (46941,335), (7416,328), (677,265), (46932,345), (29729,353), (14028,286), (553,311), (41271,176), (849,209), (5769,193), (7420,342), (21792,232), (46936,217), (36878,512)] (by decide +kernel)
private theorem r46943 : OptReplay.Span certDb 46943 46944 :=
  OptReplay.advanceRup certDb 46943 [(4521,295), (4522,279), (7381,160), (7370,144), (5927,512)] (by decide +kernel)
private theorem r46944 : OptReplay.Span certDb 46944 46945 :=
  OptReplay.advanceRup certDb 46944 [(445,257), (41299,128), (435,361), (441,337), (46942,304), (24055,329), (725,289), (30923,345), (7416,334), (32294,273), (28561,375), (46848,367), (7435,232), (46943,343), (7420,208), (28691,271), (33729,241), (39276,137), (14015,512)] (by decide +kernel)
private theorem r46945 : OptReplay.Span certDb 46945 46946 :=
  OptReplay.advanceRup certDb 46945 [(46848,367), (7435,232), (879,193), (41523,145), (46918,343), (7420,208), (5711,241), (5907,185), (39274,512)] (by decide +kernel)
private theorem r46946 : OptReplay.Span certDb 46946 46947 :=
  OptReplay.advanceRup certDb 46946 [(7420,208), (937,217), (967,177), (34385,161), (970,193), (7383,184), (39271,233), (7435,366), (21481,311), (45915,383), (32022,295), (41271,304), (7381,288), (725,512)] (by decide +kernel)
private theorem r46947 : OptReplay.Span certDb 46947 46948 :=
  OptReplay.advanceRup certDb 46947 [(974,145), (970,193), (41290,512)] (by decide +kernel)
private theorem r46948 : OptReplay.Span certDb 46948 46949 :=
  OptReplay.advanceRup certDb 46948 [(1013,177), (21599,217), (41271,304), (7427,344), (30923,512)] (by decide +kernel)
private theorem r46949 : OptReplay.Span certDb 46949 46950 :=
  OptReplay.advanceRup certDb 46949 [(46948,185), (7393,168), (1029,161), (5765,241), (37416,512)] (by decide +kernel)
private theorem r46950 : OptReplay.Span certDb 46950 46951 :=
  OptReplay.advanceRup certDb 46950 [(41299,128), (7435,366), (504,327), (21481,311), (4174,351), (4181,279), (46949,145), (41290,192), (939,217), (41589,184), (7427,344), (6177,177), (30923,305), (41271,512)] (by decide +kernel)
private theorem r46951 : OptReplay.Span certDb 46951 46952 :=
  OptReplay.advanceRup certDb 46951 [(504,327), (4181,279), (41290,512)] (by decide +kernel)
private theorem r46952 : OptReplay.Span certDb 46952 46953 :=
  OptReplay.advanceRup certDb 46952 [(5922,161), (5912,177), (7381,288), (41271,304), (725,512)] (by decide +kernel)
private theorem r46953 : OptReplay.Span certDb 46953 46954 :=
  OptReplay.advanceRup certDb 46953 [(41523,145), (24430,295), (4524,311), (31191,318), (24292,270), (36699,383), (46952,185), (7371,176), (5715,241), (5915,161), (7381,288), (3681,353), (725,305), (46635,512)] (by decide +kernel)
private theorem r46954 : OptReplay.Span certDb 46954 46955 :=
  OptReplay.advanceRup certDb 46954 [(435,361), (441,337), (445,257), (41299,128), (46944,200), (46946,342), (46950,232), (879,193), (41523,145), (46953,327), (41290,278), (633,311), (4530,295), (24881,375), (46952,185), (7371,176), (5715,241), (5915,161), (7381,288), (3681,353), (725,305), (41268,512)] (by decide +kernel)
private theorem r46955 : OptReplay.Span certDb 46955 46956 :=
  OptReplay.advanceRup certDb 46955 [(879,193), (41523,145), (46619,512)] (by decide +kernel)
private theorem r46956 : OptReplay.Span certDb 46956 46957 :=
  OptReplay.advanceRup certDb 46956 [(555,287), (24431,327), (435,361), (441,337), (445,257), (4523,335), (4182,367), (4509,351), (635,279), (4527,311), (7435,232), (7469,270), (42773,241), (46947,209), (7421,216), (46955,201), (7416,328), (46937,304), (24055,512)] (by decide +kernel)
private theorem r46957 : OptReplay.Span certDb 46957 46958 :=
  OptReplay.advanceRup certDb 46957 [(24431,327), (435,361), (441,337), (445,257), (41269,174), (38605,143), (46956,343), (46466,271), (7420,208), (46947,278), (4539,335), (4197,367), (7435,232), (33729,241), (39271,185), (39276,137), (39274,201), (7360,264), (7416,328), (677,512)] (by decide +kernel)
private theorem r46958 : OptReplay.Span certDb 46958 46959 :=
  OptReplay.advanceRup certDb 46958 [(24431,327), (554,295), (5887,177), (5889,145), (878,193), (7371,184), (41290,278), (5891,161), (4559,311), (7381,288), (41271,304), (725,512)] (by decide +kernel)
private theorem r46959 : OptReplay.Span certDb 46959 46960 :=
  OptReplay.advanceRup certDb 46959 [(7416,328), (677,265), (46932,345), (14028,512)] (by decide +kernel)
private theorem r46960 : OptReplay.Span certDb 46960 46961 :=
  OptReplay.advanceRup certDb 46960 [(555,287), (24431,327), (435,361), (441,337), (445,257), (41269,174), (38605,143), (46958,233), (7435,366), (4197,279), (46848,335), (46959,200), (967,177), (6002,161), (35734,145), (40347,193), (41290,512)] (by decide +kernel)
private theorem r46961 : OptReplay.Span certDb 46961 46962 :=
  OptReplay.advanceRup certDb 46961 [(435,361), (441,337), (41269,174), (38605,143), (46954,262), (555,287), (46957,129), (7350,224), (46960,209), (7420,342), (4523,335), (4182,367), (46959,200), (7435,232), (877,512)] (by decide +kernel)
private theorem r46962 : OptReplay.Span certDb 46962 46963 :=
  OptReplay.advanceRup certDb 46962 [(23553,311), (7435,232), (5495,217), (5502,177), (5498,209), (41271,304), (7420,342), (30923,345), (4509,351), (7427,512)] (by decide +kernel)
private theorem r46963 : OptReplay.Span certDb 46963 46964 :=
  OptReplay.advanceRup certDb 46963 [(435,361), (441,337), (46962,366), (4182,343), (447,375), (46466,271), (7420,208), (46787,160), (798,241), (46779,137), (14015,272), (7360,264), (40115,512)] (by decide +kernel)
private theorem r46964 : OptReplay.Span certDb 46964 46965 :=
  OptReplay.advanceRup certDb 46964 [(435,361), (441,337), (445,257), (41269,174), (38605,143), (24431,327), (555,287), (46963,201), (46959,334), (4523,343), (4539,279), (46848,367), (7420,208), (7435,232), (5499,193), (5501,145), (41290,512)] (by decide +kernel)
private theorem r46965 : OptReplay.Span certDb 46965 46966 :=
  OptReplay.advanceRup certDb 46965 [(808,209), (811,169), (7392,176), (44779,145), (441,337), (7420,342), (435,361), (445,257), (41269,174), (38605,143), (7435,232), (36878,216), (41930,193), (46918,335), (46959,286), (4531,279), (4529,303), (41290,326), (37994,512)] (by decide +kernel)
private theorem r46966 : OptReplay.Span certDb 46966 46967 :=
  OptReplay.advanceRup certDb 46966 [(441,337), (808,209), (7420,342), (811,169), (445,257), (7392,176), (44779,145), (46965,366), (46848,335), (4174,351), (46951,192), (7416,328), (41930,217), (46932,345), (7427,512)] (by decide +kernel)
private theorem r46967 : OptReplay.Span certDb 46967 46968 :=
  OptReplay.advanceRup certDb 46967 [(5576,239), (5595,231), (5631,167), (923,223), (5618,215), (43577,207), (44857,151), (39623,31), (774,255), (46668,153), (46930,376), (445,257), (441,337), (435,361), (46961,248), (46964,263), (41299,128), (808,209), (7420,342), (46966,200), (41895,233), (46813,177), (7435,366), (41921,217), (21481,311), (4174,351), (7427,344), (41271,304), (30923,512)] (by decide +kernel)
private theorem r46968 : OptReplay.Span certDb 46968 46969 :=
  OptReplay.advanceRup certDb 46968 [(45873,319), (39427,512)] (by decide +kernel)
private theorem r46969 : OptReplay.Span certDb 46969 46970 :=
  OptReplay.advanceRup certDb 46969 [(33874,485), (1513,453), (27948,512)] (by decide +kernel)
private theorem r46970 : OptReplay.Span certDb 46970 46971 :=
  OptReplay.advanceRup certDb 46970 [(5658,221), (778,253), (830,181), (32948,149), (7426,472), (7442,504), (7400,432), (7369,400), (35702,385), (1707,393), (23864,417), (7526,512)] (by decide +kernel)
private theorem r46971 : OptReplay.Span certDb 46971 46972 :=
  OptReplay.advanceRup certDb 46971 [(7424,212), (37101,157), (43566,173), (5970,205), (36954,512)] (by decide +kernel)
private theorem r46972 : OptReplay.Span certDb 46972 46973 :=
  OptReplay.advanceRup certDb 46972 [(901,197), (39813,512)] (by decide +kernel)
private theorem r46973 : OptReplay.Span certDb 46973 46974 :=
  OptReplay.advanceRup certDb 46973 [(201,417), (115,497), (14045,512)] (by decide +kernel)
private theorem r46974 : OptReplay.Span certDb 46974 46975 :=
  OptReplay.advanceRup certDb 46974 [(36579,184), (6186,512)] (by decide +kernel)
private theorem r46975 : OptReplay.Span certDb 46975 46976 :=
  OptReplay.advanceRup certDb 46975 [(19967,467), (2045,427), (40604,512)] (by decide +kernel)
private theorem r46976 : OptReplay.Span certDb 46976 46977 :=
  OptReplay.advanceRup certDb 46976 [(38608,453), (38361,389), (27,469), (27933,429), (7533,404), (45682,512)] (by decide +kernel)
private theorem r46977 : OptReplay.Span certDb 46977 46978 :=
  OptReplay.advanceRup certDb 46977 [(41778,469), (21384,482), (45575,420), (44147,460), (37384,501), (46489,413), (27876,445), (1263,114), (42121,99), (1245,58), (26022,75), (22492,512)] (by decide +kernel)
private theorem r46978 : OptReplay.Span certDb 46978 46979 :=
  OptReplay.advanceRup certDb 46978 [(41778,469), (1251,82), (46977,428), (35118,413), (27950,512)] (by decide +kernel)
private theorem r46979 : OptReplay.Span certDb 46979 46980 :=
  OptReplay.advanceRup certDb 46979 [(27583,437), (38172,461), (7562,512)] (by decide +kernel)
private theorem r46980 : OptReplay.Span certDb 46980 46981 :=
  OptReplay.advanceRup certDb 46980 [(21802,236), (45687,512)] (by decide +kernel)
private theorem r46981 : OptReplay.Span certDb 46981 46982 :=
  OptReplay.advanceRup certDb 46981 [(880,233), (968,209), (941,217), (1030,129), (45692,161), (42599,184), (23899,241), (7421,512)] (by decide +kernel)
private theorem r46982 : OptReplay.Span certDb 46982 46983 :=
  OptReplay.advanceRup certDb 46982 [(42599,184), (46981,248), (809,512)] (by decide +kernel)
private theorem r46983 : OptReplay.Span certDb 46983 46984 :=
  OptReplay.advanceRup certDb 46983 [(46980,157), (5836,229), (33640,512)] (by decide +kernel)
private theorem r46984 : OptReplay.Span certDb 46984 46985 :=
  OptReplay.advanceRup certDb 46984 [(881,233), (7393,168), (46981,512)] (by decide +kernel)
private theorem r46985 : OptReplay.Span certDb 46985 46986 :=
  OptReplay.advanceRup certDb 46985 [(46982,160), (1028,512)] (by decide +kernel)
private theorem r46986 : OptReplay.Span certDb 46986 46987 :=
  OptReplay.advanceRup certDb 46986 [(21793,141), (45880,239), (43577,191), (46001,512)] (by decide +kernel)
private theorem r46987 : OptReplay.Span certDb 46987 46988 :=
  OptReplay.advanceRup certDb 46987 [(5435,253), (836,245), (39449,87), (6053,189), (41429,78), (46983,237), (46980,157), (960,197), (46986,207), (37014,118), (37040,63), (39487,190), (44692,70), (33357,239), (1108,111), (1261,512)] (by decide +kernel)
private theorem r46988 : OptReplay.Span certDb 46988 46989 :=
  OptReplay.advanceRup certDb 46988 [(965,133), (46980,157), (7355,228), (5970,205), (46983,237), (836,245), (6128,189), (43566,220), (39449,87), (37033,78), (46987,247), (1264,118), (40102,23), (37040,63), (23457,55), (44883,30), (1148,95), (35286,103), (20454,7), (38944,15), (39264,46), (37957,39), (1109,111), (38977,127), (34223,512)] (by decide +kernel)
private theorem r46989 : OptReplay.Span certDb 46989 46990 :=
  OptReplay.advanceRup certDb 46989 [(40102,23), (23457,55), (44883,30), (1148,95), (35286,103), (20454,7), (38944,15), (39264,46), (37957,39), (1109,111), (38977,127), (34223,512)] (by decide +kernel)
private theorem r46990 : OptReplay.Span certDb 46990 46991 :=
  OptReplay.advanceRup certDb 46990 [(1148,95), (33606,55), (34831,39), (1255,222), (41272,230), (1240,166), (35486,214), (5776,512)] (by decide +kernel)
private theorem r46991 : OptReplay.Span certDb 46991 46992 :=
  OptReplay.advanceRup certDb 46991 [(1261,238), (44870,71), (1264,118), (46990,31), (1237,158), (29578,223), (1255,94), (1152,39), (6526,55), (41631,47), (41272,230), (1243,174), (5790,512)] (by decide +kernel)
private theorem r46992 : OptReplay.Span certDb 46992 46993 :=
  OptReplay.advanceRup certDb 46992 [(1264,118), (40102,23), (44870,71), (7272,6), (1261,238), (46991,102), (1046,127), (38509,95), (26727,39), (35286,31), (6897,47), (33707,230), (1255,222), (1237,158), (5779,512)] (by decide +kernel)
private theorem r46993 : OptReplay.Span certDb 46993 46994 :=
  OptReplay.advanceRup certDb 46993 [(836,245), (1264,118), (46983,237), (46988,173), (7397,188), (35760,221), (965,133), (46980,157), (7355,228), (5976,165), (963,181), (960,197), (40102,23), (46989,62), (44870,71), (7272,6), (46992,110), (6714,95), (1109,47), (44452,39), (38395,55), (44845,151), (34916,31), (32941,191), (8886,512)] (by decide +kernel)
private theorem r46994 : OptReplay.Span certDb 46994 46995 :=
  OptReplay.advanceRup certDb 46994 [(46988,173), (35760,221), (965,133), (46980,157), (7355,228), (5970,205), (5976,165), (46983,237), (963,181), (836,245), (1264,118), (46993,79), (1249,206), (44833,223), (44835,151), (1255,94), (36048,175), (36599,39), (1243,46), (1240,166), (38055,55), (45817,214), (6101,191), (5939,231), (38546,103), (41272,512)] (by decide +kernel)
private theorem r46995 : OptReplay.Span certDb 46995 46996 :=
  OptReplay.advanceRup certDb 46995 [(46994,246), (46983,237), (46988,173), (7397,188), (35760,221), (965,133), (46980,157), (7355,228), (5970,205), (5976,165), (963,181), (960,197), (836,245), (43577,191), (44835,151), (40725,215), (45872,512)] (by decide +kernel)
private theorem r46996 : OptReplay.Span certDb 46996 46997 :=
  OptReplay.advanceRup certDb 46996 [(46988,173), (35760,221), (965,133), (46980,157), (7355,228), (5970,205), (5976,165), (46983,237), (963,181), (960,197), (836,245), (46994,246), (46995,207), (1249,78), (44848,110), (1109,47), (1108,71), (44846,151), (1243,174), (44838,23), (7272,6), (41949,127), (44452,39), (1240,166), (17517,238), (5578,512)] (by decide +kernel)
private theorem r46997 : OptReplay.Span certDb 46997 46998 :=
  OptReplay.advanceRup certDb 46997 [(965,133), (46980,157), (7355,228), (5970,205), (46996,86), (46988,173), (836,245), (35760,221), (46983,237), (45662,127), (44831,79), (1249,206), (7397,188), (5976,165), (960,197), (36972,151), (43577,191), (40725,215), (45872,512)] (by decide +kernel)
private theorem r46998 : OptReplay.Span certDb 46998 46999 :=
  OptReplay.advanceRup certDb 46998 [(46983,237), (46980,157), (963,181), (965,133), (836,245), (7355,228), (5976,165), (5970,205), (46988,173), (35760,221), (46996,86), (45662,127), (36947,23), (44831,79), (36934,63), (1249,206), (46997,247), (1264,118), (34619,95), (40712,103), (40767,15), (1086,55), (1255,222), (19338,239), (45690,191), (1261,110), (34999,46), (42970,512)] (by decide +kernel)
private theorem r46999 : OptReplay.Span certDb 46999 47000 :=
  OptReplay.advanceRup certDb 46999 [(46616,469), (44143,389), (2330,405), (40173,512)] (by decide +kernel)
private theorem r47000 : OptReplay.Span certDb 47000 47001 :=
  OptReplay.advanceRup certDb 47000 [(1264,118), (34619,95), (43580,63), (1087,23), (40767,15), (1255,222), (1246,190), (22850,231), (37182,239), (38817,512)] (by decide +kernel)
private theorem r47001 : OptReplay.Span certDb 47001 47002 :=
  OptReplay.advanceRup certDb 47001 [(43577,207), (44857,151), (33310,223), (33357,239), (1255,94), (46560,15), (34619,119), (8883,512)] (by decide +kernel)
private theorem r47002 : OptReplay.Span certDb 47002 47003 :=
  OptReplay.advanceRup certDb 47002 [(47000,246), (45541,23), (47001,191), (1246,62), (43580,119), (37117,95), (43696,79), (1255,222), (36328,239), (33863,207), (1261,110), (45819,174), (44270,47), (22842,14), (37281,31), (34737,55), (1237,158), (8886,150), (5610,512)] (by decide +kernel)
private theorem r47003 : OptReplay.Span certDb 47003 47004 :=
  OptReplay.advanceRup certDb 47003 [(1246,62), (1261,110), (45839,79), (44270,47), (28772,71), (1114,23), (37281,31), (7308,54), (7272,6), (1237,158), (37031,119), (34330,39), (44587,103), (25129,15), (44934,215), (39650,230), (8883,150), (46202,512)] (by decide +kernel)
private theorem r47004 : OptReplay.Span certDb 47004 47005 :=
  OptReplay.advanceRup certDb 47004 [(1246,62), (47003,238), (34017,231), (1258,102), (34982,71), (31853,15), (42318,110), (23547,512)] (by decide +kernel)
private theorem r47005 : OptReplay.Span certDb 47005 47006 :=
  OptReplay.advanceRup certDb 47005 [(47004,190), (43577,207), (44857,151), (37296,79), (33310,223), (33357,239), (1255,94), (1261,110), (46560,15), (46559,71), (8883,118), (44692,62), (23559,512)] (by decide +kernel)
private theorem r47006 : OptReplay.Span certDb 47006 47007 :=
  OptReplay.advanceRup certDb 47006 [(1264,118), (37193,215), (44557,103), (40029,159), (1258,230), (1237,30), (37254,512)] (by decide +kernel)
private theorem r47007 : OptReplay.Span certDb 47007 47008 :=
  OptReplay.advanceRup certDb 47007 [(1264,118), (37296,79), (47006,111), (1261,238), (36486,207), (862,175), (37182,223), (41269,214), (1255,94), (37106,62), (43560,512)] (by decide +kernel)
private theorem r47008 : OptReplay.Span certDb 47008 47009 :=
  OptReplay.advanceRup certDb 47008 [(46998,252), (5462,189), (836,245), (960,197), (963,181), (46980,157), (46983,237), (789,173), (5435,229), (786,221), (43648,141), (7386,164), (47002,87), (47005,247), (47007,191), (1246,62), (1264,118), (37108,207), (45822,175), (37109,95), (1243,46), (1255,222), (35231,230), (5776,512)] (by decide +kernel)
private theorem r47009 : OptReplay.Span certDb 47009 47010 :=
  OptReplay.advanceRup certDb 47009 [(836,245), (960,197), (46980,157), (46983,237), (46998,252), (5435,229), (5462,189), (786,221), (963,181), (7386,164), (43648,141), (47002,87), (47005,247), (47008,215), (42774,143), (789,173), (47007,191), (1246,62), (1264,118), (7413,204), (1255,222), (35486,167), (42061,207), (41292,174), (35588,47), (5805,159), (21609,30), (8882,14), (45066,512)] (by decide +kernel)
private theorem r47010 : OptReplay.Span certDb 47010 47011 :=
  OptReplay.advanceRup certDb 47010 [(41797,23), (23559,78), (6526,55), (32550,31), (24027,103), (1237,158), (8886,150), (40017,512)] (by decide +kernel)
private theorem r47011 : OptReplay.Span certDb 47011 47012 :=
  OptReplay.advanceRup certDb 47011 [(46998,252), (786,221), (963,181), (46980,157), (5435,229), (836,245), (960,197), (46983,237), (5462,189), (7386,164), (43648,141), (47002,87), (47005,247), (1264,118), (789,173), (47007,191), (1246,62), (47010,95), (1255,222), (47008,215), (47009,110), (35486,167), (44557,103), (6489,55), (8895,512)] (by decide +kernel)
private theorem r47012 : OptReplay.Span certDb 47012 47013 :=
  OptReplay.advanceRup certDb 47012 [(836,245), (960,197), (963,181), (46980,157), (46983,237), (46998,252), (789,173), (5435,229), (5462,189), (786,221), (7386,164), (43648,141), (47002,87), (47005,247), (1264,118), (47007,191), (1246,62), (47011,239), (1261,110), (45839,79), (44270,47), (37031,30), (37281,512)] (by decide +kernel)
private theorem r47013 : OptReplay.Span certDb 47013 47014 :=
  OptReplay.advanceRup certDb 47013 [(6480,87), (44270,47), (6489,55), (45839,79), (7308,512)] (by decide +kernel)
private theorem r47014 : OptReplay.Span certDb 47014 47015 :=
  OptReplay.advanceRup certDb 47014 [(37808,3), (44849,42), (6617,99), (44644,123), (7270,512)] (by decide +kernel)
private theorem r47015 : OptReplay.Span certDb 47015 47016 :=
  OptReplay.advanceRup certDb 47015 [(44764,27), (38611,59), (36966,512)] (by decide +kernel)
private theorem r47016 : OptReplay.Span certDb 47016 47017 :=
  OptReplay.advanceRup certDb 47016 [(47015,115), (36014,27), (31654,443), (1236,410), (1245,58), (42029,19), (44718,459), (38730,10), (1248,74), (1121,107), (40668,99), (34573,512)] (by decide +kernel)
private theorem r47017 : OptReplay.Span certDb 47017 47018 :=
  OptReplay.advanceRup certDb 47017 [(1251,466), (45655,410), (27415,427), (27317,451), (21868,507), (7561,490), (41423,418), (45527,395), (19967,459), (18296,475), (2604,483), (31519,122), (18241,75), (1248,512)] (by decide +kernel)
private theorem r47018 : OptReplay.Span certDb 47018 47019 :=
  OptReplay.advanceRup certDb 47018 [(37874,306), (724,512)] (by decide +kernel)
private theorem r47019 : OptReplay.Span certDb 47019 47020 :=
  OptReplay.advanceRup certDb 47019 [(1248,458), (23276,123), (21322,512)] (by decide +kernel)
private theorem r47020 : OptReplay.Span certDb 47020 47021 :=
  OptReplay.advanceRup certDb 47020 [(6004,209), (6019,145), (7419,212), (7369,148), (47012,512)] (by decide +kernel)
private theorem r47021 : OptReplay.Span certDb 47021 47022 :=
  OptReplay.advanceRup certDb 47021 [(1236,410), (38742,83), (7287,50), (26177,122), (43352,11), (23652,75), (45701,512)] (by decide +kernel)
private theorem r47022 : OptReplay.Span certDb 47022 47023 :=
  OptReplay.advanceRup certDb 47022 [(40576,490), (2352,512)] (by decide +kernel)
private theorem r47023 : OptReplay.Span certDb 47023 47024 :=
  OptReplay.advanceRup certDb 47023 [(35985,305), (32449,345), (26552,337), (27489,321), (446,281), (21379,306), (7510,338), (18297,265), (646,331), (34917,291), (25298,347), (29295,283), (16771,512)] (by decide +kernel)
private theorem r47024 : OptReplay.Span certDb 47024 47025 :=
  OptReplay.advanceRup certDb 47024 [(35985,305), (26552,337), (27489,321), (21379,306), (41653,361), (7510,338), (18297,265), (7520,362), (651,275), (25618,323), (7460,266), (38409,283), (23039,347), (24267,512)] (by decide +kernel)
private theorem r47025 : OptReplay.Span certDb 47025 47026 :=
  OptReplay.advanceRup certDb 47025 [(43107,91), (1181,43), (42993,123), (1100,115), (45656,512)] (by decide +kernel)
private theorem r47026 : OptReplay.Span certDb 47026 47027 :=
  OptReplay.advanceRup certDb 47026 [(38362,427), (28597,418), (1242,428), (321,437), (41984,461), (37771,512)] (by decide +kernel)
private theorem r47027 : OptReplay.Span certDb 47027 47028 :=
  OptReplay.advanceRup certDb 47027 [(1257,484), (38362,427), (47025,51), (47026,42), (1072,123), (44219,11), (1183,3), (23629,59), (7270,26), (46254,91), (1254,476), (36770,501), (2253,493), (1263,114), (25944,512)] (by decide +kernel)
private theorem r47028 : OptReplay.Span certDb 47028 47029 :=
  OptReplay.advanceRup certDb 47028 [(829,245), (5866,213), (8609,221), (7424,512)] (by decide +kernel)
private theorem r47029 : OptReplay.Span certDb 47029 47030 :=
  OptReplay.advanceRup certDb 47029 [(738,297), (742,289), (38748,329), (26339,352), (25347,512)] (by decide +kernel)
private theorem r47030 : OptReplay.Span certDb 47030 47031 :=
  OptReplay.advanceRup certDb 47030 [(35131,377), (43962,305), (540,329), (21379,306), (25638,512)] (by decide +kernel)
private theorem r47031 : OptReplay.Span certDb 47031 47032 :=
  OptReplay.advanceRup certDb 47031 [(281,385), (121,401), (27311,512)] (by decide +kernel)
private theorem r47032 : OptReplay.Span certDb 47032 47033 :=
  OptReplay.advanceRup certDb 47032 [(29419,329), (34562,313), (7508,458), (7500,442), (26809,512)] (by decide +kernel)
private theorem r47033 : OptReplay.Span certDb 47033 47034 :=
  OptReplay.advanceRup certDb 47033 [(28468,321), (32449,377), (24790,265), (7524,506), (23485,451), (31446,395), (7502,322), (7460,266), (25619,512)] (by decide +kernel)
private theorem r47034 : OptReplay.Span certDb 47034 47035 :=
  OptReplay.advanceRup certDb 47034 [(34957,419), (1239,34), (1163,91), (1254,474), (43439,19), (37351,403), (1233,512)] (by decide +kernel)
private theorem r47035 : OptReplay.Span certDb 47035 47036 :=
  OptReplay.advanceRup certDb 47035 [(37179,459), (21381,466), (1233,18), (1248,74), (27415,427), (1211,27), (32697,43), (1242,512)] (by decide +kernel)
private theorem r47036 : OptReplay.Span certDb 47036 47037 :=
  OptReplay.advanceRup certDb 47036 [(1211,27), (26675,107), (1236,410), (1260,490), (2809,419), (41423,512)] (by decide +kernel)
private theorem r47037 : OptReplay.Span certDb 47037 47038 :=
  OptReplay.advanceRup certDb 47037 [(34745,491), (40574,512)] (by decide +kernel)
private theorem r47038 : OptReplay.Span certDb 47038 47039 :=
  OptReplay.advanceRup certDb 47038 [(323,437), (2904,469), (7562,512)] (by decide +kernel)
private theorem r47039 : OptReplay.Span certDb 47039 47040 :=
  OptReplay.advanceRup certDb 47039 [(24402,482), (47037,512)] (by decide +kernel)
private theorem r47040 : OptReplay.Span certDb 47040 47041 :=
  OptReplay.advanceRup certDb 47040 [(3013,461), (47038,512)] (by decide +kernel)
private theorem r47041 : OptReplay.Span certDb 47041 47042 :=
  OptReplay.advanceRup certDb 47041 [(47040,413), (7543,396), (1953,501), (1208,51), (34711,421), (142,493), (7562,468), (41768,484), (37487,115), (1455,509), (7297,34), (34744,512)] (by decide +kernel)
private theorem r47042 : OptReplay.Span certDb 47042 47043 :=
  OptReplay.advanceRup certDb 47042 [(1251,82), (23629,43), (37976,426), (31290,75), (34404,115), (1248,458), (41822,512)] (by decide +kernel)
private theorem r47043 : OptReplay.Span certDb 47043 47044 :=
  OptReplay.advanceRup certDb 47043 [(142,493), (47039,411), (47040,413), (1236,26), (41936,11), (1208,51), (27307,91), (34711,421), (36061,405), (7543,396), (26564,99), (1953,501), (47041,436), (43680,508), (2567,485), (46197,469), (17712,67), (1251,82), (38508,3), (47042,506), (16942,512)] (by decide +kernel)
private theorem r47044 : OptReplay.Span certDb 47044 47045 :=
  OptReplay.advanceRup certDb 47044 [(142,493), (47039,411), (47040,413), (1236,26), (41936,11), (27307,91), (47043,460), (258,469), (17708,500), (1251,82), (1953,397), (1405,509), (23629,43), (23392,512)] (by decide +kernel)
private theorem r47045 : OptReplay.Span certDb 47045 47046 :=
  OptReplay.advanceRup certDb 47045 [(142,493), (47040,413), (47044,122), (31609,512)] (by decide +kernel)
private theorem r47046 : OptReplay.Span certDb 47046 47047 :=
  OptReplay.advanceRup certDb 47046 [(34711,421), (36061,405), (142,493), (18404,500), (321,437), (40786,389), (2568,485), (3114,397), (36692,469), (46127,461), (1251,82), (37765,74), (40493,512)] (by decide +kernel)
private theorem r47047 : OptReplay.Span certDb 47047 47048 :=
  OptReplay.advanceRup certDb 47047 [(142,493), (37733,467), (47046,429), (47040,413), (47045,18), (47036,512)] (by decide +kernel)
private theorem r47048 : OptReplay.Span certDb 47048 47049 :=
  OptReplay.advanceRup certDb 47048 [(142,493), (36061,405), (1233,18), (26675,107), (1260,490), (26607,443), (1209,51), (1211,27), (47040,413), (47035,460), (8885,436), (17708,500), (1952,512)] (by decide +kernel)
private theorem r47049 : OptReplay.Span certDb 47049 47050 :=
  OptReplay.advanceRup certDb 47049 [(36061,405), (142,493), (47047,403), (21381,466), (1233,18), (26675,107), (1260,490), (2334,483), (47048,428), (18404,500), (40786,389), (2568,485), (3114,397), (46127,461), (1257,98), (37765,74), (6939,512)] (by decide +kernel)
private theorem r47050 : OptReplay.Span certDb 47050 47051 :=
  OptReplay.advanceRup certDb 47050 [(34711,421), (36061,405), (18404,500), (32,509), (40786,389), (36692,469), (46127,461), (36512,512)] (by decide +kernel)
private theorem r47051 : OptReplay.Span certDb 47051 47052 :=
  OptReplay.advanceRup certDb 47051 [(34711,421), (142,493), (1254,90), (1163,35), (27307,27), (1161,67), (1239,418), (37931,427), (47050,429), (47040,413), (1242,42), (1124,107), (1206,51), (34519,98), (1260,490), (6915,75), (34528,115), (34542,498), (26063,436), (25305,500), (1952,512)] (by decide +kernel)
private theorem r47052 : OptReplay.Span certDb 47052 47053 :=
  OptReplay.advanceRup certDb 47052 [(34711,421), (36061,405), (142,493), (47051,474), (47049,450), (27317,426), (47034,122), (2362,491), (1065,107), (1260,512)] (by decide +kernel)
private theorem r47053 : OptReplay.Span certDb 47053 47054 :=
  OptReplay.advanceRup certDb 47053 [(34711,421), (36061,405), (142,493), (27317,426), (34957,419), (37351,403), (2362,491), (1239,34), (1233,18), (1260,106), (31447,115), (23655,461), (41438,51), (19885,99), (6805,91), (44369,27), (24942,512)] (by decide +kernel)
private theorem r47054 : OptReplay.Span certDb 47054 47055 :=
  OptReplay.advanceRup certDb 47054 [(910,193), (914,153), (841,233), (41552,169), (7393,184), (21792,208), (41752,137), (41746,512)] (by decide +kernel)
private theorem r47055 : OptReplay.Span certDb 47055 47056 :=
  OptReplay.advanceRup certDb 47055 [(37389,185), (37416,160), (7393,168), (1029,512)] (by decide +kernel)
private theorem r47056 : OptReplay.Span certDb 47056 47057 :=
  OptReplay.advanceRup certDb 47056 [(838,181), (5665,205), (32948,220), (40739,512)] (by decide +kernel)
private theorem r47057 : OptReplay.Span certDb 47057 47058 :=
  OptReplay.advanceRup certDb 47057 [(5733,169), (5734,145), (5730,209), (36842,193), (7349,512)] (by decide +kernel)
private theorem r47058 : OptReplay.Span certDb 47058 47059 :=
  OptReplay.advanceRup certDb 47058 [(904,165), (901,197), (785,253), (47012,213), (1043,141), (47056,245), (5991,189), (7424,220), (37300,205), (39813,180), (40718,237), (8644,173), (45962,512)] (by decide +kernel)
private theorem r47059 : OptReplay.Span certDb 47059 47060 :=
  OptReplay.advanceRup certDb 47059 [(27415,467), (46540,395), (38362,507), (7524,376), (27489,321), (18297,265), (7502,322), (7460,266), (25619,512)] (by decide +kernel)
private theorem r47060 : OptReplay.Span certDb 47060 47061 :=
  OptReplay.advanceRup certDb 47060 [(35985,305), (446,281), (41653,361), (7476,282), (7520,362), (31771,512)] (by decide +kernel)
private theorem r47061 : OptReplay.Span certDb 47061 47062 :=
  OptReplay.advanceRup certDb 47061 [(7460,264), (30236,283), (754,281), (7476,512)] (by decide +kernel)
private theorem r47062 : OptReplay.Span certDb 47062 47063 :=
  OptReplay.advanceRup certDb 47062 [(25125,291), (751,283), (3594,379), (7478,288), (7476,280), (7524,376), (3726,512)] (by decide +kernel)
private theorem r47063 : OptReplay.Span certDb 47063 47064 :=
  OptReplay.advanceRup certDb 47063 [(7476,282), (34693,361), (4401,363), (7520,512)] (by decide +kernel)
private theorem r47064 : OptReplay.Span certDb 47064 47065 :=
  OptReplay.advanceRup certDb 47064 [(649,339), (7508,330), (5148,283), (527,363), (31839,314), (40829,299), (7520,360), (3586,379), (37922,307), (47030,265), (7524,376), (21379,304), (27347,512)] (by decide +kernel)
private theorem r47065 : OptReplay.Span certDb 47065 47066 :=
  OptReplay.advanceRup certDb 47065 [(8562,173), (5642,213), (35952,512)] (by decide +kernel)
private theorem r47066 : OptReplay.Span certDb 47066 47067 :=
  OptReplay.advanceRup certDb 47066 [(44821,161), (914,153), (7380,164), (7376,156), (43535,512)] (by decide +kernel)
private theorem r47067 : OptReplay.Span certDb 47067 47068 :=
  OptReplay.advanceRup certDb 47067 [(1038,157), (47012,213), (828,237), (5675,221), (5702,189), (37302,512)] (by decide +kernel)
private theorem r47068 : OptReplay.Span certDb 47068 47069 :=
  OptReplay.advanceRup certDb 47068 [(5676,181), (931,189), (7374,512)] (by decide +kernel)
private theorem r47069 : OptReplay.Span certDb 47069 47070 :=
  OptReplay.advanceRup certDb 47069 [(47058,229), (1043,141), (47012,213), (828,245), (40718,181), (45994,173), (7386,164), (7396,204), (8519,253), (5859,221), (7424,512)] (by decide +kernel)
private theorem r47070 : OptReplay.Span certDb 47070 47071 :=
  OptReplay.advanceRup certDb 47070 [(35052,157), (5869,189), (5871,181), (7374,512)] (by decide +kernel)
private theorem r47071 : OptReplay.Span certDb 47071 47072 :=
  OptReplay.advanceRup certDb 47071 [(40722,79), (43580,119), (1249,206), (1264,246), (36448,512)] (by decide +kernel)
private theorem r47072 : OptReplay.Span certDb 47072 47073 :=
  OptReplay.advanceRup certDb 47072 [(1246,62), (47071,87), (41784,151), (36942,78), (41280,158), (44797,512)] (by decide +kernel)
private theorem r47073 : OptReplay.Span certDb 47073 47074 :=
  OptReplay.advanceRup certDb 47073 [(40722,87), (36945,151), (44797,159), (1252,214), (1234,22), (1237,30), (45001,255), (40102,119), (39588,63), (33450,38), (39747,231), (41279,512)] (by decide +kernel)
private theorem r47074 : OptReplay.Span certDb 47074 47075 :=
  OptReplay.advanceRup certDb 47074 [(47072,190), (47073,79), (1249,206), (40769,23), (43577,247), (1234,150), (1264,118), (5949,231), (43661,512)] (by decide +kernel)
private theorem r47075 : OptReplay.Span certDb 47075 47076 :=
  OptReplay.advanceRup certDb 47075 [(38966,361), (25752,305), (742,289), (7520,362), (21379,306), (7478,290), (38040,512)] (by decide +kernel)
private theorem r47076 : OptReplay.Span certDb 47076 47077 :=
  OptReplay.advanceRup certDb 47076 [(3594,259), (674,283), (32252,347), (3573,339), (7267,262), (7333,350), (32315,315), (42344,319), (7315,512)] (by decide +kernel)
private theorem r47077 : OptReplay.Span certDb 47077 47078 :=
  OptReplay.advanceRup certDb 47077 [(7374,180), (33109,245), (5960,213), (36413,141), (7365,236), (40610,173), (33956,205), (40722,87), (1252,214), (40749,22), (45001,255), (40102,119), (1264,246), (45965,207), (818,223), (40750,38), (822,151), (42189,71), (40751,63), (44692,512)] (by decide +kernel)
private theorem r47078 : OptReplay.Span certDb 47078 47079 :=
  OptReplay.advanceRup certDb 47078 [(41666,281), (7377,286), (23672,337), (40454,343), (7420,512)] (by decide +kernel)
private theorem r47079 : OptReplay.Span certDb 47079 47080 :=
  OptReplay.advanceRup certDb 47079 [(21378,258), (41299,262), (24540,275), (755,279), (7286,512)] (by decide +kernel)
private theorem r47080 : OptReplay.Span certDb 47080 47081 :=
  OptReplay.advanceRup certDb 47080 [(29417,321), (678,281), (540,361), (39847,305), (7409,326), (7377,286), (7435,366), (41271,310), (38454,512)] (by decide +kernel)
private theorem r47081 : OptReplay.Span certDb 47081 47082 :=
  OptReplay.advanceRup certDb 47081 [(7390,168), (7526,392), (5742,217), (7426,472), (2823,465), (37918,433), (7558,512)] (by decide +kernel)
private theorem r47082 : OptReplay.Span certDb 47082 47083 :=
  OptReplay.advanceRup certDb 47082 [(34711,421), (37455,500), (31284,512)] (by decide +kernel)
private theorem r47083 : OptReplay.Span certDb 47083 47084 :=
  OptReplay.advanceRup certDb 47083 [(36918,441), (40763,505), (36926,512)] (by decide +kernel)
private theorem r47084 : OptReplay.Span certDb 47084 47085 :=
  OptReplay.advanceRup certDb 47084 [(1006,189), (45455,512)] (by decide +kernel)
private theorem r47085 : OptReplay.Span certDb 47085 47086 :=
  OptReplay.advanceRup certDb 47085 [(47084,157), (40610,173), (36449,253), (935,165), (930,205), (834,245), (876,149), (5833,229), (7355,132), (8606,213), (8608,197), (47074,512)] (by decide +kernel)
private theorem r47086 : OptReplay.Span certDb 47086 47087 :=
  OptReplay.advanceRup certDb 47086 [(40718,149), (40721,197), (47084,157), (40610,173), (36449,253), (37047,164), (40724,79), (1249,206), (40726,86), (40727,246), (40725,215), (40740,151), (45968,254), (41285,198), (5323,512)] (by decide +kernel)
private theorem r47087 : OptReplay.Span certDb 47087 47088 :=
  OptReplay.advanceRup certDb 47087 [(861,239), (988,191), (5621,247), (888,231), (6156,159), (44983,512)] (by decide +kernel)
private theorem r47088 : OptReplay.Span certDb 47088 47089 :=
  OptReplay.advanceRup certDb 47088 [(38966,257), (36684,321), (35131,377), (545,297), (21378,258), (43780,307), (43962,305), (21379,512)] (by decide +kernel)
private theorem r47089 : OptReplay.Span certDb 47089 47090 :=
  OptReplay.advanceRup certDb 47089 [(1177,51), (26022,115), (25113,99), (7297,512)] (by decide +kernel)
private theorem r47090 : OptReplay.Span certDb 47090 47091 :=
  OptReplay.advanceRup certDb 47090 [(36449,253), (5831,165), (5830,189), (827,245), (866,205), (867,197), (47077,79), (36942,63), (40769,23), (46259,39), (42134,512)] (by decide +kernel)
private theorem r47091 : OptReplay.Span certDb 47091 47092 :=
  OptReplay.advanceRup certDb 47091 [(628,335), (4965,287), (33613,295), (32340,375), (13967,512)] (by decide +kernel)
private theorem r47092 : OptReplay.Span certDb 47092 47093 :=
  OptReplay.advanceRup certDb 47092 [(1132,39), (46573,7), (1081,119), (36157,87), (42005,95), (41829,47), (36453,63), (32408,70), (45794,512)] (by decide +kernel)
private theorem r47093 : OptReplay.Span certDb 47093 47094 :=
  OptReplay.advanceRup certDb 47093 [(44651,91), (45596,42), (44644,512)] (by decide +kernel)
private theorem r47094 : OptReplay.Span certDb 47094 47095 :=
  OptReplay.advanceRup certDb 47094 [(45049,107), (1158,91), (28449,11), (25628,459), (102,419), (27822,476), (41475,474), (45599,512)] (by decide +kernel)
private theorem r47095 : OptReplay.Span certDb 47095 47096 :=
  OptReplay.advanceRup certDb 47095 [(1257,482), (26022,83), (34750,467), (19518,402), (1251,468), (32699,501), (41778,405), (20281,461), (7542,492), (32777,445), (42461,459), (27804,476), (45599,512)] (by decide +kernel)
private theorem r47096 : OptReplay.Span certDb 47096 47097 :=
  OptReplay.advanceRup certDb 47096 [(1257,482), (41778,405), (20281,461), (1233,402), (7542,492), (2617,443), (32777,445), (1245,512)] (by decide +kernel)
private theorem r47097 : OptReplay.Span certDb 47097 47098 :=
  OptReplay.advanceRup certDb 47097 [(1257,482), (26022,83), (6446,123), (45049,107), (1158,91), (7176,19), (7166,59), (28449,11), (45596,42), (37808,3), (47094,499), (47095,475), (41475,418), (1254,476), (22634,501), (47096,469), (1251,466), (20106,508), (37934,389), (27933,429), (7532,420), (20267,512)] (by decide +kernel)
private theorem r47098 : OptReplay.Span certDb 47098 47099 :=
  OptReplay.advanceRup certDb 47098 [(1254,476), (22634,501), (225,421), (39768,453), (46217,389), (19002,437), (7554,512)] (by decide +kernel)
private theorem r47099 : OptReplay.Span certDb 47099 47100 :=
  OptReplay.advanceRup certDb 47099 [(45599,458), (17187,512)] (by decide +kernel)
private theorem r47100 : OptReplay.Span certDb 47100 47101 :=
  OptReplay.advanceRup certDb 47100 [(32679,491), (42461,493), (1260,512)] (by decide +kernel)
private theorem r47101 : OptReplay.Span certDb 47101 47102 :=
  OptReplay.advanceRup certDb 47101 [(41778,405), (21708,444), (31269,437), (22961,512)] (by decide +kernel)
private theorem r47102 : OptReplay.Span certDb 47102 47103 :=
  OptReplay.advanceRup certDb 47102 [(41778,405), (7297,114), (47098,474), (47101,492), (38433,445), (40275,420), (42717,512)] (by decide +kernel)
private theorem r47103 : OptReplay.Span certDb 47103 47104 :=
  OptReplay.advanceRup certDb 47103 [(7166,59), (7297,114), (34689,107), (31865,19), (41950,91), (26022,83), (37706,11), (1257,482), (47097,396), (47098,474), (34750,467), (32168,507), (19518,402), (1251,468), (37976,426), (20281,461), (47099,477), (47102,500), (22673,419), (87,493), (42080,512)] (by decide +kernel)
private theorem r47104 : OptReplay.Span certDb 47104 47105 :=
  OptReplay.advanceRup certDb 47104 [(42774,246), (826,512)] (by decide +kernel)
private theorem r47105 : OptReplay.Span certDb 47105 47106 :=
  OptReplay.advanceRup certDb 47105 [(5626,247), (890,231), (918,223), (5820,239), (6162,175), (6156,199), (1255,220), (40433,512)] (by decide +kernel)
private theorem r47106 : OptReplay.Span certDb 47106 47107 :=
  OptReplay.advanceRup certDb 47106 [(499,305), (17288,313), (7471,512)] (by decide +kernel)
private theorem r47107 : OptReplay.Span certDb 47107 47108 :=
  OptReplay.advanceRup certDb 47107 [(5517,249), (6002,201), (7443,382), (7416,334), (3322,512)] (by decide +kernel)
private theorem r47108 : OptReplay.Span certDb 47108 47109 :=
  OptReplay.advanceRup certDb 47108 [(44821,129), (909,193), (7349,144), (845,241), (911,177), (946,217), (1028,169), (7392,200), (7421,248), (8542,512)] (by decide +kernel)
private theorem r47109 : OptReplay.Span certDb 47109 47110 :=
  OptReplay.advanceRup certDb 47109 [(4557,303), (4527,343), (41270,512)] (by decide +kernel)
private theorem r47110 : OptReplay.Span certDb 47110 47111 :=
  OptReplay.advanceRup certDb 47110 [(46618,247), (45797,223), (45870,214), (44934,238), (41929,190), (5786,512)] (by decide +kernel)
private theorem r47111 : OptReplay.Span certDb 47111 47112 :=
  OptReplay.advanceRup certDb 47111 [(32375,327), (34704,319), (14050,512)] (by decide +kernel)
private theorem r47112 : OptReplay.Span certDb 47112 47113 :=
  OptReplay.advanceRup certDb 47112 [(45814,215), (47104,143), (7420,342), (41292,174), (4956,319), (40418,191), (7405,512)] (by decide +kernel)
private theorem r47113 : OptReplay.Span certDb 47113 47114 :=
  OptReplay.advanceRup certDb 47113 [(5858,157), (5639,245), (1264,118), (43580,512)] (by decide +kernel)
private theorem r47114 : OptReplay.Span certDb 47114 47115 :=
  OptReplay.advanceRup certDb 47114 [(24480,259), (3553,299), (13942,512)] (by decide +kernel)
private theorem r47115 : OptReplay.Span certDb 47115 47116 :=
  OptReplay.advanceRup certDb 47115 [(7280,90), (7324,330), (33095,259), (20121,283), (36821,42), (25950,346), (32252,512)] (by decide +kernel)
private theorem r47116 : OptReplay.Span certDb 47116 47117 :=
  OptReplay.advanceRup certDb 47116 [(3570,259), (32596,283), (38489,306), (4883,299), (13942,512)] (by decide +kernel)
private theorem r47117 : OptReplay.Span certDb 47117 47118 :=
  OptReplay.advanceRup certDb 47117 [(1061,123), (47115,74), (13990,82), (26022,512)] (by decide +kernel)
private theorem r47118 : OptReplay.Span certDb 47118 47119 :=
  OptReplay.advanceRup certDb 47118 [(7278,266), (47116,347), (47117,370), (29138,306), (28713,512)] (by decide +kernel)
private theorem r47119 : OptReplay.Span certDb 47119 47120 :=
  OptReplay.advanceRup certDb 47119 [(1095,51), (1061,123), (7345,378), (47118,10), (46240,43), (28449,67), (41855,82), (7305,298), (7319,322), (26022,75), (37925,331), (7324,512)] (by decide +kernel)
private theorem r47120 : OptReplay.Span certDb 47120 47121 :=
  OptReplay.advanceRup certDb 47120 [(7342,370), (3494,307), (412,355), (13967,512)] (by decide +kernel)
private theorem r47121 : OptReplay.Span certDb 47121 47122 :=
  OptReplay.advanceRup certDb 47121 [(7305,298), (7345,378), (47120,114), (427,259), (47119,99), (7270,2), (7336,354), (41926,83), (3553,267), (3542,331), (30253,307), (13977,512)] (by decide +kernel)
private theorem r47122 : OptReplay.Span certDb 47122 47123 :=
  OptReplay.advanceRup certDb 47122 [(7345,378), (46240,43), (7305,298), (47120,114), (47121,26), (37706,512)] (by decide +kernel)
private theorem r47123 : OptReplay.Span certDb 47123 47124 :=
  OptReplay.advanceRup certDb 47123 [(46240,43), (7305,298), (7345,378), (47122,34), (43194,67), (1165,91), (7319,322), (37925,331), (7324,74), (7183,59), (1192,27), (38861,512)] (by decide +kernel)
private theorem r47124 : OptReplay.Span certDb 47124 47125 :=
  OptReplay.advanceRup certDb 47124 [(35071,107), (6412,99), (41795,115), (7336,354), (7342,370), (412,512)] (by decide +kernel)
private theorem r47125 : OptReplay.Span certDb 47125 47126 :=
  OptReplay.advanceRup certDb 47125 [(3553,355), (3613,283), (7336,98), (23660,371), (1096,115), (7342,512)] (by decide +kernel)
private theorem r47126 : OptReplay.Span certDb 47126 47127 :=
  OptReplay.advanceRup certDb 47126 [(47124,11), (7278,266), (47125,299), (7305,42), (35316,91), (1220,3), (39786,19), (46260,99), (1072,83), (1074,59), (7269,66), (6468,27), (7280,74), (37984,512)] (by decide +kernel)
private theorem r47127 : OptReplay.Span certDb 47127 47128 :=
  OptReplay.advanceRup certDb 47127 [(3594,331), (41928,371), (7324,74), (7342,114), (1138,27), (47119,512)] (by decide +kernel)
private theorem r47128 : OptReplay.Span certDb 47128 47129 :=
  OptReplay.advanceRup certDb 47128 [(7278,266), (47114,355), (7336,98), (47127,259), (13942,298), (47120,114), (673,331), (47119,26), (7324,74), (1138,512)] (by decide +kernel)
private theorem r47129 : OptReplay.Span certDb 47129 47130 :=
  OptReplay.advanceRup certDb 47129 [(47128,10), (46240,43), (47123,122), (23488,3), (7305,298), (47120,114), (1061,99), (41375,59), (7336,354), (32780,75), (3542,331), (7324,512)] (by decide +kernel)
private theorem r47130 : OptReplay.Span certDb 47130 47131 :=
  OptReplay.advanceRup certDb 47130 [(23547,103), (28772,71), (1050,127), (44270,47), (37117,95), (44485,79), (37954,7), (23600,55), (47129,512)] (by decide +kernel)
private theorem r47131 : OptReplay.Span certDb 47131 47132 :=
  OptReplay.advanceRup certDb 47131 [(46240,43), (7305,298), (423,339), (23668,274), (7328,82), (43204,512)] (by decide +kernel)
private theorem r47132 : OptReplay.Span certDb 47132 47133 :=
  OptReplay.advanceRup certDb 47132 [(23547,103), (28772,71), (1050,127), (44270,47), (47130,87), (7330,94), (37018,79), (7308,54), (42894,31), (33552,39), (7296,290), (47131,11), (7278,266), (733,299), (43272,283), (25125,259), (3582,339), (614,347), (7305,42), (7291,26), (7328,82), (38656,355), (34780,99), (7336,512)] (by decide +kernel)
private theorem r47133 : OptReplay.Span certDb 47133 47134 :=
  OptReplay.advanceRup certDb 47133 [(47125,299), (7305,42), (1220,3), (46260,99), (7270,26), (7336,354), (412,371), (7342,114), (6676,59), (38860,75), (37816,66), (7324,330), (6648,83), (3573,339), (7328,512)] (by decide +kernel)
private theorem r47134 : OptReplay.Span certDb 47134 47135 :=
  OptReplay.advanceRup certDb 47134 [(47126,123), (47133,267), (7278,10), (46240,43), (43194,67), (7305,298), (7319,322), (423,339), (37925,331), (7328,82), (7324,74), (34681,512)] (by decide +kernel)
private theorem r47135 : OptReplay.Span certDb 47135 47136 :=
  OptReplay.advanceRup certDb 47135 [(44270,47), (23547,103), (47132,34), (47126,123), (28772,71), (1050,127), (47134,86), (37117,95), (37954,7), (23600,55), (47123,11), (7278,266), (47125,299), (7305,42), (46260,99), (7336,354), (24480,259), (412,371), (17732,347), (7342,114), (13990,82), (42345,512)] (by decide +kernel)
private theorem r47136 : OptReplay.Span certDb 47136 47137 :=
  OptReplay.advanceRup certDb 47136 [(23547,103), (28772,71), (47135,78), (38550,87), (37018,512)] (by decide +kernel)
private theorem r47137 : OptReplay.Span certDb 47137 47138 :=
  OptReplay.advanceRup certDb 47137 [(23629,59), (42335,67), (13973,290), (7319,322), (568,512)] (by decide +kernel)
private theorem r47138 : OptReplay.Span certDb 47138 47139 :=
  OptReplay.advanceRup certDb 47138 [(7305,42), (35316,91), (1214,51), (46260,99), (7336,354), (418,283), (17732,347), (7291,26), (6468,123), (34860,19), (47137,83), (7329,114), (7328,338), (6676,59), (38860,75), (3573,331), (3537,323), (16611,306), (27312,512)] (by decide +kernel)
private theorem r47139 : OptReplay.Span certDb 47139 47140 :=
  OptReplay.advanceRup certDb 47139 [(47138,298), (423,339), (3553,355), (3613,283), (7328,82), (7336,98), (7291,26), (38657,74), (34682,512)] (by decide +kernel)
private theorem r47140 : OptReplay.Span certDb 47140 47141 :=
  OptReplay.advanceRup certDb 47140 [(7278,266), (47139,512)] (by decide +kernel)
private theorem r47141 : OptReplay.Span certDb 47141 47142 :=
  OptReplay.advanceRup certDb 47141 [(3613,283), (43257,58), (7291,26), (41936,512)] (by decide +kernel)
private theorem r47142 : OptReplay.Span certDb 47142 47143 :=
  OptReplay.advanceRup certDb 47142 [(46260,99), (44219,512)] (by decide +kernel)
private theorem r47143 : OptReplay.Span certDb 47143 47144 :=
  OptReplay.advanceRup certDb 47143 [(47140,10), (43194,67), (7319,322), (47142,43), (7305,298), (3597,275), (43191,266), (28708,306), (47141,512)] (by decide +kernel)
private theorem r47144 : OptReplay.Span certDb 47144 47145 :=
  OptReplay.advanceRup certDb 47144 [(1114,23), (28772,71), (7272,6), (44452,39), (1050,127), (23668,274), (733,267), (43197,512)] (by decide +kernel)
private theorem r47145 : OptReplay.Span certDb 47145 47146 :=
  OptReplay.advanceRup certDb 47145 [(1114,23), (28772,71), (7272,6), (44452,39), (7296,290), (1050,127), (44270,47), (46099,19), (47144,299), (7305,42), (1126,107), (44219,98), (1191,75), (1221,3), (40774,27), (43488,347), (6623,115), (43066,275), (38673,339), (45099,123), (32532,91), (23445,371), (16629,512)] (by decide +kernel)
private theorem r47146 : OptReplay.Span certDb 47146 47147 :=
  OptReplay.advanceRup certDb 47146 [(23547,103), (28772,71), (1114,23), (44270,47), (47136,118), (6480,87), (6489,55), (7272,6), (7308,78), (44452,39), (23797,31), (6714,95), (47143,35), (7296,290), (47145,11), (7278,266), (733,299), (43272,283), (25125,259), (3582,339), (614,347), (7305,42), (7291,26), (38656,355), (7328,82), (7336,98), (34780,512)] (by decide +kernel)
private theorem r47147 : OptReplay.Span certDb 47147 47148 :=
  OptReplay.advanceRup certDb 47147 [(28772,71), (1050,127), (44270,47), (19361,118), (7296,290), (6480,87), (6489,55), (36661,307), (733,299), (614,347), (7305,42), (32010,338), (21828,51), (1072,83), (38303,323), (5009,331), (7319,66), (16611,74), (1158,91), (23249,19), (44644,512)] (by decide +kernel)
private theorem r47148 : OptReplay.Span certDb 47148 47149 :=
  OptReplay.advanceRup certDb 47148 [(7345,122), (13942,258), (7305,42), (24540,275), (29148,323), (46246,19), (7319,66), (44651,91), (44644,512)] (by decide +kernel)
private theorem r47149 : OptReplay.Span certDb 47149 47150 :=
  OptReplay.advanceRup certDb 47149 [(21828,51), (1072,83), (41473,115), (7297,98), (37789,90), (6389,512)] (by decide +kernel)
private theorem r47150 : OptReplay.Span certDb 47150 47151 :=
  OptReplay.advanceRup certDb 47150 [(1050,127), (7345,122), (28772,71), (1114,23), (44270,47), (1201,55), (44452,7), (7272,86), (44485,79), (47148,298), (26553,307), (673,331), (7324,74), (47149,43), (7268,2), (13977,82), (44633,91), (38508,512)] (by decide +kernel)
private theorem r47151 : OptReplay.Span certDb 47151 47152 :=
  OptReplay.advanceRup certDb 47151 [(1050,127), (7345,122), (23547,103), (44270,47), (7278,266), (47150,39), (7296,290), (47147,94), (733,299), (614,347), (6714,79), (7305,42), (32010,338), (47149,75), (5009,331), (7324,512)] (by decide +kernel)
private theorem r47152 : OptReplay.Span certDb 47152 47153 :=
  OptReplay.advanceRup certDb 47152 [(23547,103), (28772,71), (1050,127), (1114,23), (38550,87), (6714,95), (7330,118), (7272,6), (44452,39), (23797,31), (7296,290), (7291,282), (733,267), (13956,346), (20188,338), (39065,512)] (by decide +kernel)
private theorem r47153 : OptReplay.Span certDb 47153 47154 :=
  OptReplay.advanceRup certDb 47153 [(38601,31), (7296,290), (7291,282), (45093,258), (45535,512)] (by decide +kernel)
private theorem r47154 : OptReplay.Span certDb 47154 47155 :=
  OptReplay.advanceRup certDb 47154 [(44270,47), (47151,10), (1050,127), (7345,122), (23488,3), (45099,43), (7305,298), (44166,27), (28772,71), (47152,79), (7324,330), (673,267), (47153,38), (1152,95), (1201,55), (44452,7), (13956,346), (7308,86), (4864,259), (6480,119), (13946,98), (39234,371), (47119,115), (7342,512)] (by decide +kernel)
private theorem r47155 : OptReplay.Span certDb 47155 47156 :=
  OptReplay.advanceRup certDb 47155 [(28772,71), (1050,127), (1114,23), (7272,86), (13946,258), (6480,119), (41978,371), (7342,512)] (by decide +kernel)
private theorem r47156 : OptReplay.Span certDb 47156 47157 :=
  OptReplay.advanceRup certDb 47156 [(1050,127), (7345,122), (23547,103), (44270,47), (47151,10), (44166,27), (23488,3), (45099,43), (7305,298), (47154,74), (35790,83), (6401,99), (6449,59), (7336,354), (32780,115), (47155,6), (44419,87), (6755,31), (7328,338), (7291,282), (3994,371), (44218,512)] (by decide +kernel)
private theorem r47157 : OptReplay.Span certDb 47157 47158 :=
  OptReplay.advanceRup certDb 47157 [(43194,67), (6440,83), (7319,322), (7328,338), (44207,512)] (by decide +kernel)
private theorem r47158 : OptReplay.Span certDb 47158 47159 :=
  OptReplay.advanceRup certDb 47158 [(23547,103), (28772,71), (44419,87), (6755,31), (7291,282), (47157,11), (7278,266), (4682,355), (23106,370), (7336,98), (23618,339), (34682,83), (7328,512)] (by decide +kernel)
private theorem r47159 : OptReplay.Span certDb 47159 47160 :=
  OptReplay.advanceRup certDb 47159 [(26553,307), (673,331), (38399,259), (13946,98), (34682,83), (46260,43), (13977,512)] (by decide +kernel)
private theorem r47160 : OptReplay.Span certDb 47160 47161 :=
  OptReplay.advanceRup certDb 47160 [(23547,103), (28772,71), (1050,127), (1114,23), (47158,7), (7272,86), (24308,55), (44485,79), (47159,267), (7278,10), (43194,67), (6412,99), (7319,322), (7336,354), (13946,258), (569,512)] (by decide +kernel)
private theorem r47161 : OptReplay.Span certDb 47161 47162 :=
  OptReplay.advanceRup certDb 47161 [(23547,103), (28772,71), (47160,26), (1192,11), (1067,99), (6455,67), (7278,266), (7336,354), (7319,322), (4682,283), (29533,259), (23566,347), (5021,339), (25126,512)] (by decide +kernel)
private theorem r47162 : OptReplay.Span certDb 47162 47163 :=
  OptReplay.advanceRup certDb 47162 [(35316,91), (1214,51), (46260,99), (44219,11), (1066,107), (1074,59), (39786,19), (44644,67), (37819,512)] (by decide +kernel)
private theorem r47163 : OptReplay.Span certDb 47163 47164 :=
  OptReplay.advanceRup certDb 47163 [(34665,59), (47162,43), (25274,26), (20047,91), (39007,66), (6455,512)] (by decide +kernel)
private theorem r47164 : OptReplay.Span certDb 47164 47165 :=
  OptReplay.advanceRup certDb 47164 [(47163,10), (43194,67), (35071,107), (6412,99), (7320,512)] (by decide +kernel)
private theorem r47165 : OptReplay.Span certDb 47165 47166 :=
  OptReplay.advanceRup certDb 47165 [(47161,75), (47164,512)] (by decide +kernel)
private theorem r47166 : OptReplay.Span certDb 47166 47167 :=
  OptReplay.advanceRup certDb 47166 [(1050,127), (44270,47), (47146,379), (7345,122), (47156,34), (47162,43), (7305,298), (47165,512)] (by decide +kernel)
private theorem r47167 : OptReplay.Span certDb 47167 47168 :=
  OptReplay.advanceRup certDb 47167 [(47164,74), (43352,51), (44166,27), (6458,59), (7291,282), (45632,512)] (by decide +kernel)
private theorem r47168 : OptReplay.Span certDb 47168 47169 :=
  OptReplay.advanceRup certDb 47168 [(682,327), (7287,18), (41887,83), (43463,67), (38776,115), (7319,322), (7342,370), (20053,331), (45631,314), (13977,306), (709,512)] (by decide +kernel)
private theorem r47169 : OptReplay.Span certDb 47169 47170 :=
  OptReplay.advanceRup certDb 47169 [(47162,43), (47164,74), (32985,39), (7273,102), (682,327), (7291,282), (47168,50), (1141,99), (23652,18), (35076,107), (41439,115), (7168,67), (13946,258), (7342,370), (7319,322), (20051,512)] (by decide +kernel)
private theorem r47170 : OptReplay.Span certDb 47170 47171 :=
  OptReplay.advanceRup certDb 47170 [(47162,43), (47164,74), (32985,39), (682,327), (47169,26), (6455,67), (6430,83), (6666,115), (7319,322), (7342,370), (20051,259), (20053,331), (13977,306), (26553,267), (24878,355), (723,291), (7452,282), (13973,346), (32199,512)] (by decide +kernel)
private theorem r47171 : OptReplay.Span certDb 47171 47172 :=
  OptReplay.advanceRup certDb 47171 [(44270,47), (47162,43), (7305,298), (47164,74), (32985,39), (28772,71), (1050,127), (47170,58), (6448,51), (7182,27), (6349,115), (6399,99), (7342,370), (13946,258), (47155,355), (24041,291), (4062,307), (16600,512)] (by decide +kernel)
private theorem r47172 : OptReplay.Span certDb 47172 47173 :=
  OptReplay.advanceRup certDb 47172 [(47162,43), (47164,74), (6448,51), (7182,27), (6349,115), (6444,67), (6399,99), (7291,282), (7342,370), (418,355), (24401,291), (3494,307), (16600,512)] (by decide +kernel)
private theorem r47173 : OptReplay.Span certDb 47173 47174 :=
  OptReplay.advanceRup certDb 47173 [(423,339), (32985,39), (7291,282), (3613,267), (45426,370), (47168,50), (30236,307), (37962,331), (1177,83), (13977,512)] (by decide +kernel)
private theorem r47174 : OptReplay.Span certDb 47174 47175 :=
  OptReplay.advanceRup certDb 47174 [(32985,39), (1050,127), (7273,102), (1114,23), (28772,71), (7272,86), (755,271), (682,327), (44270,47), (47164,74), (47162,43), (7305,298), (47167,11), (47171,378), (47172,59), (47173,26), (6455,67), (6430,83), (6666,115), (7319,322), (7342,370), (38928,315), (3597,275), (45625,283), (3494,307), (7472,512)] (by decide +kernel)
private theorem r47175 : OptReplay.Span certDb 47175 47176 :=
  OptReplay.advanceRup certDb 47175 [(28974,91), (38860,115), (38861,26), (7342,370), (7174,67), (413,347), (7319,322), (13973,290), (3487,512)] (by decide +kernel)
private theorem r47176 : OptReplay.Span certDb 47176 47177 :=
  OptReplay.advanceRup certDb 47176 [(47175,58), (7182,27), (6819,107), (42026,83), (6938,99), (1163,91), (7291,282), (41472,43), (34781,259), (418,355), (7305,298), (423,339), (3612,275), (38618,512)] (by decide +kernel)
private theorem r47177 : OptReplay.Span certDb 47177 47178 :=
  OptReplay.advanceRup certDb 47177 [(1163,91), (23289,115), (7329,82), (7342,370), (31686,67), (3481,323), (7319,512)] (by decide +kernel)
private theorem r47178 : OptReplay.Span certDb 47178 47179 :=
  OptReplay.advanceRup certDb 47178 [(28772,71), (44270,47), (43511,363), (3481,323), (7319,66), (6830,43), (45046,258), (7305,298), (427,512)] (by decide +kernel)
private theorem r47179 : OptReplay.Span certDb 47179 47180 :=
  OptReplay.advanceRup certDb 47179 [(43439,19), (38690,3), (28772,71), (47177,59), (44270,47), (42097,99), (7270,26), (43056,106), (47178,371), (7342,114), (6600,43), (6585,67), (7305,298), (7319,322), (37925,512)] (by decide +kernel)
private theorem r47180 : OptReplay.Span certDb 47180 47181 :=
  OptReplay.advanceRup certDb 47180 [(35876,151), (42061,223), (45880,247), (1234,148), (1255,220), (1264,244), (44232,512)] (by decide +kernel)
private theorem r47181 : OptReplay.Span certDb 47181 47182 :=
  OptReplay.advanceRup certDb 47181 [(41280,158), (44934,215), (45870,512)] (by decide +kernel)
private theorem r47182 : OptReplay.Span certDb 47182 47183 :=
  OptReplay.advanceRup certDb 47182 [(47181,150), (45814,215), (47105,159), (7425,254), (1255,220), (35251,174), (5360,231), (44983,512)] (by decide +kernel)
private theorem r47183 : OptReplay.Span certDb 47183 47184 :=
  OptReplay.advanceRup certDb 47183 [(7405,184), (5543,249), (1014,169), (14055,512)] (by decide +kernel)
private theorem r47184 : OptReplay.Span certDb 47184 47185 :=
  OptReplay.advanceRup certDb 47184 [(31122,337), (429,361), (7420,208), (47183,312), (444,281), (45761,256), (3627,265), (34562,321), (7377,152), (7360,136), (7409,192), (6141,512)] (by decide +kernel)
private theorem r47185 : OptReplay.Span certDb 47185 47186 :=
  OptReplay.advanceRup certDb 47185 [(808,129), (5517,225), (798,241), (5543,185), (5540,193), (46184,136), (46779,152), (36420,512)] (by decide +kernel)
private theorem r47186 : OptReplay.Span certDb 47186 47187 :=
  OptReplay.advanceRup certDb 47186 [(40801,280), (4136,265), (5050,313), (7360,136), (7405,184), (1028,169), (44852,512)] (by decide +kernel)
private theorem r47187 : OptReplay.Span certDb 47187 47188 :=
  OptReplay.advanceRup certDb 47187 [(47181,150), (47104,143), (47184,377), (7443,248), (47185,209), (7420,336), (47186,321), (7409,192), (5554,153), (994,185), (41360,256), (7377,280), (7405,312), (5061,512)] (by decide +kernel)
private theorem r47188 : OptReplay.Span certDb 47188 47189 :=
  OptReplay.advanceRup certDb 47188 [(845,225), (7443,248), (5493,153), (7377,280), (41282,256), (754,512)] (by decide +kernel)
private theorem r47189 : OptReplay.Span certDb 47189 47190 :=
  OptReplay.advanceRup certDb 47189 [(47185,209), (5493,153), (5484,193), (7420,336), (7377,280), (7409,320), (44876,512)] (by decide +kernel)
private theorem r47190 : OptReplay.Span certDb 47190 47191 :=
  OptReplay.advanceRup certDb 47190 [(7405,184), (14055,168), (1014,512)] (by decide +kernel)
private theorem r47191 : OptReplay.Span certDb 47191 47192 :=
  OptReplay.advanceRup certDb 47191 [(39771,445), (1245,442), (7404,440), (23491,459), (45461,461), (1248,512)] (by decide +kernel)
private theorem r47192 : OptReplay.Span certDb 47192 47193 :=
  OptReplay.advanceRup certDb 47192 [(47191,397), (7359,392), (39767,441), (27380,401), (45976,457), (7404,444), (7369,404), (7415,460), (43613,509), (20414,413), (24954,421), (25436,512)] (by decide +kernel)
private theorem r47193 : OptReplay.Span certDb 47193 47194 :=
  OptReplay.advanceRup certDb 47193 [(47181,150), (47104,143), (47187,369), (7439,240), (845,225), (847,217), (853,137), (851,177), (7360,264), (47188,376), (35131,361), (47189,249), (47190,312), (444,281), (31740,257), (7377,152), (21378,384), (5766,201), (5772,185), (5775,145), (47192,485), (1257,482), (7430,480), (99,491), (40576,411), (204,409), (7476,512)] (by decide +kernel)
private theorem r47194 : OptReplay.Span certDb 47194 47195 :=
  OptReplay.advanceRup certDb 47194 [(7405,312), (3728,265), (26706,272), (7360,136), (5059,337), (40155,209), (7420,512)] (by decide +kernel)
private theorem r47195 : OptReplay.Span certDb 47195 47196 :=
  OptReplay.advanceRup certDb 47195 [(21787,153), (21807,193), (7377,280), (7409,320), (3726,512)] (by decide +kernel)
private theorem r47196 : OptReplay.Span certDb 47196 47197 :=
  OptReplay.advanceRup certDb 47196 [(47181,150), (45814,215), (47104,143), (47194,184), (47195,137), (7360,264), (35131,361), (3728,313), (36606,281), (14055,168), (7377,152), (44967,209), (5737,225), (6186,201), (7420,336), (14073,320), (27420,304), (5062,512)] (by decide +kernel)
private theorem r47197 : OptReplay.Span certDb 47197 47198 :=
  OptReplay.advanceRup certDb 47197 [(47181,150), (45814,215), (47104,143), (47196,241), (7439,368), (26790,265), (429,361), (3625,313), (3621,321), (7360,136), (7405,184), (14055,168), (7409,192), (39424,224), (6020,512)] (by decide +kernel)
private theorem r47198 : OptReplay.Span certDb 47198 47199 :=
  OptReplay.advanceRup certDb 47198 [(26790,265), (429,361), (3625,313), (3621,321), (7360,136), (7405,184), (7409,192), (5551,201), (5521,225), (14073,512)] (by decide +kernel)
private theorem r47199 : OptReplay.Span certDb 47199 47200 :=
  OptReplay.advanceRup certDb 47199 [(47181,150), (45814,215), (47104,143), (47197,248), (47198,369), (7439,240), (47194,184), (798,209), (810,153), (5483,193), (7420,336), (7377,280), (7409,320), (44876,512)] (by decide +kernel)
private theorem r47200 : OptReplay.Span certDb 47200 47201 :=
  OptReplay.advanceRup certDb 47200 [(796,225), (810,153), (5483,193), (41282,256), (7409,320), (658,512)] (by decide +kernel)
private theorem r47201 : OptReplay.Span certDb 47201 47202 :=
  OptReplay.advanceRup certDb 47201 [(7381,288), (797,217), (796,225), (798,209), (7420,336), (47200,185), (7405,312), (7383,192), (40822,321), (40826,345), (31926,329), (5059,273), (23607,129), (43276,360), (19131,280), (4493,265), (543,297), (4473,257), (7360,136), (41301,168), (41282,152), (8536,512)] (by decide +kernel)
private theorem r47202 : OptReplay.Span certDb 47202 47203 :=
  OptReplay.advanceRup certDb 47202 [(40822,321), (17288,256), (7409,192), (5285,281), (7377,152), (25137,337), (5541,209), (7420,512)] (by decide +kernel)
private theorem r47203 : OptReplay.Span certDb 47203 47204 :=
  OptReplay.advanceRup certDb 47203 [(47181,150), (45814,215), (40422,167), (47104,143), (25298,339), (20188,283), (32179,259), (1096,99), (47193,161), (7381,288), (47199,377), (7443,248), (47201,241), (7439,368), (26790,265), (499,305), (23620,273), (21379,432), (47202,313), (38024,257), (7471,280), (21378,384), (45520,329), (26741,451), (43135,458), (24647,491), (25628,483), (1260,492), (34958,475), (46287,512)] (by decide +kernel)
private theorem r47204 : OptReplay.Span certDb 47204 47205 :=
  OptReplay.advanceRup certDb 47204 [(41460,395), (7518,480), (7460,392), (61,505), (200,449), (27380,401), (34600,489), (34298,512)] (by decide +kernel)
private theorem r47205 : OptReplay.Span certDb 47205 47206 :=
  OptReplay.advanceRup certDb 47205 [(7443,248), (47181,150), (47104,143), (25298,339), (20188,283), (32179,259), (47187,161), (7381,288), (26790,265), (499,305), (23620,273), (47202,313), (21379,432), (38024,257), (7405,184), (7471,280), (21378,384), (810,153), (809,169), (45520,329), (43135,458), (41282,224), (5521,193), (803,129), (7409,320), (41301,296), (5053,337), (23875,361), (18310,353), (47204,482), (148,491), (1260,492), (40837,419), (46287,474), (28597,507), (36554,395), (24043,393), (7460,512)] (by decide +kernel)
private theorem r47206 : OptReplay.Span certDb 47206 47207 :=
  OptReplay.advanceRup certDb 47206 [(47181,150), (47104,143), (7443,248), (47205,369), (7439,240), (47201,160), (853,137), (47188,265), (7360,512)] (by decide +kernel)
private theorem r47207 : OptReplay.Span certDb 47207 47208 :=
  OptReplay.advanceRup certDb 47207 [(2160,409), (36418,425), (7476,410), (7488,426), (40576,490), (2348,512)] (by decide +kernel)
private theorem r47208 : OptReplay.Span certDb 47208 47209 :=
  OptReplay.advanceRup certDb 47208 [(148,459), (1248,460), (180,485), (7430,480), (204,409), (34897,425), (7476,410), (7488,426), (2348,512)] (by decide +kernel)
private theorem r47209 : OptReplay.Span certDb 47209 47210 :=
  OptReplay.advanceRup certDb 47209 [(47207,433), (7400,436), (47208,491), (7520,488), (40576,411), (31827,409), (7476,512)] (by decide +kernel)
private theorem r47210 : OptReplay.Span certDb 47210 47211 :=
  OptReplay.advanceRup certDb 47210 [(1114,23), (47166,14), (46560,95), (45066,31), (34737,55), (1080,119), (43588,79), (32985,39), (25742,7), (1050,127), (7273,102), (28772,71), (7272,86), (44270,47), (45638,191), (47180,239), (7324,330), (24174,290), (25298,339), (20188,283), (607,323), (40696,267), (3557,299), (32179,259), (43605,363), (17734,355), (1264,244), (35409,205), (47181,150), (45814,215), (47105,159), (47104,143), (1237,156), (43539,149), (47182,222), (42900,255), (917,199), (40422,167), (1240,164), (839,141), (837,181), (5701,189), (831,229), (17620,237), (5411,253), (7397,172), (6073,221), (47203,499), (47206,376), (47199,289), (7381,160), (47187,369), (7522,496), (7439,240), (47189,249), (845,225), (853,137), (851,177), (7360,264), (35131,361), (47190,312), (444,281), (443,297), (31740,257), (7377,152), (21378,384), (46188,329), (5766,201), (14073,320), (3673,353), (47209,483), (21384,418), (7518,480), (204,409), (200,449), (24151,489), (34897,425), (7476,410), (14124,458), (7488,426), (3060,512)] (by decide +kernel)
private theorem r47211 : OptReplay.Span certDb 47211 47212 :=
  OptReplay.advanceRup certDb 47211 [(3673,321), (3676,305), (7502,448), (21379,432), (38704,512)] (by decide +kernel)
private theorem r47212 : OptReplay.Span certDb 47212 47213 :=
  OptReplay.advanceRup certDb 47212 [(7518,480), (204,409), (200,449), (115,433), (24151,489), (34897,425), (7476,410), (7502,320), (21379,304), (34481,361), (28524,329), (7520,490), (14124,458), (28426,427), (2382,403), (2377,443), (7488,296), (36622,512)] (by decide +kernel)
private theorem r47213 : OptReplay.Span certDb 47213 47214 :=
  OptReplay.advanceRup certDb 47213 [(33863,223), (1255,220), (40725,215), (47105,151), (5625,167), (1234,148), (1240,164), (34209,236), (5881,512)] (by decide +kernel)
private theorem r47214 : OptReplay.Span certDb 47214 47215 :=
  OptReplay.advanceRup certDb 47214 [(47166,14), (43588,79), (46560,95), (45066,31), (32985,39), (25742,7), (1050,127), (7273,102), (1114,23), (1080,119), (28772,71), (7272,86), (44270,47), (34737,55), (45638,191), (47180,239), (47210,246), (40725,215), (46163,231), (33863,223), (1255,220), (36480,253), (37313,172), (47213,159), (1237,156), (35884,512)] (by decide +kernel)
private theorem r47215 : OptReplay.Span certDb 47215 47216 :=
  OptReplay.advanceRup certDb 47215 [(47211,313), (7405,184), (35411,337), (5758,209), (7420,512)] (by decide +kernel)
private theorem r47216 : OptReplay.Span certDb 47216 47217 :=
  OptReplay.advanceRup certDb 47216 [(27344,451), (21384,418), (47212,512)] (by decide +kernel)
private theorem r47217 : OptReplay.Span certDb 47217 47218 :=
  OptReplay.advanceRup certDb 47217 [(7377,152), (47207,433), (21379,304), (36555,361), (37445,329), (7416,200), (984,177), (908,225), (47209,512)] (by decide +kernel)
private theorem r47218 : OptReplay.Span certDb 47218 47219 :=
  OptReplay.advanceRup certDb 47218 [(441,337), (443,313), (435,361), (7420,208), (7405,184), (44965,512)] (by decide +kernel)
private theorem r47219 : OptReplay.Span certDb 47219 47220 :=
  OptReplay.advanceRup certDb 47219 [(27344,451), (7377,152), (41269,174), (44226,143), (47215,353), (47217,483), (7518,480), (47216,256), (200,449), (34915,321), (7502,512)] (by decide +kernel)
private theorem r47220 : OptReplay.Span certDb 47220 47221 :=
  OptReplay.advanceRup certDb 47220 [(41269,174), (44226,143), (27344,451), (7522,496), (31039,345), (47219,385), (21378,256), (31172,328), (34915,321), (31740,313), (38748,265), (7480,288), (7405,184), (7360,136), (47195,512)] (by decide +kernel)
private theorem r47221 : OptReplay.Span certDb 47221 47222 :=
  OptReplay.advanceRup certDb 47221 [(31172,328), (34915,321), (32449,345), (31740,313), (38748,265), (7480,288), (7405,184), (7360,136), (47195,512)] (by decide +kernel)
private theorem r47222 : OptReplay.Span certDb 47222 47223 :=
  OptReplay.advanceRup certDb 47222 [(41269,174), (44226,143), (7405,184), (5758,209), (21787,137), (6179,201), (7420,336), (7360,264), (7416,328), (31098,512)] (by decide +kernel)
private theorem r47223 : OptReplay.Span certDb 47223 47224 :=
  OptReplay.advanceRup certDb 47223 [(5738,225), (6179,201), (14073,512)] (by decide +kernel)
private theorem r47224 : OptReplay.Span certDb 47224 47225 :=
  OptReplay.advanceRup certDb 47224 [(22749,395), (28486,483), (45649,410), (34948,459), (1257,484), (31259,444), (1248,460), (23575,493), (36567,453), (20104,477), (31579,512)] (by decide +kernel)
private theorem r47225 : OptReplay.Span certDb 47225 47226 :=
  OptReplay.advanceRup certDb 47225 [(41269,174), (44226,143), (7409,192), (47222,312), (434,361), (22096,305), (43276,249), (42789,145), (21379,432), (47223,185), (47194,289), (46188,329), (26666,336), (7416,200), (43139,507), (5753,209), (47224,451), (7502,448), (278,465), (26481,401), (7419,468), (7369,404), (41778,512)] (by decide +kernel)
private theorem r47226 : OptReplay.Span certDb 47226 47227 :=
  OptReplay.advanceRup certDb 47226 [(34481,361), (32084,329), (27420,304), (7416,200), (23739,313), (5482,249), (7405,184), (14055,168), (6186,512)] (by decide +kernel)
private theorem r47227 : OptReplay.Span certDb 47227 47228 :=
  OptReplay.advanceRup certDb 47227 [(7377,152), (41269,174), (44226,143), (47218,297), (47220,498), (47221,257), (21378,384), (47225,320), (47226,337), (7420,208), (5758,185), (5753,201), (7405,312), (7416,328), (33575,512)] (by decide +kernel)
private theorem r47228 : OptReplay.Span certDb 47228 47229 :=
  OptReplay.advanceRup certDb 47228 [(7377,152), (7439,240), (47227,377), (7443,248), (796,225), (798,209), (810,185), (5482,201), (7420,336), (7405,312), (7416,328), (31714,264), (35391,353), (19436,512)] (by decide +kernel)
private theorem r47229 : OptReplay.Span certDb 47229 47230 :=
  OptReplay.advanceRup certDb 47229 [(7443,248), (40801,321), (796,225), (798,209), (5482,201), (14073,360), (7420,336), (7416,328), (23672,512)] (by decide +kernel)
private theorem r47230 : OptReplay.Span certDb 47230 47231 :=
  OptReplay.advanceRup certDb 47230 [(47229,376), (31122,337), (429,361), (430,353), (7420,208), (5732,225), (5758,185), (5753,201), (43638,320), (7405,312), (4155,305), (34686,512)] (by decide +kernel)
private theorem r47231 : OptReplay.Span certDb 47231 47232 :=
  OptReplay.advanceRup certDb 47231 [(7416,328), (32257,321), (7409,192), (14073,224), (6006,512)] (by decide +kernel)
private theorem r47232 : OptReplay.Span certDb 47232 47233 :=
  OptReplay.advanceRup certDb 47232 [(984,177), (908,225), (7382,512)] (by decide +kernel)
private theorem r47233 : OptReplay.Span certDb 47233 47234 :=
  OptReplay.advanceRup certDb 47233 [(31122,337), (429,361), (43637,273), (7420,208), (47231,512)] (by decide +kernel)
private theorem r47234 : OptReplay.Span certDb 47234 47235 :=
  OptReplay.advanceRup certDb 47234 [(41269,174), (44226,143), (7368,222), (7377,152), (47228,368), (47187,161), (47230,241), (47232,201), (7416,328), (38553,321), (7409,192), (47233,377), (7443,248), (44772,256), (802,225), (5541,209), (42597,289), (14073,360), (7420,336), (22555,512)] (by decide +kernel)
private theorem r47235 : OptReplay.Span certDb 47235 47236 :=
  OptReplay.advanceRup certDb 47235 [(810,185), (806,217), (7405,312), (7383,192), (715,305), (47202,289), (4163,265), (5541,209), (7420,336), (32183,353), (40833,257), (39917,297), (22555,361), (37911,512)] (by decide +kernel)
private theorem r47236 : OptReplay.Span certDb 47236 47237 :=
  OptReplay.advanceRup certDb 47236 [(497,305), (18171,289), (24149,329), (40833,257), (7416,200), (41270,168), (41282,224), (5520,512)] (by decide +kernel)
private theorem r47237 : OptReplay.Span certDb 47237 47238 :=
  OptReplay.advanceRup certDb 47237 [(7420,336), (497,305), (47236,360), (38613,329), (23662,257), (7416,200), (41270,168), (41282,224), (5520,512)] (by decide +kernel)
private theorem r47238 : OptReplay.Span certDb 47238 47239 :=
  OptReplay.advanceRup certDb 47238 [(24043,393), (27360,465), (26742,497), (43175,505), (27355,449), (7460,394), (7510,466), (7570,472), (46595,403), (45527,442), (45021,441), (14097,490), (45760,512)] (by decide +kernel)
private theorem r47239 : OptReplay.Span certDb 47239 47240 :=
  OptReplay.advanceRup certDb 47239 [(7451,274), (7443,248), (47235,153), (47237,208), (46787,201), (7416,328), (678,265), (676,305), (45520,289), (45072,345), (38613,361), (21379,432), (24149,337), (46539,257), (41933,273), (21378,384), (44772,320), (574,353), (47204,482), (47238,506), (22389,458), (28597,418), (46094,491), (40837,512)] (by decide +kernel)
private theorem r47240 : OptReplay.Span certDb 47240 47241 :=
  OptReplay.advanceRup certDb 47240 [(41269,174), (44226,143), (7368,222), (47187,161), (47239,376), (429,361), (430,353), (43637,273), (446,257), (444,313), (3629,305), (34986,265), (26532,329), (7405,184), (7360,136), (7416,200), (5551,249), (46985,169), (14055,512)] (by decide +kernel)
private theorem r47241 : OptReplay.Span certDb 47241 47242 :=
  OptReplay.advanceRup certDb 47241 [(36606,265), (47195,137), (7360,512)] (by decide +kernel)
private theorem r47242 : OptReplay.Span certDb 47242 47243 :=
  OptReplay.advanceRup certDb 47242 [(26664,345), (446,257), (37521,353), (444,313), (41269,174), (44226,143), (47241,289), (7479,304), (38036,329), (7480,320), (5052,337), (7416,200), (7420,208), (5753,153), (6132,161), (968,169), (46787,249), (14055,512)] (by decide +kernel)
private theorem r47243 : OptReplay.Span certDb 47243 47244 :=
  OptReplay.advanceRup certDb 47243 [(41269,174), (44226,143), (446,257), (444,313), (37521,353), (7405,184), (47242,360), (35131,265), (34481,321), (42727,329), (36555,305), (7360,136), (7409,192), (7416,200), (41405,512)] (by decide +kernel)
private theorem r47244 : OptReplay.Span certDb 47244 47245 :=
  OptReplay.advanceRup certDb 47244 [(47166,14), (43588,79), (46560,95), (45066,31), (32985,39), (25742,7), (1050,127), (7273,102), (1114,23), (1080,119), (28772,71), (7272,86), (44270,47), (34737,55), (45638,191), (41269,174), (44226,143), (1249,204), (41280,150), (1237,156), (35637,239), (7368,222), (43539,149), (899,229), (980,181), (982,141), (929,221), (46203,237), (42895,255), (7365,244), (5697,165), (5400,253), (5685,213), (41316,189), (1240,166), (40373,199), (37140,247), (47234,280), (47240,369), (7439,240), (47243,377), (7443,248), (798,209), (796,225), (7420,336), (47200,185), (7405,312), (5061,257), (5050,321), (41282,152), (37259,329), (5482,201), (7416,512)] (by decide +kernel)
private theorem r47245 : OptReplay.Span certDb 47245 47246 :=
  OptReplay.advanceRup certDb 47245 [(41269,174), (41285,150), (5827,239), (6207,167), (7414,230), (1240,164), (7389,222), (46618,247), (42168,245), (1264,512)] (by decide +kernel)
private theorem r47246 : OptReplay.Span certDb 47246 47247 :=
  OptReplay.advanceRup certDb 47246 [(25298,339), (20188,283), (32179,259), (715,305), (31711,336), (5061,257), (5050,321), (21379,432), (21378,384), (37259,329), (43135,458), (7416,200), (34948,451), (44962,169), (7502,448), (41270,208), (38704,497), (798,241), (7438,512)] (by decide +kernel)
private theorem r47247 : OptReplay.Span certDb 47247 47248 :=
  OptReplay.advanceRup certDb 47247 [(810,153), (809,169), (7416,200), (5538,209), (5519,225), (5551,137), (41270,304), (41282,256), (7360,264), (25752,512)] (by decide +kernel)
private theorem r47248 : OptReplay.Span certDb 47248 47249 :=
  OptReplay.advanceRup certDb 47248 [(42895,255), (5934,231), (42168,245), (7443,248), (47246,313), (7405,184), (810,153), (47247,328), (678,265), (38036,288), (676,305), (7360,136), (24162,360), (20215,257), (42633,145), (35172,353), (41282,224), (41917,161), (41268,240), (796,512)] (by decide +kernel)
private theorem r47249 : OptReplay.Span certDb 47249 47250 :=
  OptReplay.advanceRup certDb 47249 [(43588,79), (1249,204), (46560,95), (45066,31), (32985,39), (1240,164), (42167,173), (1114,23), (28772,71), (25742,7), (7272,86), (34737,55), (44270,47), (35453,213), (37417,181), (41098,512)] (by decide +kernel)
private theorem r47250 : OptReplay.Span certDb 47250 47251 :=
  OptReplay.advanceRup certDb 47250 [(7443,248), (41269,174), (44226,143), (7405,184), (810,153), (47247,328), (47237,208), (45520,289), (38613,361), (47183,161), (7381,512)] (by decide +kernel)
private theorem r47251 : OptReplay.Span certDb 47251 47252 :=
  OptReplay.advanceRup certDb 47251 [(38613,361), (33575,321), (46539,257), (37259,512)] (by decide +kernel)
private theorem r47252 : OptReplay.Span certDb 47252 47253 :=
  OptReplay.advanceRup certDb 47252 [(41269,174), (5805,239), (42895,255), (45869,167), (44226,143), (25298,339), (32179,259), (7451,274), (47248,368), (7443,248), (47250,312), (715,305), (4163,265), (7360,136), (47251,329), (7416,200), (47247,185), (44187,177), (45827,153), (17539,193), (941,217), (46767,161), (7383,512)] (by decide +kernel)
private theorem r47253 : OptReplay.Span certDb 47253 47254 :=
  OptReplay.advanceRup certDb 47253 [(7381,288), (3726,321), (37726,297), (446,257), (37521,353), (444,313), (41268,240), (796,249), (841,233), (5737,169), (14055,360), (35131,265), (42727,329), (7360,136), (41301,128), (41359,512)] (by decide +kernel)
private theorem r47254 : OptReplay.Span certDb 47254 47255 :=
  OptReplay.advanceRup certDb 47254 [(26664,345), (7381,288), (3726,321), (47253,304), (31225,336), (44222,512)] (by decide +kernel)
private theorem r47255 : OptReplay.Span certDb 47255 47256 :=
  OptReplay.advanceRup certDb 47255 [(5934,231), (41269,174), (5805,239), (45869,167), (44226,143), (47252,376), (446,257), (444,313), (37521,353), (7405,184), (7431,224), (47254,160), (1014,169), (5525,249), (6012,201), (14055,360), (7416,328), (42727,512)] (by decide +kernel)
private theorem r47256 : OptReplay.Span certDb 47256 47257 :=
  OptReplay.advanceRup certDb 47256 [(7405,184), (7431,224), (845,241), (5525,249), (7438,496), (47190,360), (35131,265), (36555,305), (435,297), (429,369), (34674,257), (21379,432), (21378,384), (47204,482), (47207,512)] (by decide +kernel)
private theorem r47257 : OptReplay.Span certDb 47257 47258 :=
  OptReplay.advanceRup certDb 47257 [(47256,352), (433,361), (35411,337), (47183,209), (7420,512)] (by decide +kernel)
private theorem r47258 : OptReplay.Span certDb 47258 47259 :=
  OptReplay.advanceRup certDb 47258 [(809,169), (803,129), (41301,512)] (by decide +kernel)
private theorem r47259 : OptReplay.Span certDb 47259 47260 :=
  OptReplay.advanceRup certDb 47259 [(47207,483), (34670,393), (41460,395), (7460,512)] (by decide +kernel)
private theorem r47260 : OptReplay.Span certDb 47260 47261 :=
  OptReplay.advanceRup certDb 47260 [(34914,257), (433,361), (35411,337), (3683,265), (3663,345), (3681,297), (21378,384), (7420,208), (7462,328), (575,305), (574,321), (21379,432), (45644,457), (47259,497), (7438,240), (798,249), (5756,169), (14055,512)] (by decide +kernel)
private theorem r47261 : OptReplay.Span certDb 47261 47262 :=
  OptReplay.advanceRup certDb 47261 [(7360,136), (843,233), (35474,169), (41752,129), (41301,512)] (by decide +kernel)
private theorem r47262 : OptReplay.Span certDb 47262 47263 :=
  OptReplay.advanceRup certDb 47262 [(7360,136), (7431,224), (7381,288), (47258,249), (47261,241), (41268,304), (36555,361), (3708,337), (27347,328), (14055,168), (43483,233), (28524,321), (46981,201), (6020,193), (16720,512)] (by decide +kernel)
private theorem r47263 : OptReplay.Span certDb 47263 47264 :=
  OptReplay.advanceRup certDb 47263 [(441,337), (435,361), (725,305), (42870,241), (41268,512)] (by decide +kernel)
private theorem r47264 : OptReplay.Span certDb 47264 47265 :=
  OptReplay.advanceRup certDb 47264 [(35131,361), (41268,240), (7471,272), (42870,336), (41979,512)] (by decide +kernel)
private theorem r47265 : OptReplay.Span certDb 47265 47266 :=
  OptReplay.advanceRup certDb 47265 [(7431,224), (7381,288), (41269,174), (44226,143), (47263,297), (47262,264), (35131,361), (47264,304), (3708,337), (39847,329), (7420,208), (7416,200), (5538,249), (6011,169), (14055,512)] (by decide +kernel)
private theorem r47266 : OptReplay.Span certDb 47266 47267 :=
  OptReplay.advanceRup certDb 47266 [(7405,184), (47257,161), (7381,288), (47260,353), (7431,224), (47265,256), (3635,369), (35985,305), (26552,337), (27489,321), (34674,361), (44603,193), (41268,240), (7420,208), (43483,233), (16720,200), (5730,512)] (by decide +kernel)
private theorem r47267 : OptReplay.Span certDb 47267 47268 :=
  OptReplay.advanceRup certDb 47267 [(7431,224), (434,361), (26552,337), (27489,321), (3729,289), (3731,265), (7420,208), (7381,160), (7360,136), (911,177), (909,193), (6002,201), (35989,233), (16720,512)] (by decide +kernel)
private theorem r47268 : OptReplay.Span certDb 47268 47269 :=
  OptReplay.advanceRup certDb 47268 [(7431,224), (434,361), (845,241), (911,177), (909,193), (45918,136), (47108,208), (35989,233), (6002,201), (7416,328), (16720,320), (33575,512)] (by decide +kernel)
private theorem r47269 : OptReplay.Span certDb 47269 47270 :=
  OptReplay.advanceRup certDb 47269 [(443,297), (7431,224), (47267,257), (47268,161), (7381,288), (3728,265), (26706,272), (714,305), (7360,136), (5059,337), (41268,240), (7420,208), (40155,184), (47261,512)] (by decide +kernel)
private theorem r47270 : OptReplay.Span certDb 47270 47271 :=
  OptReplay.advanceRup certDb 47270 [(6002,209), (5998,217), (845,241), (46768,249), (7421,512)] (by decide +kernel)
private theorem r47271 : OptReplay.Span certDb 47271 47272 :=
  OptReplay.advanceRup certDb 47271 [(1028,137), (5764,241), (45918,512)] (by decide +kernel)
private theorem r47272 : OptReplay.Span certDb 47272 47273 :=
  OptReplay.advanceRup certDb 47272 [(41269,174), (44226,143), (47266,312), (25226,345), (47269,352), (33560,329), (3677,289), (3676,305), (3673,321), (7462,264), (33562,336), (7416,200), (44187,177), (7381,160), (47271,169), (44206,208), (6132,185), (5752,241), (45918,136), (45827,153), (46984,248), (46767,512)] (by decide +kernel)
private theorem r47273 : OptReplay.Span certDb 47273 47274 :=
  OptReplay.advanceRup certDb 47273 [(798,241), (5517,225), (41282,256), (46779,137), (46167,265), (7360,512)] (by decide +kernel)
private theorem r47274 : OptReplay.Span certDb 47274 47275 :=
  OptReplay.advanceRup certDb 47274 [(5517,225), (798,241), (7431,352), (47273,152), (5539,201), (36420,137), (7416,328), (7360,264), (35172,361), (23734,257), (14015,272), (44602,512)] (by decide +kernel)
private theorem r47275 : OptReplay.Span certDb 47275 47276 :=
  OptReplay.advanceRup certDb 47275 [(7416,328), (30660,273), (23672,361), (14015,136), (47108,225), (1028,169), (7431,352), (7392,176), (5559,153), (41282,256), (23674,368), (4103,512)] (by decide +kernel)
private theorem r47276 : OptReplay.Span certDb 47276 47277 :=
  OptReplay.advanceRup certDb 47276 [(47108,225), (45827,153), (881,233), (6184,193), (7431,352), (41282,256), (39808,177), (4727,305), (4103,369), (46767,328), (39044,512)] (by decide +kernel)
private theorem r47277 : OptReplay.Span certDb 47277 47278 :=
  OptReplay.advanceRup certDb 47277 [(30660,273), (23672,361), (14015,512)] (by decide +kernel)
private theorem r47278 : OptReplay.Span certDb 47278 47279 :=
  OptReplay.advanceRup certDb 47278 [(29557,273), (43962,361), (14015,512)] (by decide +kernel)
private theorem r47279 : OptReplay.Span certDb 47279 47280 :=
  OptReplay.advanceRup certDb 47279 [(44962,169), (44944,321), (47278,305), (41270,512)] (by decide +kernel)
private theorem r47280 : OptReplay.Span certDb 47280 47281 :=
  OptReplay.advanceRup certDb 47280 [(47274,209), (7420,336), (47275,200), (47276,137), (7360,264), (47277,329), (47279,256), (23662,369), (46167,353), (38043,289), (25752,305), (7479,512)] (by decide +kernel)
private theorem r47281 : OptReplay.Span certDb 47281 47282 :=
  OptReplay.advanceRup certDb 47281 [(47274,209), (7420,336), (47280,240), (853,137), (845,225), (5491,169), (5493,153), (7360,264), (7431,352), (44850,361), (41282,256), (38934,305), (23734,329), (41270,512)] (by decide +kernel)
private theorem r47282 : OptReplay.Span certDb 47282 47283 :=
  OptReplay.advanceRup certDb 47282 [(714,305), (7420,336), (38043,257), (31926,329), (7416,200), (41270,168), (44962,512)] (by decide +kernel)
private theorem r47283 : OptReplay.Span certDb 47283 47284 :=
  OptReplay.advanceRup certDb 47283 [(47281,161), (7381,288), (40822,321), (714,305), (21379,432), (47282,208), (798,241), (7438,496), (41268,352), (23594,264), (35212,257), (736,297), (21378,384), (26742,506), (38687,449), (23485,451), (7502,512)] (by decide +kernel)
private theorem r47284 : OptReplay.Span certDb 47284 47285 :=
  OptReplay.advanceRup certDb 47284 [(7449,352), (27705,272), (4701,337), (4691,345), (41933,512)] (by decide +kernel)
private theorem r47285 : OptReplay.Span certDb 47285 47286 :=
  OptReplay.advanceRup certDb 47285 [(47284,256), (24083,360), (38024,369), (42596,512)] (by decide +kernel)
private theorem r47286 : OptReplay.Span certDb 47286 47287 :=
  OptReplay.advanceRup certDb 47286 [(47166,14), (43588,79), (7324,330), (24174,290), (612,315), (25298,339), (20188,283), (607,323), (40696,267), (3557,299), (32179,259), (43605,363), (17734,355), (46560,95), (45066,31), (32985,39), (25742,7), (1050,127), (7273,102), (1114,23), (1080,119), (28772,71), (7272,86), (44270,47), (34737,55), (45638,191), (41269,174), (44226,143), (47244,158), (47245,198), (45869,167), (1240,164), (47249,222), (42895,255), (5805,239), (6044,151), (5934,231), (42168,245), (7367,246), (47255,281), (47272,377), (7443,248), (47283,313), (7405,184), (47247,328), (47285,289), (7381,160), (45563,336), (5525,225), (26699,353), (7431,512)] (by decide +kernel)
private theorem r47287 : OptReplay.Span certDb 47287 47288 :=
  OptReplay.advanceRup certDb 47287 [(45001,255), (45822,239), (44241,231), (44934,159), (41279,512)] (by decide +kernel)
private theorem r47288 : OptReplay.Span certDb 47288 47289 :=
  OptReplay.advanceRup certDb 47288 [(44270,47), (1050,127), (28772,71), (47166,14), (46560,95), (45066,31), (43588,79), (34737,55), (1080,119), (1114,23), (25742,7), (7272,86), (32985,39), (7345,378), (47176,75), (7273,102), (7324,330), (47179,83), (7329,114), (38469,107), (1102,51), (43439,19), (47177,59), (1096,99), (37829,501), (38690,3), (7269,66), (23545,42), (26626,307), (45638,191), (13990,346), (47214,207), (1249,204), (47286,214), (47287,175), (45819,238), (1243,172), (43491,223), (1255,220), (45565,247), (34413,245), (1264,512)] (by decide +kernel)
private theorem r47289 : OptReplay.Span certDb 47289 47290 :=
  OptReplay.advanceRup certDb 47289 [(43588,79), (1249,204), (46560,95), (45066,31), (32985,39), (25742,7), (1050,127), (7273,102), (1114,23), (1080,119), (28772,71), (7272,86), (44270,47), (34737,55), (45638,191), (47287,175), (45819,238), (1243,172), (43491,223), (1255,220), (45565,247), (34413,245), (1264,512)] (by decide +kernel)
private theorem r47290 : OptReplay.Span certDb 47290 47291 :=
  OptReplay.advanceRup certDb 47290 [(43588,79), (46560,95), (45066,31), (32985,39), (25742,7), (1050,127), (7273,102), (1114,23), (1080,119), (28772,71), (7272,86), (44270,47), (34737,55), (45638,191), (47289,215), (41269,174), (44226,143), (1249,204), (35637,158), (47245,198), (5805,223), (45869,167), (47249,512)] (by decide +kernel)
private theorem r47291 : OptReplay.Span certDb 47291 47292 :=
  OptReplay.advanceRup certDb 47291 [(47290,239), (43588,79), (46560,95), (45066,31), (32985,39), (25742,7), (1050,127), (7273,102), (1114,23), (1080,119), (28772,71), (7272,86), (44270,47), (34737,55), (45638,191), (47289,215), (41269,174), (44226,143), (47249,166), (35413,150), (7368,158), (33815,512)] (by decide +kernel)
private theorem r47292 : OptReplay.Span certDb 47292 47293 :=
  OptReplay.advanceRup certDb 47292 [(45563,336), (5525,225), (26699,353), (7431,512)] (by decide +kernel)
private theorem r47293 : OptReplay.Span certDb 47293 47294 :=
  OptReplay.advanceRup certDb 47293 [(7443,248), (41269,174), (44226,143), (7405,184), (810,153), (47247,328), (47292,161), (7381,288), (47285,280), (47250,369), (678,265), (676,305), (45072,345), (24162,360), (7511,336), (24277,297), (20215,257), (44850,224), (47258,512)] (by decide +kernel)
private theorem r47294 : OptReplay.Span certDb 47294 47295 :=
  OptReplay.advanceRup certDb 47294 [(714,305), (31926,337), (40824,368), (7420,208), (17288,256), (798,241), (47274,161), (35212,353), (41268,512)] (by decide +kernel)
private theorem r47295 : OptReplay.Span certDb 47295 47296 :=
  OptReplay.advanceRup certDb 47295 [(5539,153), (46787,512)] (by decide +kernel)
private theorem r47296 : OptReplay.Span certDb 47296 47297 :=
  OptReplay.advanceRup certDb 47296 [(7416,200), (714,305), (7420,336), (47282,280), (41270,168), (5061,257), (44962,512)] (by decide +kernel)
private theorem r47297 : OptReplay.Span certDb 47297 47298 :=
  OptReplay.advanceRup certDb 47297 [(47294,329), (7416,200), (47296,208), (47274,161), (5539,153), (46787,512)] (by decide +kernel)
private theorem r47298 : OptReplay.Span certDb 47298 47299 :=
  OptReplay.advanceRup certDb 47298 [(41269,174), (44226,143), (7367,246), (7443,248), (47293,312), (47297,289), (7381,160), (47274,209), (47281,280), (7420,336), (715,305), (5061,257), (5050,321), (37259,329), (7416,200), (41270,168), (44962,512)] (by decide +kernel)
private theorem r47299 : OptReplay.Span certDb 47299 47300 :=
  OptReplay.advanceRup certDb 47299 [(7420,336), (47269,352), (47271,169), (3673,321), (44206,512)] (by decide +kernel)
private theorem r47300 : OptReplay.Span certDb 47300 47301 :=
  OptReplay.advanceRup certDb 47300 [(41269,174), (44226,143), (7420,336), (47299,313), (7405,184), (35411,353), (5525,225), (7431,512)] (by decide +kernel)
private theorem r47301 : OptReplay.Span certDb 47301 47302 :=
  OptReplay.advanceRup certDb 47301 [(41269,174), (44226,143), (47300,208), (798,241), (6132,185), (5539,153), (46779,137), (7405,312), (45918,512)] (by decide +kernel)
private theorem r47302 : OptReplay.Span certDb 47302 47303 :=
  OptReplay.advanceRup certDb 47302 [(41269,174), (44226,143), (7416,200), (47301,161), (7381,288), (47295,209), (7420,336), (3708,305), (41270,168), (27420,321), (46985,137), (809,185), (5520,225), (44223,265), (44111,512)] (by decide +kernel)
private theorem r47303 : OptReplay.Span certDb 47303 47304 :=
  OptReplay.advanceRup certDb 47303 [(26552,257), (37913,313), (19323,272), (26699,353), (7405,184), (3711,281), (47265,512)] (by decide +kernel)
private theorem r47304 : OptReplay.Span certDb 47304 47305 :=
  OptReplay.advanceRup certDb 47304 [(41268,304), (47265,256), (35985,512)] (by decide +kernel)
private theorem r47305 : OptReplay.Span certDb 47305 47306 :=
  OptReplay.advanceRup certDb 47305 [(7381,288), (34914,257), (3683,265), (3681,297), (41301,512)] (by decide +kernel)
private theorem r47306 : OptReplay.Span certDb 47306 47307 :=
  OptReplay.advanceRup certDb 47306 [(41269,174), (44226,143), (808,129), (807,169), (47305,353), (798,241), (5542,177), (7382,224), (47254,281), (47304,512)] (by decide +kernel)
private theorem r47307 : OptReplay.Span certDb 47307 47308 :=
  OptReplay.advanceRup certDb 47307 [(41269,174), (44226,143), (47303,337), (7420,208), (808,129), (807,169), (47305,353), (47269,313), (47306,185), (7405,512)] (by decide +kernel)
private theorem r47308 : OptReplay.Span certDb 47308 47309 :=
  OptReplay.advanceRup certDb 47308 [(5543,185), (5517,225), (7405,312), (7431,352), (33560,512)] (by decide +kernel)
private theorem r47309 : OptReplay.Span certDb 47309 47310 :=
  OptReplay.advanceRup certDb 47309 [(41269,174), (44226,143), (7367,246), (47302,328), (47307,160), (47308,209), (7420,336), (37913,313), (7405,184), (47292,512)] (by decide +kernel)
private theorem r47310 : OptReplay.Span certDb 47310 47311 :=
  OptReplay.advanceRup certDb 47310 [(41269,174), (44226,143), (1011,177), (1014,169), (44852,137), (7392,200), (7360,264), (47299,313), (35131,361), (47190,512)] (by decide +kernel)
private theorem r47311 : OptReplay.Span certDb 47311 47312 :=
  OptReplay.advanceRup certDb 47311 [(41269,174), (44226,143), (7420,336), (47310,185), (7405,312), (47299,201), (37913,329), (7416,512)] (by decide +kernel)
private theorem r47312 : OptReplay.Span certDb 47312 47313 :=
  OptReplay.advanceRup certDb 47312 [(41269,174), (44226,143), (7405,312), (47269,352), (33560,329), (7416,200), (46984,137), (5752,241), (45918,512)] (by decide +kernel)
private theorem r47313 : OptReplay.Span certDb 47313 47314 :=
  OptReplay.advanceRup certDb 47313 [(47269,352), (33560,512)] (by decide +kernel)
private theorem r47314 : OptReplay.Span certDb 47314 47315 :=
  OptReplay.advanceRup certDb 47314 [(41269,174), (44226,143), (43511,363), (413,347), (412,355), (414,339), (47311,208), (47312,184), (1011,177), (6132,201), (5757,241), (7416,328), (7438,496), (47313,313), (47183,360), (35131,265), (34481,321), (42727,281), (36555,305), (433,353), (26665,345), (429,369), (41653,257), (7360,136), (31802,337), (21379,432), (7431,224), (1033,129), (115,481), (35989,233), (7518,482), (28486,451), (7502,448), (38704,385), (37376,473), (21378,258), (7346,388), (7516,474), (18291,489), (3501,291), (45711,421), (34750,467), (7434,492), (33502,275), (46540,395), (46253,499), (7510,464), (23268,512)] (by decide +kernel)
private theorem r47315 : OptReplay.Span certDb 47315 47316 :=
  OptReplay.advanceRup certDb 47315 [(7381,288), (41269,174), (44226,143), (7431,224), (47254,281), (47304,240), (47265,256), (5737,169), (38024,369), (42596,361), (14055,512)] (by decide +kernel)
private theorem r47316 : OptReplay.Span certDb 47316 47317 :=
  OptReplay.advanceRup certDb 47316 [(34914,257), (7516,474), (18291,489), (7426,476), (42713,403), (7434,492), (1233,404), (38609,512)] (by decide +kernel)
private theorem r47317 : OptReplay.Span certDb 47317 47318 :=
  OptReplay.advanceRup certDb 47317 [(413,347), (414,339), (3501,291), (33502,275), (47316,472), (117,465), (38515,488), (2061,425), (41754,512)] (by decide +kernel)
private theorem r47318 : OptReplay.Span certDb 47318 47319 :=
  OptReplay.advanceRup certDb 47318 [(7405,184), (7381,288), (29138,267), (43511,363), (413,347), (412,355), (47303,337), (7420,208), (47315,352), (34914,257), (433,361), (37521,281), (3681,297), (574,321), (27705,272), (575,305), (4691,345), (14055,168), (21379,432), (40766,233), (5756,241), (6076,217), (7438,496), (47317,259), (45040,299), (47272,512)] (by decide +kernel)
private theorem r47319 : OptReplay.Span certDb 47319 47320 :=
  OptReplay.advanceRup certDb 47319 [(31172,257), (37521,281), (3683,265), (3663,345), (7462,512)] (by decide +kernel)
private theorem r47320 : OptReplay.Span certDb 47320 47321 :=
  OptReplay.advanceRup certDb 47320 [(7381,288), (41269,174), (44226,143), (7405,184), (47318,329), (31172,257), (47319,353), (7431,224), (47265,280), (47254,512)] (by decide +kernel)
private theorem r47321 : OptReplay.Span certDb 47321 47322 :=
  OptReplay.advanceRup certDb 47321 [(41269,174), (44226,143), (1249,204), (7324,330), (3481,323), (414,339), (37962,283), (47245,198), (6048,167), (6044,151), (5934,231), (1240,164), (7367,246), (42167,173), (45858,213), (42168,245), (39829,252), (32894,180), (36480,221), (5421,237), (35185,133), (47298,376), (47309,249), (47314,161), (7381,288), (47320,312), (47269,352), (3677,512)] (by decide +kernel)
private theorem r47322 : OptReplay.Span certDb 47322 47323 :=
  OptReplay.advanceRup certDb 47322 [(24465,448), (2127,393), (43646,512)] (by decide +kernel)
private theorem r47323 : OptReplay.Span certDb 47323 47324 :=
  OptReplay.advanceRup certDb 47323 [(123,401), (7369,404), (41778,469), (7419,464), (47322,512)] (by decide +kernel)
private theorem r47324 : OptReplay.Span certDb 47324 47325 :=
  OptReplay.advanceRup certDb 47324 [(3481,323), (413,347), (427,259), (45039,512)] (by decide +kernel)
private theorem r47325 : OptReplay.Span certDb 47325 47326 :=
  OptReplay.advanceRup certDb 47325 [(7488,426), (27415,467), (1251,468), (41778,405), (7369,400), (280,465), (26481,449), (21391,458), (7502,450), (34948,512)] (by decide +kernel)
private theorem r47326 : OptReplay.Span certDb 47326 47327 :=
  OptReplay.advanceRup certDb 47326 [(47325,424), (345,417), (35701,505), (358,393), (34866,441), (7380,420), (7442,508), (7359,396), (7404,444), (1518,512)] (by decide +kernel)
private theorem r47327 : OptReplay.Span certDb 47327 47328 :=
  OptReplay.advanceRup certDb 47327 [(434,361), (443,297), (430,369), (33560,329), (3678,273), (3676,305), (3673,321), (7439,240), (7416,200), (21379,432), (7409,192), (43009,185), (908,225), (5482,249), (5767,145), (45827,137), (5766,161), (41589,129), (47326,385), (7346,388), (45711,421), (45723,451), (37934,509), (7380,416), (7502,448), (201,481), (31222,458), (7430,484), (21322,468), (45717,512)] (by decide +kernel)
private theorem r47328 : OptReplay.Span certDb 47328 47329 :=
  OptReplay.advanceRup certDb 47328 [(444,281), (41269,174), (44226,143), (47230,369), (7479,288), (3728,265), (40822,321), (47194,184), (7360,136), (7409,192), (21745,512)] (by decide +kernel)
private theorem r47329 : OptReplay.Span certDb 47329 47330 :=
  OptReplay.advanceRup certDb 47329 [(7439,368), (47187,161), (47233,200), (47232,512)] (by decide +kernel)
private theorem r47330 : OptReplay.Span certDb 47330 47331 :=
  OptReplay.advanceRup certDb 47330 [(41269,174), (44226,143), (755,271), (682,327), (444,281), (7377,152), (47327,353), (47329,240), (47328,304), (37445,329), (38941,337), (7416,200), (7420,208), (5717,233), (41670,512)] (by decide +kernel)
private theorem r47331 : OptReplay.Span certDb 47331 47332 :=
  OptReplay.advanceRup certDb 47331 [(7405,184), (44965,209), (47226,337), (7420,512)] (by decide +kernel)
private theorem r47332 : OptReplay.Span certDb 47332 47333 :=
  OptReplay.advanceRup certDb 47332 [(41269,174), (44226,143), (37445,329), (30923,345), (27347,264), (39763,320), (36555,361), (7405,184), (47331,153), (7377,280), (47242,368), (3629,512)] (by decide +kernel)
private theorem r47333 : OptReplay.Span certDb 47333 47334 :=
  OptReplay.advanceRup certDb 47333 [(47332,241), (7439,368), (47329,153), (3629,281), (7377,512)] (by decide +kernel)
private theorem r47334 : OptReplay.Span certDb 47334 47335 :=
  OptReplay.advanceRup certDb 47334 [(47333,305), (7439,368), (47329,153), (47187,161), (31122,337), (429,361), (43637,273), (7377,280), (7420,208), (446,257), (26532,329), (7416,200), (47295,249), (968,169), (14055,512)] (by decide +kernel)
private theorem r47335 : OptReplay.Span certDb 47335 47336 :=
  OptReplay.advanceRup certDb 47335 [(41269,174), (44226,143), (446,257), (47243,368), (31122,337), (43637,273), (31115,265), (7420,208), (26532,329), (7360,136), (21791,129), (7416,200), (23899,512)] (by decide +kernel)
private theorem r47336 : OptReplay.Span certDb 47336 47337 :=
  OptReplay.advanceRup certDb 47336 [(755,271), (682,327), (47330,313), (7405,184), (47333,305), (47334,240), (47335,281), (7377,152), (47222,193), (5758,209), (7409,320), (7420,336), (27420,512)] (by decide +kernel)
private theorem r47337 : OptReplay.Span certDb 47337 47338 :=
  OptReplay.advanceRup certDb 47337 [(795,233), (796,225), (5482,201), (5490,177), (7416,328), (7410,192), (35391,353), (19436,265), (21818,137), (7360,512)] (by decide +kernel)
private theorem r47338 : OptReplay.Span certDb 47338 47339 :=
  OptReplay.advanceRup certDb 47338 [(41269,174), (44226,143), (796,225), (798,209), (7420,336), (47200,185), (7405,312), (47337,153), (41282,256), (7377,280), (5061,512)] (by decide +kernel)
private theorem r47339 : OptReplay.Span certDb 47339 47340 :=
  OptReplay.advanceRup certDb 47339 [(41282,256), (14073,320), (24083,312), (34562,512)] (by decide +kernel)
private theorem r47340 : OptReplay.Span certDb 47340 47341 :=
  OptReplay.advanceRup certDb 47340 [(413,347), (412,355), (414,339), (21378,258), (7346,388), (3501,291), (45711,421), (33502,275), (7380,416), (201,481), (41581,473), (7518,482), (7516,474), (34750,467), (7510,464), (31751,512)] (by decide +kernel)
private theorem r47341 : OptReplay.Span certDb 47341 47342 :=
  OptReplay.advanceRup certDb 47341 [(362,393), (201,481), (31809,465), (33529,449), (3088,457), (7460,394), (31174,505), (7566,488), (31446,507), (34794,472), (21388,408), (32157,512)] (by decide +kernel)
private theorem r47342 : OptReplay.Span certDb 47342 47343 :=
  OptReplay.advanceRup certDb 47342 [(45711,389), (21868,507), (34750,475), (24043,393), (1254,476), (13993,428), (40787,512)] (by decide +kernel)
private theorem r47343 : OptReplay.Span certDb 47343 47344 :=
  OptReplay.advanceRup certDb 47343 [(412,355), (414,339), (7377,280), (47237,208), (47295,201), (808,129), (807,169), (7416,328), (678,265), (45072,345), (38613,361), (24149,337), (47339,224), (5515,193), (7409,320), (29419,257), (574,353), (47340,384), (47204,482), (47341,417), (7380,420), (47342,467), (46540,395), (7510,464), (7460,392), (280,401), (278,449), (66,505), (34298,488), (35658,512)] (by decide +kernel)
private theorem r47344 : OptReplay.Span certDb 47344 47345 :=
  OptReplay.advanceRup certDb 47344 [(29138,267), (21379,432), (47343,152), (810,185), (802,225), (806,217), (47232,201), (47235,281), (7405,312), (7383,192), (34686,321), (47202,289), (5541,209), (14073,360), (7420,336), (22555,512)] (by decide +kernel)
private theorem r47345 : OptReplay.Span certDb 47345 47346 :=
  OptReplay.advanceRup certDb 47345 [(1050,127), (3340,383), (633,343), (4559,359), (5291,303), (720,287), (698,319), (27624,375), (5295,295), (5096,335), (682,327), (755,271), (47166,14), (25742,7), (46560,95), (45066,31), (43588,79), (34737,55), (1080,119), (47174,123), (7345,378), (44270,47), (28772,71), (1114,23), (7272,86), (32985,39), (47176,75), (7324,330), (32018,366), (47288,370), (47324,299), (3481,323), (414,339), (37962,283), (7273,102), (47179,83), (7329,114), (38469,107), (1102,51), (43439,19), (47177,59), (1096,99), (37829,501), (38690,3), (27814,11), (7280,26), (26626,307), (45638,191), (1249,204), (47289,215), (41269,174), (44226,143), (47290,239), (47291,222), (42895,255), (47321,159), (41280,150), (1237,156), (43539,149), (899,229), (980,181), (982,141), (929,221), (46203,237), (7365,244), (5697,165), (5400,253), (5685,213), (41316,189), (1240,166), (40373,199), (37140,247), (7387,196), (45807,133), (47336,377), (7443,248), (47338,241), (7439,368), (47187,161), (47344,304), (497,337), (37445,329), (7420,208), (7416,200), (47295,512)] (by decide +kernel)
private theorem r47346 : OptReplay.Span certDb 47346 47347 :=
  OptReplay.advanceRup certDb 47346 [(43588,79), (45066,31), (1237,156), (43539,149), (1114,23), (46560,95), (34737,55), (1080,119), (32985,39), (25742,7), (1050,127), (7273,102), (28772,71), (7272,86), (44270,47), (45638,191), (47180,239), (40422,254), (46175,247), (42895,223), (1264,244), (42887,205), (47182,512)] (by decide +kernel)
private theorem r47347 : OptReplay.Span certDb 47347 47348 :=
  OptReplay.advanceRup certDb 47347 [(275,457), (27360,506), (7415,460), (16942,509), (23913,469), (31665,512)] (by decide +kernel)
private theorem r47348 : OptReplay.Span certDb 47348 47349 :=
  OptReplay.advanceRup certDb 47348 [(1096,99), (1102,51), (45711,389), (47347,465), (7510,466), (34750,475), (1254,476), (46287,493), (40787,429), (34268,469), (20267,512)] (by decide +kernel)
private theorem r47349 : OptReplay.Span certDb 47349 47350 :=
  OptReplay.advanceRup certDb 47349 [(1096,99), (21868,507), (34750,475), (24043,393), (46287,493), (7460,394), (1260,490), (38363,411), (46595,403), (33475,419), (45574,512)] (by decide +kernel)
private theorem r47350 : OptReplay.Span certDb 47350 47351 :=
  OptReplay.advanceRup certDb 47350 [(47204,482), (47348,421), (47349,467), (46540,395), (7510,464), (7460,392), (280,401), (278,449), (66,505), (34298,488), (35658,512)] (by decide +kernel)
private theorem r47351 : OptReplay.Span certDb 47351 47352 :=
  OptReplay.advanceRup certDb 47351 [(275,457), (280,401), (7415,460), (7369,404), (39810,445), (37932,512)] (by decide +kernel)
private theorem r47352 : OptReplay.Span certDb 47352 47353 :=
  OptReplay.advanceRup certDb 47352 [(37934,509), (45711,421), (40162,429), (36510,460), (32768,512)] (by decide +kernel)
private theorem r47353 : OptReplay.Span certDb 47353 47354 :=
  OptReplay.advanceRup certDb 47353 [(41285,150), (47104,143), (41292,174), (5624,247), (7329,114), (43439,19), (7381,288), (47199,377), (7443,248), (47201,241), (7439,368), (499,305), (47202,313), (26790,265), (38024,257), (23620,273), (21379,432), (7405,184), (7471,280), (7360,136), (42633,145), (810,153), (5551,201), (41282,224), (803,129), (47258,296), (5521,193), (23875,361), (18171,337), (18310,353), (47350,385), (7346,388), (45723,451), (37934,509), (47351,465), (47352,405), (1233,402), (14004,452), (46595,395), (31974,468), (262,512)] (by decide +kernel)
private theorem r47354 : OptReplay.Span certDb 47354 47355 :=
  OptReplay.advanceRup certDb 47354 [(7346,388), (45723,451), (37934,509), (46218,453), (47352,405), (7442,504), (1233,402), (14004,464), (7369,400), (1718,441), (46595,395), (31974,468), (1653,489), (7404,444), (14054,428), (37457,512)] (by decide +kernel)
private theorem r47355 : OptReplay.Span certDb 47355 47356 :=
  OptReplay.advanceRup certDb 47355 [(1233,402), (7369,400), (27696,465), (370,409), (7510,466), (7476,410), (27415,427), (46308,490), (19967,459), (332,443), (27317,451), (1248,460), (40286,512)] (by decide +kernel)
private theorem r47356 : OptReplay.Span certDb 47356 47357 :=
  OptReplay.advanceRup certDb 47356 [(1114,23), (47166,14), (46560,95), (45066,31), (34737,55), (1080,119), (43588,79), (32985,39), (25742,7), (1050,127), (7273,102), (28772,71), (7272,86), (44270,47), (45638,191), (47180,239), (7345,378), (47176,75), (7324,330), (47288,370), (47324,299), (47179,83), (26626,307), (29138,267), (414,339), (37962,283), (43511,363), (413,347), (412,355), (7329,114), (38469,107), (1102,51), (43439,19), (47177,59), (1096,99), (37829,501), (38690,3), (27814,11), (7280,26), (7269,66), (23545,42), (41285,150), (47105,159), (47104,143), (1237,156), (43539,149), (47346,167), (1240,164), (41292,174), (7389,222), (5624,247), (42895,255), (1264,244), (42887,205), (839,141), (837,181), (831,229), (17620,237), (5411,253), (5701,189), (5705,133), (7413,196), (5687,213), (36562,221), (47353,160), (47187,369), (7439,240), (853,137), (845,225), (847,217), (851,177), (7360,264), (47188,376), (35131,361), (41975,345), (47189,249), (47190,312), (444,281), (443,297), (7377,152), (5772,185), (5766,201), (5775,145), (14073,320), (28549,304), (3673,353), (38941,337), (7420,208), (5755,193), (5759,169), (32828,232), (34376,129), (47354,384), (47355,404), (41778,469), (1251,466), (27415,427), (7488,424), (35701,505), (358,393), (45026,457), (7442,508), (7359,396), (7415,460), (31434,413), (28342,429), (36358,512)] (by decide +kernel)
private theorem r47357 : OptReplay.Span certDb 47357 47358 :=
  OptReplay.advanceRup certDb 47357 [(1234,150), (47087,512)] (by decide +kernel)
private theorem r47358 : OptReplay.Span certDb 47358 47359 :=
  OptReplay.advanceRup certDb 47358 [(1114,23), (47166,14), (46560,95), (45066,31), (34737,55), (1080,119), (43588,79), (32985,39), (25742,7), (1050,127), (7273,102), (28772,71), (7272,86), (44270,47), (45638,191), (47180,239), (47356,198), (917,223), (40388,143), (1255,220), (36480,253), (37313,172), (47357,148), (43539,157), (1237,158), (47105,151), (47213,247), (7367,512)] (by decide +kernel)
private theorem r47359 : OptReplay.Span certDb 47359 47360 :=
  OptReplay.advanceRup certDb 47359 [(3340,383), (633,343), (4559,359), (5291,303), (720,287), (698,319), (27624,375), (5295,295), (5096,335), (682,327), (755,271), (47166,14), (25742,7), (46560,95), (45066,31), (43588,79), (34737,55), (1080,119), (47174,123), (32985,39), (1050,127), (7273,102), (1114,23), (28772,71), (7272,86), (44270,47), (45638,191), (32018,366), (47345,206), (47180,239), (47358,214), (45001,255), (950,175), (7399,512)] (by decide +kernel)
private theorem r47360 : OptReplay.Span certDb 47360 47361 :=
  OptReplay.advanceRup certDb 47360 [(3340,383), (5096,335), (682,327), (755,271), (633,343), (4559,359), (5291,303), (720,287), (698,319), (27624,375), (5295,295), (47166,14), (46560,95), (45066,31), (43588,79), (32985,39), (1114,23), (28772,71), (25742,7), (7272,86), (1080,119), (34737,55), (1050,127), (44270,47), (47174,123), (7345,378), (47176,75), (7324,330), (47359,90), (35316,43), (25633,115), (7305,298), (7342,370), (427,259), (37925,323), (3557,347), (45039,512)] (by decide +kernel)
private theorem r47361 : OptReplay.Span certDb 47361 47362 :=
  OptReplay.advanceRup certDb 47361 [(39789,51), (45596,512)] (by decide +kernel)
private theorem r47362 : OptReplay.Span certDb 47362 47363 :=
  OptReplay.advanceRup certDb 47362 [(7305,298), (37925,323), (23668,274), (7319,66), (47361,512)] (by decide +kernel)
private theorem r47363 : OptReplay.Span certDb 47363 47364 :=
  OptReplay.advanceRup certDb 47363 [(3557,347), (47324,371), (31981,512)] (by decide +kernel)
private theorem r47364 : OptReplay.Span certDb 47364 47365 :=
  OptReplay.advanceRup certDb 47364 [(25742,7), (47363,299), (13942,258), (31219,323), (3501,371), (38053,363), (31981,346), (44642,512)] (by decide +kernel)
private theorem r47365 : OptReplay.Span certDb 47365 47366 :=
  OptReplay.advanceRup certDb 47365 [(7345,378), (46560,95), (43588,79), (32985,39), (7296,290), (1080,119), (25742,7), (47362,42), (46240,11), (35804,307), (47364,82), (38485,115), (1157,67), (23629,59), (7342,370), (7319,322), (20053,512)] (by decide +kernel)
private theorem r47366 : OptReplay.Span certDb 47366 47367 :=
  OptReplay.advanceRup certDb 47366 [(46560,95), (43588,79), (32985,39), (7296,290), (7345,378), (47365,331), (7324,74), (36314,347), (1158,67), (37905,83), (31981,370), (7319,322), (3487,512)] (by decide +kernel)
private theorem r47367 : OptReplay.Span certDb 47367 47368 :=
  OptReplay.advanceRup certDb 47367 [(46560,95), (43588,79), (32985,39), (1080,119), (47366,122), (1070,59), (27817,115), (43423,67), (43000,51), (45597,98), (7342,370), (7319,322), (6389,75), (20053,331), (7324,512)] (by decide +kernel)
private theorem r47368 : OptReplay.Span certDb 47368 47369 :=
  OptReplay.advanceRup certDb 47368 [(32985,39), (7296,290), (28772,71), (44270,47), (7319,322), (7298,58), (1075,27), (1074,43), (7291,282), (7305,298), (45604,379), (25211,347), (5237,307), (733,267), (47153,331), (13977,82), (16576,10), (7324,74), (35790,512)] (by decide +kernel)
private theorem r47369 : OptReplay.Span certDb 47369 47370 :=
  OptReplay.advanceRup certDb 47369 [(32985,39), (7296,290), (1050,127), (44270,47), (47368,66), (37808,3), (31433,83), (43463,19), (47093,50), (44644,43), (39795,27), (7305,298), (7268,10), (7291,282), (723,307), (711,315), (37880,275), (41855,99), (13977,330), (24966,259), (23668,379), (13946,512)] (by decide +kernel)
private theorem r47370 : OptReplay.Span certDb 47370 47371 :=
  OptReplay.advanceRup certDb 47370 [(43588,79), (46560,95), (45066,31), (32985,39), (25742,7), (1050,127), (7273,102), (1114,23), (1080,119), (28772,71), (7272,86), (44270,47), (34737,55), (45638,191), (45001,255), (47289,206), (47180,239), (950,175), (7399,512)] (by decide +kernel)
private theorem r47371 : OptReplay.Span certDb 47371 47372 :=
  OptReplay.advanceRup certDb 47371 [(1237,158), (890,231), (47105,151), (918,223), (41267,246), (37432,181), (8886,512)] (by decide +kernel)
private theorem r47372 : OptReplay.Span certDb 47372 47373 :=
  OptReplay.advanceRup certDb 47372 [(27696,465), (26481,449), (7510,336), (7502,320), (33921,512)] (by decide +kernel)
private theorem r47373 : OptReplay.Span certDb 47373 47374 :=
  OptReplay.advanceRup certDb 47373 [(658,257), (47187,161), (24842,296), (7381,288), (5053,512)] (by decide +kernel)
private theorem r47374 : OptReplay.Span certDb 47374 47375 :=
  OptReplay.advanceRup certDb 47374 [(28574,345), (7516,472), (47373,369), (7439,240), (7522,496), (850,209), (117,465), (7419,512)] (by decide +kernel)
private theorem r47375 : OptReplay.Span certDb 47375 47376 :=
  OptReplay.advanceRup certDb 47375 [(7409,192), (7502,448), (969,209), (278,465), (7419,512)] (by decide +kernel)
private theorem r47376 : OptReplay.Span certDb 47376 47377 :=
  OptReplay.advanceRup certDb 47376 [(47372,401), (7369,144), (47375,320), (47374,337), (7420,208), (7510,464), (850,241), (972,177), (66,505), (7439,368), (7442,248), (47187,161), (5518,225), (7382,512)] (by decide +kernel)
private theorem r47377 : OptReplay.Span certDb 47377 47378 :=
  OptReplay.advanceRup certDb 47377 [(693,289), (36624,368), (7381,160), (47187,512)] (by decide +kernel)
private theorem r47378 : OptReplay.Span certDb 47378 47379 :=
  OptReplay.advanceRup certDb 47378 [(7420,208), (7510,464), (969,145), (277,401), (7369,512)] (by decide +kernel)
private theorem r47379 : OptReplay.Span certDb 47379 47380 :=
  OptReplay.advanceRup certDb 47379 [(40561,489), (277,465), (7520,360), (34716,481), (45765,353), (7518,512)] (by decide +kernel)
private theorem r47380 : OptReplay.Span certDb 47380 47381 :=
  OptReplay.advanceRup certDb 47380 [(1114,23), (47180,239), (1254,476), (34305,509), (32985,39), (1050,127), (44270,47), (40422,167), (7399,174), (1240,164), (977,143), (47371,156), (43539,149), (1234,150), (47105,159), (6153,199), (5624,247), (1264,244), (42887,205), (831,229), (17620,237), (5411,253), (7413,196), (5687,213), (47376,385), (21378,256), (47377,321), (7409,192), (7502,448), (47378,336), (42486,425), (26552,377), (31698,442), (7443,248), (19540,483), (47379,401), (7369,144), (995,185), (5555,153), (7405,312), (7377,280), (5061,512)] (by decide +kernel)
private theorem r47381 : OptReplay.Span certDb 47381 47382 :=
  OptReplay.advanceRup certDb 47381 [(47370,215), (43588,79), (46560,95), (45066,31), (32985,39), (25742,7), (1050,127), (7273,102), (1114,23), (1080,119), (28772,71), (7272,86), (44270,47), (34737,55), (45638,191), (41285,150), (7389,166), (47105,159), (47346,512)] (by decide +kernel)
private theorem r47382 : OptReplay.Span certDb 47382 47383 :=
  OptReplay.advanceRup certDb 47382 [(47370,215), (43588,79), (46560,95), (45066,31), (32985,39), (25742,7), (1050,127), (7273,102), (1114,23), (1080,119), (28772,71), (7272,86), (44270,47), (34737,55), (45638,191), (47380,254), (42895,223), (1255,220), (47381,198), (47357,148), (5385,159), (43539,157), (1237,512)] (by decide +kernel)
private theorem r47383 : OptReplay.Span certDb 47383 47384 :=
  OptReplay.advanceRup certDb 47383 [(26552,257), (31122,369), (21378,384), (7522,496), (2112,512)] (by decide +kernel)
private theorem r47384 : OptReplay.Span certDb 47384 47385 :=
  OptReplay.advanceRup certDb 47384 [(243,441), (47383,337), (7510,464), (278,385), (46564,409), (62,505), (28581,481), (7528,512)] (by decide +kernel)
private theorem r47385 : OptReplay.Span certDb 47385 47386 :=
  OptReplay.advanceRup certDb 47385 [(879,233), (40347,152), (41670,512)] (by decide +kernel)
private theorem r47386 : OptReplay.Span certDb 47386 47387 :=
  OptReplay.advanceRup certDb 47386 [(1249,204), (921,167), (1240,164), (42168,245), (1264,246), (5581,231), (5604,151), (45858,213), (1234,148), (47298,376), (33810,197), (31039,345), (7516,472), (47384,449), (7502,320), (7408,192), (27489,257), (41320,329), (21378,384), (7416,200), (47385,209), (7420,336), (7419,464), (31122,369), (36655,497), (7522,512)] (by decide +kernel)
private theorem r47387 : OptReplay.Span certDb 47387 47388 :=
  OptReplay.advanceRup certDb 47387 [(47385,209), (21601,137), (5762,241), (7419,464), (7359,392), (14014,488), (33988,512)] (by decide +kernel)
private theorem r47388 : OptReplay.Span certDb 47388 47389 :=
  OptReplay.advanceRup certDb 47388 [(117,497), (2820,417), (7522,368), (7380,160), (47187,512)] (by decide +kernel)
private theorem r47389 : OptReplay.Span certDb 47389 47390 :=
  OptReplay.advanceRup certDb 47389 [(7502,320), (658,257), (28574,345), (32084,329), (21378,384), (7516,472), (7416,200), (47372,401), (7369,144), (47387,193), (47388,465), (7419,208), (937,217), (850,241), (6134,185), (7383,160), (7439,368), (47187,512)] (by decide +kernel)
private theorem r47390 : OptReplay.Span certDb 47390 47391 :=
  OptReplay.advanceRup certDb 47390 [(47372,401), (33529,417), (7369,144), (7380,160), (850,241), (47187,369), (7439,512)] (by decide +kernel)
private theorem r47391 : OptReplay.Span certDb 47391 47392 :=
  OptReplay.advanceRup certDb 47391 [(47390,385), (21378,256), (26552,377), (658,321), (7443,248), (47338,241), (7409,192), (5541,153), (7439,368), (7377,280), (47240,512)] (by decide +kernel)
private theorem r47392 : OptReplay.Span certDb 47392 47393 :=
  OptReplay.advanceRup certDb 47392 [(47389,448), (47391,209), (7419,464), (278,385), (46564,409), (21378,256), (7476,280), (33470,392), (36647,505), (5065,305), (2127,497), (25783,433), (21379,512)] (by decide +kernel)
private theorem r47393 : OptReplay.Span certDb 47393 47394 :=
  OptReplay.advanceRup certDb 47393 [(7510,464), (47378,193), (46564,409), (7409,320), (7476,280), (36624,368), (47240,512)] (by decide +kernel)
private theorem r47394 : OptReplay.Span certDb 47394 47395 :=
  OptReplay.advanceRup certDb 47394 [(47393,449), (7502,320), (36624,368), (38747,280), (47240,512)] (by decide +kernel)
private theorem r47395 : OptReplay.Span certDb 47395 47396 :=
  OptReplay.advanceRup certDb 47395 [(44270,47), (47166,14), (46560,95), (45066,31), (43588,79), (32985,39), (7296,290), (25742,7), (34737,55), (1050,127), (28772,71), (47367,91), (47369,123), (7345,378), (1080,119), (47362,42), (46240,11), (35804,307), (47364,82), (1181,51), (42777,19), (42337,99), (7297,114), (25944,492), (1254,476), (40256,453), (22634,501), (1178,75), (38609,405), (7533,388), (41723,397), (40172,421), (24511,429), (23629,59), (21950,458), (34944,451), (42488,427), (40608,499), (34305,509), (42128,411), (21948,491), (47370,215), (7273,102), (1114,23), (7272,86), (45638,191), (733,267), (711,315), (427,259), (423,339), (417,363), (37925,323), (47324,371), (3542,355), (3557,347), (45650,283), (47382,207), (1249,204), (47290,239), (47291,222), (41269,174), (42895,255), (44226,143), (47386,199), (41285,150), (47245,159), (1237,156), (43539,149), (982,141), (46203,237), (7365,244), (5697,165), (5400,253), (5685,213), (41316,189), (1240,166), (37140,247), (47392,337), (7510,464), (47394,257), (21378,384), (278,449), (66,505), (47388,473), (7502,320), (7442,248), (7516,344), (42635,376), (32268,512)] (by decide +kernel)
private theorem r47396 : OptReplay.Span certDb 47396 47397 :=
  OptReplay.advanceRup certDb 47396 [(47185,161), (47295,512)] (by decide +kernel)
private theorem r47397 : OptReplay.Span certDb 47397 47398 :=
  OptReplay.advanceRup certDb 47397 [(7443,376), (7442,504), (32268,345), (62,473), (7516,512)] (by decide +kernel)
private theorem r47398 : OptReplay.Span certDb 47398 47399 :=
  OptReplay.advanceRup certDb 47398 [(40313,256), (29419,512)] (by decide +kernel)
private theorem r47399 : OptReplay.Span certDb 47399 47400 :=
  OptReplay.advanceRup certDb 47399 [(41269,174), (44226,143), (7420,208), (7510,464), (47397,248), (47396,201), (7416,328), (47398,512)] (by decide +kernel)
private theorem r47400 : OptReplay.Span certDb 47400 47401 :=
  OptReplay.advanceRup certDb 47400 [(28574,345), (7516,472), (658,257), (41269,174), (44226,143), (47397,248), (117,497), (47396,209), (7522,368), (31122,377), (44944,168), (44962,512)] (by decide +kernel)
private theorem r47401 : OptReplay.Span certDb 47401 47402 :=
  OptReplay.advanceRup certDb 47401 [(41269,174), (44226,143), (47399,336), (28574,345), (32084,329), (7516,472), (7416,200), (47400,465), (7419,208), (47396,249), (7443,376), (7442,504), (31122,369), (31200,497), (7522,512)] (by decide +kernel)
private theorem r47402 : OptReplay.Span certDb 47402 47403 :=
  OptReplay.advanceRup certDb 47402 [(47385,201), (969,145), (7416,328), (7369,400), (37445,305), (616,345), (21379,432), (7516,472), (2836,512)] (by decide +kernel)
private theorem r47403 : OptReplay.Span certDb 47403 47404 :=
  OptReplay.advanceRup certDb 47403 [(37445,305), (656,297), (21379,432), (7488,424), (279,512)] (by decide +kernel)
private theorem r47404 : OptReplay.Span certDb 47404 47405 :=
  OptReplay.advanceRup certDb 47404 [(41269,174), (44226,143), (1249,204), (1114,23), (44270,47), (43539,149), (980,181), (41317,189), (1234,150), (41098,172), (37140,247), (44738,253), (38587,166), (33815,159), (6193,199), (47401,321), (7502,448), (7409,192), (47378,336), (47402,209), (7419,464), (277,401), (7369,144), (995,185), (7405,312), (47403,329), (7416,200), (21601,137), (5762,241), (6185,153), (7360,264), (7439,368), (7377,280), (4163,512)] (by decide +kernel)
private theorem r47405 : OptReplay.Span certDb 47405 47406 :=
  OptReplay.advanceRup certDb 47405 [(438,345), (31122,369), (7516,472), (7522,496), (117,512)] (by decide +kernel)
private theorem r47406 : OptReplay.Span certDb 47406 47407 :=
  OptReplay.advanceRup certDb 47406 [(7390,424), (18582,496), (2128,441), (2065,489), (14054,512)] (by decide +kernel)
private theorem r47407 : OptReplay.Span certDb 47407 47408 :=
  OptReplay.advanceRup certDb 47407 [(41269,174), (44226,143), (47406,168), (968,201), (7416,328), (47313,313), (7405,184), (1014,161), (6143,153), (884,233), (47315,352), (7381,288), (46234,393), (3683,265), (7460,512)] (by decide +kernel)
private theorem r47408 : OptReplay.Span certDb 47408 47409 :=
  OptReplay.advanceRup certDb 47408 [(47405,337), (7420,208), (47407,449), (7502,320), (7408,192), (47398,329), (47385,201), (7416,512)] (by decide +kernel)
private theorem r47409 : OptReplay.Span certDb 47409 47410 :=
  OptReplay.advanceRup certDb 47409 [(41269,174), (1249,204), (1237,158), (47245,198), (6048,167), (5934,231), (6044,151), (1240,164), (38554,246), (1234,148), (33431,189), (47298,376), (8886,180), (42167,173), (39829,252), (33810,197), (47309,249), (5421,237), (47408,465), (7510,336), (438,345), (31122,369), (441,297), (7516,472), (7522,496), (7488,424), (2061,489), (119,393), (7520,360), (7460,264), (35131,512)] (by decide +kernel)
private theorem r47410 : OptReplay.Span certDb 47410 47411 :=
  OptReplay.advanceRup certDb 47410 [(7533,388), (3340,383), (5096,335), (682,327), (755,271), (633,343), (4559,359), (5291,303), (720,287), (698,319), (27624,375), (5295,295), (47166,14), (47370,215), (43588,79), (46560,95), (45066,31), (32985,39), (25742,7), (1050,127), (7273,102), (1114,23), (1080,119), (28772,71), (7272,86), (44270,47), (34737,55), (45638,191), (32018,366), (1249,204), (47290,239), (47291,222), (42895,255), (47409,156), (43539,149), (982,141), (46203,237), (47404,212), (7365,244), (5685,512)] (by decide +kernel)
private theorem r47411 : OptReplay.Span certDb 47411 47412 :=
  OptReplay.advanceRup certDb 47411 [(47199,289), (438,345), (31122,369), (7381,160), (7516,472), (7522,496), (47185,249), (31200,505), (7442,512)] (by decide +kernel)
private theorem r47412 : OptReplay.Span certDb 47412 47413 :=
  OptReplay.advanceRup certDb 47412 [(7399,174), (977,143), (40422,167), (7510,336), (7419,208), (47411,377), (7443,248), (47185,161), (798,241), (807,169), (808,129), (7381,288), (7439,368), (25137,280), (26790,265), (47373,321), (31915,329), (23610,297), (23662,257), (41301,512)] (by decide +kernel)
private theorem r47413 : OptReplay.Span certDb 47413 47414 :=
  OptReplay.advanceRup certDb 47413 [(7443,248), (47201,160), (853,137), (47188,265), (7360,512)] (by decide +kernel)
private theorem r47414 : OptReplay.Span certDb 47414 47415 :=
  OptReplay.advanceRup certDb 47414 [(47187,161), (7381,288), (499,305), (26790,265), (25215,345), (21379,432), (7460,392), (7516,472), (37919,512)] (by decide +kernel)
private theorem r47415 : OptReplay.Span certDb 47415 47416 :=
  OptReplay.advanceRup certDb 47415 [(1114,23), (47166,14), (46560,95), (45066,31), (34737,55), (1080,119), (43588,79), (32985,39), (25742,7), (1050,127), (7273,102), (28772,71), (7272,86), (44270,47), (45638,191), (47180,239), (47370,215), (40422,167), (7399,174), (1240,164), (47371,156), (977,143), (43539,149), (1234,150), (47105,159), (6153,199), (5624,247), (1264,244), (42887,205), (831,229), (17620,237), (5411,253), (7413,196), (5687,213), (47412,464), (47414,369), (7439,240), (7522,496), (47413,376), (56,505), (47199,289), (7442,248), (7381,160), (47189,512)] (by decide +kernel)
private theorem r47416 : OptReplay.Span certDb 47416 47417 :=
  OptReplay.advanceRup certDb 47416 [(37808,3), (3340,383), (5096,335), (682,327), (755,271), (633,343), (4559,359), (5291,303), (720,287), (698,319), (27624,375), (5295,295), (47166,14), (47370,215), (1050,127), (25742,7), (46560,95), (45066,31), (43588,79), (34737,55), (47360,35), (44270,47), (28772,71), (47367,91), (47369,123), (7345,378), (32985,39), (7296,290), (7273,102), (1114,23), (1080,119), (7272,86), (45638,191), (32018,366), (47362,42), (46240,11), (35804,307), (47364,82), (42777,19), (1178,75), (1181,51), (23629,59), (42337,99), (7297,114), (6585,107), (25944,492), (21950,458), (42461,475), (21948,491), (34944,451), (1254,476), (22634,501), (42488,427), (42128,411), (26044,402), (38609,405), (40256,453), (34305,509), (40608,499), (46595,395), (46308,467), (45696,418), (24511,429), (42520,469), (47395,299), (13942,258), (424,339), (3594,267), (32179,347), (31219,323), (3501,371), (38053,363), (47410,206), (47180,239), (47415,254), (42895,223), (47381,198), (888,231), (5385,159), (5323,247), (5384,175), (1237,156), (39469,512)] (by decide +kernel)
private theorem r47417 : OptReplay.Span certDb 47417 47418 :=
  OptReplay.advanceRup certDb 47417 [(7324,74), (36314,347), (24119,275), (23668,299), (23445,371), (7305,42), (13990,82), (1178,512)] (by decide +kernel)
private theorem r47418 : OptReplay.Span certDb 47418 47419 :=
  OptReplay.advanceRup certDb 47418 [(28772,71), (1050,127), (44270,47), (3340,383), (5096,335), (682,327), (755,271), (633,343), (4559,359), (5291,303), (720,287), (698,319), (27624,375), (5295,295), (47166,14), (25742,7), (46560,95), (45066,31), (43588,79), (34737,55), (1080,119), (32985,39), (47360,35), (7296,290), (47367,91), (47369,123), (7345,378), (47417,330), (47362,42), (47416,67), (46240,11), (7298,58), (35804,307), (23629,83), (47364,512)] (by decide +kernel)
private theorem r47419 : OptReplay.Span certDb 47419 47420 :=
  OptReplay.advanceRup certDb 47419 [(47370,215), (1114,23), (42895,223), (47381,198), (888,231), (5385,159), (5323,247), (5384,175), (1237,156), (39469,512)] (by decide +kernel)
private theorem r47420 : OptReplay.Span certDb 47420 47421 :=
  OptReplay.advanceRup certDb 47420 [(7360,136), (7460,392), (854,145), (125,401), (7369,512)] (by decide +kernel)
private theorem r47421 : OptReplay.Span certDb 47421 47422 :=
  OptReplay.advanceRup certDb 47421 [(2425,449), (2421,465), (7502,320), (7510,336), (4136,512)] (by decide +kernel)
private theorem r47422 : OptReplay.Span certDb 47422 47423 :=
  OptReplay.advanceRup certDb 47422 [(5517,225), (46779,152), (36420,512)] (by decide +kernel)
private theorem r47423 : OptReplay.Span certDb 47423 47424 :=
  OptReplay.advanceRup certDb 47423 [(491,361), (496,345), (7520,488), (7516,472), (47421,512)] (by decide +kernel)
private theorem r47424 : OptReplay.Span certDb 47424 47425 :=
  OptReplay.advanceRup certDb 47424 [(7516,344), (36803,305), (37700,361), (21379,432), (7520,488), (18291,512)] (by decide +kernel)
private theorem r47425 : OptReplay.Span certDb 47425 47426 :=
  OptReplay.advanceRup certDb 47425 [(45869,199), (41285,150), (47245,206), (47105,512)] (by decide +kernel)
private theorem r47426 : OptReplay.Span certDb 47426 47427 :=
  OptReplay.advanceRup certDb 47426 [(34957,451), (7541,458), (1236,412), (32635,402), (46594,483), (25316,445), (21382,506), (1245,442), (45587,512)] (by decide +kernel)
private theorem r47427 : OptReplay.Span certDb 47427 47428 :=
  OptReplay.advanceRup certDb 47427 [(62,505), (33470,392), (28467,512)] (by decide +kernel)
private theorem r47428 : OptReplay.Span certDb 47428 47429 :=
  OptReplay.advanceRup certDb 47428 [(34481,361), (45761,313), (3621,289), (3622,273), (26473,329), (7370,144), (7416,200), (42015,512)] (by decide +kernel)
private theorem r47429 : OptReplay.Span certDb 47429 47430 :=
  OptReplay.advanceRup certDb 47429 [(7431,224), (47428,369), (14076,208), (35082,241), (41920,185), (5883,233), (974,145), (41590,137), (7361,512)] (by decide +kernel)
private theorem r47430 : OptReplay.Span certDb 47430 47431 :=
  OptReplay.advanceRup certDb 47430 [(47429,352), (430,369), (574,329), (14076,208), (7416,200), (937,512)] (by decide +kernel)
private theorem r47431 : OptReplay.Span certDb 47431 47432 :=
  OptReplay.advanceRup certDb 47431 [(47430,248), (803,225), (41921,176), (7431,352), (5530,201), (574,329), (7416,512)] (by decide +kernel)
private theorem r47432 : OptReplay.Span certDb 47432 47433 :=
  OptReplay.advanceRup certDb 47432 [(41299,128), (450,359), (457,295), (27624,279), (7459,286), (38460,343), (664,335), (47431,512)] (by decide +kernel)
private theorem r47433 : OptReplay.Span certDb 47433 47434 :=
  OptReplay.advanceRup certDb 47433 [(22758,297), (574,329), (3675,273), (7391,168), (7416,200), (7370,144), (44958,233), (1029,161), (5765,241), (37416,512)] (by decide +kernel)
private theorem r47434 : OptReplay.Span certDb 47434 47435 :=
  OptReplay.advanceRup certDb 47434 [(450,359), (27624,279), (34628,343), (377,351), (3214,335), (3226,287), (3225,303), (42710,249), (7427,216), (47433,353), (7431,224), (914,153), (45798,200), (877,233), (5726,241), (47055,512)] (by decide +kernel)
private theorem r47435 : OptReplay.Span certDb 47435 47436 :=
  OptReplay.advanceRup certDb 47435 [(41299,128), (450,359), (47434,383), (7459,286), (47432,217), (3802,351), (7427,512)] (by decide +kernel)
private theorem r47436 : OptReplay.Span certDb 47436 47437 :=
  OptReplay.advanceRup certDb 47436 [(450,359), (7459,286), (7443,248), (664,335), (3802,351), (803,225), (7427,216), (7431,352), (41921,176), (574,329), (5530,201), (7416,512)] (by decide +kernel)
private theorem r47437 : OptReplay.Span certDb 47437 47438 :=
  OptReplay.advanceRup certDb 47437 [(940,153), (41282,224), (803,249), (877,233), (5726,241), (47055,512)] (by decide +kernel)
private theorem r47438 : OptReplay.Span certDb 47438 47439 :=
  OptReplay.advanceRup certDb 47438 [(450,359), (41299,128), (47435,377), (47436,382), (377,351), (3214,335), (3226,287), (7427,216), (47437,201), (7416,328), (45798,152), (574,353), (914,225), (7431,512)] (by decide +kernel)
private theorem r47439 : OptReplay.Span certDb 47439 47440 :=
  OptReplay.advanceRup certDb 47439 [(812,153), (803,225), (41282,512)] (by decide +kernel)
private theorem r47440 : OptReplay.Span certDb 47440 47441 :=
  OptReplay.advanceRup certDb 47440 [(958,205), (790,253), (964,173), (961,197), (47012,149), (7365,140), (7397,188), (7413,228), (8646,512)] (by decide +kernel)
private theorem r47441 : OptReplay.Span certDb 47441 47442 :=
  OptReplay.advanceRup certDb 47441 [(3117,445), (41729,512)] (by decide +kernel)
private theorem r47442 : OptReplay.Span certDb 47442 47443 :=
  OptReplay.advanceRup certDb 47442 [(911,161), (5512,217), (5524,185), (47020,193), (7383,512)] (by decide +kernel)
private theorem r47443 : OptReplay.Span certDb 47443 47444 :=
  OptReplay.advanceRup certDb 47443 [(6127,173), (6118,205), (7415,456), (39209,385), (7346,132), (41773,237), (35019,512)] (by decide +kernel)
private theorem r47444 : OptReplay.Span certDb 47444 47445 :=
  OptReplay.advanceRup certDb 47444 [(39209,385), (41588,512)] (by decide +kernel)
private theorem r47445 : OptReplay.Span certDb 47445 47446 :=
  OptReplay.advanceRup certDb 47445 [(31450,397), (40256,477), (139,461), (7543,412), (24329,437), (143,405), (31448,509), (142,445), (40349,420), (2552,485), (23833,501), (2314,429), (37162,459), (37171,427), (1248,74), (27317,451), (1242,42), (1189,51), (1191,11), (37172,114), (32485,91), (32744,19), (44045,99), (1254,474), (8880,410), (1233,402), (21742,512)] (by decide +kernel)
private theorem r47446 : OptReplay.Span certDb 47446 47447 :=
  OptReplay.advanceRup certDb 47446 [(1251,82), (26022,75), (31304,58), (1248,458), (19522,426), (23289,35), (38362,507), (25963,419), (1239,512)] (by decide +kernel)
private theorem r47447 : OptReplay.Span certDb 47447 47448 :=
  OptReplay.advanceRup certDb 47447 [(45870,150), (1264,118), (41267,166), (33815,206), (36347,46), (41546,39), (44557,103), (38055,55), (41272,512)] (by decide +kernel)
private theorem r47448 : OptReplay.Span certDb 47448 47449 :=
  OptReplay.advanceRup certDb 47448 [(40509,191), (45001,215), (766,231), (770,223), (35490,239), (1255,94), (1261,110), (47447,246), (5326,207), (46617,150), (5338,512)] (by decide +kernel)
private theorem r47449 : OptReplay.Span certDb 47449 47450 :=
  OptReplay.advanceRup certDb 47449 [(40509,191), (41280,150), (45001,215), (41495,143), (761,223), (5335,175), (7368,206), (41292,166), (37053,512)] (by decide +kernel)
private theorem r47450 : OptReplay.Span certDb 47450 47451 :=
  OptReplay.advanceRup certDb 47450 [(1264,118), (37284,46), (1148,79), (36599,39), (6477,111), (6500,103), (38055,55), (1261,238), (41272,230), (763,512)] (by decide +kernel)
private theorem r47451 : OptReplay.Span certDb 47451 47452 :=
  OptReplay.advanceRup certDb 47451 [(40509,191), (47448,159), (1237,30), (41280,150), (47449,247), (47450,95), (1255,222), (42978,62), (5341,239), (42895,78), (44986,512)] (by decide +kernel)
private theorem r47452 : OptReplay.Span certDb 47452 47453 :=
  OptReplay.advanceRup certDb 47452 [(41299,256), (754,265), (13994,288), (38033,360), (4092,512)] (by decide +kernel)
private theorem r47453 : OptReplay.Span certDb 47453 47454 :=
  OptReplay.advanceRup certDb 47453 [(7381,294), (40833,337), (3310,343), (7420,512)] (by decide +kernel)
private theorem r47454 : OptReplay.Span certDb 47454 47455 :=
  OptReplay.advanceRup certDb 47454 [(38033,360), (4092,512)] (by decide +kernel)
private theorem r47455 : OptReplay.Span certDb 47455 47456 :=
  OptReplay.advanceRup certDb 47455 [(47018,259), (25076,267), (7450,290), (5242,323), (38617,363), (24035,370), (42094,512)] (by decide +kernel)
private theorem r47456 : OptReplay.Span certDb 47456 47457 :=
  OptReplay.advanceRup certDb 47456 [(62,473), (56,497), (14127,512)] (by decide +kernel)
private theorem r47457 : OptReplay.Span certDb 47457 47458 :=
  OptReplay.advanceRup certDb 47457 [(45746,71), (1249,204), (30409,62), (36313,103), (5684,245), (7321,110), (1264,118), (47013,512)] (by decide +kernel)
private theorem r47458 : OptReplay.Span certDb 47458 47459 :=
  OptReplay.advanceRup certDb 47458 [(1252,212), (45685,39), (1240,164), (47457,78), (39761,118), (42837,62), (42843,94), (6856,103), (38684,46), (6531,512)] (by decide +kernel)
private theorem r47459 : OptReplay.Span certDb 47459 47460 :=
  OptReplay.advanceRup certDb 47459 [(773,191), (5390,199), (5335,247), (7389,222), (41267,230), (42847,512)] (by decide +kernel)
private theorem r47460 : OptReplay.Span certDb 47460 47461 :=
  OptReplay.advanceRup certDb 47460 [(796,241), (28492,321), (38966,361), (4117,353), (7409,192), (36609,337), (5511,217), (14081,512)] (by decide +kernel)
private theorem r47461 : OptReplay.Span certDb 47461 47462 :=
  OptReplay.advanceRup certDb 47461 [(796,241), (803,129), (5511,217), (5522,169), (14081,336), (47452,281), (13994,288), (25137,512)] (by decide +kernel)
private theorem r47462 : OptReplay.Span certDb 47462 47463 :=
  OptReplay.advanceRup certDb 47462 [(7443,248), (803,129), (47460,265), (7360,136), (41673,145), (47461,193), (7349,208), (7409,320), (34231,336), (658,512)] (by decide +kernel)
private theorem r47463 : OptReplay.Span certDb 47463 47464 :=
  OptReplay.advanceRup certDb 47463 [(46559,111), (40008,127), (42780,30), (28972,118), (1147,79), (1151,39), (35084,103), (46555,55), (26696,63), (42180,512)] (by decide +kernel)
private theorem r47464 : OptReplay.Span certDb 47464 47465 :=
  OptReplay.advanceRup certDb 47464 [(41949,111), (42014,39), (1249,204), (30874,62), (5641,245), (34056,14), (23560,54), (1264,118), (23798,512)] (by decide +kernel)
private theorem r47465 : OptReplay.Span certDb 47465 47466 :=
  OptReplay.advanceRup certDb 47465 [(1252,212), (41949,111), (1261,236), (42014,39), (1240,164), (47464,78), (39761,118), (33605,31), (37965,512)] (by decide +kernel)
private theorem r47466 : OptReplay.Span certDb 47466 47467 :=
  OptReplay.advanceRup certDb 47466 [(41267,230), (44870,63), (42838,512)] (by decide +kernel)
private theorem r47467 : OptReplay.Span certDb 47467 47468 :=
  OptReplay.advanceRup certDb 47467 [(951,215), (1252,212), (47104,143), (41292,174), (6153,207), (861,239), (988,191), (5604,247), (6044,159), (47465,127), (46556,15), (47466,79), (1249,204), (34379,140), (926,221), (38565,189), (46221,512)] (by decide +kernel)
private theorem r47468 : OptReplay.Span certDb 47468 47469 :=
  OptReplay.advanceRup certDb 47468 [(887,145), (36405,217), (800,185), (7349,208), (7383,160), (47422,512)] (by decide +kernel)
private theorem r47469 : OptReplay.Span certDb 47469 47470 :=
  OptReplay.advanceRup certDb 47469 [(803,225), (800,233), (41636,512)] (by decide +kernel)
private theorem r47470 : OptReplay.Span certDb 47470 47471 :=
  OptReplay.advanceRup certDb 47470 [(812,153), (1044,145), (1033,161), (47469,185), (7383,216), (7371,176), (46920,512)] (by decide +kernel)
private theorem r47471 : OptReplay.Span certDb 47471 47472 :=
  OptReplay.advanceRup certDb 47471 [(32550,95), (44941,512)] (by decide +kernel)
private theorem r47472 : OptReplay.Span certDb 47472 47473 :=
  OptReplay.advanceRup certDb 47472 [(1249,204), (7282,14), (926,213), (929,157), (35157,181), (1252,86), (39297,237), (8886,54), (36463,102), (1261,110), (44587,512)] (by decide +kernel)
private theorem r47473 : OptReplay.Span certDb 47473 47474 :=
  OptReplay.advanceRup certDb 47473 [(819,167), (818,215), (36328,239), (33863,207), (47471,31), (36206,7), (47472,78), (44621,87), (44870,71), (45839,111), (44695,47), (1252,212), (7330,126), (32408,38), (1261,236), (41596,245), (44916,512)] (by decide +kernel)
private theorem r47474 : OptReplay.Span certDb 47474 47475 :=
  OptReplay.advanceRup certDb 47474 [(40106,23), (47013,111), (1234,148), (1261,236), (47012,213), (828,245), (21801,157), (1252,86), (43580,512)] (by decide +kernel)
private theorem r47475 : OptReplay.Span certDb 47475 47476 :=
  OptReplay.advanceRup certDb 47475 [(818,215), (36328,239), (33863,207), (47474,119), (41280,158), (819,167), (47473,94), (37117,87), (1152,39), (1252,212), (1240,164), (47012,149), (926,205), (832,245), (935,141), (1234,22), (44853,512)] (by decide +kernel)
private theorem r47476 : OptReplay.Span certDb 47476 47477 :=
  OptReplay.advanceRup certDb 47476 [(36206,7), (1252,212), (7330,126), (47012,149), (1057,47), (1050,111), (1234,22), (36453,103), (1261,236), (44239,78), (39588,31), (1258,228), (24962,55), (45857,165), (36811,197), (19228,189), (7387,512)] (by decide +kernel)
private theorem r47477 : OptReplay.Span certDb 47477 47478 :=
  OptReplay.advanceRup certDb 47477 [(44239,78), (35813,512)] (by decide +kernel)
private theorem r47478 : OptReplay.Span certDb 47478 47479 :=
  OptReplay.advanceRup certDb 47478 [(20453,31), (41565,38), (34844,512)] (by decide +kernel)
private theorem r47479 : OptReplay.Span certDb 47479 47480 :=
  OptReplay.advanceRup certDb 47479 [(47477,23), (1234,148), (43539,157), (37475,127), (32985,111), (1201,55), (1216,47), (1261,236), (8886,180), (34360,252), (5427,512)] (by decide +kernel)
private theorem r47480 : OptReplay.Span certDb 47480 47481 :=
  OptReplay.advanceRup certDb 47480 [(258,461), (47445,493), (1248,458), (1260,490), (37270,418), (25963,512)] (by decide +kernel)
private theorem r47481 : OptReplay.Span certDb 47481 47482 :=
  OptReplay.advanceRup certDb 47481 [(37129,99), (1158,75), (13987,512)] (by decide +kernel)
private theorem r47482 : OptReplay.Span certDb 47482 47483 :=
  OptReplay.advanceRup certDb 47482 [(38362,507), (36330,477), (47445,493), (1254,474), (47039,403), (2365,491), (25713,459), (1260,106), (17908,512)] (by decide +kernel)
private theorem r47483 : OptReplay.Span certDb 47483 47484 :=
  OptReplay.advanceRup certDb 47483 [(278,385), (7346,388), (46234,393), (33470,408), (2956,441), (2644,481), (7404,444), (7430,484), (46219,477), (2264,493), (7426,472), (7434,488), (25636,512)] (by decide +kernel)
private theorem r47484 : OptReplay.Span certDb 47484 47485 :=
  OptReplay.advanceRup certDb 47484 [(7376,412), (25788,425), (2574,429), (7390,512)] (by decide +kernel)
private theorem r47485 : OptReplay.Span certDb 47485 47486 :=
  OptReplay.advanceRup certDb 47485 [(47012,213), (30851,237), (43566,173), (45962,512)] (by decide +kernel)
private theorem r47486 : OptReplay.Span certDb 47486 47487 :=
  OptReplay.advanceRup certDb 47486 [(23870,473), (46680,512)] (by decide +kernel)
private theorem r47487 : OptReplay.Span certDb 47487 47488 :=
  OptReplay.advanceRup certDb 47487 [(36330,469), (222,421), (38608,509), (41757,429), (38503,512)] (by decide +kernel)
private theorem r47488 : OptReplay.Span certDb 47488 47489 :=
  OptReplay.advanceRup certDb 47488 [(41431,425), (45706,409), (7390,428), (7376,412), (44143,512)] (by decide +kernel)
private theorem r47489 : OptReplay.Span certDb 47489 47490 :=
  OptReplay.advanceRup certDb 47489 [(7376,408), (35993,429), (21860,425), (7390,512)] (by decide +kernel)
private theorem r47490 : OptReplay.Span certDb 47490 47491 :=
  OptReplay.advanceRup certDb 47490 [(36206,7), (1052,127), (37949,87), (7330,512)] (by decide +kernel)
private theorem r47491 : OptReplay.Span certDb 47491 47492 :=
  OptReplay.advanceRup certDb 47491 [(46090,509), (306,405), (1954,501), (44012,512)] (by decide +kernel)
private theorem r47492 : OptReplay.Span certDb 47492 47493 :=
  OptReplay.advanceRup certDb 47492 [(25396,493), (1904,485), (46127,461), (7568,512)] (by decide +kernel)
private theorem r47493 : OptReplay.Span certDb 47493 47494 :=
  OptReplay.advanceRup certDb 47493 [(35385,437), (85,485), (14045,512)] (by decide +kernel)
private theorem r47494 : OptReplay.Span certDb 47494 47495 :=
  OptReplay.advanceRup certDb 47494 [(32645,466), (18475,475), (19967,403), (7516,346), (7470,274), (4869,512)] (by decide +kernel)
private theorem r47495 : OptReplay.Span certDb 47495 47496 :=
  OptReplay.advanceRup certDb 47495 [(45711,421), (38501,477), (40786,429), (183,485), (262,469), (47491,437), (7554,500), (7426,472), (7390,424), (7400,180), (7562,460), (32579,493), (1956,397), (25775,444), (2427,409), (1006,157), (3013,413), (7376,512)] (by decide +kernel)
private theorem r47496 : OptReplay.Span certDb 47496 47497 :=
  OptReplay.advanceRup certDb 47496 [(19931,417), (2061,497), (33520,481), (7550,512)] (by decide +kernel)
private theorem r47497 : OptReplay.Span certDb 47497 47498 :=
  OptReplay.advanceRup certDb 47497 [(41299,262), (42633,286), (4965,512)] (by decide +kernel)
private theorem r47498 : OptReplay.Span certDb 47498 47499 :=
  OptReplay.advanceRup certDb 47498 [(45822,239), (44934,512)] (by decide +kernel)
private theorem r47499 : OptReplay.Span certDb 47499 47500 :=
  OptReplay.advanceRup certDb 47499 [(40561,401), (35117,441), (7546,408), (19136,497), (33507,512)] (by decide +kernel)
private theorem r47500 : OptReplay.Span certDb 47500 47501 :=
  OptReplay.advanceRup certDb 47500 [(632,303), (3751,263), (44105,512)] (by decide +kernel)
private theorem r47501 : OptReplay.Span certDb 47501 47502 :=
  OptReplay.advanceRup certDb 47501 [(5615,215), (45843,512)] (by decide +kernel)
private theorem r47502 : OptReplay.Span certDb 47502 47503 :=
  OptReplay.advanceRup certDb 47502 [(828,237), (43559,512)] (by decide +kernel)
private theorem r47503 : OptReplay.Span certDb 47503 47504 :=
  OptReplay.advanceRup certDb 47503 [(47012,213), (2123,465), (198,481), (7419,468), (41778,405), (19930,429), (27,509), (7390,424), (7563,492), (3082,441), (28557,485), (7404,188), (7430,228), (5980,512)] (by decide +kernel)
private theorem r47504 : OptReplay.Span certDb 47504 47505 :=
  OptReplay.advanceRup certDb 47504 [(41778,405), (19930,429), (44119,437), (22433,485), (7390,424), (295,433), (2092,481), (7400,180), (7430,228), (902,512)] (by decide +kernel)
private theorem r47505 : OptReplay.Span certDb 47505 47506 :=
  OptReplay.advanceRup certDb 47505 [(42167,173), (47012,213), (47503,409), (7376,412), (47504,469), (7419,464), (24984,449), (47322,433), (276,425), (7390,428), (34779,453), (27574,437), (46999,493), (7408,196), (7400,180), (7434,236), (5875,512)] (by decide +kernel)
private theorem r47506 : OptReplay.Span certDb 47506 47507 :=
  OptReplay.advanceRup certDb 47506 [(117,473), (7539,392), (2127,449), (34670,385), (2132,425), (7390,428), (45800,389), (34779,453), (7346,132), (7408,196), (993,512)] (by decide +kernel)
private theorem r47507 : OptReplay.Span certDb 47507 47508 :=
  OptReplay.advanceRup certDb 47507 [(7408,196), (45805,512)] (by decide +kernel)
private theorem r47508 : OptReplay.Span certDb 47508 47509 :=
  OptReplay.advanceRup certDb 47508 [(42167,173), (47012,213), (7376,412), (29,509), (47506,465), (7419,468), (41778,405), (19930,429), (36330,453), (44119,437), (22433,485), (7390,424), (7563,492), (40406,389), (47507,448), (25788,385), (26812,481), (7346,132), (7430,228), (904,512)] (by decide +kernel)
private theorem r47509 : OptReplay.Span certDb 47509 47510 :=
  OptReplay.advanceRup certDb 47509 [(47012,213), (47505,457), (47508,408), (42328,385), (2130,465), (2099,481), (7346,388), (7419,468), (7430,484), (45717,512)] (by decide +kernel)
private theorem r47510 : OptReplay.Span certDb 47510 47511 :=
  OptReplay.advanceRup certDb 47510 [(21,509), (36692,453), (38350,413), (7376,408), (2427,425), (7390,428), (37457,389), (47492,512)] (by decide +kernel)
private theorem r47511 : OptReplay.Span certDb 47511 47512 :=
  OptReplay.advanceRup certDb 47511 [(33431,54), (45225,110), (44587,512)] (by decide +kernel)
private theorem r47512 : OptReplay.Span certDb 47512 47513 :=
  OptReplay.advanceRup certDb 47512 [(41778,405), (7404,440), (35117,449), (166,425), (7408,452), (7390,428), (2552,413), (1455,509), (38332,512)] (by decide +kernel)
private theorem r47513 : OptReplay.Span certDb 47513 47514 :=
  OptReplay.advanceRup certDb 47513 [(27843,505), (35117,441), (44737,425), (31773,417), (200,385), (42078,393), (7526,512)] (by decide +kernel)
private theorem r47514 : OptReplay.Span certDb 47514 47515 :=
  OptReplay.advanceRup certDb 47514 [(34600,393), (37473,512)] (by decide +kernel)
private theorem r47515 : OptReplay.Span certDb 47515 47516 :=
  OptReplay.advanceRup certDb 47515 [(2395,473), (2401,425), (7426,476), (7390,428), (47514,385), (7346,388), (46743,444), (25292,512)] (by decide +kernel)
private theorem r47516 : OptReplay.Span certDb 47516 47517 :=
  OptReplay.advanceRup certDb 47516 [(32948,245), (33008,237), (37101,157), (43566,173), (7424,252), (45962,164), (5442,189), (5445,181), (5440,197), (43644,204), (47002,140), (43645,512)] (by decide +kernel)
private theorem r47517 : OptReplay.Span certDb 47517 47518 :=
  OptReplay.advanceRup certDb 47517 [(1252,86), (46155,23), (33939,7), (1234,148), (37949,103), (1258,228), (47516,220), (44935,38), (44938,512)] (by decide +kernel)
private theorem r47518 : OptReplay.Span certDb 47518 47519 :=
  OptReplay.advanceRup certDb 47518 [(41334,191), (5586,175), (34017,239), (817,167), (40096,207), (45819,512)] (by decide +kernel)
private theorem r47519 : OptReplay.Span certDb 47519 47520 :=
  OptReplay.advanceRup certDb 47519 [(7511,344), (32241,273), (45808,256), (24790,512)] (by decide +kernel)
private theorem r47520 : OptReplay.Span certDb 47520 47521 :=
  OptReplay.advanceRup certDb 47520 [(3843,311), (3803,351), (41271,304), (7427,344), (36803,512)] (by decide +kernel)
private theorem r47521 : OptReplay.Span certDb 47521 47522 :=
  OptReplay.advanceRup certDb 47521 [(7367,238), (41623,175), (5786,159), (45613,512)] (by decide +kernel)
private theorem r47522 : OptReplay.Span certDb 47522 47523 :=
  OptReplay.advanceRup certDb 47522 [(45822,206), (950,512)] (by decide +kernel)
private theorem r47523 : OptReplay.Span certDb 47523 47524 :=
  OptReplay.advanceRup certDb 47523 [(36803,345), (40842,289), (14050,512)] (by decide +kernel)
private theorem r47524 : OptReplay.Span certDb 47524 47525 :=
  OptReplay.advanceRup certDb 47524 [(46197,500), (93,512)] (by decide +kernel)
private theorem r47525 : OptReplay.Span certDb 47525 47526 :=
  OptReplay.advanceRup certDb 47525 [(35989,209), (47108,512)] (by decide +kernel)
private theorem r47526 : OptReplay.Span certDb 47526 47527 :=
  OptReplay.advanceRup certDb 47526 [(47012,213), (1038,157), (993,197), (47058,229), (7413,204), (37302,220), (5675,245), (6064,181), (7386,164), (45994,173), (8523,253), (7397,512)] (by decide +kernel)
private theorem r47527 : OptReplay.Span certDb 47527 47528 :=
  OptReplay.advanceRup certDb 47527 [(14079,500), (7442,508), (21,512)] (by decide +kernel)
private theorem r47528 : OptReplay.Span certDb 47528 47529 :=
  OptReplay.advanceRup certDb 47528 [(47524,437), (47445,493), (41778,405), (23573,485), (21,501), (41768,397), (7542,512)] (by decide +kernel)
private theorem r47529 : OptReplay.Span certDb 47529 47530 :=
  OptReplay.advanceRup certDb 47529 [(911,225), (967,201), (39802,233), (6138,193), (7410,512)] (by decide +kernel)
private theorem r47530 : OptReplay.Span certDb 47530 47531 :=
  OptReplay.advanceRup certDb 47530 [(44870,71), (37018,111), (43549,512)] (by decide +kernel)
private theorem r47531 : OptReplay.Span certDb 47531 47532 :=
  OptReplay.advanceRup certDb 47531 [(8886,54), (25129,15), (6526,95), (16465,512)] (by decide +kernel)
private theorem r47532 : OptReplay.Span certDb 47532 47533 :=
  OptReplay.advanceRup certDb 47532 [(658,257), (32084,329), (41299,262), (47109,512)] (by decide +kernel)
private theorem r47533 : OptReplay.Span certDb 47533 47534 :=
  OptReplay.advanceRup certDb 47533 [(553,287), (47109,263), (41299,256), (38837,367), (582,353), (34562,313), (37258,166), (14068,230), (7405,190), (5785,512)] (by decide +kernel)
private theorem r47534 : OptReplay.Span certDb 47534 47535 :=
  OptReplay.advanceRup certDb 47534 [(40801,280), (47532,337), (47533,328), (29419,257), (44960,273), (33575,313), (41299,262), (7405,190), (4559,279), (45830,512)] (by decide +kernel)
private theorem r47535 : OptReplay.Span certDb 47535 47536 :=
  OptReplay.advanceRup certDb 47535 [(47487,477), (45804,397), (24329,512)] (by decide +kernel)
private theorem r47536 : OptReplay.Span certDb 47536 47537 :=
  OptReplay.advanceRup certDb 47536 [(47488,473), (32086,409), (45730,425), (7376,412), (7390,428), (44143,512)] (by decide +kernel)
private theorem r47537 : OptReplay.Span certDb 47537 47538 :=
  OptReplay.advanceRup certDb 47537 [(7434,488), (47499,432), (2455,393), (47536,389), (32086,409), (34023,425), (34728,505), (7533,404), (7376,412), (14062,444), (326,512)] (by decide +kernel)
private theorem r47538 : OptReplay.Span certDb 47538 47539 :=
  OptReplay.advanceRup certDb 47538 [(957,205), (40582,512)] (by decide +kernel)
private theorem r47539 : OptReplay.Span certDb 47539 47540 :=
  OptReplay.advanceRup certDb 47539 [(1255,222), (1264,246), (820,143), (36328,239), (819,167), (33863,207), (41292,174), (1249,78), (22842,14), (44752,512)] (by decide +kernel)
private theorem r47540 : OptReplay.Span certDb 47540 47541 :=
  OptReplay.advanceRup certDb 47540 [(1152,95), (1193,71), (47539,118), (38981,127), (1090,15), (39826,46), (38804,103), (1217,7), (23558,31), (7273,512)] (by decide +kernel)
private theorem r47541 : OptReplay.Span certDb 47541 47542 :=
  OptReplay.advanceRup certDb 47541 [(34711,421), (7554,500), (46127,388), (40786,429), (45723,451), (3013,413), (1405,509), (1953,397), (142,493), (36061,405), (221,477), (1242,426), (27415,467), (1251,82), (21381,402), (40493,75), (38386,459), (21394,50), (43107,91), (42993,123), (45750,11), (23392,512)] (by decide +kernel)
private theorem r47542 : OptReplay.Span certDb 47542 47543 :=
  OptReplay.advanceRup certDb 47542 [(1254,474), (42777,19), (34818,411), (38742,26), (8880,10), (34942,512)] (by decide +kernel)
private theorem r47543 : OptReplay.Span certDb 47543 47544 :=
  OptReplay.advanceRup certDb 47543 [(7534,388), (45723,451), (27415,467), (1251,82), (21381,402), (25944,115), (38386,459), (47542,90), (46254,27), (18161,474), (1236,410), (34818,512)] (by decide +kernel)
private theorem r47544 : OptReplay.Span certDb 47544 47545 :=
  OptReplay.advanceRup certDb 47544 [(1217,7), (34845,103), (7273,512)] (by decide +kernel)
private theorem r47545 : OptReplay.Span certDb 47545 47546 :=
  OptReplay.advanceRup certDb 47545 [(24629,339), (690,259), (23548,306), (37865,379), (31147,512)] (by decide +kernel)
private theorem r47546 : OptReplay.Span certDb 47546 47547 :=
  OptReplay.advanceRup certDb 47546 [(38128,339), (32353,512)] (by decide +kernel)
private theorem r47547 : OptReplay.Span certDb 47547 47548 :=
  OptReplay.advanceRup certDb 47547 [(6399,99), (23651,107), (34573,512)] (by decide +kernel)
private theorem r47548 : OptReplay.Span certDb 47548 47549 :=
  OptReplay.advanceRup certDb 47548 [(46560,95), (34859,512)] (by decide +kernel)
private theorem r47549 : OptReplay.Span certDb 47549 47550 :=
  OptReplay.advanceRup certDb 47549 [(1249,206), (1264,246), (33824,236), (46163,231), (43577,191), (40725,215), (45015,188), (46162,158), (33863,223), (5849,221), (45411,255), (16486,512)] (by decide +kernel)
private theorem r47550 : OptReplay.Span certDb 47550 47551 :=
  OptReplay.advanceRup certDb 47550 [(47538,197), (5643,237), (7413,512)] (by decide +kernel)
private theorem r47551 : OptReplay.Span certDb 47551 47552 :=
  OptReplay.advanceRup certDb 47551 [(1249,206), (33074,212), (44189,253), (47549,244), (33408,229), (47550,189), (1246,190), (45015,247), (33090,159), (33276,512)] (by decide +kernel)
private theorem r47552 : OptReplay.Span certDb 47552 47553 :=
  OptReplay.advanceRup certDb 47552 [(42698,142), (42688,512)] (by decide +kernel)
private theorem r47553 : OptReplay.Span certDb 47553 47554 :=
  OptReplay.advanceRup certDb 47553 [(42700,223), (47552,512)] (by decide +kernel)
private theorem r47554 : OptReplay.Span certDb 47554 47555 :=
  OptReplay.advanceRup certDb 47554 [(1261,236), (33832,246), (42325,512)] (by decide +kernel)
private theorem r47555 : OptReplay.Span certDb 47555 47556 :=
  OptReplay.advanceRup certDb 47555 [(47551,204), (47553,239), (1261,236), (47554,245), (34610,189), (868,197), (1264,246), (44692,512)] (by decide +kernel)
private theorem r47556 : OptReplay.Span certDb 47556 47557 :=
  OptReplay.advanceRup certDb 47556 [(7300,94), (46560,15), (47555,110), (46165,207), (46502,255), (33411,213), (1252,214), (44934,159), (41279,230), (1237,156), (40023,512)] (by decide +kernel)
private theorem r47557 : OptReplay.Span certDb 47557 47558 :=
  OptReplay.advanceRup certDb 47557 [(5685,213), (5697,165), (5400,253), (1240,166), (37374,512)] (by decide +kernel)
private theorem r47558 : OptReplay.Span certDb 47558 47559 :=
  OptReplay.advanceRup certDb 47558 [(28561,359), (19516,318), (20477,287), (23667,327), (7459,382), (7458,342), (34628,512)] (by decide +kernel)
private theorem r47559 : OptReplay.Span certDb 47559 47560 :=
  OptReplay.advanceRup certDb 47559 [(37808,67), (38655,99), (38690,35), (32039,58), (34404,512)] (by decide +kernel)
private theorem r47560 : OptReplay.Span certDb 47560 47561 :=
  OptReplay.advanceRup certDb 47560 [(23551,51), (23669,74), (34689,27), (36817,99), (6590,35), (38959,512)] (by decide +kernel)
private theorem r47561 : OptReplay.Span certDb 47561 47562 :=
  OptReplay.advanceRup certDb 47561 [(41375,123), (26022,83), (7269,66), (31862,27), (6617,99), (7270,512)] (by decide +kernel)
private theorem r47562 : OptReplay.Span certDb 47562 47563 :=
  OptReplay.advanceRup certDb 47562 [(7281,110), (41949,512)] (by decide +kernel)
private theorem r47563 : OptReplay.Span certDb 47563 47564 :=
  OptReplay.advanceRup certDb 47563 [(32084,337), (47398,465), (7510,512)] (by decide +kernel)
private theorem r47564 : OptReplay.Span certDb 47564 47565 :=
  OptReplay.advanceRup certDb 47564 [(40183,429), (42718,512)] (by decide +kernel)
private theorem r47565 : OptReplay.Span certDb 47565 47566 :=
  OptReplay.advanceRup certDb 47565 [(1019,157), (43566,229), (44743,253), (7355,512)] (by decide +kernel)
private theorem r47566 : OptReplay.Span certDb 47566 47567 :=
  OptReplay.advanceRup certDb 47566 [(1025,165), (981,205), (1004,189), (44743,253), (7387,196), (42107,157), (5986,229), (40354,512)] (by decide +kernel)
private theorem r47567 : OptReplay.Span certDb 47567 47568 :=
  OptReplay.advanceRup certDb 47567 [(5463,165), (5419,237), (5460,189), (44828,197), (7387,512)] (by decide +kernel)
private theorem r47568 : OptReplay.Span certDb 47568 47569 :=
  OptReplay.advanceRup certDb 47568 [(830,229), (5699,197), (7413,512)] (by decide +kernel)
private theorem r47569 : OptReplay.Span certDb 47569 47570 :=
  OptReplay.advanceRup certDb 47569 [(997,145), (7361,240), (14016,216), (21815,512)] (by decide +kernel)
private theorem r47570 : OptReplay.Span certDb 47570 47571 :=
  OptReplay.advanceRup certDb 47570 [(935,141), (5857,173), (5853,205), (14022,244), (832,213), (837,181), (7396,512)] (by decide +kernel)
private theorem r47571 : OptReplay.Span certDb 47571 47572 :=
  OptReplay.advanceRup certDb 47571 [(44148,389), (45575,428), (24192,445), (46861,452), (35993,412), (1529,512)] (by decide +kernel)
private theorem r47572 : OptReplay.Span certDb 47572 47573 :=
  OptReplay.advanceRup certDb 47572 [(19,501), (38485,83), (27307,59), (27222,75), (46586,493), (1245,444), (1248,460), (20104,477), (19818,468), (44827,512)] (by decide +kernel)
private theorem r47573 : OptReplay.Span certDb 47573 47574 :=
  OptReplay.advanceRup certDb 47573 [(1257,484), (19,501), (25,413), (1263,114), (47572,91), (37556,461), (1254,476), (1248,74), (35908,421), (20469,428), (1190,51), (6666,35), (18415,436), (41592,512)] (by decide +kernel)
private theorem r47574 : OptReplay.Span certDb 47574 47575 :=
  OptReplay.advanceRup certDb 47574 [(41855,11), (32611,19), (1254,476), (27854,59), (41578,445), (1245,512)] (by decide +kernel)
private theorem r47575 : OptReplay.Span certDb 47575 47576 :=
  OptReplay.advanceRup certDb 47575 [(47573,98), (1138,75), (18505,107), (38657,83), (41855,11), (37271,42), (38658,35), (47574,90), (43593,18), (27307,59), (6919,67), (23782,115), (1245,444), (1263,500), (44656,493), (1405,453), (8900,512)] (by decide +kernel)
private theorem r47576 : OptReplay.Span certDb 47576 47577 :=
  OptReplay.advanceRup certDb 47576 [(1138,75), (18505,107), (37271,42), (38657,83), (41855,11), (43593,18), (27307,59), (6919,67), (23782,115), (1245,444), (41425,501), (1263,512)] (by decide +kernel)
private theorem r47577 : OptReplay.Span certDb 47577 47578 :=
  OptReplay.advanceRup certDb 47577 [(100,499), (44179,123), (1138,75), (38657,83), (1248,460), (31519,468), (47576,91), (7329,114), (1254,476), (19898,493), (40345,512)] (by decide +kernel)
private theorem r47578 : OptReplay.Span certDb 47578 47579 :=
  OptReplay.advanceRup certDb 47578 [(44165,483), (34512,490), (19967,459), (45655,410), (100,499), (47575,509), (47577,99), (1257,484), (44179,123), (37556,461), (1254,476), (1248,74), (45785,114), (1192,11), (1190,51), (6666,35), (34689,107), (41993,83), (22634,501), (20170,405), (31519,468), (28557,493), (43724,437), (24535,421), (18415,512)] (by decide +kernel)
private theorem r47579 : OptReplay.Span certDb 47579 47580 :=
  OptReplay.advanceRup certDb 47579 [(27307,59), (20120,66), (25633,35), (23565,19), (27222,75), (7043,51), (6800,107), (20281,461), (1248,512)] (by decide +kernel)
private theorem r47580 : OptReplay.Span certDb 47580 47581 :=
  OptReplay.advanceRup certDb 47580 [(19967,459), (45717,389), (47579,115), (1263,500), (45785,75), (46127,461), (1248,512)] (by decide +kernel)
private theorem r47581 : OptReplay.Span certDb 47581 47582 :=
  OptReplay.advanceRup certDb 47581 [(45655,410), (45527,395), (34512,490), (27415,427), (27317,451), (19967,459), (44165,483), (100,499), (44179,123), (47575,509), (47577,99), (1257,484), (47578,90), (27307,59), (1245,444), (47580,469), (31974,82), (46254,43), (17127,429), (1242,512)] (by decide +kernel)
private theorem r47582 : OptReplay.Span certDb 47582 47583 :=
  OptReplay.advanceRup certDb 47582 [(27307,59), (27222,115), (25623,512)] (by decide +kernel)
private theorem r47583 : OptReplay.Span certDb 47583 47584 :=
  OptReplay.advanceRup certDb 47583 [(36449,253), (7442,248), (812,153), (7376,156), (929,205), (47084,181), (7415,200), (7400,176), (46813,512)] (by decide +kernel)
private theorem r47584 : OptReplay.Span certDb 47584 47585 :=
  OptReplay.advanceRup certDb 47584 [(812,153), (7376,156), (46831,193), (46813,177), (47470,137), (7400,180), (40610,173), (5654,245), (40734,197), (1006,189), (7424,212), (7438,240), (7387,164), (8615,133), (44680,161), (14002,512)] (by decide +kernel)
private theorem r47585 : OptReplay.Span certDb 47585 47586 :=
  OptReplay.advanceRup certDb 47585 [(47583,221), (7442,248), (812,153), (811,169), (7376,156), (47584,201), (46925,241), (7415,204), (7438,244), (5647,512)] (by decide +kernel)
private theorem r47586 : OptReplay.Span certDb 47586 47587 :=
  OptReplay.advanceRup certDb 47586 [(7434,236), (47583,221), (47585,252), (777,245), (43682,197), (782,189), (7438,240), (7387,164), (45355,193), (5425,181), (7400,176), (39041,249), (849,209), (14075,512)] (by decide +kernel)
private theorem r47587 : OptReplay.Span certDb 47587 47588 :=
  OptReplay.advanceRup certDb 47587 [(7438,240), (795,249), (33729,209), (14075,512)] (by decide +kernel)
private theorem r47588 : OptReplay.Span certDb 47588 47589 :=
  OptReplay.advanceRup certDb 47588 [(47583,221), (47587,244), (777,253), (7442,248), (41895,201), (812,153), (7415,204), (7376,156), (5647,512)] (by decide +kernel)
private theorem r47589 : OptReplay.Span certDb 47589 47590 :=
  OptReplay.advanceRup certDb 47589 [(47069,149), (36449,221), (794,157), (790,213), (782,189), (43666,204), (7374,180), (5421,512)] (by decide +kernel)
private theorem r47590 : OptReplay.Span certDb 47590 47591 :=
  OptReplay.advanceRup certDb 47590 [(47065,197), (5640,221), (35021,512)] (by decide +kernel)
private theorem r47591 : OptReplay.Span certDb 47591 47592 :=
  OptReplay.advanceRup certDb 47591 [(47590,245), (35052,205), (1039,141), (905,229), (1038,149), (794,253), (7424,212), (35025,181), (964,173), (35370,95), (41773,189), (1255,222), (39824,47), (39830,126), (1243,174), (39832,15), (22842,118), (1046,103), (1258,230), (22850,191), (1246,62), (47540,39), (42064,23), (39833,246), (1234,150), (35935,512)] (by decide +kernel)
private theorem r47592 : OptReplay.Span certDb 47592 47593 :=
  OptReplay.advanceRup certDb 47592 [(35052,205), (47591,220), (47084,181), (35016,173), (35042,512)] (by decide +kernel)
private theorem r47593 : OptReplay.Span certDb 47593 47594 :=
  OptReplay.advanceRup certDb 47593 [(1038,149), (1039,141), (47592,237), (7365,244), (929,205), (5682,181), (35016,173), (35042,512)] (by decide +kernel)
private theorem r47594 : OptReplay.Span certDb 47594 47595 :=
  OptReplay.advanceRup certDb 47594 [(1047,95), (45662,87), (35939,215), (1252,512)] (by decide +kernel)
private theorem r47595 : OptReplay.Span certDb 47595 47596 :=
  OptReplay.advanceRup certDb 47595 [(36749,110), (6481,512)] (by decide +kernel)
private theorem r47596 : OptReplay.Span certDb 47596 47597 :=
  OptReplay.advanceRup certDb 47596 [(35937,46), (35939,215), (1252,86), (47595,512)] (by decide +kernel)
private theorem r47597 : OptReplay.Span certDb 47597 47598 :=
  OptReplay.advanceRup certDb 47597 [(47593,221), (47592,237), (1039,141), (794,253), (1038,149), (7365,244), (5685,213), (5705,165), (45807,197), (7387,188), (6172,173), (45539,247), (47594,127), (47596,94), (34619,87), (35058,63), (44198,54), (33967,239), (23457,79), (1088,39), (47557,512)] (by decide +kernel)
private theorem r47598 : OptReplay.Span certDb 47598 47599 :=
  OptReplay.advanceRup certDb 47598 [(1038,149), (1039,141), (47592,237), (7365,244), (47597,14), (1080,111), (1090,39), (22384,87), (34460,512)] (by decide +kernel)
private theorem r47599 : OptReplay.Span certDb 47599 47600 :=
  OptReplay.advanceRup certDb 47599 [(47593,221), (47592,237), (1039,141), (794,253), (1038,149), (7365,244), (5685,213), (5705,165), (45807,197), (7387,188), (6172,173), (45539,247), (47598,102), (1046,127), (1081,55), (44557,111), (1261,238), (33967,86), (42061,207), (5796,215), (37002,79), (47595,47), (41098,512)] (by decide +kernel)
private theorem r47600 : OptReplay.Span certDb 47600 47601 :=
  OptReplay.advanceRup certDb 47600 [(47593,221), (47592,237), (1039,141), (794,253), (1038,149), (7365,244), (5685,213), (5705,165), (45807,197), (7387,188), (6172,173), (45539,247), (905,229), (47599,231), (1258,102), (41267,166), (44557,111), (5806,239), (1261,512)] (by decide +kernel)
private theorem r47601 : OptReplay.Span certDb 47601 47602 :=
  OptReplay.advanceRup certDb 47601 [(1038,149), (1039,141), (47592,237), (7365,244), (5705,165), (47593,221), (45807,197), (7387,188), (905,229), (47600,151), (1234,22), (39232,207), (1089,55), (1087,87), (1079,111), (44198,102), (1261,238), (40326,190), (37182,512)] (by decide +kernel)
private theorem r47602 : OptReplay.Span certDb 47602 47603 :=
  OptReplay.advanceRup certDb 47602 [(1038,149), (1039,141), (47592,237), (7365,244), (5705,165), (47593,221), (45807,197), (7387,188), (6172,173), (5685,213), (794,253), (45539,247), (47601,223), (1255,94), (34619,87), (1047,127), (35264,512)] (by decide +kernel)
private theorem r47603 : OptReplay.Span certDb 47603 47604 :=
  OptReplay.advanceRup certDb 47603 [(24881,279), (3750,303), (19279,327), (13944,512)] (by decide +kernel)
private theorem r47604 : OptReplay.Span certDb 47604 47605 :=
  OptReplay.advanceRup certDb 47604 [(631,263), (46590,335), (28567,279), (584,351), (7416,328), (7370,272), (7427,344), (4915,512)] (by decide +kernel)
private theorem r47605 : OptReplay.Span certDb 47605 47606 :=
  OptReplay.advanceRup certDb 47605 [(45662,127), (46560,15), (35467,23), (6711,47), (1234,150), (1243,174), (42493,191), (21804,239), (8889,512)] (by decide +kernel)
private theorem r47606 : OptReplay.Span certDb 47606 47607 :=
  OptReplay.advanceRup certDb 47606 [(36057,150), (21804,512)] (by decide +kernel)
private theorem r47607 : OptReplay.Span certDb 47607 47608 :=
  OptReplay.advanceRup certDb 47607 [(510,303), (45904,383), (13979,512)] (by decide +kernel)
private theorem r47608 : OptReplay.Span certDb 47608 47609 :=
  OptReplay.advanceRup certDb 47608 [(1261,238), (33472,207), (5785,231), (8901,512)] (by decide +kernel)
private theorem r47609 : OptReplay.Span certDb 47609 47610 :=
  OptReplay.advanceRup certDb 47609 [(34562,321), (445,377), (661,337), (4925,345), (5283,273), (23901,281), (7524,378), (7511,368), (7516,346), (7470,274), (18545,305), (3568,267), (21379,306), (41786,512)] (by decide +kernel)
private theorem r47610 : OptReplay.Span certDb 47610 47611 :=
  OptReplay.advanceRup certDb 47610 [(19513,290), (733,512)] (by decide +kernel)
private theorem r47611 : OptReplay.Span certDb 47611 47612 :=
  OptReplay.advanceRup certDb 47611 [(38608,453), (34305,493), (8900,512)] (by decide +kernel)
private theorem r47612 : OptReplay.Span certDb 47612 47613 :=
  OptReplay.advanceRup certDb 47612 [(1254,476), (22634,501), (46308,490), (100,499), (2340,483), (19967,459), (37893,445), (47561,2), (37808,67), (47611,509), (8903,468), (41778,405), (19930,429), (7563,492), (28557,485), (37622,512)] (by decide +kernel)
private theorem r47613 : OptReplay.Span certDb 47613 47614 :=
  OptReplay.advanceRup certDb 47613 [(7279,114), (46308,490), (156,443), (47581,27), (7280,74), (47612,59), (7307,42), (7287,50), (1189,512)] (by decide +kernel)
private theorem r47614 : OptReplay.Span certDb 47614 47615 :=
  OptReplay.advanceRup certDb 47614 [(7279,114), (22634,501), (46308,490), (156,443), (47581,27), (2340,483), (27415,427), (47613,90), (43593,99), (25633,35), (7270,2), (1257,484), (27824,74), (44648,43), (27222,58), (44650,51), (1242,428), (45408,420), (33874,512)] (by decide +kernel)
private theorem r47615 : OptReplay.Span certDb 47615 47616 :=
  OptReplay.advanceRup certDb 47615 [(46308,490), (156,443), (47581,27), (46595,395), (19967,459), (7541,410), (27415,427), (21380,418), (2340,483), (7279,114), (22634,501), (47614,122), (1061,99), (27817,91), (23552,51), (41795,35), (47093,67), (1257,484), (1254,476), (7280,74), (7287,58), (47611,509), (41473,43), (1242,428), (35786,445), (21565,461), (37552,493), (46616,469), (18523,452), (44768,512)] (by decide +kernel)
private theorem r47616 : OptReplay.Span certDb 47616 47617 :=
  OptReplay.advanceRup certDb 47616 [(1254,476), (46308,490), (156,443), (47581,27), (46595,395), (19967,459), (7541,410), (27415,427), (47615,18), (7280,74), (45785,114), (32744,43), (22634,501), (38776,58), (31447,35), (1242,428), (7268,2), (45396,512)] (by decide +kernel)
private theorem r47617 : OptReplay.Span certDb 47617 47618 :=
  OptReplay.advanceRup certDb 47617 [(27415,427), (46595,395), (21380,418), (46308,490), (1105,115), (25150,59), (41883,512)] (by decide +kernel)
private theorem r47618 : OptReplay.Span certDb 47618 47619 :=
  OptReplay.advanceRup certDb 47618 [(27857,35), (31443,50), (21536,512)] (by decide +kernel)
private theorem r47619 : OptReplay.Span certDb 47619 47620 :=
  OptReplay.advanceRup certDb 47619 [(27415,427), (1242,428), (1254,476), (24511,404), (46308,490), (100,499), (1263,114), (2340,483), (27426,83), (34501,2), (46585,74), (47618,11), (47616,106), (26333,123), (6590,35), (35078,51), (20169,512)] (by decide +kernel)
private theorem r47620 : OptReplay.Span certDb 47620 47621 :=
  OptReplay.advanceRup certDb 47620 [(27415,427), (1242,428), (1254,476), (46595,395), (19967,459), (7541,410), (46308,490), (156,443), (1061,123), (6617,67), (26751,19), (36817,107), (37350,74), (47612,82), (25112,512)] (by decide +kernel)
private theorem r47621 : OptReplay.Span certDb 47621 47622 :=
  OptReplay.advanceRup certDb 47621 [(46308,490), (100,499), (2340,483), (1263,114), (47620,99), (1257,484), (47619,512)] (by decide +kernel)
private theorem r47622 : OptReplay.Span certDb 47622 47623 :=
  OptReplay.advanceRup certDb 47622 [(1254,476), (46595,395), (19967,459), (7541,410), (27415,427), (1242,428), (47621,500), (26533,461), (22634,115), (1248,74), (45785,512)] (by decide +kernel)
private theorem r47623 : OptReplay.Span certDb 47623 47624 :=
  OptReplay.advanceRup certDb 47623 [(47622,42), (1206,51), (1124,107), (1074,123), (1254,476), (46308,490), (156,443), (47581,27), (46595,395), (19967,459), (7541,410), (100,499), (27224,469), (20,509), (22634,115), (8903,82), (45785,75), (42777,19), (31686,67), (38952,35), (42091,512)] (by decide +kernel)
private theorem r47624 : OptReplay.Span certDb 47624 47625 :=
  OptReplay.advanceRup certDb 47624 [(46308,490), (156,443), (47581,27), (46595,395), (19967,459), (7541,410), (100,499), (47622,42), (1074,123), (1124,107), (1206,51), (47623,501), (1263,114), (33452,74), (27424,99), (36790,35), (1191,11), (26010,83), (47616,512)] (by decide +kernel)
private theorem r47625 : OptReplay.Span certDb 47625 47626 :=
  OptReplay.advanceRup certDb 47625 [(1254,476), (46308,490), (156,443), (47624,59), (1245,444), (25132,421), (47581,27), (100,499), (19967,459), (1263,114), (20104,461), (22347,11), (36966,83), (1248,74), (47616,106), (23658,512)] (by decide +kernel)
private theorem r47626 : OptReplay.Span certDb 47626 47627 :=
  OptReplay.advanceRup certDb 47626 [(1254,476), (1245,444), (224,413), (41578,509), (24218,34), (27224,469), (22634,115), (25090,19), (47021,512)] (by decide +kernel)
private theorem r47627 : OptReplay.Span certDb 47627 47628 :=
  OptReplay.advanceRup certDb 47627 [(46308,490), (156,443), (47581,27), (100,499), (2340,483), (19967,459), (46595,395), (27415,427), (1254,476), (47624,59), (1245,444), (26517,405), (47626,501), (24511,429), (47625,43), (1242,512)] (by decide +kernel)
private theorem r47628 : OptReplay.Span certDb 47628 47629 :=
  OptReplay.advanceRup certDb 47628 [(27222,115), (45785,512)] (by decide +kernel)
private theorem r47629 : OptReplay.Span certDb 47629 47630 :=
  OptReplay.advanceRup certDb 47629 [(1242,428), (41984,512)] (by decide +kernel)
private theorem r47630 : OptReplay.Span certDb 47630 47631 :=
  OptReplay.advanceRup certDb 47630 [(46308,490), (156,443), (1245,444), (19967,459), (46595,395), (7541,410), (47627,90), (47628,75), (1248,460), (46127,388), (45496,421), (27415,427), (2340,483), (47629,42), (25396,493), (321,437), (32,509), (260,469), (40786,453), (44143,413), (18152,123), (18163,512)] (by decide +kernel)
private theorem r47631 : OptReplay.Span certDb 47631 47632 :=
  OptReplay.advanceRup certDb 47631 [(41374,103), (37786,79), (13985,512)] (by decide +kernel)
private theorem r47632 : OptReplay.Span certDb 47632 47633 :=
  OptReplay.advanceRup certDb 47632 [(46560,15), (7281,22), (7339,366), (3759,319), (3765,263), (7315,62), (7267,6), (7006,512)] (by decide +kernel)
private theorem r47633 : OptReplay.Span certDb 47633 47634 :=
  OptReplay.advanceRup certDb 47633 [(1090,15), (1045,127), (44452,7), (34823,31), (18587,512)] (by decide +kernel)
private theorem r47634 : OptReplay.Span certDb 47634 47635 :=
  OptReplay.advanceRup certDb 47634 [(7339,366), (23438,270), (45732,383), (23538,512)] (by decide +kernel)
private theorem r47635 : OptReplay.Span certDb 47635 47636 :=
  OptReplay.advanceRup certDb 47635 [(739,271), (3765,375), (4229,335), (13950,22), (7324,78), (40102,512)] (by decide +kernel)
private theorem r47636 : OptReplay.Span certDb 47636 47637 :=
  OptReplay.advanceRup certDb 47636 [(18587,126), (42570,512)] (by decide +kernel)
private theorem r47637 : OptReplay.Span certDb 47637 47638 :=
  OptReplay.advanceRup certDb 47637 [(1047,127), (36599,78), (22562,512)] (by decide +kernel)
private theorem r47638 : OptReplay.Span certDb 47638 47639 :=
  OptReplay.advanceRup certDb 47638 [(40102,23), (1148,31), (6473,111), (24027,103), (7291,286), (7339,366), (47634,327), (47635,263), (13940,382), (40809,271), (3231,375), (13950,512)] (by decide +kernel)
private theorem r47639 : OptReplay.Span certDb 47639 47640 :=
  OptReplay.advanceRup certDb 47639 [(34619,87), (47638,79), (23559,63), (7324,334), (7315,318), (4226,367), (28617,327), (5090,287), (7339,110), (25996,31), (7291,512)] (by decide +kernel)
private theorem r47640 : OptReplay.Span certDb 47640 47641 :=
  OptReplay.advanceRup certDb 47640 [(23575,493), (17708,453), (8900,512)] (by decide +kernel)
private theorem r47641 : OptReplay.Span certDb 47641 47642 :=
  OptReplay.advanceRup certDb 47641 [(36206,94), (38304,512)] (by decide +kernel)
private theorem r47642 : OptReplay.Span certDb 47642 47643 :=
  OptReplay.advanceRup certDb 47642 [(971,169), (804,249), (6075,185), (7393,512)] (by decide +kernel)
private theorem r47643 : OptReplay.Span certDb 47643 47644 :=
  OptReplay.advanceRup certDb 47643 [(1260,106), (40574,411), (1126,11), (22665,115), (1236,26), (35313,91), (18505,99), (44369,19), (37851,512)] (by decide +kernel)
private theorem r47644 : OptReplay.Span certDb 47644 47645 :=
  OptReplay.advanceRup certDb 47644 [(1953,397), (47052,59), (142,493), (1902,485), (1952,437), (1405,509), (45496,421), (7562,460), (47040,413), (47541,42), (47543,427), (47643,490), (25190,475), (99,499), (22634,115), (1254,90), (19851,51), (35316,35), (7297,98), (18151,26), (24553,512)] (by decide +kernel)
private theorem r47645 : OptReplay.Span certDb 47645 47646 :=
  OptReplay.advanceRup certDb 47645 [(1953,397), (142,493), (1902,485), (1952,437), (1248,458), (37765,475), (40492,51), (24205,419), (37769,512)] (by decide +kernel)
private theorem r47646 : OptReplay.Span certDb 47646 47647 :=
  OptReplay.advanceRup certDb 47646 [(28486,451), (1120,107), (1260,490), (148,459), (31642,122), (42081,34), (47162,512)] (by decide +kernel)
private theorem r47647 : OptReplay.Span certDb 47647 47648 :=
  OptReplay.advanceRup certDb 47647 [(162,489), (295,433), (34736,393), (1622,497), (7538,512)] (by decide +kernel)
private theorem r47648 : OptReplay.Span certDb 47648 47649 :=
  OptReplay.advanceRup certDb 47648 [(7538,488), (41407,449), (1650,465), (34995,385), (7527,512)] (by decide +kernel)
private theorem r47649 : OptReplay.Span certDb 47649 47650 :=
  OptReplay.advanceRup certDb 47649 [(275,433), (40698,512)] (by decide +kernel)
private theorem r47650 : OptReplay.Span certDb 47650 47651 :=
  OptReplay.advanceRup certDb 47650 [(31173,392), (7527,448), (3076,512)] (by decide +kernel)
private theorem r47651 : OptReplay.Span certDb 47651 47652 :=
  OptReplay.advanceRup certDb 47651 [(47649,465), (27460,385), (47650,512)] (by decide +kernel)
private theorem r47652 : OptReplay.Span certDb 47652 47653 :=
  OptReplay.advanceRup certDb 47652 [(543,361), (443,377), (7503,320), (7449,256), (34562,512)] (by decide +kernel)
private theorem r47653 : OptReplay.Span certDb 47653 47654 :=
  OptReplay.advanceRup certDb 47653 [(36020,343), (391,303), (7496,334), (7312,54), (44667,512)] (by decide +kernel)
private theorem r47654 : OptReplay.Span certDb 47654 47655 :=
  OptReplay.advanceRup certDb 47654 [(1074,43), (1070,91), (41855,11), (26751,19), (1061,115), (34482,512)] (by decide +kernel)
private theorem r47655 : OptReplay.Span certDb 47655 47656 :=
  OptReplay.advanceRup certDb 47655 [(24480,259), (3542,299), (565,323), (45525,339), (36523,315), (7450,266), (19513,512)] (by decide +kernel)
private theorem r47656 : OptReplay.Span certDb 47656 47657 :=
  OptReplay.advanceRup certDb 47656 [(38837,367), (7459,382), (7507,334), (3286,512)] (by decide +kernel)
private theorem r47657 : OptReplay.Span certDb 47657 47658 :=
  OptReplay.advanceRup certDb 47657 [(21378,256), (14086,288), (737,512)] (by decide +kernel)
private theorem r47658 : OptReplay.Span certDb 47658 47659 :=
  OptReplay.advanceRup certDb 47658 [(58,505), (2440,409), (27885,481), (7528,512)] (by decide +kernel)
private theorem r47659 : OptReplay.Span certDb 47659 47660 :=
  OptReplay.advanceRup certDb 47659 [(418,283), (412,371), (3534,347), (31815,274), (24119,512)] (by decide +kernel)
private theorem r47660 : OptReplay.Span certDb 47660 47661 :=
  OptReplay.advanceRup certDb 47660 [(7516,344), (37931,427), (45740,281), (7488,296), (7476,410), (32516,329), (39996,369), (7508,458), (7522,498), (2046,512)] (by decide +kernel)
private theorem r47661 : OptReplay.Span certDb 47661 47662 :=
  OptReplay.advanceRup certDb 47661 [(720,287), (32333,512)] (by decide +kernel)
private theorem r47662 : OptReplay.Span certDb 47662 47663 :=
  OptReplay.advanceRup certDb 47662 [(1114,63), (44284,71), (16596,512)] (by decide +kernel)
private theorem r47663 : OptReplay.Span certDb 47663 47664 :=
  OptReplay.advanceRup certDb 47663 [(42552,94), (7006,63), (34843,39), (1225,31), (40003,127), (24538,15), (45746,71), (46573,55), (38509,119), (38488,111), (47555,512)] (by decide +kernel)
private theorem r47664 : OptReplay.Span certDb 47664 47665 :=
  OptReplay.advanceRup certDb 47664 [(45691,327), (3232,263), (34628,343), (7458,512)] (by decide +kernel)
private theorem r47665 : OptReplay.Span certDb 47665 47666 :=
  OptReplay.advanceRup certDb 47665 [(47664,375), (38541,334), (3257,367), (34753,512)] (by decide +kernel)
private theorem r47666 : OptReplay.Span certDb 47666 47667 :=
  OptReplay.advanceRup certDb 47666 [(22389,507), (21382,482), (2617,443), (41778,405), (27853,428), (23226,397), (24511,477), (8880,512)] (by decide +kernel)
private theorem r47667 : OptReplay.Span certDb 47667 47668 :=
  OptReplay.advanceRup certDb 47667 [(27,477), (26104,420), (33885,397), (8880,512)] (by decide +kernel)
private theorem r47668 : OptReplay.Span certDb 47668 47669 :=
  OptReplay.advanceRup certDb 47668 [(1236,412), (47667,509), (22389,507), (21382,482), (45649,451), (35166,467), (21385,426), (2336,491), (47666,512)] (by decide +kernel)
private theorem r47669 : OptReplay.Span certDb 47669 47670 :=
  OptReplay.advanceRup certDb 47669 [(45649,451), (27415,427), (19984,499), (34747,475), (28552,394), (19967,403), (37576,418), (2930,512)] (by decide +kernel)
private theorem r47670 : OptReplay.Span certDb 47670 47671 :=
  OptReplay.advanceRup certDb 47670 [(41778,405), (1254,476), (45696,418), (19930,429), (21629,512)] (by decide +kernel)
private theorem r47671 : OptReplay.Span certDb 47671 47672 :=
  OptReplay.advanceRup certDb 47671 [(2797,427), (23706,483), (1242,428), (1257,484), (34779,453), (24511,477), (36796,493), (46861,512)] (by decide +kernel)
private theorem r47672 : OptReplay.Span certDb 47672 47673 :=
  OptReplay.advanceRup certDb 47672 [(23682,91), (1236,412), (24952,445), (45649,451), (23658,58), (35078,51), (36817,99), (46598,83), (39267,35), (22665,501), (34374,491), (47669,467), (21381,402), (1251,468), (41778,405), (47670,474), (2016,499), (47671,419), (1239,420), (46542,482), (33929,509), (34446,429), (24604,512)] (by decide +kernel)
private theorem r47673 : OptReplay.Span certDb 47673 47674 :=
  OptReplay.advanceRup certDb 47673 [(27853,442), (28387,499), (33915,477), (20263,512)] (by decide +kernel)
private theorem r47674 : OptReplay.Span certDb 47674 47675 :=
  OptReplay.advanceRup certDb 47674 [(1251,468), (41778,405), (35847,11), (22665,501), (46540,395), (7541,474), (45649,451), (21381,402), (22389,507), (21382,482), (16922,74), (34689,27), (23658,58), (6590,35), (1236,412), (35078,51), (1239,420), (47667,509), (23225,492), (26003,491), (47673,428), (24511,477), (27574,437), (33883,512)] (by decide +kernel)
private theorem r47675 : OptReplay.Span certDb 47675 47676 :=
  OptReplay.advanceRup certDb 47675 [(7522,368), (582,353), (47454,289), (39841,305), (21409,512)] (by decide +kernel)
private theorem r47676 : OptReplay.Span certDb 47676 47677 :=
  OptReplay.advanceRup certDb 47676 [(7522,368), (21378,256), (14086,264), (25752,305), (4117,353), (21409,512)] (by decide +kernel)
private theorem r47677 : OptReplay.Span certDb 47677 47678 :=
  OptReplay.advanceRup certDb 47677 [(42032,327), (47665,263), (7458,342), (3242,367), (27371,512)] (by decide +kernel)
private theorem r47678 : OptReplay.Span certDb 47678 47679 :=
  OptReplay.advanceRup certDb 47678 [(34844,79), (40358,512)] (by decide +kernel)
private theorem r47679 : OptReplay.Span certDb 47679 47680 :=
  OptReplay.advanceRup certDb 47679 [(7268,34), (7279,114), (36311,66), (23545,512)] (by decide +kernel)
private theorem r47680 : OptReplay.Span certDb 47680 47681 :=
  OptReplay.advanceRup certDb 47680 [(42005,95), (23622,63), (38467,39), (7300,512)] (by decide +kernel)
private theorem r47681 : OptReplay.Span certDb 47681 47682 :=
  OptReplay.advanceRup certDb 47681 [(45794,62), (34982,512)] (by decide +kernel)
private theorem r47682 : OptReplay.Span certDb 47682 47683 :=
  OptReplay.advanceRup certDb 47682 [(4864,299), (17734,355), (45535,291), (4025,371), (672,307), (7481,512)] (by decide +kernel)
private theorem r47683 : OptReplay.Span certDb 47683 47684 :=
  OptReplay.advanceRup certDb 47683 [(7312,306), (37348,512)] (by decide +kernel)
private theorem r47684 : OptReplay.Span certDb 47684 47685 :=
  OptReplay.advanceRup certDb 47684 [(27415,467), (166,425), (58,505), (35117,449), (7524,376), (38340,337), (21387,256), (41919,361), (24653,265), (3638,369), (36302,312), (26690,512)] (by decide +kernel)
private theorem r47685 : OptReplay.Span certDb 47685 47686 :=
  OptReplay.advanceRup certDb 47685 [(7328,342), (45514,512)] (by decide +kernel)
private theorem r47686 : OptReplay.Span certDb 47686 47687 :=
  OptReplay.advanceRup certDb 47686 [(24082,370), (480,512)] (by decide +kernel)
private theorem r47687 : OptReplay.Span certDb 47687 47688 :=
  OptReplay.advanceRup certDb 47687 [(44180,319), (26875,512)] (by decide +kernel)
private theorem r47688 : OptReplay.Span certDb 47688 47689 :=
  OptReplay.advanceRup certDb 47688 [(7328,342), (47687,303), (47685,311), (26876,375), (13992,350), (593,287), (38059,279), (7475,512)] (by decide +kernel)
private theorem r47689 : OptReplay.Span certDb 47689 47690 :=
  OptReplay.advanceRup certDb 47689 [(45747,3), (45099,11), (37789,99), (7279,18), (41885,512)] (by decide +kernel)
private theorem r47690 : OptReplay.Span certDb 47690 47691 :=
  OptReplay.advanceRup certDb 47690 [(42192,39), (47548,15), (13938,512)] (by decide +kernel)
private theorem r47691 : OptReplay.Span certDb 47691 47692 :=
  OptReplay.advanceRup certDb 47691 [(38362,507), (7524,376), (38340,512)] (by decide +kernel)
private theorem r47692 : OptReplay.Span certDb 47692 47693 :=
  OptReplay.advanceRup certDb 47692 [(67,505), (2956,409), (33470,392), (32444,480), (2660,512)] (by decide +kernel)
private theorem r47693 : OptReplay.Span certDb 47693 47694 :=
  OptReplay.advanceRup certDb 47693 [(26552,257), (40663,273), (39048,329), (14097,490), (21391,458), (24647,512)] (by decide +kernel)
private theorem r47694 : OptReplay.Span certDb 47694 47695 :=
  OptReplay.advanceRup certDb 47694 [(22399,507), (37976,426), (21381,450), (45649,410), (2365,475), (28486,483), (27344,498), (38359,419), (46540,395), (1254,90), (37905,83), (1158,67), (47582,27), (1251,468), (41778,405), (17914,59), (1233,18), (40660,509), (31259,444), (27222,115), (6798,107), (7037,51), (41425,501), (42041,429), (16485,122), (6389,99), (1257,484), (25332,34), (31079,437), (23220,412), (23826,493), (47040,453), (8900,512)] (by decide +kernel)
private theorem r47695 : OptReplay.Span certDb 47695 47696 :=
  OptReplay.advanceRup certDb 47695 [(34957,419), (28486,483), (1158,67), (19504,107), (8900,512)] (by decide +kernel)
private theorem r47696 : OptReplay.Span certDb 47696 47697 :=
  OptReplay.advanceRup certDb 47696 [(7345,382), (46576,350), (39423,512)] (by decide +kernel)
private theorem r47697 : OptReplay.Span certDb 47697 47698 :=
  OptReplay.advanceRup certDb 47697 [(45824,310), (454,375), (3294,279), (25949,319), (7342,118), (7286,22), (7315,62), (41797,512)] (by decide +kernel)
private theorem r47698 : OptReplay.Span certDb 47698 47699 :=
  OptReplay.advanceRup certDb 47698 [(7345,382), (47696,359), (7336,102), (13992,374), (34628,343), (460,279), (3224,319), (7458,326), (7286,22), (7315,62), (44410,310), (42192,39), (31853,15), (3225,303), (13938,512)] (by decide +kernel)
private theorem r47699 : OptReplay.Span certDb 47699 47700 :=
  OptReplay.advanceRup certDb 47699 [(46911,247), (33090,207), (1264,244), (40029,214), (33252,221), (36922,512)] (by decide +kernel)
private theorem r47700 : OptReplay.Span certDb 47700 47701 :=
  OptReplay.advanceRup certDb 47700 [(37117,95), (35813,79), (27462,55), (39588,31), (1114,111), (42192,39), (35356,173), (46163,207), (35422,166), (17274,512)] (by decide +kernel)
private theorem r47701 : OptReplay.Span certDb 47701 47702 :=
  OptReplay.advanceRup certDb 47701 [(1249,204), (33816,238), (37182,223), (44243,512)] (by decide +kernel)
private theorem r47702 : OptReplay.Span certDb 47702 47703 :=
  OptReplay.advanceRup certDb 47702 [(7345,382), (460,279), (45006,359), (47664,295), (3224,319), (7286,22), (7336,102), (7315,62), (7487,326), (32214,263), (42192,39), (1114,111), (34982,71), (39588,31), (41797,119), (44410,310), (47698,86), (3225,303), (24880,14), (27462,55), (35813,79), (37117,95), (47690,47), (43496,190), (40516,255), (47699,159), (1237,156), (41279,230), (47700,247), (1264,244), (47701,206), (36486,239), (40418,175), (45690,223), (40421,167), (1261,236), (39559,165), (1240,512)] (by decide +kernel)
private theorem r47703 : OptReplay.Span certDb 47703 47704 :=
  OptReplay.advanceRup certDb 47703 [(40783,432), (40381,512)] (by decide +kernel)
private theorem r47704 : OptReplay.Span certDb 47704 47705 :=
  OptReplay.advanceRup certDb 47704 [(983,169), (6085,185), (5530,249), (7393,512)] (by decide +kernel)
private theorem r47705 : OptReplay.Span certDb 47705 47706 :=
  OptReplay.advanceRup certDb 47705 [(45649,410), (34957,419), (28486,483), (27317,426), (27344,498), (22749,395), (23485,507), (33,445), (29,477), (38172,461), (25,485), (31259,58), (37990,405), (1257,98), (40660,402), (24402,475), (2045,459), (1254,90), (1248,74), (6915,512)] (by decide +kernel)
private theorem r47706 : OptReplay.Span certDb 47706 47707 :=
  OptReplay.advanceRup certDb 47706 [(27415,467), (24402,475), (332,443), (2393,491), (2045,459), (1254,90), (43591,35), (6915,59), (6389,123), (37905,83), (1239,420), (27222,115), (24485,501), (16485,512)] (by decide +kernel)
private theorem r47707 : OptReplay.Span certDb 47707 47708 :=
  OptReplay.advanceRup certDb 47707 [(36550,405), (1257,98), (27415,467), (47706,403), (1233,18), (6939,59), (31259,444), (38776,115), (27328,501), (2322,397), (37206,459), (37205,490), (47694,512)] (by decide +kernel)
private theorem r47708 : OptReplay.Span certDb 47708 47709 :=
  OptReplay.advanceRup certDb 47708 [(788,157), (47445,453), (7408,196), (928,205), (5449,173), (14016,396), (7390,428), (40183,512)] (by decide +kernel)
private theorem r47709 : OptReplay.Span certDb 47709 47710 :=
  OptReplay.advanceRup certDb 47709 [(42029,19), (31686,67), (27426,115), (42779,106), (1263,498), (23651,75), (25628,459), (1248,512)] (by decide +kernel)
private theorem r47710 : OptReplay.Span certDb 47710 47711 :=
  OptReplay.advanceRup certDb 47710 [(37699,39), (1106,79), (1240,166), (1249,206), (40421,231), (40422,214), (41279,158), (44934,512)] (by decide +kernel)
private theorem r47711 : OptReplay.Span certDb 47711 47712 :=
  OptReplay.advanceRup certDb 47711 [(1249,206), (42061,223), (45880,247), (36486,191), (858,175), (1246,62), (35883,151), (1234,22), (35742,255), (35810,39), (36941,86), (35642,126), (19062,512)] (by decide +kernel)
private theorem r47712 : OptReplay.Span certDb 47712 47713 :=
  OptReplay.advanceRup certDb 47712 [(42061,223), (33742,231), (45880,247), (36486,191), (858,175), (1246,62), (6878,39), (6856,95), (41563,23), (1234,150), (45814,215), (5820,159), (35891,512)] (by decide +kernel)
private theorem r47713 : OptReplay.Span certDb 47713 47714 :=
  OptReplay.advanceRup certDb 47713 [(45662,127), (1169,47), (16477,512)] (by decide +kernel)
private theorem r47714 : OptReplay.Span certDb 47714 47715 :=
  OptReplay.advanceRup certDb 47714 [(47712,207), (1128,71), (1234,150), (24027,95), (814,247), (863,191), (865,143), (1246,62), (6878,39), (1240,166), (5806,223), (17278,175), (7368,158), (5351,255), (47713,87), (7272,6), (8904,126), (34721,512)] (by decide +kernel)
private theorem r47715 : OptReplay.Span certDb 47715 47716 :=
  OptReplay.advanceRup certDb 47715 [(1258,230), (34017,247), (33606,55), (8895,166), (5792,151), (5785,191), (1234,22), (1246,62), (39588,512)] (by decide +kernel)
private theorem r47716 : OptReplay.Span certDb 47716 47717 :=
  OptReplay.advanceRup certDb 47716 [(1070,91), (6449,11), (8880,512)] (by decide +kernel)
private theorem r47717 : OptReplay.Span certDb 47717 47718 :=
  OptReplay.advanceRup certDb 47717 [(34481,377), (26478,305), (25638,307), (21379,512)] (by decide +kernel)
private theorem r47718 : OptReplay.Span certDb 47718 47719 :=
  OptReplay.advanceRup certDb 47718 [(27489,377), (44873,361), (693,289), (42072,305), (7524,378), (7520,362), (7478,290), (21379,306), (38040,512)] (by decide +kernel)
private theorem r47719 : OptReplay.Span certDb 47719 47720 :=
  OptReplay.advanceRup certDb 47719 [(1261,110), (44532,127), (44557,119), (37795,31), (44587,55), (37699,39), (1106,79), (47710,254), (40023,86), (40516,191), (33192,247), (1249,206), (42847,223), (33256,62), (47182,94), (37117,512)] (by decide +kernel)
private theorem r47720 : OptReplay.Span certDb 47720 47721 :=
  OptReplay.advanceRup certDb 47720 [(7478,290), (14086,298), (723,512)] (by decide +kernel)
private theorem r47721 : OptReplay.Span certDb 47721 47722 :=
  OptReplay.advanceRup certDb 47721 [(7478,288), (7450,298), (714,313), (24283,347), (14110,512)] (by decide +kernel)
private theorem r47722 : OptReplay.Span certDb 47722 47723 :=
  OptReplay.advanceRup certDb 47722 [(45527,395), (33876,512)] (by decide +kernel)
private theorem r47723 : OptReplay.Span certDb 47723 47724 :=
  OptReplay.advanceRup certDb 47723 [(39962,312), (4473,361), (5061,281), (7520,362), (7476,282), (41781,339), (20058,512)] (by decide +kernel)
private theorem r47724 : OptReplay.Span certDb 47724 47725 :=
  OptReplay.advanceRup certDb 47724 [(45554,266), (45553,512)] (by decide +kernel)
private theorem r47725 : OptReplay.Span certDb 47725 47726 :=
  OptReplay.advanceRup certDb 47725 [(125,497), (27380,385), (369,409), (31072,259), (7522,368), (21378,256), (4167,281), (497,337), (26546,378), (35985,377), (7476,282), (14127,346), (28708,267), (43398,512)] (by decide +kernel)
private theorem r47726 : OptReplay.Span certDb 47726 47727 :=
  OptReplay.advanceRup certDb 47726 [(1245,58), (37250,114), (34528,43), (27578,459), (36821,91), (1242,426), (1248,74), (35095,482), (28426,491), (2620,411), (17897,512)] (by decide +kernel)
private theorem r47727 : OptReplay.Span certDb 47727 47728 :=
  OptReplay.advanceRup certDb 47727 [(33742,207), (1249,78), (35813,23), (1168,55), (38550,63), (47715,31), (7288,512)] (by decide +kernel)
private theorem r47728 : OptReplay.Span certDb 47728 47729 :=
  OptReplay.advanceRup certDb 47728 [(652,339), (28546,306), (3981,371), (22781,512)] (by decide +kernel)
private theorem r47729 : OptReplay.Span certDb 47729 47730 :=
  OptReplay.advanceRup certDb 47729 [(34305,477), (35383,397), (40361,501), (1263,114), (23358,51), (40784,420), (44827,461), (34571,412), (17894,98), (1248,74), (6915,91), (26022,83), (47667,10), (41855,512)] (by decide +kernel)
private theorem r47730 : OptReplay.Span certDb 47730 47731 :=
  OptReplay.advanceRup certDb 47730 [(21384,482), (27416,467), (34305,477), (24358,445), (1245,58), (47729,469), (27335,83), (1251,512)] (by decide +kernel)
private theorem r47731 : OptReplay.Span certDb 47731 47732 :=
  OptReplay.advanceRup certDb 47731 [(21384,482), (27416,467), (1251,82), (37270,459), (27344,451), (41423,411), (47730,493), (7553,474), (19518,402), (39782,389), (1245,58), (42029,19), (38611,115), (45577,420), (1263,500), (46969,429), (1406,453), (46977,405), (7533,512)] (by decide +kernel)
private theorem r47732 : OptReplay.Span certDb 47732 47733 :=
  OptReplay.advanceRup certDb 47732 [(1239,34), (45577,18), (23190,512)] (by decide +kernel)
private theorem r47733 : OptReplay.Span certDb 47733 47734 :=
  OptReplay.advanceRup certDb 47733 [(21384,482), (27416,467), (23601,404), (1466,485), (46978,512)] (by decide +kernel)
private theorem r47734 : OptReplay.Span certDb 47734 47735 :=
  OptReplay.advanceRup certDb 47734 [(27344,451), (7553,474), (21384,482), (27416,467), (19518,402), (41423,411), (37270,459), (47730,493), (47732,420), (47733,445), (47731,468), (41778,405), (20273,512)] (by decide +kernel)
private theorem r47735 : OptReplay.Span certDb 47735 47736 :=
  OptReplay.advanceRup certDb 47735 [(36449,253), (7442,248), (39297,205), (7400,176), (7396,172), (7415,200), (967,209), (47704,217), (5639,245), (5480,241), (16723,512)] (by decide +kernel)
private theorem r47736 : OptReplay.Span certDb 47736 47737 :=
  OptReplay.advanceRup certDb 47736 [(805,217), (7415,200), (14016,136), (5551,512)] (by decide +kernel)
private theorem r47737 : OptReplay.Span certDb 47737 47738 :=
  OptReplay.advanceRup certDb 47737 [(7442,248), (805,217), (5486,241), (5542,209), (16723,512)] (by decide +kernel)
private theorem r47738 : OptReplay.Span certDb 47738 47739 :=
  OptReplay.advanceRup certDb 47738 [(21378,256), (36496,312), (31915,289), (23733,265), (47720,512)] (by decide +kernel)
private theorem r47739 : OptReplay.Span certDb 47739 47740 :=
  OptReplay.advanceRup certDb 47739 [(4868,283), (38388,355), (24283,299), (7476,280), (23326,512)] (by decide +kernel)
private theorem r47740 : OptReplay.Span certDb 47740 47741 :=
  OptReplay.advanceRup certDb 47740 [(28597,507), (7522,368), (14127,336), (47738,512)] (by decide +kernel)
private theorem r47741 : OptReplay.Span certDb 47741 47742 :=
  OptReplay.advanceRup certDb 47741 [(47739,347), (47740,370), (45554,266), (3494,299), (23113,283), (23326,281), (7476,512)] (by decide +kernel)
private theorem r47742 : OptReplay.Span certDb 47742 47743 :=
  OptReplay.advanceRup certDb 47742 [(21384,482), (27416,467), (27344,451), (277,449), (169,489), (2978,417), (280,433), (34629,480), (2823,473), (28597,507), (21379,304), (28708,267), (29086,355), (47725,370), (47721,290), (3487,512)] (by decide +kernel)
private theorem r47743 : OptReplay.Span certDb 47743 47744 :=
  OptReplay.advanceRup certDb 47743 [(21378,256), (28597,507), (47741,329), (7508,330), (607,347), (45759,371), (7522,368), (14127,336), (23662,512)] (by decide +kernel)
private theorem r47744 : OptReplay.Span certDb 47744 47745 :=
  OptReplay.advanceRup certDb 47744 [(27380,385), (21378,256), (27344,451), (7553,474), (41942,395), (21384,482), (25190,426), (27416,467), (41423,411), (2823,473), (2953,457), (277,449), (2978,417), (2977,425), (125,497), (369,409), (37270,459), (47742,306), (47743,376), (446,281), (31172,328), (18297,265), (19392,291), (47739,347), (47720,288), (14110,312), (3729,512)] (by decide +kernel)
private theorem r47745 : OptReplay.Span certDb 47745 47746 :=
  OptReplay.advanceRup certDb 47745 [(27380,385), (21378,256), (27344,451), (7553,474), (41942,395), (41423,411), (277,449), (169,489), (2978,417), (280,433), (34629,480), (2823,473), (1724,505), (2977,425), (369,409), (28597,507), (47744,379), (7524,376), (26546,306), (446,281), (18297,265), (25618,339), (7476,282), (47720,288), (38427,291), (4868,347), (3729,313), (14110,512)] (by decide +kernel)
private theorem r47746 : OptReplay.Span certDb 47746 47747 :=
  OptReplay.advanceRup certDb 47746 [(27344,451), (7553,474), (41942,395), (21384,482), (27416,467), (41423,411), (2823,473), (1724,505), (2953,457), (2978,417), (2977,425), (125,497), (27380,385), (369,409), (37270,459), (28597,507), (21378,256), (47745,320), (33920,306), (27489,377), (7524,378), (47743,512)] (by decide +kernel)
private theorem r47747 : OptReplay.Span certDb 47747 47748 :=
  OptReplay.advanceRup certDb 47747 [(649,339), (44662,283), (38774,371), (37926,299), (7476,280), (7522,368), (37922,331), (7508,328), (45520,289), (7478,290), (708,315), (20473,363), (17188,346), (36572,512)] (by decide +kernel)
private theorem r47748 : OptReplay.Span certDb 47748 47749 :=
  OptReplay.advanceRup certDb 47748 [(27344,451), (41423,411), (277,449), (169,489), (2978,417), (280,433), (34629,480), (2823,473), (1724,505), (2953,457), (125,497), (27380,385), (369,409), (37270,459), (28597,507), (47746,258), (47747,307), (21379,304), (37735,379), (44596,363), (31072,370), (7524,376), (26546,257), (44646,347), (44670,291), (36019,345), (7478,288), (3708,337), (714,313), (31225,281), (14110,320), (7476,282), (28524,329), (5148,331), (7508,512)] (by decide +kernel)
private theorem r47749 : OptReplay.Span certDb 47749 47750 :=
  OptReplay.advanceRup certDb 47749 [(1252,214), (40726,207), (47522,175), (7416,334), (7391,302), (40814,318), (5100,287), (4765,351), (42434,279), (7377,158), (7427,222), (7370,150), (5807,512)] (by decide +kernel)
private theorem r47750 : OptReplay.Span certDb 47750 47751 :=
  OptReplay.advanceRup certDb 47750 [(47749,86), (36108,119), (1264,246), (36328,223), (45880,207), (35152,39), (7427,350), (7416,334), (7296,294), (4766,512)] (by decide +kernel)
private theorem r47751 : OptReplay.Span certDb 47751 47752 :=
  OptReplay.advanceRup certDb 47751 [(4231,287), (505,327), (4232,279), (7377,158), (41290,214), (44934,512)] (by decide +kernel)
private theorem r47752 : OptReplay.Span certDb 47752 47753 :=
  OptReplay.advanceRup certDb 47752 [(45968,254), (40740,151), (5323,199), (41285,512)] (by decide +kernel)
private theorem r47753 : OptReplay.Span certDb 47753 47754 :=
  OptReplay.advanceRup certDb 47753 [(31210,345), (42072,257), (28524,329), (5854,149), (5853,165), (5645,245), (34610,189), (870,141), (866,229), (40610,173), (47084,157), (36449,253), (7478,288), (714,313), (725,297), (5249,273), (7490,376), (3708,337), (3726,281), (7476,282), (34781,379), (47018,275), (47750,239), (7435,366), (47751,335), (7416,206), (37045,215), (47752,247), (40726,86), (1264,118), (36108,512)] (by decide +kernel)
private theorem r47754 : OptReplay.Span certDb 47754 47755 :=
  OptReplay.advanceRup certDb 47754 [(36449,253), (40726,86), (37045,215), (36108,119), (47752,247), (1264,512)] (by decide +kernel)
private theorem r47755 : OptReplay.Span certDb 47755 47756 :=
  OptReplay.advanceRup certDb 47755 [(505,327), (4232,279), (41290,512)] (by decide +kernel)
private theorem r47756 : OptReplay.Span certDb 47756 47757 :=
  OptReplay.advanceRup certDb 47756 [(1252,86), (36108,119), (1264,246), (47755,367), (7435,238), (35749,23), (814,151), (1234,512)] (by decide +kernel)
private theorem r47757 : OptReplay.Span certDb 47757 47758 :=
  OptReplay.advanceRup certDb 47757 [(36319,6), (1059,512)] (by decide +kernel)
private theorem r47758 : OptReplay.Span certDb 47758 47759 :=
  OptReplay.advanceRup certDb 47758 [(391,383), (27535,367), (5100,287), (7345,126), (7339,110), (7291,30), (47757,512)] (by decide +kernel)
private theorem r47759 : OptReplay.Span certDb 47759 47760 :=
  OptReplay.advanceRup certDb 47759 [(7502,320), (31210,345), (42072,257), (28524,329), (5854,149), (5853,165), (5645,245), (34610,189), (870,141), (866,229), (40610,173), (47084,157), (28597,507), (47753,290), (4399,363), (45535,283), (7476,280), (5052,337), (715,313), (31225,289), (16799,314), (36522,370), (3501,379), (23807,275), (7524,376), (3732,297), (47754,207), (7416,334), (47756,214), (47758,303), (7391,174), (47522,239), (35438,167), (7435,366), (7381,294), (4229,512)] (by decide +kernel)
private theorem r47760 : OptReplay.Span certDb 47760 47761 :=
  OptReplay.advanceRup certDb 47760 [(7502,320), (28597,507), (21379,304), (42072,257), (28524,329), (41299,262), (47717,361), (7508,330), (47759,346), (3558,379), (23637,291), (47682,283), (7524,376), (7478,288), (7476,280), (3726,512)] (by decide +kernel)
private theorem r47761 : OptReplay.Span certDb 47761 47762 :=
  OptReplay.advanceRup certDb 47761 [(25638,376), (7508,330), (672,283), (37923,291), (7476,280), (7478,288), (3726,512)] (by decide +kernel)
private theorem r47762 : OptReplay.Span certDb 47762 47763 :=
  OptReplay.advanceRup certDb 47762 [(26880,368), (45520,512)] (by decide +kernel)
private theorem r47763 : OptReplay.Span certDb 47763 47764 :=
  OptReplay.advanceRup certDb 47763 [(29419,257), (125,497), (38553,369), (21876,371), (7522,512)] (by decide +kernel)
private theorem r47764 : OptReplay.Span certDb 47764 47765 :=
  OptReplay.advanceRup certDb 47764 [(277,449), (27344,451), (7502,320), (2823,473), (1724,505), (2953,457), (280,433), (2978,417), (369,409), (28597,507), (47760,306), (47761,328), (47763,280), (3716,377), (47762,289), (7524,378), (7478,290), (35878,512)] (by decide +kernel)
private theorem r47765 : OptReplay.Span certDb 47765 47766 :=
  OptReplay.advanceRup certDb 47765 [(21378,256), (33920,306), (693,289), (28492,265), (47720,512)] (by decide +kernel)
private theorem r47766 : OptReplay.Span certDb 47766 47767 :=
  OptReplay.advanceRup certDb 47766 [(1724,505), (2953,457), (2978,417), (369,409), (28597,507), (47761,328), (47763,280), (3716,377), (47762,289), (7524,378), (7478,290), (35878,512)] (by decide +kernel)
private theorem r47767 : OptReplay.Span certDb 47767 47768 :=
  OptReplay.advanceRup certDb 47767 [(1724,505), (36449,253), (7442,248), (1245,58), (21384,482), (27416,467), (1251,82), (1248,74), (42026,35), (1177,51), (37905,91), (42029,19), (31380,123), (27380,385), (2977,425), (2978,417), (27344,451), (7553,474), (41942,395), (277,449), (7502,320), (47765,258), (2823,473), (2953,457), (125,497), (7415,204), (869,173), (926,213), (39297,180), (5673,245), (5853,165), (14062,184), (47737,177), (810,153), (805,217), (809,169), (14045,224), (5525,161), (5521,193), (803,129), (5526,145), (47764,512)] (by decide +kernel)
private theorem r47768 : OptReplay.Span certDb 47768 47769 :=
  OptReplay.advanceRup certDb 47768 [(5539,153), (47295,160), (36419,512)] (by decide +kernel)
private theorem r47769 : OptReplay.Span certDb 47769 47770 :=
  OptReplay.advanceRup certDb 47769 [(47768,209), (7349,192), (5548,185), (14030,180), (14062,172), (40610,512)] (by decide +kernel)
private theorem r47770 : OptReplay.Span certDb 47770 47771 :=
  OptReplay.advanceRup certDb 47770 [(47069,149), (47592,157), (873,189), (40610,181), (7374,512)] (by decide +kernel)
private theorem r47771 : OptReplay.Span certDb 47771 47772 :=
  OptReplay.advanceRup certDb 47771 [(36449,253), (7442,248), (7346,132), (47592,157), (47769,144), (47770,173), (14062,184), (805,217), (47736,204), (5538,209), (5488,241), (926,213), (39297,180), (5673,245), (16723,512)] (by decide +kernel)
private theorem r47772 : OptReplay.Span certDb 47772 47773 :=
  OptReplay.advanceRup certDb 47772 [(1245,58), (1248,74), (27860,27), (2823,473), (1724,505), (2953,457), (280,433), (2978,417), (2977,425), (125,497), (27380,385), (369,409), (36449,253), (7442,248), (47767,200), (47771,128), (46813,177), (803,225), (46831,193), (7400,180), (41921,217), (47470,137), (47084,157), (14016,204), (5673,245), (5853,165), (14045,512)] (by decide +kernel)
private theorem r47773 : OptReplay.Span certDb 47773 47774 :=
  OptReplay.advanceRup certDb 47773 [(41921,176), (5512,225), (41930,193), (47704,201), (7410,512)] (by decide +kernel)
private theorem r47774 : OptReplay.Span certDb 47774 47775 :=
  OptReplay.advanceRup certDb 47774 [(47773,249), (7442,252), (777,245), (14075,208), (974,145), (6078,185), (41747,153), (47642,177), (7371,512)] (by decide +kernel)
private theorem r47775 : OptReplay.Span certDb 47775 47776 :=
  OptReplay.advanceRup certDb 47775 [(2823,473), (1724,505), (2977,425), (125,497), (27380,385), (47772,221), (7426,216), (47774,129), (7346,132), (47589,253), (47770,173), (7442,248), (14062,184), (805,512)] (by decide +kernel)
private theorem r47776 : OptReplay.Span certDb 47776 47777 :=
  OptReplay.advanceRup certDb 47776 [(801,169), (5497,161), (36405,137), (7348,512)] (by decide +kernel)
private theorem r47777 : OptReplay.Span certDb 47777 47778 :=
  OptReplay.advanceRup certDb 47777 [(47776,217), (801,169), (799,225), (7348,160), (14016,204), (5506,177), (39297,180), (5673,245), (5853,165), (14045,512)] (by decide +kernel)
private theorem r47778 : OptReplay.Span certDb 47778 47779 :=
  OptReplay.advanceRup certDb 47778 [(7346,132), (47592,157), (47589,253), (7442,248), (795,241), (800,185), (47776,217), (7426,220), (47777,136), (881,201), (887,145), (47468,192), (7415,204), (14030,180), (5499,209), (926,213), (5673,245), (16723,512)] (by decide +kernel)
private theorem r47779 : OptReplay.Span certDb 47779 47780 :=
  OptReplay.advanceRup certDb 47779 [(4229,295), (507,271), (47755,214), (7381,166), (35435,238), (47522,512)] (by decide +kernel)
private theorem r47780 : OptReplay.Span certDb 47780 47781 :=
  OptReplay.advanceRup certDb 47780 [(45535,283), (4399,363), (41351,174), (47758,303), (7305,46), (47779,367), (7339,110), (1051,127), (7345,382), (32220,271), (3288,351), (45477,327), (7333,94), (42778,512)] (by decide +kernel)
private theorem r47781 : OptReplay.Span certDb 47781 47782 :=
  OptReplay.advanceRup certDb 47781 [(505,327), (18956,311), (7319,70), (7312,54), (16956,351), (46555,95), (7333,512)] (by decide +kernel)
private theorem r47782 : OptReplay.Span certDb 47782 47783 :=
  OptReplay.advanceRup certDb 47782 [(46560,15), (46559,71), (36429,39), (7319,326), (7296,294), (13938,302), (37256,374), (46588,287), (32189,382), (45691,512)] (by decide +kernel)
private theorem r47783 : OptReplay.Span certDb 47783 47784 :=
  OptReplay.advanceRup certDb 47783 [(46258,278), (4767,512)] (by decide +kernel)
private theorem r47784 : OptReplay.Span certDb 47784 47785 :=
  OptReplay.advanceRup certDb 47784 [(868,197), (869,173), (870,141), (7353,132), (7387,188), (47592,157), (5868,181), (14030,512)] (by decide +kernel)
private theorem r47785 : OptReplay.Span certDb 47785 47786 :=
  OptReplay.advanceRup certDb 47785 [(42663,127), (24611,87), (1151,39), (46574,295), (7296,512)] (by decide +kernel)
private theorem r47786 : OptReplay.Span certDb 47786 47787 :=
  OptReplay.advanceRup certDb 47786 [(682,279), (681,295), (7286,22), (7296,38), (35810,512)] (by decide +kernel)
private theorem r47787 : OptReplay.Span certDb 47787 47788 :=
  OptReplay.advanceRup certDb 47787 [(34781,379), (47018,275), (5012,339), (45535,291), (47786,327), (47783,351), (7319,70), (7333,94), (47785,512)] (by decide +kernel)
private theorem r47788 : OptReplay.Span certDb 47788 47789 :=
  OptReplay.advanceRup certDb 47788 [(28597,507), (3558,379), (23637,291), (47682,283), (7524,376), (7478,288), (7476,280), (3726,512)] (by decide +kernel)
private theorem r47789 : OptReplay.Span certDb 47789 47790 :=
  OptReplay.advanceRup certDb 47789 [(973,209), (811,249), (7442,252), (36449,221), (777,245), (14075,512)] (by decide +kernel)
private theorem r47790 : OptReplay.Span certDb 47790 47791 :=
  OptReplay.advanceRup certDb 47790 [(39282,153), (970,209), (879,201), (7362,216), (5496,249), (7442,252), (36449,221), (777,245), (14075,512)] (by decide +kernel)
private theorem r47791 : OptReplay.Span certDb 47791 47792 :=
  OptReplay.advanceRup certDb 47791 [(974,209), (41913,249), (7442,252), (36449,221), (777,245), (14075,512)] (by decide +kernel)
private theorem r47792 : OptReplay.Span certDb 47792 47793 :=
  OptReplay.advanceRup certDb 47792 [(47791,145), (47789,169), (47790,193), (47780,512)] (by decide +kernel)
private theorem r47793 : OptReplay.Span certDb 47793 47794 :=
  OptReplay.advanceRup certDb 47793 [(5923,185), (843,241), (23537,176), (41590,209), (36876,216), (46920,249), (7442,252), (36449,221), (777,245), (14075,512)] (by decide +kernel)
private theorem r47794 : OptReplay.Span certDb 47794 47795 :=
  OptReplay.advanceRup certDb 47794 [(47791,145), (44021,249), (5922,185), (7442,252), (36449,221), (777,245), (7426,216), (14075,208), (44702,153), (6079,177), (7371,512)] (by decide +kernel)
private theorem r47795 : OptReplay.Span certDb 47795 47796 :=
  OptReplay.advanceRup certDb 47795 [(47791,145), (7442,252), (36449,221), (777,245), (43682,197), (782,189), (7426,216), (14075,208), (7387,164), (39271,185), (937,201), (5425,181), (7415,204), (14030,156), (5422,512)] (by decide +kernel)
private theorem r47796 : OptReplay.Span certDb 47796 47797 :=
  OptReplay.advanceRup certDb 47796 [(47793,137), (47789,169), (7502,320), (47788,347), (42072,257), (28524,329), (31210,345), (28597,507), (4399,363), (45535,283), (22087,339), (7476,280), (31215,299), (5052,337), (715,313), (31225,289), (16799,314), (36522,370), (3501,379), (7524,376), (3732,297), (47792,335), (41351,174), (7416,206), (950,215), (40418,191), (7420,342), (7405,318), (46471,271), (24342,303), (23212,366), (4221,512)] (by decide +kernel)
private theorem r47797 : OptReplay.Span certDb 47797 47798 :=
  OptReplay.advanceRup certDb 47797 [(950,215), (7420,342), (635,279), (631,327), (45815,512)] (by decide +kernel)
private theorem r47798 : OptReplay.Span certDb 47798 47799 :=
  OptReplay.advanceRup certDb 47798 [(7420,342), (635,279), (46590,327), (41290,512)] (by decide +kernel)
private theorem r47799 : OptReplay.Span certDb 47799 47800 :=
  OptReplay.advanceRup certDb 47799 [(47793,137), (47790,193), (47791,145), (47789,169), (7502,320), (47788,347), (42072,257), (28524,329), (47796,291), (7478,288), (714,313), (725,297), (5249,273), (7490,376), (41351,174), (3726,281), (3708,337), (7476,282), (4401,363), (47797,207), (7416,334), (47787,78), (47798,214), (47498,159), (47522,239), (7377,286), (47751,367), (36312,327), (7339,110), (7319,70), (1108,512)] (by decide +kernel)
private theorem r47800 : OptReplay.Span certDb 47800 47801 :=
  OptReplay.advanceRup certDb 47800 [(45746,7), (46559,95), (41954,127), (46553,55), (44284,23), (38970,279), (7286,512)] (by decide +kernel)
private theorem r47801 : OptReplay.Span certDb 47801 47802 :=
  OptReplay.advanceRup certDb 47801 [(7286,22), (7370,150), (1114,63), (35043,512)] (by decide +kernel)
private theorem r47802 : OptReplay.Span certDb 47802 47803 :=
  OptReplay.advanceRup certDb 47802 [(47801,278), (5079,303), (5083,287), (7391,174), (7377,158), (47498,512)] (by decide +kernel)
private theorem r47803 : OptReplay.Span certDb 47803 47804 :=
  OptReplay.advanceRup certDb 47803 [(868,197), (21379,304), (714,313), (725,297), (5249,273), (7490,376), (3726,281), (3708,337), (7476,282), (34781,379), (4401,363), (47018,275), (45535,291), (7339,110), (47800,71), (7319,326), (46590,343), (38692,351), (7333,94), (47782,221), (47784,164), (5869,189), (7420,214), (47801,278), (47802,206), (5079,303), (950,175), (7391,512)] (by decide +kernel)
private theorem r47804 : OptReplay.Span certDb 47804 47805 :=
  OptReplay.advanceRup certDb 47804 [(5079,303), (37465,375), (7391,174), (7439,246), (5586,512)] (by decide +kernel)
private theorem r47805 : OptReplay.Span certDb 47805 47806 :=
  OptReplay.advanceRup certDb 47805 [(868,197), (1245,58), (7502,320), (47788,347), (28597,507), (47062,267), (21379,304), (31210,345), (42072,257), (47781,367), (47803,289), (7478,290), (4399,363), (45535,283), (7339,110), (7476,280), (5052,337), (715,313), (726,273), (44664,353), (16799,314), (36522,370), (3501,379), (23807,275), (7524,376), (47800,71), (3732,297), (3629,369), (7319,326), (547,359), (46590,343), (7431,230), (7420,214), (47804,279), (7286,22), (7370,150), (47801,188), (40357,31), (5946,159), (5870,157), (1237,512)] (by decide +kernel)
private theorem r47806 : OptReplay.Span certDb 47806 47807 :=
  OptReplay.advanceRup certDb 47806 [(726,281), (5249,289), (7476,282), (7478,290), (45535,512)] (by decide +kernel)
private theorem r47807 : OptReplay.Span certDb 47807 47808 :=
  OptReplay.advanceRup certDb 47807 [(46163,247), (890,159), (5949,191), (7439,374), (7377,286), (7405,318), (3815,512)] (by decide +kernel)
private theorem r47808 : OptReplay.Span certDb 47808 47809 :=
  OptReplay.advanceRup certDb 47808 [(45814,215), (28597,507), (47062,267), (42072,257), (28524,329), (7476,282), (34781,379), (45535,291), (7524,376), (7478,288), (3621,369), (3708,337), (47319,353), (714,313), (7420,342), (584,351), (7333,94), (46560,15), (47807,231), (1258,102), (7431,358), (41374,39), (24292,270), (23143,512)] (by decide +kernel)
private theorem r47809 : OptReplay.Span certDb 47809 47810 :=
  OptReplay.advanceRup certDb 47809 [(1258,102), (7431,358), (4524,311), (504,367), (7312,54), (7339,110), (44587,512)] (by decide +kernel)
private theorem r47810 : OptReplay.Span certDb 47810 47811 :=
  OptReplay.advanceRup certDb 47810 [(7502,320), (47788,347), (31210,345), (42072,257), (28597,507), (45814,215), (47808,280), (5052,337), (715,313), (44664,353), (31225,289), (7420,342), (16799,314), (7478,290), (36522,370), (4399,363), (3501,379), (7524,376), (3629,369), (47809,230), (46163,247), (5949,191), (7439,374), (7405,318), (3773,359), (23567,271), (31255,303), (23102,512)] (by decide +kernel)
private theorem r47811 : OptReplay.Span certDb 47811 47812 :=
  OptReplay.advanceRup certDb 47811 [(509,367), (7502,320), (31210,345), (28597,507), (5052,337), (715,313), (31225,289), (7420,214), (16799,314), (7478,290), (950,175), (36522,370), (4399,363), (1243,46), (3501,379), (7339,110), (7524,376), (1051,127), (3732,297), (7345,382), (7391,302), (40051,512)] (by decide +kernel)
private theorem r47812 : OptReplay.Span certDb 47812 47813 :=
  OptReplay.advanceRup certDb 47812 [(7502,320), (47806,273), (47788,347), (28597,507), (47810,151), (7370,278), (509,367), (28567,343), (47811,281), (7476,282), (34781,379), (4401,363), (45535,291), (7524,376), (7339,110), (7478,288), (3708,337), (725,297), (7420,214), (950,175), (1243,46), (7391,302), (1051,127), (40051,383), (7345,512)] (by decide +kernel)
private theorem r47813 : OptReplay.Span certDb 47813 47814 :=
  OptReplay.advanceRup certDb 47813 [(42072,257), (28597,507), (34781,379), (4401,363), (47018,275), (45535,291), (7524,376), (47800,111), (7478,288), (3621,369), (3708,337), (7339,366), (714,313), (45815,278), (511,319), (26668,375), (7405,190), (7439,246), (43577,512)] (by decide +kernel)
private theorem r47814 : OptReplay.Span certDb 47814 47815 :=
  OptReplay.advanceRup certDb 47814 [(1245,58), (21384,482), (27416,467), (1251,82), (1248,74), (42026,35), (27860,27), (1177,51), (37905,91), (18016,43), (38611,115), (31686,67), (42029,19), (31380,123), (44113,3), (369,409), (2978,417), (277,449), (27344,451), (7502,320), (27380,385), (2977,425), (7553,474), (41942,395), (47765,258), (280,433), (47766,307), (21379,304), (2953,457), (42072,257), (28524,329), (7508,330), (47806,273), (1724,505), (47788,347), (47717,361), (31210,345), (2823,473), (125,497), (28597,507), (47775,232), (47778,128), (47789,169), (47791,145), (47793,137), (47790,193), (47794,161), (47795,248), (795,241), (799,225), (800,185), (808,209), (812,153), (41895,201), (7415,204), (866,229), (869,173), (47799,263), (47805,335), (7416,206), (47812,327), (7319,70), (47813,283), (7476,280), (5052,337), (715,313), (31225,289), (45815,278), (16799,314), (7478,290), (36522,370), (4399,363), (3501,379), (23807,275), (7524,376), (47800,111), (3629,369), (7339,366), (511,319), (26668,375), (7405,190), (7439,246), (43577,512)] (by decide +kernel)
private theorem r47815 : OptReplay.Span certDb 47815 47816 :=
  OptReplay.advanceRup certDb 47815 [(511,319), (26668,375), (7405,190), (7439,246), (764,255), (42333,512)] (by decide +kernel)
private theorem r47816 : OptReplay.Span certDb 47816 47817 :=
  OptReplay.advanceRup certDb 47816 [(801,169), (799,225), (34017,231), (814,151), (38784,175), (7431,358), (7370,144), (7391,302), (41913,129), (22861,177), (45935,512)] (by decide +kernel)
private theorem r47817 : OptReplay.Span certDb 47817 47818 :=
  OptReplay.advanceRup certDb 47817 [(800,185), (795,241), (45746,7), (47800,111), (1261,238), (7339,366), (47815,279), (7286,22), (47816,247), (7439,374), (26669,383), (7345,126), (47681,103), (42014,39), (41960,47), (19068,119), (7299,54), (7271,14), (7305,302), (46552,512)] (by decide +kernel)
private theorem r47818 : OptReplay.Span certDb 47818 47819 :=
  OptReplay.advanceRup certDb 47818 [(799,225), (504,359), (7431,230), (505,335), (795,241), (47816,247), (33742,207), (7439,374), (7416,200), (31892,311), (19279,302), (41895,129), (31047,263), (41299,512)] (by decide +kernel)
private theorem r47819 : OptReplay.Span certDb 47819 47820 :=
  OptReplay.advanceRup certDb 47819 [(47818,239), (1261,110), (40357,31), (7291,286), (3251,383), (38454,311), (7345,126), (7312,54), (44438,7), (23555,512)] (by decide +kernel)
private theorem r47820 : OptReplay.Span certDb 47820 47821 :=
  OptReplay.advanceRup certDb 47820 [(1079,119), (40357,31), (7312,54), (44587,103), (23555,6), (34330,39), (23654,47), (40003,127), (39566,158), (7305,302), (7345,382), (44934,215), (37938,343), (7420,512)] (by decide +kernel)
private theorem r47821 : OptReplay.Span certDb 47821 47822 :=
  OptReplay.advanceRup certDb 47821 [(7286,22), (1114,63), (35467,87), (1079,119), (40357,31), (7319,326), (47820,310), (32561,295), (38460,343), (34707,263), (7420,214), (16542,6), (44934,159), (37983,39), (39566,512)] (by decide +kernel)
private theorem r47822 : OptReplay.Span certDb 47822 47823 :=
  OptReplay.advanceRup certDb 47822 [(7286,22), (1114,63), (35467,87), (1079,119), (40357,31), (7319,326), (32561,295), (38460,343), (38458,319), (34707,263), (553,359), (7405,190), (16542,6), (7431,230), (37983,39), (39566,158), (5786,512)] (by decide +kernel)
private theorem r47823 : OptReplay.Span certDb 47823 47824 :=
  OptReplay.advanceRup certDb 47823 [(7319,326), (800,185), (799,225), (22087,339), (572,355), (7286,22), (47819,367), (7339,110), (40357,31), (1079,119), (35467,87), (7291,286), (47821,238), (47822,311), (7312,54), (44587,103), (23555,6), (34330,39), (37881,47), (22086,351), (40003,127), (39566,158), (7305,302), (46576,359), (38068,319), (7431,230), (7405,190), (5786,512)] (by decide +kernel)
private theorem r47824 : OptReplay.Span certDb 47824 47825 :=
  OptReplay.advanceRup certDb 47824 [(682,263), (7391,302), (44736,271), (40051,383), (41297,294), (28237,512)] (by decide +kernel)
private theorem r47825 : OptReplay.Span certDb 47825 47826 :=
  OptReplay.advanceRup certDb 47825 [(7319,326), (800,185), (801,169), (795,241), (47823,278), (682,263), (28567,343), (41299,128), (7420,214), (812,153), (41895,201), (44021,161), (41913,145), (45001,255), (7371,176), (41910,216), (46920,137), (47824,174), (47522,239), (950,207), (44934,159), (7416,334), (41279,230), (47804,512)] (by decide +kernel)
private theorem r47826 : OptReplay.Span certDb 47826 47827 :=
  OptReplay.advanceRup certDb 47826 [(799,225), (47817,71), (47825,208), (5498,201), (804,217), (7415,204), (14071,196), (7426,220), (928,512)] (by decide +kernel)
private theorem r47827 : OptReplay.Span certDb 47827 47828 :=
  OptReplay.advanceRup certDb 47827 [(5447,181), (928,197), (7400,176), (30356,512)] (by decide +kernel)
private theorem r47828 : OptReplay.Span certDb 47828 47829 :=
  OptReplay.advanceRup certDb 47828 [(7426,220), (788,157), (47827,205), (7415,200), (14016,136), (881,512)] (by decide +kernel)
private theorem r47829 : OptReplay.Span certDb 47829 47830 :=
  OptReplay.advanceRup certDb 47829 [(1079,119), (1114,63), (1264,246), (1246,190), (44857,512)] (by decide +kernel)
private theorem r47830 : OptReplay.Span certDb 47830 47831 :=
  OptReplay.advanceRup certDb 47830 [(7286,22), (7370,150), (47829,111), (1261,238), (7339,366), (863,191), (814,247), (505,335), (7405,318), (7439,374), (510,303), (23102,512)] (by decide +kernel)
private theorem r47831 : OptReplay.Span certDb 47831 47832 :=
  OptReplay.advanceRup certDb 47831 [(862,191), (858,207), (7405,318), (7416,334), (23667,512)] (by decide +kernel)
private theorem r47832 : OptReplay.Span certDb 47832 47833 :=
  OptReplay.advanceRup certDb 47832 [(34769,374), (43478,512)] (by decide +kernel)
private theorem r47833 : OptReplay.Span certDb 47833 47834 :=
  OptReplay.advanceRup certDb 47833 [(47828,216), (5883,225), (5898,185), (846,241), (937,201), (5900,145), (5899,169), (14071,196), (7415,204), (5466,189), (5397,245), (5467,157), (43731,180), (35185,133), (6166,165), (7346,128), (14045,176), (41590,137), (6079,161), (47830,278), (682,263), (47824,174), (47831,239), (47832,319), (7405,190), (1002,167), (7381,294), (28237,382), (45691,375), (39280,150), (7439,246), (44857,512)] (by decide +kernel)
private theorem r47834 : OptReplay.Span certDb 47834 47835 :=
  OptReplay.advanceRup certDb 47834 [(36480,118), (788,157), (36108,87), (1045,127), (14030,180), (39259,311), (44743,173), (7312,54), (37192,95), (37406,512)] (by decide +kernel)
private theorem r47835 : OptReplay.Span certDb 47835 47836 :=
  OptReplay.advanceRup certDb 47835 [(778,229), (7502,320), (5052,337), (682,263), (28567,343), (7420,214), (31210,345), (31225,289), (7478,290), (4399,363), (509,367), (7339,110), (5398,205), (837,165), (44743,173), (838,149), (7415,200), (880,169), (47811,207), (1249,78), (1145,87), (6716,23), (36829,512)] (by decide +kernel)
private theorem r47836 : OptReplay.Span certDb 47836 47837 :=
  OptReplay.advanceRup certDb 47836 [(780,213), (778,229), (715,313), (682,263), (47832,319), (7405,190), (7502,320), (5052,337), (28567,343), (7420,214), (37191,94), (31210,345), (31225,289), (7478,290), (4399,363), (509,367), (7339,110), (28597,507), (16799,314), (36522,370), (3501,379), (7524,376), (3732,297), (42072,257), (47835,181), (14030,156), (44689,141), (43544,149), (38859,165), (5400,205), (7415,200), (880,169), (881,137), (5902,161), (47824,174), (950,207), (1249,78), (45672,512)] (by decide +kernel)
private theorem r47837 : OptReplay.Span certDb 47837 47838 :=
  OptReplay.advanceRup certDb 47837 [(47836,188), (792,157), (5404,181), (14030,512)] (by decide +kernel)
private theorem r47838 : OptReplay.Span certDb 47838 47839 :=
  OptReplay.advanceRup certDb 47838 [(21379,304), (715,313), (682,263), (47832,319), (7405,190), (7502,320), (5052,337), (28567,343), (7420,214), (31210,345), (31225,289), (7478,290), (4399,363), (509,367), (7339,110), (7442,252), (16799,314), (36522,370), (23807,275), (3501,379), (45535,283), (22087,339), (47834,221), (7426,216), (14075,244), (47837,512)] (by decide +kernel)
private theorem r47839 : OptReplay.Span certDb 47839 47840 :=
  OptReplay.advanceRup certDb 47839 [(36002,225), (41523,201), (14071,196), (7415,204), (928,221), (5397,245), (14075,512)] (by decide +kernel)
private theorem r47840 : OptReplay.Span certDb 47840 47841 :=
  OptReplay.advanceRup certDb 47840 [(7442,252), (21379,304), (28597,507), (7502,320), (31210,345), (5052,337), (31225,289), (7478,290), (715,313), (16799,314), (36522,370), (3501,379), (7524,376), (3732,297), (45535,283), (4399,363), (711,299), (42072,257), (509,367), (682,263), (28567,343), (7339,110), (41299,128), (7420,214), (47839,145), (47838,184), (884,169), (5923,137), (5922,161), (47824,174), (47522,239), (35438,167), (7381,294), (28237,382), (42027,287), (589,351), (40051,303), (7291,30), (7333,94), (7305,46), (40357,23), (7014,7), (6711,87), (7272,512)] (by decide +kernel)
private theorem r47841 : OptReplay.Span certDb 47841 47842 :=
  OptReplay.advanceRup certDb 47841 [(41534,225), (7426,216), (14075,244), (5901,201), (7415,204), (14071,196), (5397,512)] (by decide +kernel)
private theorem r47842 : OptReplay.Span certDb 47842 47843 :=
  OptReplay.advanceRup certDb 47842 [(885,145), (7370,150), (47841,220), (787,189), (36480,118), (786,213), (1079,111), (41797,63), (45538,247), (41485,231), (1261,238), (1246,190), (36486,207), (35704,512)] (by decide +kernel)
private theorem r47843 : OptReplay.Span certDb 47843 47844 :=
  OptReplay.advanceRup certDb 47843 [(1079,111), (41797,63), (40102,79), (1089,55), (7339,366), (35810,39), (7312,310), (33494,31), (38454,287), (7291,512)] (by decide +kernel)
private theorem r47844 : OptReplay.Span certDb 47844 47845 :=
  OptReplay.advanceRup certDb 47844 [(7319,326), (505,335), (7286,22), (7291,30), (32543,310), (32517,295), (42093,55), (46591,87), (1225,7), (31892,375), (4217,343), (13967,102), (16542,262), (1052,127), (32375,271), (7345,382), (45477,512)] (by decide +kernel)
private theorem r47845 : OptReplay.Span certDb 47845 47846 :=
  OptReplay.advanceRup certDb 47845 [(7319,326), (7286,22), (47843,119), (1261,238), (7339,366), (47844,286), (3251,383), (38454,311), (7345,126), (7312,54), (45662,87), (41829,47), (45736,15), (27470,103), (42093,31), (42005,95), (1255,222), (23622,63), (38780,512)] (by decide +kernel)
private theorem r47846 : OptReplay.Span certDb 47846 47847 :=
  OptReplay.advanceRup certDb 47846 [(7442,252), (21379,304), (28597,507), (7502,320), (31210,345), (5052,337), (31225,289), (7478,290), (715,313), (16799,314), (36522,370), (3501,379), (7524,376), (3629,369), (3732,297), (23807,275), (45535,283), (22087,339), (4399,363), (572,355), (711,299), (42072,257), (28524,329), (7319,326), (47833,209), (47840,279), (7286,22), (47842,185), (47843,119), (36480,221), (14075,244), (47845,110), (40357,31), (35467,87), (7291,286), (45665,127), (47821,238), (7345,382), (392,263), (38466,319), (41299,128), (7405,190), (47839,145), (863,151), (7370,512)] (by decide +kernel)
private theorem r47847 : OptReplay.Span certDb 47847 47848 :=
  OptReplay.advanceRup certDb 47847 [(3251,383), (38454,311), (7345,126), (7312,54), (47681,103), (41960,47), (42093,31), (13940,262), (7305,302), (4255,512)] (by decide +kernel)
private theorem r47848 : OptReplay.Span certDb 47848 47849 :=
  OptReplay.advanceRup certDb 47848 [(505,335), (509,279), (7286,22), (1170,87), (47847,287), (7291,30), (32543,310), (32517,295), (42093,55), (39253,103), (31892,375), (13967,512)] (by decide +kernel)
private theorem r47849 : OptReplay.Span certDb 47849 47850 :=
  OptReplay.advanceRup certDb 47849 [(1170,87), (42093,55), (39253,103), (34277,118), (6998,95), (7312,310), (6562,39), (31786,127), (41987,295), (7345,382), (13967,374), (26669,512)] (by decide +kernel)
private theorem r47850 : OptReplay.Span certDb 47850 47851 :=
  OptReplay.advanceRup certDb 47850 [(44597,383), (4248,303), (7345,126), (7305,46), (41960,512)] (by decide +kernel)
private theorem r47851 : OptReplay.Span certDb 47851 47852 :=
  OptReplay.advanceRup certDb 47851 [(47849,31), (7291,286), (47850,311), (7312,54), (46555,95), (42086,126), (47092,103), (23654,47), (7333,350), (7305,302), (4211,512)] (by decide +kernel)
private theorem r47852 : OptReplay.Span certDb 47852 47853 :=
  OptReplay.advanceRup certDb 47852 [(3258,383), (4213,351), (7345,126), (7333,94), (42663,512)] (by decide +kernel)
private theorem r47853 : OptReplay.Span certDb 47853 47854 :=
  OptReplay.advanceRup certDb 47853 [(26668,375), (47681,103), (42663,95), (37698,55), (7333,350), (13967,294), (4212,512)] (by decide +kernel)
private theorem r47854 : OptReplay.Span certDb 47854 47855 :=
  OptReplay.advanceRup certDb 47854 [(1245,58), (7502,320), (21379,304), (42072,257), (28524,329), (31210,345), (28597,507), (5052,337), (715,313), (44664,353), (31225,289), (16799,314), (7478,290), (711,299), (36522,370), (572,355), (4399,363), (45535,283), (22087,339), (3501,379), (23807,275), (7524,376), (44183,264), (3732,297), (3629,369), (47826,249), (47846,70), (47800,111), (7339,366), (47848,327), (47851,23), (7286,278), (26668,375), (47852,287), (7291,30), (34277,118), (36108,87), (47853,127), (7345,382), (13992,350), (3240,512)] (by decide +kernel)
private theorem r47855 : OptReplay.Span certDb 47855 47856 :=
  OptReplay.advanceRup certDb 47855 [(3260,263), (3240,351), (3255,311), (47781,335), (23292,512)] (by decide +kernel)
private theorem r47856 : OptReplay.Span certDb 47856 47857 :=
  OptReplay.advanceRup certDb 47856 [(47800,111), (7339,366), (47852,287), (47855,383), (7345,126), (42014,39), (42663,95), (7296,294), (7333,350), (32334,334), (32350,262), (4229,512)] (by decide +kernel)
private theorem r47857 : OptReplay.Span certDb 47857 47858 :=
  OptReplay.advanceRup certDb 47857 [(509,367), (1051,47), (41949,22), (44438,7), (7305,302), (23555,55), (5079,335), (40051,383), (7312,310), (32535,286), (720,512)] (by decide +kernel)
private theorem r47858 : OptReplay.Span certDb 47858 47859 :=
  OptReplay.advanceRup certDb 47858 [(47856,71), (7319,326), (509,367), (682,263), (7339,110), (47857,127), (7345,382), (40051,303), (7305,46), (31235,55), (47690,23), (17722,7), (38970,94), (7272,86), (6711,512)] (by decide +kernel)
private theorem r47859 : OptReplay.Span certDb 47859 47860 :=
  OptReplay.advanceRup certDb 47859 [(7345,382), (42192,39), (7296,294), (681,263), (47677,335), (38539,303), (13938,512)] (by decide +kernel)
private theorem r47860 : OptReplay.Span certDb 47860 47861 :=
  OptReplay.advanceRup certDb 47860 [(7286,22), (44284,71), (1079,119), (40357,31), (35467,87), (27738,15), (7319,326), (47859,126), (1051,47), (44438,7), (42652,95), (7305,302), (23555,55), (7333,350), (26605,343), (7312,310), (16542,262), (4206,367), (40019,512)] (by decide +kernel)
private theorem r47861 : OptReplay.Span certDb 47861 47862 :=
  OptReplay.advanceRup certDb 47861 [(7319,326), (4218,343), (4206,351), (16542,262), (23632,512)] (by decide +kernel)
private theorem r47862 : OptReplay.Span certDb 47862 47863 :=
  OptReplay.advanceRup certDb 47862 [(7286,22), (40003,7), (7319,326), (505,335), (47861,303), (7305,46), (19279,375), (41829,55), (7312,310), (38454,287), (32517,295), (7296,38), (13967,102), (34845,512)] (by decide +kernel)
private theorem r47863 : OptReplay.Span certDb 47863 47864 :=
  OptReplay.advanceRup certDb 47863 [(7286,22), (45662,87), (47862,70), (42014,39), (41960,47), (42663,95), (7296,294), (7305,302), (7333,350), (4210,512)] (by decide +kernel)
private theorem r47864 : OptReplay.Span certDb 47864 47865 :=
  OptReplay.advanceRup certDb 47864 [(45711,389), (47734,509), (36866,412), (1245,58), (369,409), (2978,417), (27344,451), (41423,411), (277,449), (47748,323), (7502,320), (27380,385), (2977,425), (7553,474), (41942,395), (47765,258), (280,433), (37270,459), (47766,307), (21379,304), (2953,457), (42072,257), (28524,329), (7508,330), (47806,273), (1724,505), (47788,347), (28597,507), (47062,267), (47717,361), (21384,482), (27416,467), (19518,402), (2823,473), (169,489), (125,497), (34323,477), (7563,428), (26175,469), (24190,437), (31435,461), (26329,500), (350,397), (33874,485), (1251,82), (44113,3), (1248,74), (31380,123), (42029,19), (31686,67), (38611,115), (18016,43), (37905,91), (1177,51), (26569,107), (17719,98), (27860,27), (42026,35), (47814,237), (7434,232), (47854,281), (7476,282), (34781,379), (573,355), (4401,363), (47018,275), (5012,339), (45535,291), (5164,299), (47858,279), (7286,22), (47860,111), (7339,366), (47863,127), (7345,382), (42192,39), (7296,294), (47677,335), (38539,303), (38541,263), (7305,46), (47690,512)] (by decide +kernel)
private theorem r47865 : OptReplay.Span certDb 47865 47866 :=
  OptReplay.advanceRup certDb 47865 [(34781,379), (47018,275), (45535,291), (5164,299), (7345,382), (7286,22), (42192,39), (7296,294), (47677,335), (38539,303), (38541,263), (7305,46), (47690,512)] (by decide +kernel)
private theorem r47866 : OptReplay.Span certDb 47866 47867 :=
  OptReplay.advanceRup certDb 47866 [(7286,22), (7291,30), (47844,70), (47849,512)] (by decide +kernel)
private theorem r47867 : OptReplay.Span certDb 47867 47868 :=
  OptReplay.advanceRup certDb 47867 [(42029,19), (42337,10), (37780,3), (7502,320), (31210,345), (6399,123), (37905,91), (26022,115), (42026,35), (47865,283), (7476,280), (5052,337), (715,313), (31225,289), (16799,314), (7478,290), (711,299), (36522,370), (572,355), (22087,339), (3501,379), (23807,275), (7345,382), (7286,22), (47866,286), (3251,327), (7319,70), (47851,512)] (by decide +kernel)
private theorem r47868 : OptReplay.Span certDb 47868 47869 :=
  OptReplay.advanceRup certDb 47868 [(46556,15), (42086,55), (7312,310), (3254,287), (3247,335), (7291,30), (13956,94), (6998,512)] (by decide +kernel)
private theorem r47869 : OptReplay.Span certDb 47869 47870 :=
  OptReplay.advanceRup certDb 47869 [(42029,19), (42337,10), (37780,3), (18016,43), (27344,451), (7502,320), (31210,345), (21384,482), (27416,467), (47867,75), (1248,460), (34806,477), (26531,501), (25715,35), (1263,114), (1063,123), (47865,283), (7476,280), (5052,337), (715,313), (31225,289), (16799,314), (7478,290), (36522,370), (22087,339), (3501,379), (23807,275), (7345,382), (7286,22), (26669,375), (47868,71), (7319,326), (505,335), (3251,287), (38709,270), (7291,30), (3261,263), (3246,343), (46591,87), (1225,7), (16542,512)] (by decide +kernel)
private theorem r47870 : OptReplay.Span certDb 47870 47871 :=
  OptReplay.advanceRup certDb 47870 [(40003,7), (42014,39), (41960,47), (42663,95), (7305,302), (7271,14), (31786,54), (46552,512)] (by decide +kernel)
private theorem r47871 : OptReplay.Span certDb 47871 47872 :=
  OptReplay.advanceRup certDb 47871 [(7339,366), (7502,320), (31210,345), (7476,280), (5052,337), (715,313), (31225,289), (16799,314), (7478,290), (711,299), (36522,370), (22087,339), (23807,275), (7286,22), (40003,7), (38794,87), (47870,71), (7319,326), (47861,303), (505,335), (7305,46), (41829,55), (7312,310), (34730,15), (38454,287), (13956,94), (7291,30), (1055,512)] (by decide +kernel)
private theorem r47872 : OptReplay.Span certDb 47872 47873 :=
  OptReplay.advanceRup certDb 47872 [(7286,22), (38794,87), (40003,7), (7319,326), (47861,303), (505,335), (7305,46), (41829,55), (7312,310), (34730,15), (4217,343), (38454,287), (13956,94), (16542,262), (41368,39), (32527,79), (47786,512)] (by decide +kernel)
private theorem r47873 : OptReplay.Span certDb 47873 47874 :=
  OptReplay.advanceRup certDb 47873 [(7339,366), (42029,19), (42779,98), (42337,10), (40774,27), (47869,126), (37780,3), (18016,43), (21384,482), (27416,467), (27344,451), (1248,460), (34806,477), (26531,501), (39024,429), (25715,35), (40566,91), (47871,282), (47018,275), (5012,339), (45535,291), (5164,299), (7286,22), (47872,70), (42014,39), (41960,47), (42663,95), (7296,294), (7305,302), (7333,350), (4210,512)] (by decide +kernel)
private theorem r47874 : OptReplay.Span certDb 47874 47875 :=
  OptReplay.advanceRup certDb 47874 [(573,355), (47018,275), (5012,339), (45535,291), (5164,299), (7286,22), (38794,87), (47862,70), (42014,39), (41960,47), (42663,95), (7296,294), (7305,302), (7333,350), (4210,512)] (by decide +kernel)
private theorem r47875 : OptReplay.Span certDb 47875 47876 :=
  OptReplay.advanceRup certDb 47875 [(7339,366), (27344,451), (7502,320), (31210,345), (42029,19), (18016,43), (42779,98), (42337,10), (40774,27), (37780,3), (47869,126), (47873,74), (6399,123), (37905,91), (26022,115), (42026,35), (47874,283), (7476,280), (5052,337), (715,313), (31225,289), (16799,314), (7478,290), (711,299), (36522,370), (572,355), (22087,339), (3501,379), (23807,275), (7286,22), (47866,286), (40003,7), (38794,87), (47870,71), (7319,326), (47861,303), (38454,311), (7305,46), (7312,54), (41829,512)] (by decide +kernel)
private theorem r47876 : OptReplay.Span certDb 47876 47877 :=
  OptReplay.advanceRup certDb 47876 [(4218,303), (4217,311), (7305,46), (7312,54), (41829,512)] (by decide +kernel)
private theorem r47877 : OptReplay.Span certDb 47877 47878 :=
  OptReplay.advanceRup certDb 47877 [(7306,74), (38794,87), (7328,342), (47876,327), (7319,70), (47681,103), (41960,47), (42663,95), (7305,302), (26605,351), (4180,359), (7336,98), (7333,90), (23543,512)] (by decide +kernel)
private theorem r47878 : OptReplay.Span certDb 47878 47879 :=
  OptReplay.advanceRup certDb 47878 [(7306,74), (47877,23), (7286,18), (6939,99), (25150,11), (7035,91), (26003,512)] (by decide +kernel)
private theorem r47879 : OptReplay.Span certDb 47879 47880 :=
  OptReplay.advanceRup certDb 47879 [(27344,451), (7553,474), (21384,482), (27416,467), (19518,402), (41423,411), (37270,459), (25150,11), (1211,27), (38428,35), (46544,99), (25332,91), (26003,512)] (by decide +kernel)
private theorem r47880 : OptReplay.Span certDb 47880 47881 :=
  OptReplay.advanceRup certDb 47880 [(27344,451), (7553,474), (21384,482), (27416,467), (19518,402), (41423,411), (47879,19), (7269,2), (27854,99), (1221,11), (26003,90), (34519,512)] (by decide +kernel)
private theorem r47881 : OptReplay.Span certDb 47881 47882 :=
  OptReplay.advanceRup certDb 47881 [(28597,507), (24480,379), (573,283), (572,291), (7524,376), (7476,280), (7478,288), (3726,512)] (by decide +kernel)
private theorem r47882 : OptReplay.Span certDb 47882 47883 :=
  OptReplay.advanceRup certDb 47882 [(7502,320), (31210,345), (47018,283), (7476,280), (5052,337), (715,313), (31225,289), (16799,314), (7478,290), (3604,379), (26703,512)] (by decide +kernel)
private theorem r47883 : OptReplay.Span certDb 47883 47884 :=
  OptReplay.advanceRup certDb 47883 [(7306,74), (47878,278), (509,327), (7319,70), (47681,103), (42663,95), (38353,87), (7328,342), (4201,351), (4181,359), (7333,90), (7336,98), (6915,512)] (by decide +kernel)
private theorem r47884 : OptReplay.Span certDb 47884 47885 :=
  OptReplay.advanceRup certDb 47884 [(509,327), (7319,70), (47681,103), (38353,87), (7336,358), (7328,342), (4181,512)] (by decide +kernel)
private theorem r47885 : OptReplay.Span certDb 47885 47886 :=
  OptReplay.advanceRup certDb 47885 [(47681,103), (41960,47), (7336,358), (7305,302), (4180,512)] (by decide +kernel)
private theorem r47886 : OptReplay.Span certDb 47886 47887 :=
  OptReplay.advanceRup certDb 47886 [(47883,50), (1209,19), (38065,99), (7269,2), (21536,11), (47884,279), (7286,22), (38794,87), (7328,342), (47885,71), (7319,326), (504,359), (4218,303), (4217,311), (7336,102), (19279,375), (34364,271), (42033,15), (7278,512)] (by decide +kernel)
private theorem r47887 : OptReplay.Span certDb 47887 47888 :=
  OptReplay.advanceRup certDb 47887 [(28597,507), (424,379), (24082,370), (3967,363), (19548,291), (5012,283), (7524,376), (7478,288), (7476,280), (3726,512)] (by decide +kernel)
private theorem r47888 : OptReplay.Span certDb 47888 47889 :=
  OptReplay.advanceRup certDb 47888 [(1161,91), (37808,3), (1209,19), (38065,99), (1208,27), (7164,75), (23551,115), (45032,107), (22097,34), (20399,512)] (by decide +kernel)
private theorem r47889 : OptReplay.Span certDb 47889 47890 :=
  OptReplay.advanceRup certDb 47889 [(1161,91), (47888,51), (45596,34), (7306,74), (28449,11), (6938,99), (26003,512)] (by decide +kernel)
private theorem r47890 : OptReplay.Span certDb 47890 47891 :=
  OptReplay.advanceRup certDb 47890 [(28597,507), (427,379), (24041,291), (5164,283), (7524,376), (7478,288), (7476,280), (3726,512)] (by decide +kernel)
private theorem r47891 : OptReplay.Span certDb 47891 47892 :=
  OptReplay.advanceRup certDb 47891 [(47889,67), (47886,512)] (by decide +kernel)
private theorem r47892 : OptReplay.Span certDb 47892 47893 :=
  OptReplay.advanceRup certDb 47892 [(27344,451), (7553,474), (21384,482), (27416,467), (19518,402), (41423,411), (1206,51), (1074,123), (47880,66), (28449,11), (1161,91), (26003,98), (7329,114), (34528,512)] (by decide +kernel)
private theorem r47893 : OptReplay.Span certDb 47893 47894 :=
  OptReplay.advanceRup certDb 47893 [(34781,379), (4401,363), (7339,110), (47800,71), (38355,87), (47757,31), (44438,7), (1045,119), (7319,326), (7328,342), (42652,95), (584,351), (7333,512)] (by decide +kernel)
private theorem r47894 : OptReplay.Span certDb 47894 47895 :=
  OptReplay.advanceRup certDb 47894 [(31210,345), (22835,107), (41855,11), (26751,19), (23543,91), (1138,27), (47893,283), (7476,280), (5052,337), (31225,289), (7478,290), (4399,363), (31847,379), (7339,110), (47800,71), (44532,103), (38355,87), (47757,31), (44438,7), (7328,342), (38662,38), (42011,512)] (by decide +kernel)
private theorem r47895 : OptReplay.Span certDb 47895 47896 :=
  OptReplay.advanceRup certDb 47895 [(31210,345), (7476,280), (5052,337), (31225,289), (7478,290), (4399,363), (7339,110), (44532,103), (38355,87), (47757,31), (1051,47), (7336,358), (7328,342), (7291,286), (7305,302), (4529,512)] (by decide +kernel)
private theorem r47896 : OptReplay.Span certDb 47896 47897 :=
  OptReplay.advanceRup certDb 47896 [(44532,103), (38355,87), (41949,22), (44438,7), (41954,71), (23555,55), (7336,358), (7328,342), (7319,326), (7312,310), (4524,512)] (by decide +kernel)
private theorem r47897 : OptReplay.Span certDb 47897 47898 :=
  OptReplay.advanceRup certDb 47897 [(47895,282), (7339,362), (4401,512)] (by decide +kernel)
private theorem r47898 : OptReplay.Span certDb 47898 47899 :=
  OptReplay.advanceRup certDb 47898 [(7306,74), (47894,99), (21669,501), (26002,397), (1263,114), (34446,429), (33915,477), (27860,27), (47716,123), (47896,111), (47897,106), (36076,19), (6796,91), (47674,512)] (by decide +kernel)
private theorem r47899 : OptReplay.Span certDb 47899 47900 :=
  OptReplay.advanceRup certDb 47899 [(44532,103), (38355,87), (1051,47), (41954,71), (7336,358), (7328,342), (7305,302), (7319,326), (4525,512)] (by decide +kernel)
private theorem r47900 : OptReplay.Span certDb 47900 47901 :=
  OptReplay.advanceRup certDb 47900 [(27344,451), (41423,411), (21384,482), (19518,402), (47889,67), (37270,459), (47891,367), (47898,50), (1209,19), (38065,99), (1208,27), (7269,2), (47899,111), (47897,106), (39267,35), (35078,115), (6818,75), (20127,512)] (by decide +kernel)
private theorem r47901 : OptReplay.Span certDb 47901 47902 :=
  OptReplay.advanceRup certDb 47901 [(26675,19), (35078,115), (6818,75), (22097,512)] (by decide +kernel)
private theorem r47902 : OptReplay.Span certDb 47902 47903 :=
  OptReplay.advanceRup certDb 47902 [(47889,67), (26675,19), (35847,11), (7269,2), (39267,35), (6840,27), (47901,51), (21515,91), (26003,512)] (by decide +kernel)
private theorem r47903 : OptReplay.Span certDb 47903 47904 :=
  OptReplay.advanceRup certDb 47903 [(47890,299), (47887,339), (28597,507), (38053,379), (22782,283), (4399,291), (7524,376), (7476,280), (7478,288), (3726,512)] (by decide +kernel)
private theorem r47904 : OptReplay.Span certDb 47904 47905 :=
  OptReplay.advanceRup certDb 47904 [(7328,342), (384,351), (38480,303), (20475,287), (7333,94), (7305,46), (7291,30), (46560,15), (33554,39), (7014,7), (6477,119), (37796,512)] (by decide +kernel)
private theorem r47905 : OptReplay.Span certDb 47905 47906 :=
  OptReplay.advanceRup certDb 47905 [(42778,326), (6711,47), (40051,303), (7305,512)] (by decide +kernel)
private theorem r47906 : OptReplay.Span certDb 47906 47907 :=
  OptReplay.advanceRup certDb 47906 [(44349,327), (3281,311), (7319,70), (7312,54), (46553,512)] (by decide +kernel)
private theorem r47907 : OptReplay.Span certDb 47907 47908 :=
  OptReplay.advanceRup certDb 47907 [(1107,71), (17733,47), (7319,326), (7305,302), (40051,512)] (by decide +kernel)
private theorem r47908 : OptReplay.Span certDb 47908 47909 :=
  OptReplay.advanceRup certDb 47908 [(35467,23), (7286,278), (47905,95), (47907,103), (7336,358), (37954,7), (47906,512)] (by decide +kernel)
private theorem r47909 : OptReplay.Span certDb 47909 47910 :=
  OptReplay.advanceRup certDb 47909 [(31847,379), (7320,74), (21669,501), (26002,397), (1263,114), (34446,429), (33915,477), (27860,27), (47716,123), (33459,19), (7345,382), (47908,87), (7328,342), (20475,287), (7291,30), (37795,103), (40357,23), (7336,358), (7286,278), (3271,512)] (by decide +kernel)
private theorem r47910 : OptReplay.Span certDb 47910 47911 :=
  OptReplay.advanceRup certDb 47910 [(7339,110), (7320,74), (31210,345), (7476,280), (5052,337), (31225,289), (7478,290), (31847,379), (47909,50), (1209,19), (1208,27), (7179,11), (6448,123), (7033,91), (7345,382), (47904,86), (35467,23), (7286,278), (47905,95), (7333,350), (47907,103), (37954,7), (33723,287), (41805,263), (3294,311), (7273,30), (46563,55), (33611,39), (42018,512)] (by decide +kernel)
private theorem r47911 : OptReplay.Span certDb 47911 47912 :=
  OptReplay.advanceRup certDb 47911 [(7286,278), (3271,343), (44349,327), (7328,86), (7319,70), (45746,7), (46553,55), (37361,30), (6728,47), (47906,50), (42018,38), (7305,302), (7179,11), (42025,512)] (by decide +kernel)
private theorem r47912 : OptReplay.Span certDb 47912 47913 :=
  OptReplay.advanceRup certDb 47912 [(44284,71), (35467,87), (7319,326), (7328,342), (23500,310), (4524,512)] (by decide +kernel)
private theorem r47913 : OptReplay.Span certDb 47913 47914 :=
  OptReplay.advanceRup certDb 47913 [(1209,51), (25150,11), (26507,91), (26003,512)] (by decide +kernel)
private theorem r47914 : OptReplay.Span certDb 47914 47915 :=
  OptReplay.advanceRup certDb 47914 [(47911,359), (7286,278), (7336,102), (37795,31), (44587,55), (47907,94), (7288,62), (46560,15), (23547,512)] (by decide +kernel)
private theorem r47915 : OptReplay.Span certDb 47915 47916 :=
  OptReplay.advanceRup certDb 47915 [(1163,91), (23652,51), (27857,11), (32785,512)] (by decide +kernel)
private theorem r47916 : OptReplay.Span certDb 47916 47917 :=
  OptReplay.advanceRup certDb 47916 [(47914,22), (42192,39), (44284,71), (35467,87), (7296,294), (7319,326), (7328,342), (40661,512)] (by decide +kernel)
private theorem r47917 : OptReplay.Span certDb 47917 47918 :=
  OptReplay.advanceRup certDb 47917 [(27344,451), (41423,411), (47889,67), (21384,482), (25190,426), (37270,459), (47902,107), (7320,74), (7339,110), (47910,282), (34781,379), (45535,291), (47913,19), (47915,35), (47916,383), (7345,122), (1070,91), (6448,51), (6449,11), (32785,512)] (by decide +kernel)
private theorem r47918 : OptReplay.Span certDb 47918 47919 :=
  OptReplay.advanceRup certDb 47918 [(7296,294), (40661,343), (589,351), (7328,86), (7333,94), (42023,47), (41992,303), (7305,512)] (by decide +kernel)
private theorem r47919 : OptReplay.Span certDb 47919 47920 :=
  OptReplay.advanceRup certDb 47919 [(7306,74), (6938,35), (41855,11), (26751,19), (43593,91), (47654,123), (42072,257), (7478,288), (46582,264), (40842,376), (3726,281), (7476,282), (34781,379), (7345,382), (47800,71), (7319,326), (47918,38), (44452,7), (42192,23), (7272,86), (7286,278), (40051,303), (7305,46), (1212,55), (6711,95), (38970,512)] (by decide +kernel)
private theorem r47920 : OptReplay.Span certDb 47920 47921 :=
  OptReplay.advanceRup certDb 47920 [(27344,451), (41423,411), (47889,67), (37270,459), (47917,98), (46548,51), (22835,107), (41855,11), (47654,123), (26751,19), (43593,91), (7306,74), (7339,110), (1138,27), (47919,290), (45535,283), (31847,379), (7345,382), (47800,71), (47904,86), (7319,326), (35467,23), (7286,278), (40051,303), (47905,95), (7305,46), (38970,54), (1172,512)] (by decide +kernel)
private theorem r47921 : OptReplay.Span certDb 47921 47922 :=
  OptReplay.advanceRup certDb 47921 [(1138,27), (47800,71), (40357,31), (7319,326), (7291,286), (3251,512)] (by decide +kernel)
private theorem r47922 : OptReplay.Span certDb 47922 47923 :=
  OptReplay.advanceRup certDb 47922 [(26669,375), (505,335), (3251,287), (38709,270), (7291,30), (3246,343), (7328,86), (46591,70), (1170,512)] (by decide +kernel)
private theorem r47923 : OptReplay.Span certDb 47923 47924 :=
  OptReplay.advanceRup certDb 47923 [(1138,27), (41855,11), (43593,91), (47654,123), (45535,283), (31847,379), (7345,382), (47855,279), (7286,22), (47921,111), (47922,327), (7319,70), (40809,271), (46556,15), (7278,512)] (by decide +kernel)
private theorem r47924 : OptReplay.Span certDb 47924 47925 :=
  OptReplay.advanceRup certDb 47924 [(42072,257), (46548,51), (41855,11), (47654,123), (26751,19), (43593,91), (7306,74), (6938,35), (47923,291), (7478,288), (46582,264), (40842,376), (3726,281), (7476,282), (34781,379), (7345,382), (47855,279), (7286,22), (42192,39), (7296,294), (45732,271), (3239,351), (7278,14), (7333,94), (46560,512)] (by decide +kernel)
private theorem r47925 : OptReplay.Span certDb 47925 47926 :=
  OptReplay.advanceRup certDb 47925 [(46556,15), (42086,55), (7278,10), (7312,50), (7179,512)] (by decide +kernel)
private theorem r47926 : OptReplay.Span certDb 47926 47927 :=
  OptReplay.advanceRup certDb 47926 [(42192,39), (7296,294), (3253,311), (45732,271), (47925,71), (7319,326), (505,335), (3251,287), (32517,512)] (by decide +kernel)
private theorem r47927 : OptReplay.Span certDb 47927 47928 :=
  OptReplay.advanceRup certDb 47927 [(45915,359), (7336,102), (47926,23), (7286,278), (509,327), (3245,343), (7319,70), (7328,86), (46556,15), (44598,512)] (by decide +kernel)
private theorem r47928 : OptReplay.Span certDb 47928 47929 :=
  OptReplay.advanceRup certDb 47928 [(1070,91), (6448,51), (6449,11), (32785,512)] (by decide +kernel)
private theorem r47929 : OptReplay.Span certDb 47929 47930 :=
  OptReplay.advanceRup certDb 47929 [(42072,257), (34781,283), (31847,291), (7476,280), (7478,288), (46582,264), (40842,376), (3726,512)] (by decide +kernel)
private theorem r47930 : OptReplay.Span certDb 47930 47931 :=
  OptReplay.advanceRup certDb 47930 [(26669,375), (45904,319), (45915,359), (509,327), (3260,263), (3245,343), (3258,287), (3240,351), (3255,311), (45892,303), (40809,271), (26176,512)] (by decide +kernel)
private theorem r47931 : OptReplay.Span certDb 47931 47932 :=
  OptReplay.advanceRup certDb 47931 [(7319,70), (40809,271), (46556,15), (7278,512)] (by decide +kernel)
private theorem r47932 : OptReplay.Span certDb 47932 47933 :=
  OptReplay.advanceRup certDb 47932 [(26003,90), (47930,279), (7286,22), (47931,326), (3251,287), (47922,110), (7291,30), (40357,512)] (by decide +kernel)
private theorem r47933 : OptReplay.Span certDb 47933 47934 :=
  OptReplay.advanceRup certDb 47933 [(3251,287), (47922,110), (7291,30), (40357,512)] (by decide +kernel)
private theorem r47934 : OptReplay.Span certDb 47934 47935 :=
  OptReplay.advanceRup certDb 47934 [(7345,382), (7320,74), (27344,451), (41423,411), (47913,19), (34573,114), (7269,2), (37270,459), (26002,397), (34446,429), (33915,477), (27860,27), (47932,10), (7056,91), (47855,279), (7286,22), (47933,327), (7319,70), (40809,271), (1170,87), (39253,31), (47925,310), (7291,286), (47850,512)] (by decide +kernel)
private theorem r47935 : OptReplay.Span certDb 47935 47936 :=
  OptReplay.advanceRup certDb 47935 [(1245,58), (27344,451), (41423,411), (7553,474), (41942,395), (47929,379), (47734,509), (21384,482), (27416,467), (19518,402), (25190,426), (37270,459), (47892,43), (47889,67), (47900,127), (47920,366), (47924,99), (47902,107), (47913,19), (7320,74), (47915,35), (47928,123), (7345,382), (45915,359), (47927,290), (7336,102), (45535,283), (47934,50), (1208,27), (7179,11), (47931,326), (509,279), (47933,23), (7286,512)] (by decide +kernel)
private theorem r47936 : OptReplay.Span certDb 47936 47937 :=
  OptReplay.advanceRup certDb 47936 [(27344,451), (47882,275), (42029,19), (7286,22), (31686,67), (37905,91), (1177,51), (26022,115), (34677,86), (23651,107), (35467,111), (47875,512)] (by decide +kernel)
private theorem r47937 : OptReplay.Span certDb 47937 47938 :=
  OptReplay.advanceRup certDb 47937 [(26669,375), (18016,43), (31686,67), (42029,19), (45711,389), (27344,451), (47882,275), (31071,370), (7553,474), (21384,482), (27416,467), (19518,402), (509,279), (505,335), (3251,287), (7286,22), (38709,270), (32517,295), (512,303), (3261,263), (3246,343), (38967,351), (47936,75), (1248,460), (23455,437), (34806,477), (31451,397), (24099,485), (26531,501), (24142,114), (18099,35), (23358,51), (38485,91), (19426,107), (41926,3), (7333,94), (47875,110), (42683,78), (6716,512)] (by decide +kernel)
private theorem r47938 : OptReplay.Span certDb 47938 47939 :=
  OptReplay.advanceRup certDb 47938 [(31686,67), (42029,19), (27344,451), (47882,275), (7286,22), (47869,110), (44284,512)] (by decide +kernel)
private theorem r47939 : OptReplay.Span certDb 47939 47940 :=
  OptReplay.advanceRup certDb 47939 [(31686,67), (45711,389), (47734,509), (27344,451), (7553,474), (21384,482), (27416,467), (19518,402), (41423,411), (37270,459), (47937,327), (7319,70), (47931,10), (46566,51), (41936,27), (37780,3), (7270,98), (47938,278), (47855,90), (1163,35), (46547,512)] (by decide +kernel)
private theorem r47940 : OptReplay.Span certDb 47940 47941 :=
  OptReplay.advanceRup certDb 47940 [(31686,67), (42029,19), (37905,75), (38485,115), (41819,107), (1163,35), (27307,27), (20403,98), (34976,3), (34497,512)] (by decide +kernel)
private theorem r47941 : OptReplay.Span certDb 47941 47942 :=
  OptReplay.advanceRup certDb 47941 [(45746,7), (46553,55), (46559,95), (7312,310), (7333,350), (3294,512)] (by decide +kernel)
private theorem r47942 : OptReplay.Span certDb 47942 47943 :=
  OptReplay.advanceRup certDb 47942 [(47941,111), (7339,106), (6586,115), (22835,99), (1263,500), (21669,512)] (by decide +kernel)
private theorem r47943 : OptReplay.Span certDb 47943 47944 :=
  OptReplay.advanceRup certDb 47943 [(31686,67), (42029,19), (23551,115), (46566,11), (1208,27), (38730,512)] (by decide +kernel)
private theorem r47944 : OptReplay.Span certDb 47944 47945 :=
  OptReplay.advanceRup certDb 47944 [(31686,67), (42029,19), (7319,70), (47942,279), (7286,22), (42086,55), (7312,310), (44600,271), (7468,374), (23625,512)] (by decide +kernel)
private theorem r47945 : OptReplay.Span certDb 47945 47946 :=
  OptReplay.advanceRup certDb 47945 [(6586,115), (22835,99), (1263,500), (21669,512)] (by decide +kernel)
private theorem r47946 : OptReplay.Span certDb 47946 47947 :=
  OptReplay.advanceRup certDb 47946 [(868,205), (867,229), (1249,206), (1258,230), (890,512)] (by decide +kernel)
private theorem r47947 : OptReplay.Span certDb 47947 47948 :=
  OptReplay.advanceRup certDb 47947 [(1114,63), (1079,119), (890,231), (46165,247), (32868,151), (978,143), (1258,228), (7367,238), (19271,512)] (by decide +kernel)
private theorem r47948 : OptReplay.Span certDb 47948 47949 :=
  OptReplay.advanceRup certDb 47948 [(7286,22), (35467,87), (1079,119), (7330,94), (6716,79), (40357,31), (44284,71), (42192,39), (42072,257), (7476,280), (7291,286), (44664,353), (3726,289), (392,263), (382,359), (20475,343), (42028,295), (41299,128), (16542,6), (23809,47), (39566,158), (47663,103), (45452,193), (7408,196), (47947,207), (1249,204), (957,213), (897,229), (1252,214), (1258,230), (5930,223), (46618,247), (44601,512)] (by decide +kernel)
private theorem r47949 : OptReplay.Span certDb 47949 47950 :=
  OptReplay.advanceRup certDb 47949 [(21384,482), (27416,467), (6938,75), (1096,115), (1248,460), (1263,500), (34806,477), (26531,512)] (by decide +kernel)
private theorem r47950 : OptReplay.Span certDb 47950 47951 :=
  OptReplay.advanceRup certDb 47950 [(47948,282), (47865,512)] (by decide +kernel)
private theorem r47951 : OptReplay.Span certDb 47951 47952 :=
  OptReplay.advanceRup certDb 47951 [(7305,46), (38968,15), (1109,79), (13938,38), (47690,23), (31235,55), (37699,103), (38635,30), (34823,86), (7312,310), (6711,95), (3294,351), (7333,512)] (by decide +kernel)
private theorem r47952 : OptReplay.Span certDb 47952 47953 :=
  OptReplay.advanceRup certDb 47952 [(40658,287), (17624,375), (44349,359), (3294,311), (589,295), (7486,512)] (by decide +kernel)
private theorem r47953 : OptReplay.Span certDb 47953 47954 :=
  OptReplay.advanceRup certDb 47953 [(1245,58), (37270,459), (27344,451), (41423,411), (18016,43), (31686,67), (42029,19), (47445,453), (45711,389), (47882,275), (7502,320), (47806,273), (47734,509), (47939,367), (47940,91), (38508,3), (47943,51), (47944,326), (47945,107), (7339,110), (42779,98), (47679,10), (41936,27), (47949,35), (47950,278), (682,263), (40051,303), (40658,287), (47942,71), (7305,46), (47951,290), (45535,283), (7291,30), (40357,23), (47952,351), (7333,94), (47905,87), (7014,7), (7272,512)] (by decide +kernel)
private theorem r47954 : OptReplay.Span certDb 47954 47955 :=
  OptReplay.advanceRup certDb 47954 [(42029,19), (1063,115), (44179,27), (32681,35), (47547,75), (20127,512)] (by decide +kernel)
private theorem r47955 : OptReplay.Span certDb 47955 47956 :=
  OptReplay.advanceRup certDb 47955 [(47945,107), (18016,43), (31686,67), (47855,367), (7339,110), (47942,71), (47857,327), (7319,512)] (by decide +kernel)
private theorem r47956 : OptReplay.Span certDb 47956 47957 :=
  OptReplay.advanceRup certDb 47956 [(37270,459), (27344,451), (41423,411), (1245,58), (47734,509), (18016,43), (21384,482), (47954,123), (47940,91), (38508,3), (47943,51), (47945,107), (31686,67), (42029,19), (45711,389), (47882,275), (47953,126), (47955,279), (7286,22), (47875,110), (40003,7), (1079,119), (40357,31), (1051,47), (23555,55), (42652,95), (7305,302), (7312,310), (7333,350), (3292,512)] (by decide +kernel)
private theorem r47957 : OptReplay.Span certDb 47957 47958 :=
  OptReplay.advanceRup certDb 47957 [(38508,3), (47943,51), (18016,43), (31686,67), (42029,19), (27344,451), (47882,275), (7286,22), (47875,110), (40003,7), (44284,71), (1079,119), (40357,31), (1051,47), (23555,55), (7319,326), (42652,95), (7305,302), (7312,310), (33780,286), (7333,350), (4783,512)] (by decide +kernel)
private theorem r47958 : OptReplay.Span certDb 47958 47959 :=
  OptReplay.advanceRup certDb 47958 [(41954,71), (47857,327), (7319,512)] (by decide +kernel)
private theorem r47959 : OptReplay.Span certDb 47959 47960 :=
  OptReplay.advanceRup certDb 47959 [(45711,389), (1245,58), (1724,505), (28597,507), (369,409), (27380,385), (2977,425), (2978,417), (27344,451), (41423,411), (7553,474), (41942,395), (277,449), (47748,323), (7502,320), (47765,258), (37270,459), (47766,307), (280,433), (21379,304), (2953,457), (42072,257), (28524,329), (7508,330), (47062,267), (2823,473), (47788,347), (47882,275), (47887,339), (31071,370), (47890,299), (47929,379), (7524,376), (47903,363), (47881,355), (47734,509), (21384,482), (36866,412), (47864,492), (40172,468), (47935,82), (42029,19), (31686,67), (18016,43), (47954,123), (47940,91), (38508,3), (47943,51), (47945,107), (42779,98), (47679,10), (47949,35), (41936,27), (47956,383), (7345,126), (47957,278), (47958,111), (7339,366), (509,327), (7319,70), (42014,39), (42663,95), (47852,287), (7333,350), (4212,295), (4205,335), (7296,290), (45535,283), (7291,30), (47853,114), (35075,15), (26022,75), (13956,512)] (by decide +kernel)
private theorem r47960 : OptReplay.Span certDb 47960 47961 :=
  OptReplay.advanceRup certDb 47960 [(1245,58), (47734,509), (47959,404), (41778,469), (46489,413), (35687,397), (31664,461), (36913,512)] (by decide +kernel)
private theorem r47961 : OptReplay.Span certDb 47961 47962 :=
  OptReplay.advanceRup certDb 47961 [(47958,111), (7339,366), (509,327), (7319,70), (42014,39), (42663,95), (38353,87), (47852,287), (7333,350), (4205,335), (13956,14), (35075,31), (33590,54), (41829,47), (7305,302), (13981,310), (4249,512)] (by decide +kernel)
private theorem r47962 : OptReplay.Span certDb 47962 47963 :=
  OptReplay.advanceRup certDb 47962 [(7339,366), (7319,70), (47681,103), (42014,39), (42663,95), (41960,47), (24109,79), (7333,350), (7305,302), (26604,319), (4211,287), (27535,335), (7475,310), (16620,358), (4187,512)] (by decide +kernel)
private theorem r47963 : OptReplay.Span certDb 47963 47964 :=
  OptReplay.advanceRup certDb 47963 [(42663,95), (41960,47), (7333,350), (7305,302), (4206,512)] (by decide +kernel)
private theorem r47964 : OptReplay.Span certDb 47964 47965 :=
  OptReplay.advanceRup certDb 47964 [(1249,204), (34830,247), (7416,200), (1264,244), (7439,240), (33255,221), (33032,214), (33816,238), (7426,216), (47522,175), (941,137), (847,161), (41297,512)] (by decide +kernel)
private theorem r47965 : OptReplay.Span certDb 47965 47966 :=
  OptReplay.advanceRup certDb 47965 [(1264,244), (7439,240), (33472,191), (33255,221), (7405,184), (7426,216), (805,249), (35183,153), (5708,233), (5728,225), (7350,128), (7434,236), (47774,512)] (by decide +kernel)
private theorem r47966 : OptReplay.Span certDb 47966 47967 :=
  OptReplay.advanceRup certDb 47966 [(7502,320), (47788,347), (47882,275), (7286,22), (38794,87), (40003,7), (47887,339), (31071,370), (47903,363), (47890,299), (47881,355), (47806,273), (28597,507), (47062,267), (42072,257), (28524,329), (7339,366), (47871,282), (45535,291), (7478,288), (714,313), (725,297), (499,369), (5062,337), (47962,326), (505,335), (47876,343), (23538,271), (47963,71), (47861,303), (16542,262), (7305,46), (19279,375), (7496,310), (681,295), (44966,319), (34707,287), (41829,55), (1057,63), (34730,15), (13956,94), (41368,39), (1047,119), (1055,31), (32527,79), (47964,206), (47965,246), (45880,239), (46163,231), (43577,191), (40725,215), (46162,158), (5626,151), (1261,236), (7405,184), (1246,188), (7420,208), (7370,144), (782,253), (5544,249), (7442,512)] (by decide +kernel)
private theorem r47967 : OptReplay.Span certDb 47967 47968 :=
  OptReplay.advanceRup certDb 47967 [(7502,320), (47788,347), (47882,275), (7286,22), (40003,7), (47887,339), (31071,370), (47890,299), (47966,110), (47757,31), (1051,47), (41954,71), (1045,119), (23555,55), (42652,95), (7305,302), (7319,326), (7312,310), (7333,350), (4783,287), (33780,512)] (by decide +kernel)
private theorem r47968 : OptReplay.Span certDb 47968 47969 :=
  OptReplay.advanceRup certDb 47968 [(40003,7), (47757,31), (1051,47), (1045,119), (23555,55), (42652,95), (7305,302), (7312,310), (7333,350), (3292,512)] (by decide +kernel)
private theorem r47969 : OptReplay.Span certDb 47969 47970 :=
  OptReplay.advanceRup certDb 47969 [(7502,320), (42072,257), (28524,329), (28597,507), (7524,376), (27347,264), (47788,347), (47882,275), (47887,339), (31071,370), (47903,363), (47890,299), (47881,355), (47062,267), (47961,279), (7286,22), (40003,7), (38794,87), (47967,382), (47968,111), (7339,366), (47962,326), (26669,375), (505,335), (47876,343), (47963,71), (38709,270), (16542,262), (3261,512)] (by decide +kernel)
private theorem r47970 : OptReplay.Span certDb 47970 47971 :=
  OptReplay.advanceRup certDb 47970 [(42192,39), (26669,375), (505,335), (3251,287), (38709,270), (512,303), (3261,263), (7305,46), (22181,351), (47690,290), (7333,94), (13992,86), (45535,283), (20164,31), (7291,512)] (by decide +kernel)
private theorem r47971 : OptReplay.Span certDb 47971 47972 :=
  OptReplay.advanceRup certDb 47971 [(1249,204), (42694,222), (40321,190), (33715,231), (39248,512)] (by decide +kernel)
private theorem r47972 : OptReplay.Span certDb 47972 47973 :=
  OptReplay.advanceRup certDb 47972 [(1249,204), (1264,244), (33832,238), (7439,240), (47971,237), (7434,232), (877,225), (880,169), (5717,153), (7431,230), (7391,174), (7377,158), (5790,512)] (by decide +kernel)
private theorem r47973 : OptReplay.Span certDb 47973 47974 :=
  OptReplay.advanceRup certDb 47973 [(7434,232), (1261,238), (877,225), (34017,231), (7431,512)] (by decide +kernel)
private theorem r47974 : OptReplay.Span certDb 47974 47975 :=
  OptReplay.advanceRup certDb 47974 [(1249,204), (7416,200), (47972,246), (47973,236), (870,141), (42325,245), (34610,189), (1246,190), (44857,151), (33357,239), (8883,512)] (by decide +kernel)
private theorem r47975 : OptReplay.Span certDb 47975 47976 :=
  OptReplay.advanceRup certDb 47975 [(45880,239), (46163,231), (43577,191), (33863,223), (40725,215), (46162,158), (1261,236), (1246,188), (5326,255), (5643,245), (5849,221), (782,253), (16486,512)] (by decide +kernel)
private theorem r47976 : OptReplay.Span certDb 47976 47977 :=
  OptReplay.advanceRup certDb 47976 [(7319,70), (42086,55), (1170,87), (46556,15), (42192,39), (16620,102), (34982,63), (39253,31), (6510,119), (47974,206), (33074,212), (47975,247), (1264,244), (33472,191), (33024,214), (33518,239), (45814,151), (47181,512)] (by decide +kernel)
private theorem r47977 : OptReplay.Span certDb 47977 47978 :=
  OptReplay.advanceRup certDb 47977 [(42072,257), (28524,329), (27347,264), (7339,366), (45915,359), (26669,375), (47855,279), (7286,22), (47970,327), (7319,70), (46556,15), (1170,87), (47868,282), (42086,55), (13992,350), (45535,291), (7312,310), (33723,287), (3237,335), (3292,303), (7478,288), (13956,94), (725,297), (499,369), (3683,353), (3726,281), (47976,78), (1147,512)] (by decide +kernel)
private theorem r47978 : OptReplay.Span certDb 47978 47979 :=
  OptReplay.advanceRup certDb 47978 [(7345,382), (7312,310), (39259,279), (7286,22), (42192,39), (44284,71), (40357,31), (1114,63), (7319,326), (38488,7), (47970,367), (38708,270), (45514,343), (16542,262), (40019,351), (33942,375), (13992,512)] (by decide +kernel)
private theorem r47979 : OptReplay.Span certDb 47979 47980 :=
  OptReplay.advanceRup certDb 47979 [(44587,103), (44284,71), (23654,47), (7319,326), (7305,302), (38856,359), (25941,512)] (by decide +kernel)
private theorem r47980 : OptReplay.Span certDb 47980 47981 :=
  OptReplay.advanceRup certDb 47980 [(47979,23), (7286,278), (47941,71), (47952,327), (7319,512)] (by decide +kernel)
private theorem r47981 : OptReplay.Span certDb 47981 47982 :=
  OptReplay.advanceRup certDb 47981 [(7345,382), (47978,54), (47980,351), (7333,94), (13992,374), (46559,71), (34628,343), (7319,326), (36025,335), (40423,263), (24855,279), (16542,6), (7286,22), (23809,47), (7305,302), (13981,310), (3225,512)] (by decide +kernel)
private theorem r47982 : OptReplay.Span certDb 47982 47983 :=
  OptReplay.advanceRup certDb 47982 [(1245,58), (1163,91), (28597,507), (7524,376), (27344,451), (7502,320), (47788,347), (47882,275), (47887,339), (31071,370), (47903,363), (47890,299), (47881,355), (47062,267), (21384,482), (27416,467), (1251,82), (42029,19), (31686,67), (18016,43), (42026,75), (6436,123), (38508,3), (1248,460), (23289,115), (47943,51), (26780,107), (1263,500), (43056,27), (25714,493), (34369,477), (47969,127), (7345,382), (47977,110), (47981,86), (35467,23), (7286,278), (47855,367), (47941,71), (7319,326), (47952,351), (682,263), (40051,303), (7333,94), (47951,290), (47905,512)] (by decide +kernel)
private theorem r47983 : OptReplay.Span certDb 47983 47984 :=
  OptReplay.advanceRup certDb 47983 [(41778,405), (7563,428), (260,461), (46616,477), (46861,452), (38332,412), (28636,396), (2910,512)] (by decide +kernel)
private theorem r47984 : OptReplay.Span certDb 47984 47985 :=
  OptReplay.advanceRup certDb 47984 [(369,409), (27380,385), (2977,425), (2978,417), (27344,451), (41423,411), (7553,474), (41942,395), (277,449), (47748,323), (7502,320), (47765,258), (37270,459), (47766,307), (280,433), (21379,304), (28597,507), (1724,505), (2953,457), (42072,257), (28524,329), (7508,330), (47062,267), (2823,473), (47788,347), (47882,275), (47887,339), (31071,370), (47890,299), (47929,379), (47734,509), (21384,482), (25190,426), (169,489), (125,497), (1245,58), (47960,421), (1239,34), (1163,91), (47982,468), (41778,405), (47983,492), (40349,413), (47445,453), (36866,388), (7555,476), (45716,512)] (by decide +kernel)
private theorem r47985 : OptReplay.Span certDb 47985 47986 :=
  OptReplay.advanceRup certDb 47985 [(27528,413), (1239,34), (1236,26), (6666,512)] (by decide +kernel)
private theorem r47986 : OptReplay.Span certDb 47986 47987 :=
  OptReplay.advanceRup certDb 47986 [(25396,429), (27328,501), (36408,405), (23575,461), (1263,114), (1248,74), (26022,83), (1251,468), (24597,477), (34786,437), (47985,420), (2262,485), (2320,397), (40577,90), (23374,35), (1099,11), (32485,43), (37203,3), (7268,512)] (by decide +kernel)
private theorem r47987 : OptReplay.Span certDb 47987 47988 :=
  OptReplay.advanceRup certDb 47987 [(1239,420), (41450,501), (45711,389), (22497,413), (31661,468), (1263,114), (1236,26), (36869,461), (47579,98), (26564,512)] (by decide +kernel)
private theorem r47988 : OptReplay.Span certDb 47988 47989 :=
  OptReplay.advanceRup certDb 47988 [(35467,23), (44349,359), (40051,303), (7336,102), (7305,46), (38423,14), (38968,512)] (by decide +kernel)
private theorem r47989 : OptReplay.Span certDb 47989 47990 :=
  OptReplay.advanceRup certDb 47989 [(35467,23), (7286,278), (47988,327), (7319,70), (45746,7), (1107,103), (47906,359), (7336,512)] (by decide +kernel)
private theorem r47990 : OptReplay.Span certDb 47990 47991 :=
  OptReplay.advanceRup certDb 47990 [(45746,7), (1107,103), (47906,359), (7336,512)] (by decide +kernel)
private theorem r47991 : OptReplay.Span certDb 47991 47992 :=
  OptReplay.advanceRup certDb 47991 [(47989,87), (7286,278), (47990,71), (7319,326), (7272,6), (44349,359), (40051,303), (7336,102), (7305,46), (6705,512)] (by decide +kernel)
private theorem r47992 : OptReplay.Span certDb 47992 47993 :=
  OptReplay.advanceRup certDb 47992 [(27738,15), (1114,63), (40357,31), (1079,119), (44284,71), (42192,39), (46165,247), (33074,212), (7439,240), (32935,221), (44189,253), (7426,216), (7442,248), (797,512)] (by decide +kernel)
private theorem r47993 : OptReplay.Span certDb 47993 47994 :=
  OptReplay.advanceRup certDb 47993 [(7442,248), (35103,231), (803,225), (7431,512)] (by decide +kernel)
private theorem r47994 : OptReplay.Span certDb 47994 47995 :=
  OptReplay.advanceRup certDb 47994 [(1264,244), (7439,240), (33514,213), (47993,252), (36480,221), (44738,173), (47081,512)] (by decide +kernel)
private theorem r47995 : OptReplay.Span certDb 47995 47996 :=
  OptReplay.advanceRup certDb 47995 [(44410,310), (1114,63), (40357,31), (1079,119), (44284,71), (42192,39), (47952,351), (44349,359), (682,263), (40051,303), (460,375), (5085,335), (698,319), (7336,102), (41299,128), (7305,46), (47690,290), (44587,55), (45535,283), (7476,280), (715,313), (44664,353), (3629,369), (47992,207), (1249,204), (7416,200), (47994,246), (47556,238), (36328,223), (34017,231), (33357,191), (7427,216), (7431,224), (7405,184), (5997,512)] (by decide +kernel)
private theorem r47996 : OptReplay.Span certDb 47996 47997 :=
  OptReplay.advanceRup certDb 47996 [(40357,31), (44284,71), (44587,55), (47663,7), (13959,318), (46388,263), (16542,342), (3307,512)] (by decide +kernel)
private theorem r47997 : OptReplay.Span certDb 47997 47998 :=
  OptReplay.advanceRup certDb 47997 [(7336,358), (24876,47), (41833,303), (7305,512)] (by decide +kernel)
private theorem r47998 : OptReplay.Span certDb 47998 47999 :=
  OptReplay.advanceRup certDb 47998 [(47989,87), (47991,22), (42192,39), (44284,71), (1079,119), (27738,15), (7319,326), (7330,94), (7278,270), (42247,79), (44410,310), (47995,279), (47997,102), (44587,55), (47663,7), (47996,282), (45535,291), (42037,295), (23143,359), (16600,374), (34628,343), (40423,263), (16542,512)] (by decide +kernel)
private theorem r47999 : OptReplay.Span certDb 47999 48000 :=
  OptReplay.advanceRup certDb 47999 [(42192,39), (7330,94), (46560,15), (7278,270), (7271,46), (42037,295), (44600,326), (44426,335), (13987,70), (42086,55), (16600,374), (40423,263), (34663,303), (47690,512)] (by decide +kernel)
private theorem r48000 : OptReplay.Span certDb 48000 48001 :=
  OptReplay.advanceRup certDb 48000 [(7336,102), (42192,39), (47999,118), (6510,71), (42159,15), (13987,334), (7278,270), (44426,512)] (by decide +kernel)
private theorem r48001 : OptReplay.Span certDb 48001 48002 :=
  OptReplay.advanceRup certDb 48001 [(6510,71), (41797,63), (1089,55), (33494,31), (13987,334), (13959,318), (3320,512)] (by decide +kernel)
private theorem r48002 : OptReplay.Span certDb 48002 48003 :=
  OptReplay.advanceRup certDb 48002 [(13987,334), (46590,343), (3322,263), (16542,512)] (by decide +kernel)
private theorem r48003 : OptReplay.Span certDb 48003 48004 :=
  OptReplay.advanceRup certDb 48003 [(1249,204), (7416,200), (47994,246), (47973,236), (869,173), (47789,169), (7390,512)] (by decide +kernel)
private theorem r48004 : OptReplay.Span certDb 48004 48005 :=
  OptReplay.advanceRup certDb 48004 [(7336,102), (47663,7), (42192,39), (48000,290), (45535,283), (7476,280), (44664,353), (3629,369), (48001,119), (7330,94), (46560,15), (7278,270), (44600,326), (48002,70), (42086,55), (34982,63), (39253,31), (46388,263), (42216,375), (13959,318), (41299,128), (41461,335), (48003,206), (33074,212), (47975,247), (1264,244), (33472,191), (33024,214), (33518,239), (47181,150), (45814,512)] (by decide +kernel)
private theorem r48005 : OptReplay.Span certDb 48005 48006 :=
  OptReplay.advanceRup certDb 48005 [(7312,54), (45621,71), (6903,15), (7319,326), (7278,270), (44410,512)] (by decide +kernel)
private theorem r48006 : OptReplay.Span certDb 48006 48007 :=
  OptReplay.advanceRup certDb 48006 [(42192,39), (7336,102), (48005,310), (48004,78), (41563,94), (42247,512)] (by decide +kernel)
private theorem r48007 : OptReplay.Span certDb 48007 48008 :=
  OptReplay.advanceRup certDb 48007 [(7345,382), (382,287), (37472,303), (7305,46), (383,263), (45915,367), (48005,310), (17709,326), (4524,343), (3277,319), (16609,62), (34982,71), (6897,7), (16542,512)] (by decide +kernel)
private theorem r48008 : OptReplay.Span certDb 48008 48009 :=
  OptReplay.advanceRup certDb 48008 [(42192,39), (7345,382), (48006,358), (45915,367), (382,287), (37472,303), (7305,46), (48007,103), (24876,118), (23654,55), (41797,63), (7312,310), (16609,318), (3277,512)] (by decide +kernel)
private theorem r48009 : OptReplay.Span certDb 48009 48010 :=
  OptReplay.advanceRup certDb 48009 [(383,263), (37472,303), (7305,46), (47690,512)] (by decide +kernel)
private theorem r48010 : OptReplay.Span certDb 48010 48011 :=
  OptReplay.advanceRup certDb 48010 [(42192,39), (7345,382), (48008,86), (27462,55), (1170,71), (1087,119), (46591,31), (7312,310), (7299,102), (7319,326), (34214,287), (38708,270), (42021,295), (34969,319), (13959,282), (45535,291), (48009,359), (32012,334), (16600,374), (3214,512)] (by decide +kernel)
private theorem r48011 : OptReplay.Span certDb 48011 48012 :=
  OptReplay.advanceRup certDb 48011 [(42192,39), (7345,382), (7336,102), (48005,310), (698,319), (3337,303), (3255,367), (7305,46), (16609,62), (47548,15), (34982,71), (7278,270), (7319,326), (13987,334), (5085,512)] (by decide +kernel)
private theorem r48012 : OptReplay.Span certDb 48012 48013 :=
  OptReplay.advanceRup certDb 48012 [(7345,382), (48010,278), (48011,358), (44349,327), (3281,311), (7319,70), (7312,54), (42086,512)] (by decide +kernel)
private theorem r48013 : OptReplay.Span certDb 48013 48014 :=
  OptReplay.advanceRup certDb 48013 [(45006,375), (44349,327), (3281,311), (3279,319), (13950,270), (45824,351), (4538,335), (32351,295), (7487,512)] (by decide +kernel)
private theorem r48014 : OptReplay.Span certDb 48014 48015 :=
  OptReplay.advanceRup certDb 48014 [(45621,71), (37779,47), (7319,326), (7305,302), (40051,512)] (by decide +kernel)
private theorem r48015 : OptReplay.Span certDb 48015 48016 :=
  OptReplay.advanceRup certDb 48015 [(7345,382), (47998,111), (48012,23), (7286,278), (48013,359), (7336,102), (48014,55), (7312,310), (698,319), (27624,375), (3337,303), (3255,367), (13950,270), (16609,62), (41465,326), (5085,335), (34982,71), (13987,512)] (by decide +kernel)
private theorem r48016 : OptReplay.Span certDb 48016 48017 :=
  OptReplay.advanceRup certDb 48016 [(48013,359), (7336,102), (47681,71), (47092,55), (7319,326), (13987,334), (7312,310), (38708,270), (5085,512)] (by decide +kernel)
private theorem r48017 : OptReplay.Span certDb 48017 48018 :=
  OptReplay.advanceRup certDb 48017 [(7336,102), (47681,71), (47092,55), (7319,326), (13987,334), (7312,310), (23641,271), (509,367), (45789,512)] (by decide +kernel)
private theorem r48018 : OptReplay.Span certDb 48018 48019 :=
  OptReplay.advanceRup certDb 48018 [(39261,271), (27624,375), (13950,512)] (by decide +kernel)
private theorem r48019 : OptReplay.Span certDb 48019 48020 :=
  OptReplay.advanceRup certDb 48019 [(7286,278), (48016,383), (48017,358), (48018,311), (7312,54), (36157,87), (41829,47), (7305,302), (13981,334), (23909,350), (3793,375), (665,271), (13950,512)] (by decide +kernel)
private theorem r48020 : OptReplay.Span certDb 48020 48021 :=
  OptReplay.advanceRup certDb 48020 [(38794,87), (7312,54), (47092,103), (37698,31), (42005,95), (37850,47), (7336,358), (7305,302), (13981,334), (4532,319), (4536,263), (547,327), (13940,282), (7319,70), (45535,291), (42014,39), (13973,512)] (by decide +kernel)
private theorem r48021 : OptReplay.Span certDb 48021 48022 :=
  OptReplay.advanceRup certDb 48021 [(24432,327), (7319,70), (47681,103), (42014,39), (42663,95), (41960,47), (19068,119), (24109,79), (7305,302), (39735,31), (695,319), (4557,263), (13973,290), (13940,282), (45535,512)] (by decide +kernel)
private theorem r48022 : OptReplay.Span certDb 48022 48023 :=
  OptReplay.advanceRup certDb 48022 [(48020,310), (48021,359), (7336,102), (47681,71), (42033,15), (7319,326), (7278,270), (45557,512)] (by decide +kernel)
private theorem r48023 : OptReplay.Span certDb 48023 48024 :=
  OptReplay.advanceRup certDb 48023 [(38794,87), (40003,7), (7336,102), (47681,71), (42033,15), (7319,326), (13987,334), (7278,270), (48002,278), (41529,512)] (by decide +kernel)
private theorem r48024 : OptReplay.Span certDb 48024 48025 :=
  OptReplay.advanceRup certDb 48024 [(38794,87), (40003,7), (48023,358), (383,263), (3281,279), (3269,343), (3280,303), (16542,70), (7305,46), (41960,512)] (by decide +kernel)
private theorem r48025 : OptReplay.Span certDb 48025 48026 :=
  OptReplay.advanceRup certDb 48025 [(48019,22), (38794,87), (48022,382), (48024,311), (7312,54), (47092,103), (42005,95), (37850,47), (7336,358), (7305,302), (41833,512)] (by decide +kernel)
private theorem r48026 : OptReplay.Span certDb 48026 48027 :=
  OptReplay.advanceRup certDb 48026 [(48025,110), (44532,103), (38355,87), (1051,47), (34743,15), (41954,71), (7336,358), (7305,302), (7278,270), (7319,326), (41833,383), (37265,512)] (by decide +kernel)
private theorem r48027 : OptReplay.Span certDb 48027 48028 :=
  OptReplay.advanceRup certDb 48027 [(28597,507), (7524,376), (27344,451), (7502,320), (42072,257), (28524,329), (7508,330), (47788,347), (47887,339), (31071,370), (47903,363), (47890,299), (47881,355), (47062,267), (31210,345), (47987,34), (1163,59), (43591,99), (35316,43), (25633,115), (45500,51), (1165,11), (41832,3), (1263,500), (19873,413), (33999,429), (1236,26), (44179,123), (45070,106), (47582,75), (7064,19), (6800,67), (43025,82), (34535,477), (41834,436), (43680,453), (93,469), (48015,126), (48026,512)] (by decide +kernel)
private theorem r48028 : OptReplay.Span certDb 48028 48029 :=
  OptReplay.advanceRup certDb 48028 [(44591,123), (21384,482), (27416,467), (27344,451), (41423,411), (37270,459), (1263,500), (7329,82), (7297,34), (40285,58), (18016,43), (26780,512)] (by decide +kernel)
private theorem r48029 : OptReplay.Span certDb 48029 48030 :=
  OptReplay.advanceRup certDb 48029 [(7320,106), (37270,459), (1248,460), (47734,509), (27344,451), (41423,411), (18022,429), (48028,114), (22665,501), (23669,59), (17708,453), (32745,405), (36430,468), (20104,477), (16479,420), (37049,512)] (by decide +kernel)
private theorem r48030 : OptReplay.Span certDb 48030 48031 :=
  OptReplay.advanceRup certDb 48030 [(7320,106), (44591,123), (37270,459), (1248,460), (48029,10), (21564,3), (35067,115), (7270,26), (1263,500), (41936,59), (37820,512)] (by decide +kernel)
private theorem r48031 : OptReplay.Span certDb 48031 48032 :=
  OptReplay.advanceRup certDb 48031 [(37265,382), (3283,512)] (by decide +kernel)
private theorem r48032 : OptReplay.Span certDb 48032 48033 :=
  OptReplay.advanceRup certDb 48032 [(44532,103), (1051,47), (34743,15), (41954,71), (7336,358), (7305,302), (7278,270), (7319,326), (48031,512)] (by decide +kernel)
private theorem r48033 : OptReplay.Span certDb 48033 48034 :=
  OptReplay.advanceRup certDb 48033 [(35075,31), (46560,95), (7321,78), (45736,55), (6316,63), (42591,174), (44193,207), (22849,236), (38781,239), (7416,200), (47789,169), (7435,232), (7390,172), (41895,249), (783,253), (7442,512)] (by decide +kernel)
private theorem r48034 : OptReplay.Span certDb 48034 48035 :=
  OptReplay.advanceRup certDb 48034 [(47789,169), (869,173), (7390,512)] (by decide +kernel)
private theorem r48035 : OptReplay.Span certDb 48035 48036 :=
  OptReplay.advanceRup certDb 48035 [(44591,123), (24431,263), (504,367), (547,335), (36668,383), (4525,343), (48031,271), (41299,128), (7278,14), (46560,95), (35075,31), (7333,350), (31861,375), (13950,22), (38794,87), (42033,103), (37900,47), (44129,119), (44127,282), (45535,291), (7478,288), (499,369), (48033,70), (42014,39), (24109,79), (19062,63), (41830,207), (1249,204), (7416,200), (36263,229), (1258,230), (42048,190), (40516,255), (48034,237), (7434,232), (1261,238), (41319,223), (34017,247), (7439,240), (45615,512)] (by decide +kernel)
private theorem r48036 : OptReplay.Span certDb 48036 48037 :=
  OptReplay.advanceRup certDb 48036 [(929,157), (928,197), (7376,152), (7408,192), (39282,512)] (by decide +kernel)
private theorem r48037 : OptReplay.Span certDb 48037 48038 :=
  OptReplay.advanceRup certDb 48037 [(36263,229), (48034,237), (1258,230), (7434,232), (1261,238), (34017,247), (48036,221), (1255,222), (33715,62), (33695,54), (41319,30), (34111,512)] (by decide +kernel)
private theorem r48038 : OptReplay.Span certDb 48038 48039 :=
  OptReplay.advanceRup certDb 48038 [(47681,103), (1258,228), (23560,63), (1246,188), (5967,181), (5658,245), (933,165), (41272,512)] (by decide +kernel)
private theorem r48039 : OptReplay.Span certDb 48039 48040 :=
  OptReplay.advanceRup certDb 48039 [(1246,188), (30355,197), (17230,245), (5967,181), (787,253), (933,165), (6052,213), (7408,192), (7380,160), (46972,133), (40557,512)] (by decide +kernel)
private theorem r48040 : OptReplay.Span certDb 48040 48041 :=
  OptReplay.advanceRup certDb 48040 [(1249,206), (38353,87), (42663,95), (42014,39), (47681,103), (33742,231), (857,199), (45880,247), (858,175), (42061,223), (36486,191), (41267,166), (1258,228), (1255,220), (48038,54), (37698,31), (41829,47), (40846,14), (1243,172), (33718,214), (45814,151), (48039,62), (6563,119), (19062,23), (1264,244), (36480,253), (1234,148), (5671,133), (7442,248), (47066,225), (14006,152), (812,512)] (by decide +kernel)
private theorem r48041 : OptReplay.Span certDb 48041 48042 :=
  OptReplay.advanceRup certDb 48041 [(47789,169), (7390,172), (783,253), (40610,181), (7442,248), (14052,208), (808,512)] (by decide +kernel)
private theorem r48042 : OptReplay.Span certDb 48042 48043 :=
  OptReplay.advanceRup certDb 48042 [(38353,87), (42663,95), (42014,39), (47681,103), (41299,128), (48037,205), (48041,237), (1261,238), (48040,78), (33605,31), (24109,23), (7286,278), (48013,383), (13940,282), (45535,291), (13973,318), (42228,375), (5256,271), (13950,512)] (by decide +kernel)
private theorem r48043 : OptReplay.Span certDb 48043 48044 :=
  OptReplay.advanceRup certDb 48043 [(34017,247), (33715,223), (862,175), (1264,244), (1255,220), (1243,172), (5674,512)] (by decide +kernel)
private theorem r48044 : OptReplay.Span certDb 48044 48045 :=
  OptReplay.advanceRup certDb 48044 [(44591,123), (48035,327), (7319,70), (47681,103), (42014,39), (42663,95), (38353,87), (48042,262), (4192,367), (3787,375), (4536,335), (729,271), (7278,14), (13950,22), (35075,31), (37900,47), (44129,119), (24109,79), (19062,63), (41830,207), (1249,204), (7416,200), (36263,229), (1258,230), (42048,190), (48043,239), (1261,236), (7435,232), (868,197), (879,193), (7408,512)] (by decide +kernel)
private theorem r48045 : OptReplay.Span certDb 48045 48046 :=
  OptReplay.advanceRup certDb 48045 [(45810,383), (22897,327), (39422,311), (7319,70), (38059,279), (41960,23), (7286,512)] (by decide +kernel)
private theorem r48046 : OptReplay.Span certDb 48046 48047 :=
  OptReplay.advanceRup certDb 48046 [(48032,111), (7320,106), (48044,303), (7305,46), (1056,87), (41829,55), (34730,15), (7278,270), (48045,351), (7333,94), (42663,71), (41368,39), (1055,31), (32527,79), (7319,326), (504,367), (547,335), (37994,287), (23143,290), (42684,512)] (by decide +kernel)
private theorem r48047 : OptReplay.Span certDb 48047 48048 :=
  OptReplay.advanceRup certDb 48047 [(7320,106), (37270,459), (1248,460), (27344,451), (41423,411), (21384,482), (27416,467), (7553,474), (25190,426), (19518,402), (47734,509), (47986,493), (7502,320), (42072,257), (28524,329), (7508,330), (47887,339), (47882,275), (47881,355), (28597,507), (47062,267), (47717,361), (48030,50), (38415,11), (18281,413), (23055,26), (18022,429), (43514,43), (1208,59), (27405,34), (1102,115), (38690,3), (1263,500), (45496,421), (46127,388), (18223,485), (40549,397), (19423,476), (20256,469), (221,453), (22764,437), (48032,111), (48046,359), (7336,102), (47681,71), (34721,7), (7319,326), (13987,334), (46590,343), (38692,351), (7333,94), (46560,15), (1053,87), (7278,270), (5085,279), (5074,319), (16542,262), (28024,512)] (by decide +kernel)
private theorem r48048 : OptReplay.Span certDb 48048 48049 :=
  OptReplay.advanceRup certDb 48048 [(37270,459), (1248,460), (7320,106), (48047,18), (26675,59), (45754,512)] (by decide +kernel)
private theorem r48049 : OptReplay.Span certDb 48049 48050 :=
  OptReplay.advanceRup certDb 48049 [(42777,83), (1123,107), (43463,123), (38686,35), (39787,51), (45442,26), (34522,10), (46099,512)] (by decide +kernel)
private theorem r48050 : OptReplay.Span certDb 48050 48051 :=
  OptReplay.advanceRup certDb 48050 [(44219,43), (28458,27), (28439,83), (28449,50), (25392,58), (47888,512)] (by decide +kernel)
private theorem r48051 : OptReplay.Span certDb 48051 48052 :=
  OptReplay.advanceRup certDb 48051 [(46560,15), (1047,119), (1055,31), (40848,7), (42005,55), (1053,87), (7278,270), (42652,111), (7312,310), (7328,342), (7339,366), (4222,512)] (by decide +kernel)
private theorem r48052 : OptReplay.Span certDb 48052 48053 :=
  OptReplay.advanceRup certDb 48052 [(38967,262), (34710,343), (755,279), (7328,86), (7286,22), (38794,512)] (by decide +kernel)
private theorem r48053 : OptReplay.Span certDb 48053 48054 :=
  OptReplay.advanceRup certDb 48053 [(38794,23), (36157,55), (38353,71), (7286,278), (7312,310), (40020,263), (44107,512)] (by decide +kernel)
private theorem r48054 : OptReplay.Span certDb 48054 48055 :=
  OptReplay.advanceRup certDb 48054 [(7339,366), (48053,87), (7328,342), (4174,359), (583,335), (7336,102), (13987,70), (47681,512)] (by decide +kernel)
private theorem r48055 : OptReplay.Span certDb 48055 48056 :=
  OptReplay.advanceRup certDb 48055 [(37808,3), (37270,459), (1248,460), (27344,451), (41423,411), (21384,482), (48050,11), (23055,26), (8880,396), (47679,42), (7279,114), (44179,123), (31451,421), (25944,83), (1239,34), (1102,51), (48051,95), (7333,350), (48054,110), (44532,103), (38355,87), (1051,47), (1050,63), (34743,15), (7336,358), (7328,342), (42006,310), (7278,270), (39422,512)] (by decide +kernel)
private theorem r48056 : OptReplay.Span certDb 48056 48057 :=
  OptReplay.advanceRup certDb 48056 [(37270,459), (27344,451), (41423,411), (21384,482), (27416,467), (7553,474), (25190,426), (19518,402), (47734,509), (47986,493), (41942,395), (7502,320), (21379,304), (28597,507), (42072,257), (28524,329), (7508,330), (47062,267), (47788,347), (47882,275), (47887,339), (31071,370), (47890,299), (47929,379), (47903,363), (47881,355), (1248,460), (48048,66), (23544,477), (48049,19), (48055,106), (45032,59), (38357,11), (45703,51), (8880,396), (31451,421), (1239,34), (6830,43), (45560,83), (7306,512)] (by decide +kernel)
private theorem r48057 : OptReplay.Span certDb 48057 48058 :=
  OptReplay.advanceRup certDb 48057 [(45049,107), (23055,26), (41993,83), (7174,35), (37553,512)] (by decide +kernel)
private theorem r48058 : OptReplay.Span certDb 48058 48059 :=
  OptReplay.advanceRup certDb 48058 [(6662,115), (43194,35), (1263,500), (41450,512)] (by decide +kernel)
private theorem r48059 : OptReplay.Span certDb 48059 48060 :=
  OptReplay.advanceRup certDb 48059 [(44532,103), (41949,22), (44438,7), (34743,15), (7336,358), (23555,55), (7278,270), (39422,311), (7312,512)] (by decide +kernel)
private theorem r48060 : OptReplay.Span certDb 48060 48061 :=
  OptReplay.advanceRup certDb 48060 [(48051,95), (7333,350), (4174,343), (7328,86), (42020,310), (38794,23), (4188,279), (7286,512)] (by decide +kernel)
private theorem r48061 : OptReplay.Span certDb 48061 48062 :=
  OptReplay.advanceRup certDb 48061 [(1189,51), (7279,114), (21379,304), (1251,468), (17945,429), (41473,123), (41472,35), (1239,420), (48051,95), (43681,437), (7333,350), (48059,111), (7339,366), (48052,271), (7278,14), (35075,31), (31849,7), (48060,359), (7336,102), (47681,71), (47092,55), (1046,119), (42033,23), (33558,47), (7312,310), (7286,278), (7288,62), (7272,86), (633,343), (698,319), (6316,79), (6324,39), (45642,191), (45737,290), (45662,236), (45535,283), (19043,229), (7476,280), (17273,173), (5052,337), (715,313), (7390,168), (1243,174), (7405,184), (809,249), (1010,177), (42464,204), (7442,252), (7400,180), (5421,512)] (by decide +kernel)
private theorem r48062 : OptReplay.Span certDb 48062 48063 :=
  OptReplay.advanceRup certDb 48062 [(45049,107), (41993,83), (41472,35), (36793,59), (23249,19), (48061,512)] (by decide +kernel)
private theorem r48063 : OptReplay.Span certDb 48063 48064 :=
  OptReplay.advanceRup certDb 48063 [(37270,459), (27344,451), (41423,411), (21384,482), (27416,467), (7553,474), (25190,426), (19518,402), (47734,509), (47986,493), (21379,304), (42072,257), (28524,329), (7508,330), (37808,3), (45049,107), (48058,11), (48057,461), (48062,43), (47679,18), (7268,34), (37540,512)] (by decide +kernel)
private theorem r48064 : OptReplay.Span certDb 48064 48065 :=
  OptReplay.advanceRup certDb 48064 [(40685,27), (1236,412), (33459,115), (25337,501), (1263,512)] (by decide +kernel)
private theorem r48065 : OptReplay.Span certDb 48065 48066 :=
  OptReplay.advanceRup certDb 48065 [(27344,451), (7553,474), (21384,482), (27416,467), (19518,402), (41993,83), (7339,366), (1251,468), (47884,279), (41778,405), (17945,429), (48064,19), (7269,2), (7286,22), (47877,50), (1190,27), (23652,35), (6450,123), (1239,420), (23225,512)] (by decide +kernel)
private theorem r48066 : OptReplay.Span certDb 48066 48067 :=
  OptReplay.advanceRup certDb 48066 [(26022,115), (1177,51), (1263,500), (34002,512)] (by decide +kernel)
private theorem r48067 : OptReplay.Span certDb 48067 48068 :=
  OptReplay.advanceRup certDb 48067 [(21384,482), (27416,467), (27344,451), (7553,474), (48032,111), (48065,106), (48066,83), (1251,468), (27869,34), (17891,501), (6590,115), (1263,512)] (by decide +kernel)
private theorem r48068 : OptReplay.Span certDb 48068 48069 :=
  OptReplay.advanceRup certDb 48068 [(37270,459), (27344,451), (41423,411), (21384,482), (27416,467), (7553,474), (25190,426), (19518,402), (47734,509), (47986,493), (28597,507), (48067,42), (1178,83), (1120,107), (1189,51), (41472,35), (37819,58), (34514,26), (32778,512)] (by decide +kernel)
private theorem r48069 : OptReplay.Span certDb 48069 48070 :=
  OptReplay.advanceRup certDb 48069 [(37270,459), (27344,451), (41423,411), (21384,482), (27416,467), (7553,474), (25190,426), (19518,402), (47734,509), (47986,493), (41942,395), (7502,320), (21379,304), (28597,507), (42072,257), (28524,329), (7508,330), (47062,267), (47788,347), (47882,275), (47887,339), (31071,370), (47890,299), (47929,379), (47903,363), (47881,355), (48056,74), (48063,67), (48068,10), (1121,107), (40774,27), (1236,412), (22497,421), (224,477), (1239,34), (34681,83), (7183,59), (43352,51), (1251,468), (16479,452), (21682,512)] (by decide +kernel)
private theorem r48070 : OptReplay.Span certDb 48070 48071 :=
  OptReplay.advanceRup certDb 48070 [(44219,43), (40774,27), (48064,19), (1236,412), (7269,2), (22497,421), (45097,58), (1239,34), (7183,512)] (by decide +kernel)
private theorem r48071 : OptReplay.Span certDb 48071 48072 :=
  OptReplay.advanceRup certDb 48071 [(7339,366), (47931,326), (47855,279), (26669,375), (505,335), (3251,287), (32543,310), (38708,270), (40384,303), (7286,22), (4217,343), (3261,263), (7305,46), (42192,39), (47933,282), (7328,86), (41299,128), (47548,15), (45535,291), (27462,55), (1170,71), (1087,119), (46591,31), (24880,63), (33272,247), (7478,288), (33256,221), (1264,244), (499,369), (7426,216), (7439,240), (21815,193), (847,161), (797,249), (7408,196), (7380,164), (7442,252), (5402,512)] (by decide +kernel)
private theorem r48072 : OptReplay.Span certDb 48072 48073 :=
  OptReplay.advanceRup certDb 48072 [(27344,451), (41423,411), (48070,11), (41778,405), (7502,320), (42072,257), (28524,329), (28597,507), (7524,376), (27347,264), (37270,459), (7508,330), (31210,345), (21384,482), (41472,43), (48064,19), (47679,2), (23652,51), (23235,58), (6459,123), (7241,27), (23069,461), (23225,421), (7345,382), (1236,412), (37898,477), (2904,453), (48071,110), (47989,87), (47991,22), (47912,359), (7328,342), (42192,39), (44284,71), (1079,119), (40357,31), (1114,63), (27738,15), (7336,102), (20124,319), (384,351), (36020,263), (34628,375), (7319,326), (7278,270), (1106,79), (44587,55), (26875,303), (41299,128), (46590,335), (37334,287), (7291,282), (45535,291), (7478,288), (714,313), (725,297), (499,369), (3683,353), (47992,207), (1249,204), (7416,200), (47994,246), (47556,238), (38784,175), (36328,223), (33357,191), (7391,168), (7427,216), (7405,184), (6095,512)] (by decide +kernel)
private theorem r48073 : OptReplay.Span certDb 48073 48074 :=
  OptReplay.advanceRup certDb 48073 [(42072,257), (28524,329), (31210,345), (47989,87), (47991,22), (47912,359), (47916,290), (7328,342), (42192,39), (44284,71), (1079,119), (40357,31), (1114,63), (27738,15), (7336,102), (20124,319), (45535,283), (384,351), (36020,263), (34628,375), (7319,326), (7278,270), (1106,79), (44587,55), (7476,280), (41299,128), (28567,279), (46590,335), (40661,295), (3246,367), (715,313), (44664,353), (3629,369), (3726,289), (47992,207), (1249,204), (7416,200), (47994,246), (33446,151), (47556,238), (36328,223), (44958,233), (7370,144), (7427,216), (47773,249), (47055,240), (21816,512)] (by decide +kernel)
private theorem r48074 : OptReplay.Span certDb 48074 48075 :=
  OptReplay.advanceRup certDb 48074 [(28597,507), (7524,376), (27344,451), (41423,411), (7502,320), (37270,459), (42072,257), (28524,329), (7508,330), (47788,347), (47887,339), (31071,370), (47903,363), (47890,299), (47881,355), (47806,273), (47062,267), (48070,11), (48072,35), (7298,58), (1239,420), (22497,413), (25132,477), (34711,453), (1236,26), (47036,19), (31609,123), (32778,43), (1190,51), (7345,382), (48073,111), (7339,366), (47927,290), (47931,326), (47855,279), (26669,375), (505,335), (3251,287), (45535,283), (32543,310), (38708,270), (40384,303), (7286,22), (32517,295), (7476,280), (4217,343), (3261,263), (7305,46), (42192,39), (5052,337), (3629,369), (3726,289), (7328,86), (41299,128), (47548,15), (27462,55), (1170,71), (1087,119), (46591,31), (24880,63), (33272,247), (33256,221), (1264,244), (7439,240), (7426,216), (797,249), (21815,193), (846,209), (847,161), (21816,145), (7442,252), (7408,196), (7420,214), (7381,166), (7370,150), (5401,189), (6114,191), (1246,512)] (by decide +kernel)
private theorem r48075 : OptReplay.Span certDb 48075 48076 :=
  OptReplay.advanceRup certDb 48075 [(45904,319), (27462,55), (1170,71), (46591,31), (7312,310), (3253,295), (3244,343), (3255,279), (20258,283), (13959,512)] (by decide +kernel)
private theorem r48076 : OptReplay.Span certDb 48076 48077 :=
  OptReplay.advanceRup certDb 48076 [(384,351), (3246,271), (7333,94), (7278,14), (46560,512)] (by decide +kernel)
private theorem r48077 : OptReplay.Span certDb 48077 48078 :=
  OptReplay.advanceRup certDb 48077 [(7339,366), (45915,359), (7336,102), (48076,343), (7328,86), (42020,310), (48075,23), (3255,279), (7286,512)] (by decide +kernel)
private theorem r48078 : OptReplay.Span certDb 48078 48079 :=
  OptReplay.advanceRup certDb 48078 [(7286,278), (42020,310), (13939,262), (3340,512)] (by decide +kernel)
private theorem r48079 : OptReplay.Span certDb 48079 48080 :=
  OptReplay.advanceRup certDb 48079 [(35467,23), (7286,278), (47941,71), (48078,342), (384,351), (3271,359), (3245,367), (633,311), (3309,319), (7333,94), (7336,102), (7312,54), (33303,512)] (by decide +kernel)
private theorem r48080 : OptReplay.Span certDb 48080 48081 :=
  OptReplay.advanceRup certDb 48080 [(21815,193), (21816,145), (797,249), (7408,196), (45815,207), (7442,252), (5397,205), (1249,512)] (by decide +kernel)
private theorem r48081 : OptReplay.Span certDb 48081 48082 :=
  OptReplay.advanceRup certDb 48081 [(1264,244), (7439,240), (48080,217), (7426,220), (32935,207), (47583,237), (1249,204), (7434,232), (48036,512)] (by decide +kernel)
private theorem r48082 : OptReplay.Span certDb 48082 48083 :=
  OptReplay.advanceRup certDb 48082 [(40357,31), (1079,119), (42192,39), (7312,54), (44410,327), (44587,103), (39402,6), (39566,158), (48081,246), (46165,207), (46618,231), (1249,204), (1258,228), (36263,512)] (by decide +kernel)
private theorem r48083 : OptReplay.Span certDb 48083 48084 :=
  OptReplay.advanceRup certDb 48083 [(37808,3), (28597,507), (7524,376), (21379,304), (42072,257), (1239,420), (23249,19), (7268,42), (43681,437), (22497,413), (25132,477), (34711,453), (44644,123), (1189,51), (36793,59), (7345,382), (48077,110), (48079,87), (7328,342), (384,351), (36020,263), (34628,375), (48076,367), (7333,94), (41299,128), (46560,15), (46559,71), (7278,270), (41434,335), (45739,290), (37787,279), (45535,283), (7286,22), (7476,280), (40357,31), (6716,79), (5052,337), (3629,369), (48082,310), (3269,359), (3307,319), (7336,102), (33303,55), (13959,512)] (by decide +kernel)
private theorem r48084 : OptReplay.Span certDb 48084 48085 :=
  OptReplay.advanceRup certDb 48084 [(37270,459), (27344,451), (41423,411), (21384,482), (27416,467), (7553,474), (25190,426), (19518,402), (47734,509), (47986,493), (41942,395), (7502,320), (21379,304), (28597,507), (42072,257), (28524,329), (7508,330), (47062,267), (47788,347), (47882,275), (47887,339), (31071,370), (47890,299), (47929,379), (47903,363), (47881,355), (47806,273), (47717,361), (1251,468), (17945,429), (48074,66), (37808,3), (48058,11), (48057,461), (48083,34), (41472,43), (37540,19), (47679,512)] (by decide +kernel)
private theorem r48085 : OptReplay.Span certDb 48085 48086 :=
  OptReplay.advanceRup certDb 48085 [(48084,82), (38508,3), (26022,115), (1177,51), (40858,10), (34681,35), (7297,512)] (by decide +kernel)
private theorem r48086 : OptReplay.Span certDb 48086 48087 :=
  OptReplay.advanceRup certDb 48086 [(37270,459), (27344,451), (41423,411), (21384,482), (27416,467), (7553,474), (25190,426), (19518,402), (47734,509), (47986,493), (48085,106), (1120,43), (1121,11), (48066,83), (1251,468), (27869,34), (17891,501), (6590,115), (1263,512)] (by decide +kernel)
private theorem r48087 : OptReplay.Span certDb 48087 48088 :=
  OptReplay.advanceRup certDb 48087 [(1251,468), (27869,34), (47164,123), (38469,115), (7329,512)] (by decide +kernel)
private theorem r48088 : OptReplay.Span certDb 48088 48089 :=
  OptReplay.advanceRup certDb 48088 [(1263,500), (7270,26), (27344,451), (41423,411), (37270,459), (8893,50), (17888,396), (38415,11), (41968,429), (40549,512)] (by decide +kernel)
private theorem r48089 : OptReplay.Span certDb 48089 48090 :=
  OptReplay.advanceRup certDb 48089 [(37270,459), (1248,460), (1263,500), (46127,388), (45496,421), (27344,451), (7553,474), (41423,411), (21384,482), (27416,467), (25190,426), (19518,402), (47734,509), (47986,493), (48087,82), (38508,3), (43080,123), (7270,26), (37684,485), (48088,436), (3162,397), (43680,453), (19423,10), (16479,66), (28458,512)] (by decide +kernel)
private theorem r48090 : OptReplay.Span certDb 48090 48091 :=
  OptReplay.advanceRup certDb 48090 [(384,351), (34628,375), (7333,94), (38480,303), (13992,86), (6711,47), (7305,512)] (by decide +kernel)
private theorem r48091 : OptReplay.Span certDb 48091 48092 :=
  OptReplay.advanceRup certDb 48091 [(35467,23), (47988,279), (7286,512)] (by decide +kernel)
private theorem r48092 : OptReplay.Span certDb 48092 48093 :=
  OptReplay.advanceRup certDb 48092 [(7345,382), (46560,15), (46559,71), (7278,270), (7319,326), (44410,310), (48091,87), (47696,359), (39259,279), (7336,102), (7286,22), (1106,79), (47663,7), (16542,262), (33942,375), (32420,351), (13992,512)] (by decide +kernel)
private theorem r48093 : OptReplay.Span certDb 48093 48094 :=
  OptReplay.advanceRup certDb 48093 [(7345,382), (7330,118), (1079,23), (1080,15), (7286,278), (7278,270), (39259,311), (3344,303), (38059,512)] (by decide +kernel)
private theorem r48094 : OptReplay.Span certDb 48094 48095 :=
  OptReplay.advanceRup certDb 48094 [(7345,382), (48090,343), (48092,95), (7333,350), (48093,86), (35467,23), (48091,327), (7286,278), (7319,70), (3294,311), (46556,15), (45824,271), (7278,512)] (by decide +kernel)
private theorem r48095 : OptReplay.Span certDb 48095 48096 :=
  OptReplay.advanceRup certDb 48095 [(7286,278), (48013,359), (7336,102), (38423,14), (46560,95), (46556,71), (7333,350), (7319,326), (47952,512)] (by decide +kernel)
private theorem r48096 : OptReplay.Span certDb 48096 48097 :=
  OptReplay.advanceRup certDb 48096 [(7345,382), (47952,351), (509,367), (682,263), (40051,303), (47832,319), (7333,94), (16609,62), (37117,512)] (by decide +kernel)
private theorem r48097 : OptReplay.Span certDb 48097 48098 :=
  OptReplay.advanceRup certDb 48097 [(7345,382), (48095,22), (42192,39), (27462,55), (1170,71), (1087,119), (39539,31), (7319,326), (7299,102), (48096,279), (39873,351), (7333,94), (46560,15), (7278,270), (34969,319), (44410,310), (13959,282), (34214,287), (45535,291), (48009,359), (44426,335), (32012,512)] (by decide +kernel)
private theorem r48098 : OptReplay.Span certDb 48098 48099 :=
  OptReplay.advanceRup certDb 48098 [(47696,359), (7345,382), (13992,374), (26669,367), (3224,319), (47664,295), (7487,326), (44410,310), (36025,335), (3225,303), (13987,70), (16609,62), (34982,512)] (by decide +kernel)
private theorem r48099 : OptReplay.Span certDb 48099 48100 :=
  OptReplay.advanceRup certDb 48099 [(7345,382), (47696,359), (7336,102), (48098,350), (39873,70), (33723,287), (25949,319), (25941,303), (3300,263), (34982,63), (22181,367), (16609,512)] (by decide +kernel)
private theorem r48100 : OptReplay.Span certDb 48100 48101 :=
  OptReplay.advanceRup certDb 48100 [(7286,22), (42192,39), (48099,271), (7278,14), (46560,95), (1224,31), (7330,118), (42044,512)] (by decide +kernel)
private theorem r48101 : OptReplay.Span certDb 48101 48102 :=
  OptReplay.advanceRup certDb 48101 [(46560,95), (46556,71), (7333,350), (7319,326), (47952,512)] (by decide +kernel)
private theorem r48102 : OptReplay.Span certDb 48102 48103 :=
  OptReplay.advanceRup certDb 48102 [(37270,459), (27344,451), (7553,474), (41423,411), (21384,482), (27416,467), (25190,426), (19518,402), (47734,509), (47986,493), (48087,82), (43080,123), (7345,382), (38508,3), (42777,19), (1248,460), (1263,500), (48089,476), (23544,67), (22567,50), (38415,11), (43514,43), (48094,111), (48097,87), (48100,278), (39259,311), (48101,15), (7278,270), (460,375), (45824,351), (13992,512)] (by decide +kernel)
private theorem r48103 : OptReplay.Span certDb 48103 48104 :=
  OptReplay.advanceRup certDb 48103 [(37270,459), (27344,451), (7553,474), (41423,411), (21384,482), (27416,467), (25190,426), (19518,402), (47734,509), (47986,493), (48087,82), (42777,19), (1100,51), (6585,67), (48030,512)] (by decide +kernel)
private theorem r48104 : OptReplay.Span certDb 48104 48105 :=
  OptReplay.advanceRup certDb 48104 [(37270,459), (1248,460), (48103,115), (1263,500), (48102,58), (41450,34), (35170,512)] (by decide +kernel)
private theorem r48105 : OptReplay.Span certDb 48105 48106 :=
  OptReplay.advanceRup certDb 48105 [(7320,66), (37808,3), (47679,42), (44644,123), (45915,359), (48076,343), (7336,102), (7328,86), (42020,310), (3255,279), (3247,335), (7286,22), (32012,512)] (by decide +kernel)
private theorem r48106 : OptReplay.Span certDb 48106 48107 :=
  OptReplay.advanceRup certDb 48106 [(6716,79), (1114,63), (40357,31), (1079,119), (46559,71), (46560,15), (36020,263), (41299,128), (384,351), (38480,303), (34628,375), (3307,319), (3269,359), (13983,46), (23795,55), (47992,207), (1249,204), (7416,200), (47994,246), (33411,213), (47556,238), (1252,214), (34017,231), (47522,175), (7431,224), (7391,168), (42715,512)] (by decide +kernel)
private theorem r48107 : OptReplay.Span certDb 48107 48108 :=
  OptReplay.advanceRup certDb 48107 [(37270,459), (27344,451), (7553,474), (41423,411), (47734,509), (21379,304), (7502,320), (42072,257), (28524,329), (7508,330), (47788,347), (47882,275), (41942,395), (28597,507), (47062,267), (47887,339), (31071,370), (47890,299), (47929,379), (21384,482), (27416,467), (25190,426), (19518,402), (47986,493), (48027,91), (7524,376), (27347,264), (47903,363), (47881,355), (48069,127), (48086,75), (1248,460), (48104,107), (7320,66), (48050,11), (37808,3), (23544,477), (48049,19), (7280,26), (18022,429), (7279,114), (8880,396), (47679,42), (44644,123), (21311,83), (21492,453), (7345,382), (1251,468), (37553,34), (32036,501), (34744,59), (7219,51), (48105,367), (7339,110), (48079,87), (7328,342), (384,351), (20475,287), (7333,94), (46560,15), (7278,270), (45738,295), (41434,335), (42002,39), (37787,279), (7286,22), (40357,31), (6716,79), (42684,291), (7478,288), (725,297), (499,369), (3683,353), (48106,311), (7312,54), (13981,46), (23795,512)] (by decide +kernel)
private theorem r48108 : OptReplay.Span certDb 48108 48109 :=
  OptReplay.advanceRup certDb 48108 [(19510,107), (38686,19), (47164,123), (46260,43), (18102,512)] (by decide +kernel)
private theorem r48109 : OptReplay.Span certDb 48109 48110 :=
  OptReplay.advanceRup certDb 48109 [(1248,460), (48108,35), (1239,420), (41450,501), (31661,468), (37049,512)] (by decide +kernel)
private theorem r48110 : OptReplay.Span certDb 48110 48111 :=
  OptReplay.advanceRup certDb 48110 [(19510,107), (48109,74), (1138,27), (23222,18), (25113,83), (24608,34), (31447,115), (6942,11), (41472,43), (1139,67), (41877,512)] (by decide +kernel)
private theorem r48111 : OptReplay.Span certDb 48111 48112 :=
  OptReplay.advanceRup certDb 48111 [(6938,35), (1138,27), (1239,420), (1236,412), (22497,512)] (by decide +kernel)
private theorem r48112 : OptReplay.Span certDb 48112 48113 :=
  OptReplay.advanceRup certDb 48112 [(1239,420), (41450,501), (31661,468), (37049,512)] (by decide +kernel)
private theorem r48113 : OptReplay.Span certDb 48113 48114 :=
  OptReplay.advanceRup certDb 48113 [(2823,473), (1724,505), (2953,457), (280,433), (277,449), (2978,417), (2977,425), (169,489), (125,497), (27380,385), (369,409), (37270,459), (28597,507), (27344,451), (21384,482), (7553,474), (41423,411), (27416,467), (25190,426), (19518,402), (41942,395), (47734,509), (47748,323), (7502,320), (47765,258), (47766,307), (21379,304), (42072,257), (28524,329), (7508,330), (47062,267), (47788,347), (47882,275), (47887,339), (31071,370), (47890,299), (47929,379), (47984,444), (47986,493), (48027,91), (48107,98), (46548,51), (48110,58), (48111,75), (1248,460), (48112,34), (1096,115), (47164,123), (6958,19), (6957,27), (7329,82), (38742,512)] (by decide +kernel)
private theorem r48114 : OptReplay.Span certDb 48114 48115 :=
  OptReplay.advanceRup certDb 48114 [(48112,34), (46127,501), (23369,405), (23575,493), (20104,477), (1233,18), (24641,512)] (by decide +kernel)
private theorem r48115 : OptReplay.Span certDb 48115 48116 :=
  OptReplay.advanceRup certDb 48115 [(1248,74), (47694,476), (221,453), (224,413), (42777,83), (43439,122), (24633,67), (1251,468), (18534,99), (8900,106), (41778,405), (41438,51), (44369,27), (21518,512)] (by decide +kernel)
private theorem r48116 : OptReplay.Span certDb 48116 48117 :=
  OptReplay.advanceRup certDb 48116 [(21379,304), (23637,291), (7478,288), (714,313), (23636,267), (39250,355), (7481,370), (27423,283), (14103,272), (7472,314), (5249,321), (45235,265), (37929,299), (46582,512)] (by decide +kernel)
private theorem r48117 : OptReplay.Span certDb 48117 48118 :=
  OptReplay.advanceRup certDb 48117 [(21379,304), (125,497), (27380,385), (369,409), (28597,507), (7524,376), (26546,257), (30923,345), (7516,346), (23637,291), (7478,288), (499,369), (3708,337), (48116,274), (653,339), (4026,371), (16832,512)] (by decide +kernel)
private theorem r48118 : OptReplay.Span certDb 48118 48119 :=
  OptReplay.advanceRup certDb 48118 [(125,497), (27380,385), (369,409), (28597,507), (21379,304), (48117,378), (427,299), (34781,283), (424,339), (32179,347), (7491,330), (7516,344), (3594,267), (36803,265), (30923,377), (36801,337), (14127,370), (3501,291), (7478,288), (24153,275), (46582,256), (714,313), (5318,273), (45232,512)] (by decide +kernel)
private theorem r48119 : OptReplay.Span certDb 48119 48120 :=
  OptReplay.advanceRup certDb 48119 [(427,299), (37338,331), (35878,291), (27312,267), (7508,328), (7478,288), (24055,297), (39847,265), (499,369), (21400,256), (23305,360), (42596,512)] (by decide +kernel)
private theorem r48120 : OptReplay.Span certDb 48120 48121 :=
  OptReplay.advanceRup certDb 48120 [(7524,376), (3708,337), (499,369), (30923,345), (7516,346), (31370,320), (29417,329), (3683,353), (7508,330), (14124,362), (646,339), (3962,371), (16832,512)] (by decide +kernel)
private theorem r48121 : OptReplay.Span certDb 48121 48122 :=
  OptReplay.advanceRup certDb 48121 [(46582,266), (25080,283), (5161,331), (14096,512)] (by decide +kernel)
private theorem r48122 : OptReplay.Span certDb 48122 48123 :=
  OptReplay.advanceRup certDb 48122 [(652,339), (4062,371), (16832,512)] (by decide +kernel)
private theorem r48123 : OptReplay.Span certDb 48123 48124 :=
  OptReplay.advanceRup certDb 48123 [(28597,507), (48119,379), (7524,376), (30923,345), (7516,346), (35985,257), (21382,410), (27421,467), (499,369), (3708,337), (48120,265), (48122,299), (48121,290), (31812,371), (4853,339), (16832,512)] (by decide +kernel)
private theorem r48124 : OptReplay.Span certDb 48124 48125 :=
  OptReplay.advanceRup certDb 48124 [(28597,507), (48119,379), (7524,376), (48123,289), (7478,290), (44183,264), (37923,331), (41974,320), (29417,329), (7508,512)] (by decide +kernel)
private theorem r48125 : OptReplay.Span certDb 48125 48126 :=
  OptReplay.advanceRup certDb 48125 [(7478,290), (17188,346), (37923,331), (4884,283), (7508,328), (34309,321), (26474,353), (26472,256), (27451,345), (18297,265), (14096,512)] (by decide +kernel)
private theorem r48126 : OptReplay.Span certDb 48126 48127 :=
  OptReplay.advanceRup certDb 48126 [(1079,119), (1114,63), (27738,15), (44512,319), (7315,512)] (by decide +kernel)
private theorem r48127 : OptReplay.Span certDb 48127 48128 :=
  OptReplay.advanceRup certDb 48127 [(47697,351), (460,375), (13992,512)] (by decide +kernel)
private theorem r48128 : OptReplay.Span certDb 48128 48129 :=
  OptReplay.advanceRup certDb 48128 [(48127,271), (7278,14), (46560,95), (1080,119), (7330,512)] (by decide +kernel)
private theorem r48129 : OptReplay.Span certDb 48129 48130 :=
  OptReplay.advanceRup certDb 48129 [(48126,23), (7286,278), (48128,86), (47988,327), (7319,70), (46556,15), (1107,103), (6728,47), (7278,270), (37343,303), (7305,512)] (by decide +kernel)
private theorem r48130 : OptReplay.Span certDb 48130 48131 :=
  OptReplay.advanceRup certDb 48130 [(7278,270), (7281,118), (3344,303), (755,263), (48127,86), (7305,46), (41299,128), (47595,220), (36757,236), (47583,512)] (by decide +kernel)
private theorem r48131 : OptReplay.Span certDb 48131 48132 :=
  OptReplay.advanceRup certDb 48131 [(48130,14), (46560,95), (46556,71), (7319,326), (44349,359), (40658,287), (40051,303), (7336,102), (17624,375), (7305,46), (48014,55), (7342,118), (34845,39), (43600,512)] (by decide +kernel)
private theorem r48132 : OptReplay.Span certDb 48132 48133 :=
  OptReplay.advanceRup certDb 48132 [(46560,95), (46556,71), (37900,47), (7319,326), (7305,302), (40051,512)] (by decide +kernel)
private theorem r48133 : OptReplay.Span certDb 48133 48134 :=
  OptReplay.advanceRup certDb 48133 [(48131,22), (48132,15), (7278,270), (460,375), (48127,86), (7342,118), (1087,512)] (by decide +kernel)
private theorem r48134 : OptReplay.Span certDb 48134 48135 :=
  OptReplay.advanceRup certDb 48134 [(1087,87), (41797,63), (13992,374), (7315,318), (3224,512)] (by decide +kernel)
private theorem r48135 : OptReplay.Span certDb 48135 48136 :=
  OptReplay.advanceRup certDb 48135 [(7286,22), (7278,270), (47697,351), (48134,119), (7342,374), (44512,319), (45006,359), (34628,343), (47664,295), (32214,263), (7315,62), (7336,102), (34982,71), (24880,87), (7330,94), (16542,6), (7006,512)] (by decide +kernel)
private theorem r48136 : OptReplay.Span certDb 48136 48137 :=
  OptReplay.advanceRup certDb 48136 [(28625,43), (6825,3), (1192,11), (6430,123), (7345,382), (48129,111), (48133,279), (7286,22), (42192,39), (48135,14), (46560,95), (46556,71), (1224,31), (37900,47), (7319,326), (7300,62), (42044,119), (7305,302), (44386,335), (7153,79), (7342,374), (3225,311), (40843,271), (377,351), (13952,512)] (by decide +kernel)
private theorem r48137 : OptReplay.Span certDb 48137 48138 :=
  OptReplay.advanceRup certDb 48137 [(42033,103), (44129,119), (7336,358), (7342,374), (45006,512)] (by decide +kernel)
private theorem r48138 : OptReplay.Span certDb 48138 48139 :=
  OptReplay.advanceRup certDb 48138 [(7342,374), (44512,319), (45006,359), (34628,343), (47664,295), (32214,263), (7315,62), (7336,102), (16542,70), (34982,512)] (by decide +kernel)
private theorem r48139 : OptReplay.Span certDb 48139 48140 :=
  OptReplay.advanceRup certDb 48139 [(40102,79), (19068,38), (46259,512)] (by decide +kernel)
private theorem r48140 : OptReplay.Span certDb 48140 48141 :=
  OptReplay.advanceRup certDb 48140 [(7286,22), (48139,119), (38794,87), (40003,7), (48137,15), (48138,512)] (by decide +kernel)
private theorem r48141 : OptReplay.Span certDb 48141 48142 :=
  OptReplay.advanceRup certDb 48141 [(32522,367), (7319,326), (45557,311), (41704,263), (33856,295), (34968,319), (16542,342), (31249,512)] (by decide +kernel)
private theorem r48142 : OptReplay.Span certDb 48142 48143 :=
  OptReplay.advanceRup certDb 48142 [(7286,22), (38794,87), (40003,7), (7278,270), (48141,70), (42014,39), (41960,47), (7271,512)] (by decide +kernel)
private theorem r48143 : OptReplay.Span certDb 48143 48144 :=
  OptReplay.advanceRup certDb 48143 [(48032,111), (7286,22), (48139,119), (7342,374), (48140,383), (48142,14), (46560,95), (35075,31), (42033,103), (37900,47), (13940,262), (7336,358), (7305,302), (3787,512)] (by decide +kernel)
private theorem r48144 : OptReplay.Span certDb 48144 48145 :=
  OptReplay.advanceRup certDb 48144 [(48139,119), (7342,374), (460,271), (7278,14), (46560,95), (35075,31), (42033,103), (37900,47), (13940,262), (7336,358), (7305,302), (3787,512)] (by decide +kernel)
private theorem r48145 : OptReplay.Span certDb 48145 48146 :=
  OptReplay.advanceRup certDb 48145 [(27624,311), (460,271), (35075,31), (3837,319), (3848,263), (7315,62), (13940,102), (34982,71), (23622,55), (6316,79), (6324,39), (34254,350), (16585,286), (41925,358), (3770,512)] (by decide +kernel)
private theorem r48146 : OptReplay.Span certDb 48146 48147 :=
  OptReplay.advanceRup certDb 48146 [(1056,87), (41829,55), (34730,512)] (by decide +kernel)
private theorem r48147 : OptReplay.Span certDb 48147 48148 :=
  OptReplay.advanceRup certDb 48147 [(7342,374), (48145,512)] (by decide +kernel)
private theorem r48148 : OptReplay.Span certDb 48148 48149 :=
  OptReplay.advanceRup certDb 48148 [(35075,31), (48146,47), (7305,302), (48147,118), (31328,54), (1046,103), (23798,63), (13940,262), (7315,318), (5257,512)] (by decide +kernel)
private theorem r48149 : OptReplay.Span certDb 48149 48150 :=
  OptReplay.advanceRup certDb 48149 [(48144,23), (40008,95), (48148,15), (7278,270), (47562,118), (755,263), (460,375), (39261,311), (23641,327), (1048,87), (1046,103), (36984,39), (41299,128), (38484,7), (41271,176), (13940,30), (7271,46), (47586,232), (33605,79), (1057,63), (47588,237), (36878,216), (30874,199), (1261,238), (7409,192), (40697,247), (21815,241), (7439,512)] (by decide +kernel)
private theorem r48150 : OptReplay.Span certDb 48150 48151 :=
  OptReplay.advanceRup certDb 48150 [(3344,303), (460,375), (7305,46), (7342,118), (1057,63), (1046,103), (7315,318), (7336,358), (3279,512)] (by decide +kernel)
private theorem r48151 : OptReplay.Span certDb 48151 48152 :=
  OptReplay.advanceRup certDb 48151 [(28625,43), (6825,3), (1192,11), (6430,123), (431,369), (4914,257), (48136,126), (48032,111), (48143,278), (48149,382), (48150,271), (7278,14), (48146,47), (7305,302), (3229,375), (40051,327), (34972,319), (7342,118), (7319,70), (7315,62), (41471,512)] (by decide +kernel)
private theorem r48152 : OptReplay.Span certDb 48152 48153 :=
  OptReplay.advanceRup certDb 48152 [(7524,376), (1251,82), (1248,74), (29321,355), (31812,371), (708,315), (36661,267), (723,299), (17188,346), (37923,331), (45501,275), (4884,283), (4853,339), (7508,328), (34309,321), (31674,272), (48151,345), (14096,264), (31115,369), (23732,337), (16832,512)] (by decide +kernel)
private theorem r48153 : OptReplay.Span certDb 48153 48154 :=
  OptReplay.advanceRup certDb 48153 [(28597,507), (7524,376), (21382,410), (27421,467), (21390,352), (3663,345), (22758,297), (430,369), (3683,265), (34914,257), (27887,337), (7516,346), (48122,299), (16832,338), (21400,266), (23814,512)] (by decide +kernel)
private theorem r48154 : OptReplay.Span certDb 48154 48155 :=
  OptReplay.advanceRup certDb 48154 [(5161,331), (41928,512)] (by decide +kernel)
private theorem r48155 : OptReplay.Span certDb 48155 48156 :=
  OptReplay.advanceRup certDb 48155 [(48146,47), (35075,31), (46560,95), (391,263), (3229,375), (40051,327), (3337,311), (42025,39), (34972,319), (41299,128), (7319,70), (41271,176), (7315,62), (47586,232), (47681,103), (38353,87), (36878,216), (6316,79), (19062,23), (41471,119), (47588,237), (44780,191), (1261,238), (7405,184), (19021,192), (805,249), (40626,512)] (by decide +kernel)
private theorem r48156 : OptReplay.Span certDb 48156 48157 :=
  OptReplay.advanceRup certDb 48156 [(47586,232), (47588,237), (36878,216), (1261,238), (45390,512)] (by decide +kernel)
private theorem r48157 : OptReplay.Span certDb 48157 48158 :=
  OptReplay.advanceRup certDb 48157 [(6324,39), (19062,23), (6316,79), (48146,47), (35075,31), (46560,95), (7319,70), (47681,103), (38353,87), (39008,311), (44780,191), (41271,176), (7405,184), (1011,161), (1012,153), (7380,164), (7376,156), (43535,149), (1234,150), (48156,129), (7346,132), (47592,237), (5705,245), (1039,141), (7365,512)] (by decide +kernel)
private theorem r48158 : OptReplay.Span certDb 48158 48159 :=
  OptReplay.advanceRup certDb 48158 [(6324,39), (19062,23), (35075,31), (48157,326), (23641,271), (509,367), (682,263), (28567,343), (28237,295), (31868,358), (13940,102), (24432,311), (4547,287), (47092,55), (16585,512)] (by decide +kernel)
private theorem r48159 : OptReplay.Span certDb 48159 48160 :=
  OptReplay.advanceRup certDb 48159 [(5257,263), (47832,327), (13940,102), (7319,70), (47681,512)] (by decide +kernel)
private theorem r48160 : OptReplay.Span certDb 48160 48161 :=
  OptReplay.advanceRup certDb 48160 [(35075,31), (48159,319), (7315,62), (6324,39), (19062,23), (48158,374), (48145,512)] (by decide +kernel)
private theorem r48161 : OptReplay.Span certDb 48161 48162 :=
  OptReplay.advanceRup certDb 48161 [(35075,31), (48155,383), (48159,319), (7315,62), (6316,79), (48160,118), (37031,86), (1048,512)] (by decide +kernel)
private theorem r48162 : OptReplay.Span certDb 48162 48163 :=
  OptReplay.advanceRup certDb 48162 [(6324,39), (19062,512)] (by decide +kernel)
private theorem r48163 : OptReplay.Span certDb 48163 48164 :=
  OptReplay.advanceRup certDb 48163 [(48032,111), (35075,31), (48146,47), (7305,302), (48161,279), (7286,22), (42033,103), (7336,358), (48162,63), (7315,318), (4552,263), (3783,375), (34972,383), (13940,512)] (by decide +kernel)
private theorem r48164 : OptReplay.Span certDb 48164 48165 :=
  OptReplay.advanceRup certDb 48164 [(48139,119), (42663,95), (41960,47), (34277,31), (40846,55), (42643,512)] (by decide +kernel)
private theorem r48165 : OptReplay.Span certDb 48165 48166 :=
  OptReplay.advanceRup certDb 48165 [(7286,22), (48164,71), (7319,326), (38794,87), (40003,7), (7278,270), (48142,375), (23640,295), (45557,311), (41704,263), (7486,358), (23143,38), (35810,78), (34845,103), (41377,31), (13940,512)] (by decide +kernel)
private theorem r48166 : OptReplay.Span certDb 48166 48167 :=
  OptReplay.advanceRup certDb 48166 [(7278,270), (7286,22), (40003,7), (38794,87), (48164,71), (7319,326), (588,351), (44735,303), (7305,46), (48165,382), (23767,343), (23820,263), (16542,512)] (by decide +kernel)
private theorem r48167 : OptReplay.Span certDb 48167 48168 :=
  OptReplay.advanceRup certDb 48167 [(7278,270), (48166,278), (755,263), (47832,327), (37743,38), (7319,70), (42014,512)] (by decide +kernel)
private theorem r48168 : OptReplay.Span certDb 48168 48169 :=
  OptReplay.advanceRup certDb 48168 [(729,263), (3344,383), (44736,327), (38484,7), (7319,70), (7271,38), (42014,512)] (by decide +kernel)
private theorem r48169 : OptReplay.Span certDb 48169 48170 :=
  OptReplay.advanceRup certDb 48169 [(48032,111), (48163,15), (7278,270), (48167,319), (7315,62), (1057,47), (7305,302), (729,263), (26875,343), (41299,128), (47586,232), (47588,237), (45662,87), (48168,279), (7286,22), (40003,7), (48164,71), (16542,512)] (by decide +kernel)
private theorem r48170 : OptReplay.Span certDb 48170 48171 :=
  OptReplay.advanceRup certDb 48170 [(665,335), (3283,359), (40843,310), (34663,375), (25941,351), (695,319), (37871,86), (7315,62), (24880,512)] (by decide +kernel)
private theorem r48171 : OptReplay.Span certDb 48171 48172 :=
  OptReplay.advanceRup certDb 48171 [(7345,382), (3978,315), (48154,267), (4062,299), (483,339), (486,275), (478,355), (42192,39), (48170,303), (7305,46), (40680,262), (3300,351), (45534,319), (36020,343), (48134,119), (47702,375), (7315,62), (34677,86), (38292,94), (37117,512)] (by decide +kernel)
private theorem r48172 : OptReplay.Span certDb 48172 48173 :=
  OptReplay.advanceRup certDb 48172 [(7345,382), (27417,283), (48154,267), (7464,346), (486,275), (33358,362), (4062,299), (483,339), (478,355), (7278,270), (48171,23), (7286,278), (755,263), (743,287), (3344,303), (7305,46), (40680,38), (47544,30), (34845,103), (7336,358), (47696,86), (39423,351), (35644,311), (33611,512)] (by decide +kernel)
private theorem r48173 : OptReplay.Span certDb 48173 48174 :=
  OptReplay.advanceRup certDb 48173 [(46556,71), (7319,326), (46560,95), (40051,303), (48132,23), (682,263), (47832,319), (44349,359), (7305,46), (41299,128), (7315,62), (7336,102), (38968,111), (1216,39), (38397,79), (6515,119), (37778,55), (17722,7), (47586,232), (45066,31), (45642,191), (47588,237), (7405,184), (1261,238), (5922,161), (36575,153), (42038,151), (7380,164), (7376,156), (1234,148), (43535,512)] (by decide +kernel)
private theorem r48174 : OptReplay.Span certDb 48174 48175 :=
  OptReplay.advanceRup certDb 48174 [(27417,283), (486,275), (33358,362), (3978,315), (31674,272), (48154,267), (4062,299), (483,339), (478,355), (678,281), (24653,257), (3728,313), (48169,127), (7345,382), (48172,14), (46560,95), (46556,71), (7319,326), (48173,279), (7286,22), (42192,39), (27738,111), (37900,47), (1224,31), (24538,7), (42044,119), (7300,62), (38662,102), (7305,302), (32408,86), (44231,190), (7153,79), (391,263), (37322,319), (36668,359), (40516,255), (47699,159), (41299,128), (36576,335), (25941,351), (41279,230), (47586,232), (34254,270), (47700,247), (3343,287), (34663,375), (7439,240), (7377,152), (41532,512)] (by decide +kernel)
private theorem r48175 : OptReplay.Span certDb 48175 48176 :=
  OptReplay.advanceRup certDb 48175 [(14096,344), (3694,297), (4914,257), (21400,512)] (by decide +kernel)
private theorem r48176 : OptReplay.Span certDb 48176 48177 :=
  OptReplay.advanceRup certDb 48176 [(48154,267), (4062,299), (27417,283), (28597,507), (7524,376), (48125,288), (1239,34), (1248,74), (23652,51), (7508,328), (34309,321), (48175,264), (31115,369), (48174,512)] (by decide +kernel)
private theorem r48177 : OptReplay.Span certDb 48177 48178 :=
  OptReplay.advanceRup certDb 48177 [(48124,305), (1248,74), (28625,43), (1239,34), (23235,106), (6825,3), (1192,11), (28597,507), (21382,410), (27421,467), (1251,82), (6430,123), (23652,51), (45723,389), (7524,376), (48125,288), (48152,291), (48153,370), (27417,283), (4062,299), (48176,330), (45067,314), (41790,347), (42772,361), (7516,344), (22549,272), (625,265), (3694,297), (4937,257), (42764,512)] (by decide +kernel)
private theorem r48178 : OptReplay.Span certDb 48178 48179 :=
  OptReplay.advanceRup certDb 48178 [(21380,426), (1239,34), (1248,74), (23652,51), (26251,26), (28597,507), (21382,410), (27421,467), (7553,450), (277,449), (2823,473), (2978,417), (7551,440), (169,489), (280,433), (34629,480), (1724,505), (2953,457), (2977,425), (125,497), (27380,385), (369,409), (48118,306), (48124,305), (48177,378), (34781,283), (37338,331), (35878,291), (31789,371), (7508,328), (34309,321), (7478,288), (21390,352), (4691,345), (35212,257), (4701,337), (14096,264), (7448,272), (4742,512)] (by decide +kernel)
private theorem r48179 : OptReplay.Span certDb 48179 48180 :=
  OptReplay.advanceRup certDb 48179 [(38774,371), (3561,347), (35878,291), (7516,344), (21390,352), (616,337), (3663,377), (31125,512)] (by decide +kernel)
private theorem r48180 : OptReplay.Span certDb 48180 48181 :=
  OptReplay.advanceRup certDb 48180 [(37926,299), (38774,371), (649,339), (690,275), (48179,379), (40832,291), (48153,512)] (by decide +kernel)
private theorem r48181 : OptReplay.Span certDb 48181 48182 :=
  OptReplay.advanceRup certDb 48181 [(48180,289), (7478,290), (708,315), (38080,363), (17188,346), (36572,512)] (by decide +kernel)
private theorem r48182 : OptReplay.Span certDb 48182 48183 :=
  OptReplay.advanceRup certDb 48182 [(649,339), (21379,306), (37926,299), (37922,331), (7508,328), (48181,512)] (by decide +kernel)
private theorem r48183 : OptReplay.Span certDb 48183 48184 :=
  OptReplay.advanceRup certDb 48183 [(649,339), (44662,283), (38774,371), (37926,299), (37922,331), (7508,328), (36069,337), (39847,265), (14096,344), (30923,377), (7524,378), (14127,346), (3561,512)] (by decide +kernel)
private theorem r48184 : OptReplay.Span certDb 48184 48185 :=
  OptReplay.advanceRup certDb 48184 [(48183,307), (37735,379), (44596,363), (7524,376), (44646,347), (30923,345), (7516,512)] (by decide +kernel)
private theorem r48185 : OptReplay.Span certDb 48185 48186 :=
  OptReplay.advanceRup certDb 48185 [(28597,507), (21382,410), (27421,467), (2823,473), (1724,505), (2953,457), (280,433), (2978,417), (2977,425), (125,497), (27380,385), (369,409), (48178,322), (48182,304), (48184,512)] (by decide +kernel)
private theorem r48186 : OptReplay.Span certDb 48186 48187 :=
  OptReplay.advanceRup certDb 48186 [(35985,377), (28597,507), (36069,337), (4914,289), (14127,370), (7478,290), (3487,512)] (by decide +kernel)
private theorem r48187 : OptReplay.Span certDb 48187 48188 :=
  OptReplay.advanceRup certDb 48187 [(35985,377), (7553,450), (7516,344), (48186,329), (7508,330), (36525,315), (3481,371), (39134,283), (39047,336), (36801,512)] (by decide +kernel)
private theorem r48188 : OptReplay.Span certDb 48188 48189 :=
  OptReplay.advanceRup certDb 48188 [(29086,355), (48187,346), (413,371), (607,331), (36314,291), (7481,512)] (by decide +kernel)
private theorem r48189 : OptReplay.Span certDb 48189 48190 :=
  OptReplay.advanceRup certDb 48189 [(21378,256), (28597,507), (25752,265), (35985,377), (7524,378), (48188,306), (47720,288), (714,313), (725,297), (499,369), (5063,337), (7490,360), (42596,329), (7508,330), (607,347), (45759,371), (14127,512)] (by decide +kernel)
private theorem r48190 : OptReplay.Span certDb 48190 48191 :=
  OptReplay.advanceRup certDb 48190 [(21378,256), (32449,377), (24790,265), (44062,361), (47720,288), (22549,272), (40834,512)] (by decide +kernel)
private theorem r48191 : OptReplay.Span certDb 48191 48192 :=
  OptReplay.advanceRup certDb 48191 [(21378,256), (48189,305), (21379,306), (48190,345), (7516,346), (607,331), (4869,275), (606,339), (4868,283), (36320,291), (14096,264), (7478,288), (742,512)] (by decide +kernel)
private theorem r48192 : OptReplay.Span certDb 48192 48193 :=
  OptReplay.advanceRup certDb 48192 [(614,267), (41788,512)] (by decide +kernel)
private theorem r48193 : OptReplay.Span certDb 48193 48194 :=
  OptReplay.advanceRup certDb 48193 [(21378,256), (21379,306), (28730,371), (48190,345), (7516,346), (48192,291), (7478,288), (21390,352), (35212,512)] (by decide +kernel)
private theorem r48194 : OptReplay.Span certDb 48194 48195 :=
  OptReplay.advanceRup certDb 48194 [(7478,290), (14086,298), (3534,355), (24283,512)] (by decide +kernel)
private theorem r48195 : OptReplay.Span certDb 48195 48196 :=
  OptReplay.advanceRup certDb 48195 [(28597,507), (21378,256), (35985,377), (7524,378), (25752,265), (25298,339), (7451,274), (3568,267), (26817,307), (43398,283), (48194,288), (714,313), (5318,273), (14103,512)] (by decide +kernel)
private theorem r48196 : OptReplay.Span certDb 48196 48197 :=
  OptReplay.advanceRup certDb 48196 [(35985,377), (5063,337), (35212,353), (31125,329), (19547,339), (14127,370), (14124,362), (7451,274), (476,512)] (by decide +kernel)
private theorem r48197 : OptReplay.Span certDb 48197 48198 :=
  OptReplay.advanceRup certDb 48197 [(28597,507), (21382,410), (27421,467), (7553,450), (280,433), (277,449), (21378,256), (47765,321), (48191,323), (48193,304), (25752,265), (35985,377), (7524,378), (48195,347), (7516,344), (48196,289), (7478,290), (47720,307), (14086,298), (417,363), (45040,371), (23668,274), (3612,283), (39047,336), (36801,512)] (by decide +kernel)
private theorem r48198 : OptReplay.Span certDb 48198 48199 :=
  OptReplay.advanceRup certDb 48198 [(28597,507), (21382,410), (27421,467), (7551,440), (169,489), (125,497), (27380,385), (369,409), (48184,323), (48118,306), (48124,512)] (by decide +kernel)
private theorem r48199 : OptReplay.Span certDb 48199 48200 :=
  OptReplay.advanceRup certDb 48199 [(28597,507), (17188,291), (7516,344), (7478,288), (7482,314), (625,265), (707,299), (40781,379), (5271,267), (7524,376), (3694,297), (32449,257), (21400,512)] (by decide +kernel)
private theorem r48200 : OptReplay.Span certDb 48200 48201 :=
  OptReplay.advanceRup certDb 48200 [(37270,459), (369,409), (27380,385), (125,497), (169,489), (2977,425), (2978,417), (2953,457), (1724,505), (2823,473), (48113,498), (99,483), (25255,395), (27828,475), (100,403), (48197,258), (7553,450), (45723,389), (28597,507), (21382,410), (27421,467), (1233,404), (41778,469), (35665,397), (324,437), (326,413), (36061,453), (45712,34), (1251,82), (45719,99), (1257,484), (45707,421), (1906,501), (43613,509), (25436,461), (7572,476), (25290,493), (1248,74), (22763,115), (37906,91), (27708,59), (35206,67), (48185,512)] (by decide +kernel)
private theorem r48201 : OptReplay.Span certDb 48201 48202 :=
  OptReplay.advanceRup certDb 48201 [(27828,475), (7553,450), (45723,389), (28597,507), (99,483), (21382,410), (27421,467), (25255,395), (21380,426), (100,403), (37270,459), (1248,74), (47694,476), (41578,509), (224,413), (24323,493), (25132,421), (221,453), (7534,484), (1239,34), (47695,91), (48115,512)] (by decide +kernel)
private theorem r48202 : OptReplay.Span certDb 48202 48203 :=
  OptReplay.advanceRup certDb 48202 [(27828,475), (7553,450), (45723,389), (28597,507), (99,483), (21382,410), (27421,467), (100,403), (37270,459), (1248,74), (48201,436), (47694,476), (41578,509), (24434,512)] (by decide +kernel)
private theorem r48203 : OptReplay.Span certDb 48203 48204 :=
  OptReplay.advanceRup certDb 48203 [(48113,498), (27828,475), (7553,450), (45723,389), (100,403), (37270,459), (48200,18), (48202,460), (48114,508), (24824,469), (23190,35), (45712,512)] (by decide +kernel)
private theorem r48204 : OptReplay.Span certDb 48204 48205 :=
  OptReplay.advanceRup certDb 48204 [(1245,58), (28597,507), (21382,410), (27421,467), (7553,450), (37270,459), (42029,83), (1251,468), (41778,405), (40660,509), (24837,429), (7563,492), (31589,461), (1248,74), (18482,484), (47694,476), (28557,512)] (by decide +kernel)
private theorem r48205 : OptReplay.Span certDb 48205 48206 :=
  OptReplay.advanceRup certDb 48205 [(46556,71), (46560,95), (42192,39), (1224,31), (42044,119), (7300,62), (7342,374), (7153,79), (20388,335), (7324,512)] (by decide +kernel)
private theorem r48206 : OptReplay.Span certDb 48206 48207 :=
  OptReplay.advanceRup certDb 48206 [(46556,71), (7319,326), (48205,23), (7286,278), (40051,303), (40658,287), (44349,359), (7305,46), (17624,375), (7336,102), (6515,119), (7342,512)] (by decide +kernel)
private theorem r48207 : OptReplay.Span certDb 48207 48208 :=
  OptReplay.advanceRup certDb 48207 [(7345,382), (44410,310), (44349,359), (39259,86), (7336,102), (38423,512)] (by decide +kernel)
private theorem r48208 : OptReplay.Span certDb 48208 48209 :=
  OptReplay.advanceRup certDb 48208 [(460,375), (7345,382), (48207,327), (44600,311), (45824,351), (23292,334), (13992,86), (4538,359), (38423,103), (7336,512)] (by decide +kernel)
private theorem r48209 : OptReplay.Span certDb 48209 48210 :=
  OptReplay.advanceRup certDb 48209 [(7345,382), (460,375), (7342,118), (48208,22), (1087,87), (39259,311), (13992,350), (45824,512)] (by decide +kernel)
private theorem r48210 : OptReplay.Span certDb 48210 48211 :=
  OptReplay.advanceRup certDb 48210 [(44410,327), (40808,287), (41437,367), (7507,334), (7475,318), (41461,512)] (by decide +kernel)
private theorem r48211 : OptReplay.Span certDb 48211 48212 :=
  OptReplay.advanceRup certDb 48211 [(38692,351), (3214,375), (13992,512)] (by decide +kernel)
private theorem r48212 : OptReplay.Span certDb 48212 48213 :=
  OptReplay.advanceRup certDb 48212 [(7286,22), (7345,382), (47696,359), (7336,102), (48210,310), (44600,326), (45514,343), (48211,335), (7324,78), (1128,71), (6884,7), (40102,119), (16542,262), (7342,374), (34661,512)] (by decide +kernel)
private theorem r48213 : OptReplay.Span certDb 48213 48214 :=
  OptReplay.advanceRup certDb 48213 [(7345,382), (48206,15), (7278,270), (48209,279), (7286,22), (42192,39), (48212,86), (34967,95), (1170,71), (1175,7), (32419,512)] (by decide +kernel)
private theorem r48214 : OptReplay.Span certDb 48214 48215 :=
  OptReplay.advanceRup certDb 48214 [(7286,22), (48139,119), (7342,374), (38794,87), (40003,7), (48137,15), (34661,263), (34628,343), (48164,71), (16542,512)] (by decide +kernel)
private theorem r48215 : OptReplay.Span certDb 48215 48216 :=
  OptReplay.advanceRup certDb 48215 [(48032,111), (7286,22), (48139,119), (7342,374), (48214,383), (48142,14), (35075,31), (48146,47), (42033,103), (7305,302), (7336,358), (13940,262), (3787,512)] (by decide +kernel)
private theorem r48216 : OptReplay.Span certDb 48216 48217 :=
  OptReplay.advanceRup certDb 48216 [(48146,47), (27624,311), (37740,335), (19512,263), (7324,78), (13981,86), (13940,102), (24483,62), (6316,512)] (by decide +kernel)
private theorem r48217 : OptReplay.Span certDb 48217 48218 :=
  OptReplay.advanceRup certDb 48217 [(35075,31), (48146,47), (7305,302), (48159,319), (48216,375), (7342,118), (1048,87), (1046,103), (7336,358), (39008,311), (13940,262), (4539,335), (13981,512)] (by decide +kernel)
private theorem r48218 : OptReplay.Span certDb 48218 48219 :=
  OptReplay.advanceRup certDb 48218 [(48032,111), (48144,23), (48217,15), (7278,270), (47562,118), (755,263), (743,287), (1048,87), (1046,103), (36984,39), (7459,358), (13940,30), (4538,335), (33605,79), (7324,512)] (by decide +kernel)
private theorem r48219 : OptReplay.Span certDb 48219 48220 :=
  OptReplay.advanceRup certDb 48219 [(460,375), (3344,303), (7342,118), (7305,46), (1046,103), (48139,23), (36984,39), (20166,79), (7336,358), (7324,334), (43938,512)] (by decide +kernel)
private theorem r48220 : OptReplay.Span certDb 48220 48221 :=
  OptReplay.advanceRup certDb 48220 [(48218,382), (48219,271), (7278,14), (48146,47), (7305,302), (3229,375), (7342,118), (1048,87), (1046,103), (41833,359), (7336,512)] (by decide +kernel)
private theorem r48221 : OptReplay.Span certDb 48221 48222 :=
  OptReplay.advanceRup certDb 48221 [(32202,291), (4062,371), (48153,512)] (by decide +kernel)
private theorem r48222 : OptReplay.Span certDb 48222 48223 :=
  OptReplay.advanceRup certDb 48222 [(48199,346), (48221,299), (1257,484), (48153,290), (29321,355), (614,267), (37923,331), (4885,275), (4884,283), (4853,339), (48213,126), (48215,278), (48220,512)] (by decide +kernel)
private theorem r48223 : OptReplay.Span certDb 48223 48224 :=
  OptReplay.advanceRup certDb 48223 [(7305,302), (40051,327), (7319,70), (47681,103), (38353,87), (7336,358), (41833,512)] (by decide +kernel)
private theorem r48224 : OptReplay.Span certDb 48224 48225 :=
  OptReplay.advanceRup certDb 48224 [(48032,111), (48223,46), (1056,87), (48146,15), (41829,55), (7278,270), (34731,7), (755,263), (3344,303), (40680,38), (42014,71), (46259,78), (34845,103), (7319,326), (41377,31), (39008,311), (44410,512)] (by decide +kernel)
private theorem r48225 : OptReplay.Span certDb 48225 48226 :=
  OptReplay.advanceRup certDb 48225 [(7278,270), (48167,319), (755,263), (23641,327), (38947,335), (7319,70), (7324,78), (47681,103), (42014,39), (38353,87), (33605,31), (13940,512)] (by decide +kernel)
private theorem r48226 : OptReplay.Span certDb 48226 48227 :=
  OptReplay.advanceRup certDb 48226 [(37950,87), (7336,358), (39008,311), (13940,262), (13981,334), (4539,512)] (by decide +kernel)
private theorem r48227 : OptReplay.Span certDb 48227 48228 :=
  OptReplay.advanceRup certDb 48227 [(48032,111), (48224,383), (48225,14), (35075,31), (48146,47), (7305,302), (48226,102), (47681,71), (47092,55), (42033,23), (7319,326), (7288,62), (5079,335), (6316,79), (7324,512)] (by decide +kernel)
private theorem r48228 : OptReplay.Span certDb 48228 48229 :=
  OptReplay.advanceRup certDb 48228 [(35075,31), (48146,47), (42033,103), (7305,302), (7336,358), (13940,262), (555,287), (24336,350), (4779,319), (4557,311), (7475,512)] (by decide +kernel)
private theorem r48229 : OptReplay.Span certDb 48229 48230 :=
  OptReplay.advanceRup certDb 48229 [(7286,22), (38794,87), (48032,111), (48228,15), (7278,270), (48165,47), (48167,319), (48164,71), (38947,335), (7319,326), (13981,310), (45557,512)] (by decide +kernel)
private theorem r48230 : OptReplay.Span certDb 48230 48231 :=
  OptReplay.advanceRup certDb 48230 [(391,263), (26875,343), (16542,512)] (by decide +kernel)
private theorem r48231 : OptReplay.Span certDb 48231 48232 :=
  OptReplay.advanceRup certDb 48231 [(7319,326), (16542,342), (40680,38), (4524,359), (34845,103), (7336,512)] (by decide +kernel)
private theorem r48232 : OptReplay.Span certDb 48232 48233 :=
  OptReplay.advanceRup certDb 48232 [(7286,22), (38794,87), (40003,7), (48032,111), (7278,270), (48167,319), (48164,71), (7319,326), (44410,310), (48230,303), (7305,46), (48231,262), (32220,335), (383,359), (7324,78), (7336,102), (23783,512)] (by decide +kernel)
private theorem r48233 : OptReplay.Span certDb 48233 48234 :=
  OptReplay.advanceRup certDb 48233 [(48227,279), (7286,22), (38794,87), (48229,382), (48232,14), (48146,47), (42033,103), (7305,302), (7336,358), (41833,512)] (by decide +kernel)
private theorem r48234 : OptReplay.Span certDb 48234 48235 :=
  OptReplay.advanceRup certDb 48234 [(42192,39), (46560,95), (46556,71), (37900,47), (24538,7), (7319,326), (32408,86), (7305,302), (37322,319), (35813,79), (36576,335), (7324,512)] (by decide +kernel)
private theorem r48235 : OptReplay.Span certDb 48235 48236 :=
  OptReplay.advanceRup certDb 48235 [(7305,302), (7271,6), (665,335), (42552,94), (37959,79), (7324,512)] (by decide +kernel)
private theorem r48236 : OptReplay.Span certDb 48236 48237 :=
  OptReplay.advanceRup certDb 48236 [(3283,359), (665,335), (25941,351), (7324,78), (34663,375), (37871,86), (1169,512)] (by decide +kernel)
private theorem r48237 : OptReplay.Span certDb 48237 48238 :=
  OptReplay.advanceRup certDb 48237 [(31812,291), (486,275), (7286,22), (42192,39), (48234,15), (7278,270), (48235,46), (48236,303), (47690,262), (34661,375), (3300,351), (32220,335), (37871,86), (7324,78), (35813,512)] (by decide +kernel)
private theorem r48238 : OptReplay.Span certDb 48238 48239 :=
  OptReplay.advanceRup certDb 48238 [(7345,382), (7278,270), (755,263), (3344,303), (48208,22), (7305,46), (47690,512)] (by decide +kernel)
private theorem r48239 : OptReplay.Span certDb 48239 48240 :=
  OptReplay.advanceRup certDb 48239 [(1257,484), (48199,346), (48221,299), (48222,370), (27417,283), (478,355), (486,275), (31812,291), (483,339), (48154,267), (4018,315), (45067,331), (7492,362), (48233,127), (7345,382), (48237,278), (48238,14), (46556,71), (7319,326), (40051,303), (682,263), (40658,287), (47952,351), (44349,359), (7305,46), (17722,7), (17624,375), (37871,86), (7336,102), (38397,79), (37949,31), (7324,334), (13952,270), (5085,512)] (by decide +kernel)
private theorem r48240 : OptReplay.Span certDb 48240 48241 :=
  OptReplay.advanceRup certDb 48240 [(48175,264), (3683,512)] (by decide +kernel)
private theorem r48241 : OptReplay.Span certDb 48241 48242 :=
  OptReplay.advanceRup certDb 48241 [(1248,460), (48239,378), (427,299), (34781,283), (37338,331), (35878,291), (35372,371), (27312,267), (7508,328), (34309,321), (21390,352), (48240,377), (44772,369), (4691,345), (4701,337), (7511,512)] (by decide +kernel)
private theorem r48242 : OptReplay.Span certDb 48242 48243 :=
  OptReplay.advanceRup certDb 48242 [(28597,507), (7478,290), (48125,377), (35878,379), (7524,512)] (by decide +kernel)
private theorem r48243 : OptReplay.Span certDb 48243 48244 :=
  OptReplay.advanceRup certDb 48243 [(169,489), (125,497), (27380,385), (369,409), (37270,459), (28597,507), (2977,425), (2978,417), (277,449), (280,433), (2953,457), (1724,505), (2823,473), (34629,480), (48113,498), (99,483), (25255,395), (27828,475), (100,403), (21382,410), (21380,426), (7553,450), (27421,467), (48197,258), (48198,305), (21379,306), (48182,323), (48203,445), (1245,58), (48204,19), (1233,404), (41778,469), (45712,34), (1251,82), (1163,91), (32681,123), (45719,99), (42026,75), (31686,67), (22492,115), (1254,476), (38508,3), (1257,484), (1248,460), (38952,26), (7320,106), (27298,493), (19786,428), (41936,11), (41968,51), (1124,43), (48242,288), (48239,378), (48241,256), (35878,291), (35372,371), (35212,353), (21390,512)] (by decide +kernel)
private theorem r48244 : OptReplay.Span certDb 48244 48245 :=
  OptReplay.advanceRup certDb 48244 [(35212,257), (7508,328), (34309,321), (4691,345), (4701,337), (14096,264), (7448,272), (4742,512)] (by decide +kernel)
private theorem r48245 : OptReplay.Span certDb 48245 48246 :=
  OptReplay.advanceRup certDb 48245 [(21391,328), (7510,336), (4701,512)] (by decide +kernel)
private theorem r48246 : OptReplay.Span certDb 48246 48247 :=
  OptReplay.advanceRup certDb 48246 [(653,275), (480,371), (39250,355), (7481,512)] (by decide +kernel)
private theorem r48247 : OptReplay.Span certDb 48247 48248 :=
  OptReplay.advanceRup certDb 48247 [(7508,328), (48244,353), (616,345), (19436,265), (14096,512)] (by decide +kernel)
private theorem r48248 : OptReplay.Span certDb 48248 48249 :=
  OptReplay.advanceRup certDb 48248 [(3300,263), (39423,359), (13938,302), (25941,512)] (by decide +kernel)
private theorem r48249 : OptReplay.Span certDb 48249 48250 :=
  OptReplay.advanceRup certDb 48249 [(37270,459), (1248,460), (41460,395), (21380,426), (28597,507), (21382,410), (2365,475), (41423,450), (27421,467), (41778,469), (45712,34), (1251,82), (1165,91), (45719,99), (38952,26), (1254,476), (21524,445), (19596,452), (218,512)] (by decide +kernel)
private theorem r48250 : OptReplay.Span certDb 48250 48251 :=
  OptReplay.advanceRup certDb 48250 [(1121,107), (1191,43), (25150,59), (31036,91), (6942,99), (7178,67), (41798,83), (22840,493), (18210,512)] (by decide +kernel)
private theorem r48251 : OptReplay.Span certDb 48251 48252 :=
  OptReplay.advanceRup certDb 48251 [(48250,19), (1233,404), (41778,469), (45712,34), (1251,82), (34681,512)] (by decide +kernel)
private theorem r48252 : OptReplay.Span certDb 48252 48253 :=
  OptReplay.advanceRup certDb 48252 [(7319,70), (13973,38), (42014,512)] (by decide +kernel)
private theorem r48253 : OptReplay.Span certDb 48253 48254 :=
  OptReplay.advanceRup certDb 48253 [(46560,15), (7305,46), (13938,38), (41368,512)] (by decide +kernel)
private theorem r48254 : OptReplay.Span certDb 48254 48255 :=
  OptReplay.advanceRup certDb 48254 [(7345,382), (391,303), (45534,319), (3261,367), (16609,512)] (by decide +kernel)
private theorem r48255 : OptReplay.Span certDb 48255 48256 :=
  OptReplay.advanceRup certDb 48255 [(7278,14), (45477,327), (46556,71), (7319,512)] (by decide +kernel)
private theorem r48256 : OptReplay.Span certDb 48256 48257 :=
  OptReplay.advanceRup certDb 48256 [(575,329), (714,313), (725,297), (35212,257), (47319,377), (19541,361), (7490,512)] (by decide +kernel)
private theorem r48257 : OptReplay.Span certDb 48257 48258 :=
  OptReplay.advanceRup certDb 48257 [(45765,361), (38934,512)] (by decide +kernel)
private theorem r48258 : OptReplay.Span certDb 48258 48259 :=
  OptReplay.advanceRup certDb 48258 [(40283,346), (4343,512)] (by decide +kernel)
private theorem r48259 : OptReplay.Span certDb 48259 48260 :=
  OptReplay.advanceRup certDb 48259 [(28597,507), (21382,410), (41423,450), (45723,389), (41460,395), (21380,426), (2393,403), (2365,475), (21384,498), (48204,444), (48202,460), (48114,512)] (by decide +kernel)
private theorem r48260 : OptReplay.Span certDb 48260 48261 :=
  OptReplay.advanceRup certDb 48260 [(7336,102), (1079,119), (44587,55), (16600,512)] (by decide +kernel)
private theorem r48261 : OptReplay.Span certDb 48261 48262 :=
  OptReplay.advanceRup certDb 48261 [(7435,232), (41532,153), (33729,209), (7377,158), (7420,214), (44934,512)] (by decide +kernel)
private theorem r48262 : OptReplay.Span certDb 48262 48263 :=
  OptReplay.advanceRup certDb 48262 [(28597,507), (21382,410), (41423,450), (45723,389), (41460,395), (21380,426), (2393,403), (2365,475), (27421,467), (21384,498), (37270,459), (33496,429), (40660,404), (44827,469), (45575,420), (45712,34), (1251,82), (45707,98), (45719,512)] (by decide +kernel)
private theorem r48263 : OptReplay.Span certDb 48263 48264 :=
  OptReplay.advanceRup certDb 48263 [(7500,312), (14108,288), (714,512)] (by decide +kernel)
private theorem r48264 : OptReplay.Span certDb 48264 48265 :=
  OptReplay.advanceRup certDb 48264 [(5050,321), (5061,257), (715,305), (444,377), (37259,329), (46042,512)] (by decide +kernel)
private theorem r48265 : OptReplay.Span certDb 48265 48266 :=
  OptReplay.advanceRup certDb 48265 [(48150,271), (7278,14), (48146,47), (7305,302), (40051,327), (3229,375), (7319,70), (7342,118), (34972,319), (41471,63), (7315,512)] (by decide +kernel)
private theorem r48266 : OptReplay.Span certDb 48266 48267 :=
  OptReplay.advanceRup certDb 48266 [(48265,279), (7286,22), (40003,7), (48139,119), (48137,15), (7342,374), (7278,270), (45006,359), (3224,319), (7336,102), (7315,62), (24307,512)] (by decide +kernel)
private theorem r48267 : OptReplay.Span certDb 48267 48268 :=
  OptReplay.advanceRup certDb 48267 [(3828,335), (3837,319), (27756,512)] (by decide +kernel)
private theorem r48268 : OptReplay.Span certDb 48268 48269 :=
  OptReplay.advanceRup certDb 48268 [(4390,315), (652,299), (35075,31), (31849,7), (48146,47), (7305,302), (48267,375), (7342,118), (1048,87), (42570,54), (41938,358), (7272,70), (23798,63), (6553,79), (7315,318), (7324,334), (4532,512)] (by decide +kernel)
private theorem r48269 : OptReplay.Span certDb 48269 48270 :=
  OptReplay.advanceRup certDb 48269 [(653,275), (1048,87), (48139,23), (36984,39), (41938,358), (7286,278), (4549,327), (4538,335), (7319,70), (7324,78), (33605,31), (37965,512)] (by decide +kernel)
private theorem r48270 : OptReplay.Span certDb 48270 48271 :=
  OptReplay.advanceRup certDb 48270 [(4855,347), (7482,290), (652,299), (41376,267), (5012,331), (41941,371), (48269,119), (7342,374), (454,351), (7333,94), (42663,71), (35024,63), (7319,326), (7315,318), (34968,512)] (by decide +kernel)
private theorem r48271 : OptReplay.Span certDb 48271 48272 :=
  OptReplay.advanceRup certDb 48271 [(3793,335), (3799,319), (27756,512)] (by decide +kernel)
private theorem r48272 : OptReplay.Span certDb 48272 48273 :=
  OptReplay.advanceRup certDb 48272 [(4390,315), (4855,347), (7482,290), (652,299), (41376,267), (5012,331), (41941,371), (48258,355), (653,275), (48032,111), (48266,383), (48270,271), (7278,14), (46560,95), (48146,47), (7333,350), (7305,302), (48271,375), (7342,118), (48139,23), (7286,278), (48268,512)] (by decide +kernel)
private theorem r48273 : OptReplay.Span certDb 48273 48274 :=
  OptReplay.advanceRup certDb 48273 [(25385,87), (37959,79), (47663,512)] (by decide +kernel)
private theorem r48274 : OptReplay.Span certDb 48274 48275 :=
  OptReplay.advanceRup certDb 48274 [(48273,95), (42552,512)] (by decide +kernel)
private theorem r48275 : OptReplay.Span certDb 48275 48276 :=
  OptReplay.advanceRup certDb 48275 [(37787,334), (41434,512)] (by decide +kernel)
private theorem r48276 : OptReplay.Span certDb 48276 48277 :=
  OptReplay.advanceRup certDb 48276 [(38423,87), (34982,71), (36313,7), (7272,512)] (by decide +kernel)
private theorem r48277 : OptReplay.Span certDb 48277 48278 :=
  OptReplay.advanceRup certDb 48277 [(7538,488), (7527,448), (30567,425), (35117,441), (24279,457), (19138,433), (7558,512)] (by decide +kernel)
private theorem r48278 : OptReplay.Span certDb 48278 48279 :=
  OptReplay.advanceRup certDb 48278 [(494,345), (4136,321), (26790,289), (7480,512)] (by decide +kernel)
private theorem r48279 : OptReplay.Span certDb 48279 48280 :=
  OptReplay.advanceRup certDb 48279 [(22389,507), (7508,328), (7524,376), (37913,512)] (by decide +kernel)
private theorem r48280 : OptReplay.Span certDb 48280 48281 :=
  OptReplay.advanceRup certDb 48280 [(33507,496), (35905,473), (47424,512)] (by decide +kernel)
private theorem r48281 : OptReplay.Span certDb 48281 48282 :=
  OptReplay.advanceRup certDb 48281 [(204,481), (36884,457), (23626,441), (21860,433), (32096,496), (7566,488), (19136,512)] (by decide +kernel)
private theorem r48282 : OptReplay.Span certDb 48282 48283 :=
  OptReplay.advanceRup certDb 48282 [(1245,444), (38362,427), (31446,395), (22399,402), (21868,467), (16942,509), (45649,451), (37600,91), (19510,107), (1260,492), (25396,429), (1242,42), (46260,35), (37789,123), (19685,3), (7298,66), (8876,388), (19706,26), (32761,469), (32487,512)] (by decide +kernel)
private theorem r48283 : OptReplay.Span certDb 48283 48284 :=
  OptReplay.advanceRup certDb 48283 [(1245,444), (38362,427), (31446,395), (22399,402), (21868,467), (16942,509), (45649,451), (48282,476), (224,413), (31547,501), (1236,26), (1263,114), (20104,461), (1138,75), (18505,107), (32487,468), (37271,42), (17845,512)] (by decide +kernel)
private theorem r48284 : OptReplay.Span certDb 48284 48285 :=
  OptReplay.advanceRup certDb 48284 [(1257,484), (38362,427), (21868,467), (16942,509), (19908,115), (1891,501), (1263,512)] (by decide +kernel)
private theorem r48285 : OptReplay.Span certDb 48285 48286 :=
  OptReplay.advanceRup certDb 48285 [(32168,483), (38362,427), (25186,499), (22389,458), (26809,443), (31772,491), (48283,99), (1257,484), (1245,444), (22399,402), (21868,467), (16942,509), (1263,500), (45773,106), (1905,413), (1904,429), (33435,42), (1066,123), (1236,26), (32685,34), (36723,512)] (by decide +kernel)
private theorem r48286 : OptReplay.Span certDb 48286 48287 :=
  OptReplay.advanceRup certDb 48286 [(85,493), (27373,512)] (by decide +kernel)
private theorem r48287 : OptReplay.Span certDb 48287 48288 :=
  OptReplay.advanceRup certDb 48287 [(22389,458), (26809,443), (1245,444), (31772,491), (38362,427), (25186,499), (21868,467), (16942,509), (1260,106), (37482,428), (23658,75), (33874,421), (19790,50), (1102,35), (24590,512)] (by decide +kernel)
private theorem r48288 : OptReplay.Span certDb 48288 48289 :=
  OptReplay.advanceRup certDb 48288 [(32168,483), (22389,458), (31772,491), (26809,443), (38362,427), (25186,499), (21868,467), (16942,509), (1245,444), (48283,99), (1257,484), (48284,477), (37600,91), (48285,114), (48286,501), (7572,468), (37493,389), (48287,492), (25396,429), (2263,413), (2262,421), (2261,437), (23575,461), (1242,42), (1236,26), (37693,512)] (by decide +kernel)
private theorem r48289 : OptReplay.Span certDb 48289 48290 :=
  OptReplay.advanceRup certDb 48289 [(38423,87), (48276,63), (37054,39), (7272,6), (7300,94), (1135,31), (42476,512)] (by decide +kernel)
private theorem r48290 : OptReplay.Span certDb 48290 48291 :=
  OptReplay.advanceRup certDb 48290 [(7464,330), (7452,378), (3511,512)] (by decide +kernel)
private theorem r48291 : OptReplay.Span certDb 48291 48292 :=
  OptReplay.advanceRup certDb 48291 [(1258,228), (33675,237), (8901,196), (40659,255), (38815,245), (38946,189), (41279,158), (1264,246), (1246,190), (5576,512)] (by decide +kernel)
private theorem r48292 : OptReplay.Span certDb 48292 48293 :=
  OptReplay.advanceRup certDb 48292 [(7345,382), (42192,39), (3293,295), (7296,512)] (by decide +kernel)
private theorem r48293 : OptReplay.Span certDb 48293 48294 :=
  OptReplay.advanceRup certDb 48293 [(44284,111), (48164,512)] (by decide +kernel)
private theorem r48294 : OptReplay.Span certDb 48294 48295 :=
  OptReplay.advanceRup certDb 48294 [(46556,126), (37347,111), (38699,39), (35075,31), (7296,294), (7291,286), (4785,512)] (by decide +kernel)
private theorem r48295 : OptReplay.Span certDb 48295 48296 :=
  OptReplay.advanceRup certDb 48295 [(36223,374), (3746,512)] (by decide +kernel)
private theorem r48296 : OptReplay.Span certDb 48296 48297 :=
  OptReplay.advanceRup certDb 48296 [(7345,382), (13946,358), (45915,512)] (by decide +kernel)
private theorem r48297 : OptReplay.Span certDb 48297 48298 :=
  OptReplay.advanceRup certDb 48297 [(42127,315), (7482,512)] (by decide +kernel)
private theorem r48298 : OptReplay.Span certDb 48298 48299 :=
  OptReplay.advanceRup certDb 48298 [(46262,266), (32380,512)] (by decide +kernel)
private theorem r48299 : OptReplay.Span certDb 48299 48300 :=
  OptReplay.advanceRup certDb 48299 [(14110,320), (36624,257), (17607,512)] (by decide +kernel)
private theorem r48300 : OptReplay.Span certDb 48300 48301 :=
  OptReplay.advanceRup certDb 48300 [(24055,329), (715,281), (47652,352), (27844,512)] (by decide +kernel)
private theorem r48301 : OptReplay.Span certDb 48301 48302 :=
  OptReplay.advanceRup certDb 48301 [(659,337), (19541,353), (31092,272), (22895,512)] (by decide +kernel)
private theorem r48302 : OptReplay.Span certDb 48302 48303 :=
  OptReplay.advanceRup certDb 48302 [(7500,314), (14118,378), (22839,338), (23816,512)] (by decide +kernel)
private theorem r48303 : OptReplay.Span certDb 48303 48304 :=
  OptReplay.advanceRup certDb 48303 [(584,327), (4755,279), (13944,512)] (by decide +kernel)
private theorem r48304 : OptReplay.Span certDb 48304 48305 :=
  OptReplay.advanceRup certDb 48304 [(46559,95), (7328,86), (13990,118), (6728,47), (25642,512)] (by decide +kernel)
private theorem r48305 : OptReplay.Span certDb 48305 48306 :=
  OptReplay.advanceRup certDb 48305 [(39210,216), (972,209), (1021,153), (35371,225), (7420,214), (41282,254), (45001,512)] (by decide +kernel)
private theorem r48306 : OptReplay.Span certDb 48306 48307 :=
  OptReplay.advanceRup certDb 48306 [(35467,111), (35813,79), (46591,31), (13952,512)] (by decide +kernel)
private theorem r48307 : OptReplay.Span certDb 48307 48308 :=
  OptReplay.advanceRup certDb 48307 [(34911,311), (593,287), (46557,303), (45048,263), (7291,30), (22181,367), (40357,111), (7339,512)] (by decide +kernel)
private theorem r48308 : OptReplay.Span certDb 48308 48309 :=
  OptReplay.advanceRup certDb 48308 [(1225,7), (46591,87), (13944,512)] (by decide +kernel)
private theorem r48309 : OptReplay.Span certDb 48309 48310 :=
  OptReplay.advanceRup certDb 48309 [(4412,315), (477,371), (7500,312), (7522,368), (4109,512)] (by decide +kernel)
private theorem r48310 : OptReplay.Span certDb 48310 48311 :=
  OptReplay.advanceRup certDb 48310 [(46560,15), (35084,71), (24027,79), (48289,512)] (by decide +kernel)
private theorem r48311 : OptReplay.Span certDb 48311 48312 :=
  OptReplay.advanceRup certDb 48311 [(34845,39), (33556,30), (43597,512)] (by decide +kernel)
private theorem r48312 : OptReplay.Span certDb 48312 48313 :=
  OptReplay.advanceRup certDb 48312 [(45711,389), (1257,484), (33874,429), (182,453), (2271,405), (1242,426), (7533,468), (1233,402), (38362,507), (24488,509), (18155,411), (21382,512)] (by decide +kernel)
private theorem r48313 : OptReplay.Span certDb 48313 48314 :=
  OptReplay.advanceRup certDb 48313 [(39962,312), (23662,328), (5061,281), (7476,408), (38030,512)] (by decide +kernel)
private theorem r48314 : OptReplay.Span certDb 48314 48315 :=
  OptReplay.advanceRup certDb 48314 [(7452,378), (25218,322), (3574,512)] (by decide +kernel)
private theorem r48315 : OptReplay.Span certDb 48315 48316 :=
  OptReplay.advanceRup certDb 48315 [(4430,353), (32291,512)] (by decide +kernel)
private theorem r48316 : OptReplay.Span certDb 48316 48317 :=
  OptReplay.advanceRup certDb 48316 [(31827,409), (34670,393), (7539,512)] (by decide +kernel)
private theorem r48317 : OptReplay.Span certDb 48317 48318 :=
  OptReplay.advanceRup certDb 48317 [(169,401), (2432,449), (21387,512)] (by decide +kernel)
private theorem r48318 : OptReplay.Span certDb 48318 48319 :=
  OptReplay.advanceRup certDb 48318 [(7470,272), (26811,443), (3730,313), (14118,512)] (by decide +kernel)
private theorem r48319 : OptReplay.Span certDb 48319 48320 :=
  OptReplay.advanceRup certDb 48319 [(41949,111), (37950,87), (7339,366), (7328,342), (4181,512)] (by decide +kernel)
private theorem r48320 : OptReplay.Span certDb 48320 48321 :=
  OptReplay.advanceRup certDb 48320 [(1131,39), (47681,127), (46556,15), (44598,87), (7296,294), (7328,342), (4753,512)] (by decide +kernel)
private theorem r48321 : OptReplay.Span certDb 48321 48322 :=
  OptReplay.advanceRup certDb 48321 [(4201,367), (4753,295), (7339,110), (7296,38), (37699,512)] (by decide +kernel)
private theorem r48322 : OptReplay.Span certDb 48322 48323 :=
  OptReplay.advanceRup certDb 48322 [(873,173), (44883,119), (1264,244), (5638,221), (5651,165), (5652,157), (33812,204), (44793,87), (44810,512)] (by decide +kernel)
private theorem r48323 : OptReplay.Span certDb 48323 48324 :=
  OptReplay.advanceRup certDb 48323 [(860,199), (36486,207), (7409,320), (7416,328), (29417,512)] (by decide +kernel)
private theorem r48324 : OptReplay.Span certDb 48324 48325 :=
  OptReplay.advanceRup certDb 48324 [(987,167), (888,231), (41267,512)] (by decide +kernel)
private theorem r48325 : OptReplay.Span certDb 48325 48326 :=
  OptReplay.advanceRup certDb 48325 [(1237,156), (5640,221), (5651,189), (5654,181), (5649,197), (35984,94), (35045,70), (41289,54), (46555,512)] (by decide +kernel)
private theorem r48326 : OptReplay.Span certDb 48326 48327 :=
  OptReplay.advanceRup certDb 48326 [(35093,509), (14075,468), (23507,500), (1873,512)] (by decide +kernel)
private theorem r48327 : OptReplay.Span certDb 48327 48328 :=
  OptReplay.advanceRup certDb 48327 [(41935,412), (1882,445), (23079,512)] (by decide +kernel)
private theorem r48328 : OptReplay.Span certDb 48328 48329 :=
  OptReplay.advanceRup certDb 48328 [(647,299), (7500,442), (7492,362), (22942,499), (3967,371), (7522,512)] (by decide +kernel)
private theorem r48329 : OptReplay.Span certDb 48329 48330 :=
  OptReplay.advanceRup certDb 48329 [(647,299), (3967,363), (414,379), (7492,512)] (by decide +kernel)
private theorem r48330 : OptReplay.Span certDb 48330 48331 :=
  OptReplay.advanceRup certDb 48330 [(41433,91), (41439,106), (26672,512)] (by decide +kernel)
private theorem r48331 : OptReplay.Span certDb 48331 48332 :=
  OptReplay.advanceRup certDb 48331 [(21828,43), (43000,91), (7305,46), (7333,94), (6531,512)] (by decide +kernel)
private theorem r48332 : OptReplay.Span certDb 48332 48333 :=
  OptReplay.advanceRup certDb 48332 [(647,299), (41378,267), (24082,370), (5012,283), (47686,347), (23803,291), (7291,30), (7333,94), (48253,110), (6477,512)] (by decide +kernel)
private theorem r48333 : OptReplay.Span certDb 48333 48334 :=
  OptReplay.advanceRup certDb 48333 [(41378,267), (47686,347), (7278,14), (7333,94), (46560,512)] (by decide +kernel)
private theorem r48334 : OptReplay.Span certDb 48334 48335 :=
  OptReplay.advanceRup certDb 48334 [(6806,107), (7064,35), (7339,110), (7296,38), (44452,512)] (by decide +kernel)
private theorem r48335 : OptReplay.Span certDb 48335 48336 :=
  OptReplay.advanceRup certDb 48335 [(45446,3), (7267,6), (48334,27), (7270,98), (7291,30), (43591,35), (34831,39), (7296,512)] (by decide +kernel)
private theorem r48336 : OptReplay.Span certDb 48336 48337 :=
  OptReplay.advanceRup certDb 48336 [(24082,370), (47686,347), (4643,355), (23803,291), (7333,94), (7336,102), (7296,38), (41374,512)] (by decide +kernel)
private theorem r48337 : OptReplay.Span certDb 48337 48338 :=
  OptReplay.advanceRup certDb 48337 [(46560,15), (46559,71), (23547,63), (13969,512)] (by decide +kernel)
private theorem r48338 : OptReplay.Span certDb 48338 48339 :=
  OptReplay.advanceRup certDb 48338 [(34600,393), (23529,512)] (by decide +kernel)
private theorem r48339 : OptReplay.Span certDb 48339 48340 :=
  OptReplay.advanceRup certDb 48339 [(45650,258), (5164,512)] (by decide +kernel)
private theorem r48340 : OptReplay.Span certDb 48340 48341 :=
  OptReplay.advanceRup certDb 48340 [(510,303), (45904,383), (504,359), (505,335), (23102,375), (37982,295), (42665,311), (7486,512)] (by decide +kernel)
private theorem r48341 : OptReplay.Span certDb 48341 48342 :=
  OptReplay.advanceRup certDb 48341 [(43439,35), (39787,51), (46099,11), (26565,99), (41898,107), (42777,83), (7329,114), (37808,67), (28565,43), (1228,27), (40816,58), (7320,74), (45397,500), (22634,474), (22672,419), (1239,420), (21669,498), (44668,429), (33979,512)] (by decide +kernel)
private theorem r48342 : OptReplay.Span certDb 48342 48343 :=
  OptReplay.advanceRup certDb 48342 [(45746,71), (44452,39), (25742,15), (7296,290), (572,355), (7336,102), (6705,47), (1106,79), (48289,22), (48274,512)] (by decide +kernel)
private theorem r48343 : OptReplay.Span certDb 48343 48344 :=
  OptReplay.advanceRup certDb 48343 [(45446,3), (32391,43), (41898,107), (7270,26), (41896,75), (37271,512)] (by decide +kernel)
private theorem r48344 : OptReplay.Span certDb 48344 48345 :=
  OptReplay.advanceRup certDb 48344 [(27415,467), (28426,491), (1251,468), (1260,492), (38364,512)] (by decide +kernel)
private theorem r48345 : OptReplay.Span certDb 48345 48346 :=
  OptReplay.advanceRup certDb 48345 [(974,129), (850,241), (6083,217), (41299,256), (7439,368), (7427,344), (39996,512)] (by decide +kernel)
private theorem r48346 : OptReplay.Span certDb 48346 48347 :=
  OptReplay.advanceRup certDb 48346 [(7442,248), (1044,129), (41673,225), (1040,153), (1028,169), (44142,429), (14052,512)] (by decide +kernel)
private theorem r48347 : OptReplay.Span certDb 48347 48348 :=
  OptReplay.advanceRup certDb 48347 [(46013,460), (46235,469), (38382,509), (352,429), (38374,485), (3037,437), (7442,248), (40552,169), (7400,176), (5545,209), (14052,512)] (by decide +kernel)
private theorem r48348 : OptReplay.Span certDb 48348 48349 :=
  OptReplay.advanceRup certDb 48348 [(997,193), (41914,185), (44779,177), (7383,216), (41921,512)] (by decide +kernel)
private theorem r48349 : OptReplay.Span certDb 48349 48350 :=
  OptReplay.advanceRup certDb 48349 [(1044,129), (7346,388), (38382,509), (38374,485), (7442,248), (14006,224), (41673,512)] (by decide +kernel)
private theorem r48350 : OptReplay.Span certDb 48350 48351 :=
  OptReplay.advanceRup certDb 48350 [(1044,129), (7346,388), (5556,185), (41673,225), (7404,444), (14006,484), (45717,469), (2573,437), (37493,500), (1908,429), (7400,176), (972,209), (5558,169), (14052,512)] (by decide +kernel)
private theorem r48351 : OptReplay.Span certDb 48351 48352 :=
  OptReplay.advanceRup certDb 48351 [(32948,229), (828,237), (838,181), (47012,213), (43644,156), (43539,78), (43544,95), (1009,189), (43535,165), (1255,222), (39239,86), (39232,207), (45662,127), (37145,63), (1167,71), (37002,119), (42109,512)] (by decide +kernel)
private theorem r48352 : OptReplay.Span certDb 48352 48353 :=
  OptReplay.advanceRup certDb 48352 [(840,141), (828,237), (922,167), (37182,239), (923,159), (33310,247), (1261,110), (1237,30), (40374,55), (45492,512)] (by decide +kernel)
private theorem r48353 : OptReplay.Span certDb 48353 48354 :=
  OptReplay.advanceRup certDb 48353 [(37117,63), (44692,247), (22860,110), (41623,175), (6711,47), (1243,512)] (by decide +kernel)
private theorem r48354 : OptReplay.Span certDb 48354 48355 :=
  OptReplay.advanceRup certDb 48354 [(48353,70), (24611,512)] (by decide +kernel)
private theorem r48355 : OptReplay.Span certDb 48355 48356 :=
  OptReplay.advanceRup certDb 48355 [(5702,189), (48351,204), (5698,157), (828,237), (43559,190), (5696,173), (5694,197), (48352,223), (1255,94), (48354,512)] (by decide +kernel)
private theorem r48356 : OptReplay.Span certDb 48356 48357 :=
  OptReplay.advanceRup certDb 48356 [(46217,477), (46013,460), (7426,216), (3037,437), (5536,177), (7400,512)] (by decide +kernel)
private theorem r48357 : OptReplay.Span certDb 48357 48358 :=
  OptReplay.advanceRup certDb 48357 [(19002,452), (39768,512)] (by decide +kernel)
private theorem r48358 : OptReplay.Span certDb 48358 48359 :=
  OptReplay.advanceRup certDb 48358 [(39210,177), (7426,476), (7400,436), (48357,512)] (by decide +kernel)
private theorem r48359 : OptReplay.Span certDb 48359 48360 :=
  OptReplay.advanceRup certDb 48359 [(35665,405), (45804,493), (1957,501), (14037,420), (43681,508), (23601,512)] (by decide +kernel)
private theorem r48360 : OptReplay.Span certDb 48360 48361 :=
  OptReplay.advanceRup certDb 48360 [(42663,127), (1151,39), (43686,167), (1240,512)] (by decide +kernel)
private theorem r48361 : OptReplay.Span certDb 48361 48362 :=
  OptReplay.advanceRup certDb 48361 [(1152,63), (41374,103), (33554,31), (47637,119), (33442,78), (44806,512)] (by decide +kernel)
private theorem r48362 : OptReplay.Span certDb 48362 48363 :=
  OptReplay.advanceRup certDb 48362 [(1240,166), (1252,214), (48360,71), (5617,247), (43686,126), (1055,31), (35024,63), (42005,55), (32527,79), (45665,111), (47608,512)] (by decide +kernel)
private theorem r48363 : OptReplay.Span certDb 48363 48364 :=
  OptReplay.advanceRup certDb 48363 [(41829,127), (46555,71), (8904,246), (35056,110), (35091,102), (44587,512)] (by decide +kernel)
private theorem r48364 : OptReplay.Span certDb 48364 48365 :=
  OptReplay.advanceRup certDb 48364 [(5696,173), (47012,213), (1252,214), (41280,158), (47498,175), (1243,46), (5698,157), (5694,197), (828,237), (838,181), (48363,55), (8886,30), (1055,127), (1148,79), (8904,246), (34156,231), (35091,102), (44605,119), (37795,111), (28958,71), (42318,512)] (by decide +kernel)
private theorem r48365 : OptReplay.Span certDb 48365 48366 :=
  OptReplay.advanceRup certDb 48365 [(46560,15), (26696,71), (43557,512)] (by decide +kernel)
private theorem r48366 : OptReplay.Span certDb 48366 48367 :=
  OptReplay.advanceRup certDb 48366 [(44587,55), (32787,31), (8886,512)] (by decide +kernel)
private theorem r48367 : OptReplay.Span certDb 48367 48368 :=
  OptReplay.advanceRup certDb 48367 [(32744,19), (32485,91), (47098,474), (1233,402), (37733,512)] (by decide +kernel)
private theorem r48368 : OptReplay.Span certDb 48368 48369 :=
  OptReplay.advanceRup certDb 48368 [(1120,107), (1191,11), (48367,115), (31654,443), (28625,27), (7279,18), (1245,58), (32697,512)] (by decide +kernel)
private theorem r48369 : OptReplay.Span certDb 48369 48370 :=
  OptReplay.advanceRup certDb 48369 [(27317,451), (1242,42), (37976,466), (48368,75), (1248,458), (34747,475), (19967,403), (19984,499), (1254,90), (1233,18), (1263,114), (35998,491), (32391,98), (36817,107), (1260,512)] (by decide +kernel)
private theorem r48370 : OptReplay.Span certDb 48370 48371 :=
  OptReplay.advanceRup certDb 48370 [(27415,467), (39800,443), (23233,491), (1245,58), (1260,106), (6586,115), (22505,499), (1263,512)] (by decide +kernel)
private theorem r48371 : OptReplay.Span certDb 48371 48372 :=
  OptReplay.advanceRup certDb 48371 [(40558,477), (16942,507), (31451,461), (1518,445), (35687,405), (7568,452), (1406,501), (19377,123), (48369,426), (27415,467), (1251,82), (48370,459), (1248,74), (1178,43), (26022,115), (36569,107), (37905,91), (7307,58), (1260,490), (40553,512)] (by decide +kernel)
private theorem r48372 : OptReplay.Span certDb 48372 48373 :=
  OptReplay.advanceRup certDb 48372 [(887,233), (41673,225), (7434,488), (7430,480), (2401,512)] (by decide +kernel)
private theorem r48373 : OptReplay.Span certDb 48373 48374 :=
  OptReplay.advanceRup certDb 48373 [(276,457), (2976,393), (2647,481), (2817,473), (7359,136), (7538,496), (7566,448), (1044,129), (5556,185), (41673,225), (2126,417), (7430,484), (7380,160), (2264,445), (36416,193), (14047,512)] (by decide +kernel)
private theorem r48374 : OptReplay.Span certDb 48374 48375 :=
  OptReplay.advanceRup certDb 48374 [(32833,204), (7386,180), (6064,512)] (by decide +kernel)
private theorem r48375 : OptReplay.Span certDb 48375 48376 :=
  OptReplay.advanceRup certDb 48375 [(27415,467), (2393,403), (47694,512)] (by decide +kernel)
private theorem r48376 : OptReplay.Span certDb 48376 48377 :=
  OptReplay.advanceRup certDb 48376 [(27415,467), (46540,395), (38362,507), (24540,267), (47018,283), (7460,264), (47030,361), (7520,362), (42036,299), (3529,379), (42030,355), (7524,376), (31784,291), (7518,352), (7478,288), (3683,512)] (by decide +kernel)
private theorem r48377 : OptReplay.Span certDb 48377 48378 :=
  OptReplay.advanceRup certDb 48377 [(36947,23), (43580,119), (1264,246), (43696,79), (1249,206), (46003,254), (5326,512)] (by decide +kernel)
private theorem r48378 : OptReplay.Span certDb 48378 48379 :=
  OptReplay.advanceRup certDb 48378 [(31847,306), (31822,347), (17188,512)] (by decide +kernel)
private theorem r48379 : OptReplay.Span certDb 48379 48380 :=
  OptReplay.advanceRup certDb 48379 [(26706,313), (7500,314), (4637,355), (7518,352), (47319,328), (27705,512)] (by decide +kernel)
private theorem r48380 : OptReplay.Span certDb 48380 48381 :=
  OptReplay.advanceRup certDb 48380 [(27415,467), (46540,395), (38362,507), (24540,267), (47018,283), (690,323), (7460,264), (47030,361), (7520,362), (533,315), (3529,379), (31784,291), (7500,312), (7482,346), (7524,376), (26706,289), (3731,257), (4866,331), (46188,329), (7508,512)] (by decide +kernel)
private theorem r48381 : OptReplay.Span certDb 48381 48382 :=
  OptReplay.advanceRup certDb 48381 [(38966,361), (25752,305), (7520,362), (21379,306), (35802,512)] (by decide +kernel)
private theorem r48382 : OptReplay.Span certDb 48382 48383 :=
  OptReplay.advanceRup certDb 48382 [(47718,321), (47075,379), (18297,377), (7524,512)] (by decide +kernel)
private theorem r48383 : OptReplay.Span certDb 48383 48384 :=
  OptReplay.advanceRup certDb 48383 [(21380,418), (27317,451), (37976,466), (18475,475), (24205,483), (28552,490), (2927,443), (1254,90), (21382,410), (32108,512)] (by decide +kernel)
private theorem r48384 : OptReplay.Span certDb 48384 48385 :=
  OptReplay.advanceRup certDb 48384 [(32760,475), (2047,499), (34466,75), (1254,90), (1263,114), (25259,50), (19529,512)] (by decide +kernel)
private theorem r48385 : OptReplay.Span certDb 48385 48386 :=
  OptReplay.advanceRup certDb 48385 [(41948,429), (1242,42), (7572,468), (1236,26), (19798,474), (17079,99), (25186,499), (37693,512)] (by decide +kernel)
private theorem r48386 : OptReplay.Span certDb 48386 48387 :=
  OptReplay.advanceRup certDb 48386 [(21380,418), (7572,468), (41948,429), (36550,405), (48383,506), (21868,467), (22399,402), (46094,491), (40622,483), (48385,410), (2047,499), (37485,443), (48384,512)] (by decide +kernel)
private theorem r48387 : OptReplay.Span certDb 48387 48388 :=
  OptReplay.advanceRup certDb 48387 [(45655,410), (24496,475), (1254,90), (32485,115), (32106,402), (45785,512)] (by decide +kernel)
private theorem r48388 : OptReplay.Span certDb 48388 48389 :=
  OptReplay.advanceRup certDb 48388 [(41723,389), (27629,477), (41948,429), (1242,42), (27317,451), (35382,421), (31450,453), (7555,444), (35383,509), (36550,405), (87,501), (43562,461), (21380,418), (48386,459), (1248,74), (21385,466), (28552,490), (48387,442), (2939,403), (39034,19), (1233,512)] (by decide +kernel)
private theorem r48389 : OptReplay.Span certDb 48389 48390 :=
  OptReplay.advanceRup certDb 48389 [(28004,429), (47528,469), (38421,461), (7562,512)] (by decide +kernel)
private theorem r48390 : OptReplay.Span certDb 48390 48391 :=
  OptReplay.advanceRup certDb 48390 [(37934,500), (19,512)] (by decide +kernel)
private theorem r48391 : OptReplay.Span certDb 48391 48392 :=
  OptReplay.advanceRup certDb 48391 [(1246,62), (7399,238), (44270,111), (1200,55), (1057,127), (8886,30), (45666,71), (23558,512)] (by decide +kernel)
private theorem r48392 : OptReplay.Span certDb 48392 48393 :=
  OptReplay.advanceRup certDb 48392 [(777,245), (782,189), (781,229), (36449,221), (5425,181), (1246,62), (43677,213), (41797,119), (39588,31), (43669,231), (1264,246), (1258,102), (46155,214), (45966,87), (46575,55), (44205,512)] (by decide +kernel)
private theorem r48393 : OptReplay.Span certDb 48393 48394 :=
  OptReplay.advanceRup certDb 48393 [(866,205), (5830,221), (7415,456), (7426,472), (31148,512)] (by decide +kernel)
private theorem r48394 : OptReplay.Span certDb 48394 48395 :=
  OptReplay.advanceRup certDb 48394 [(811,129), (807,209), (7349,512)] (by decide +kernel)
private theorem r48395 : OptReplay.Span certDb 48395 48396 :=
  OptReplay.advanceRup certDb 48395 [(39041,177), (796,225), (14045,512)] (by decide +kernel)
private theorem r48396 : OptReplay.Span certDb 48396 48397 :=
  OptReplay.advanceRup certDb 48396 [(1248,74), (21385,426), (1192,11), (47582,91), (1190,51), (1138,99), (20263,443), (32785,491), (42717,58), (1075,123), (32778,43), (8888,512)] (by decide +kernel)
private theorem r48397 : OptReplay.Span certDb 48397 48398 :=
  OptReplay.advanceRup certDb 48397 [(45649,451), (46595,395), (32628,467), (7563,492), (48396,458), (37158,114), (44048,499), (148,491), (2608,443), (44179,123), (1245,58), (8888,42), (1206,51), (34528,99), (32778,75), (37770,419), (8893,512)] (by decide +kernel)
private theorem r48398 : OptReplay.Span certDb 48398 48399 :=
  OptReplay.advanceRup certDb 48398 [(7563,492), (37158,114), (44048,499), (148,491), (2608,443), (1245,58), (17902,11), (31525,91), (1254,474), (7280,74), (2593,419), (34802,99), (8893,50), (1206,43), (6448,123), (24604,512)] (by decide +kernel)
private theorem r48399 : OptReplay.Span certDb 48399 48400 :=
  OptReplay.advanceRup certDb 48399 [(3515,379), (4412,315), (23352,512)] (by decide +kernel)
private theorem r48400 : OptReplay.Span certDb 48400 48401 :=
  OptReplay.advanceRup certDb 48400 [(3344,303), (38059,310), (3294,512)] (by decide +kernel)
private theorem r48401 : OptReplay.Span certDb 48401 48402 :=
  OptReplay.advanceRup certDb 48401 [(48400,351), (44349,327), (35644,311), (46654,295), (7487,512)] (by decide +kernel)
private theorem r48402 : OptReplay.Span certDb 48402 48403 :=
  OptReplay.advanceRup certDb 48402 [(45801,232), (5710,512)] (by decide +kernel)
private theorem r48403 : OptReplay.Span certDb 48403 48404 :=
  OptReplay.advanceRup certDb 48403 [(47437,201), (797,249), (21815,193), (48402,153), (47054,225), (41282,512)] (by decide +kernel)
private theorem r48404 : OptReplay.Span certDb 48404 48405 :=
  OptReplay.advanceRup certDb 48404 [(47012,213), (6101,207), (5617,247), (828,237), (838,181), (1261,110), (41949,127), (43686,252), (779,221), (5406,189), (5403,197), (5412,157), (5410,173), (778,229), (1255,94), (37106,119), (1237,30), (39740,512)] (by decide +kernel)
private theorem r48405 : OptReplay.Span certDb 48405 48406 :=
  OptReplay.advanceRup certDb 48405 [(1086,87), (23457,79), (1088,39), (38003,7), (33494,70), (39402,111), (46555,95), (1261,236), (41937,512)] (by decide +kernel)
private theorem r48406 : OptReplay.Span certDb 48406 48407 :=
  OptReplay.advanceRup certDb 48406 [(37808,67), (7336,98), (13985,106), (38302,512)] (by decide +kernel)
private theorem r48407 : OptReplay.Span certDb 48407 48408 :=
  OptReplay.advanceRup certDb 48407 [(46341,7), (37949,87), (6500,95), (38595,39), (41937,512)] (by decide +kernel)
private theorem r48408 : OptReplay.Span certDb 48408 48409 :=
  OptReplay.advanceRup certDb 48408 [(45001,255), (44934,159), (41279,230), (1261,236), (47012,213), (43539,157), (874,189), (1246,190), (37191,220), (44253,206), (5859,165), (36449,253), (40704,512)] (by decide +kernel)
private theorem r48409 : OptReplay.Span certDb 48409 48410 :=
  OptReplay.advanceRup certDb 48409 [(915,223), (45814,151), (1255,220), (1234,22), (41485,512)] (by decide +kernel)
private theorem r48410 : OptReplay.Span certDb 48410 48411 :=
  OptReplay.advanceRup certDb 48410 [(41485,23), (5636,245), (39297,180), (34390,189), (1234,150), (35127,38), (1246,190), (6029,223), (35152,512)] (by decide +kernel)
private theorem r48411 : OptReplay.Span certDb 48411 48412 :=
  OptReplay.advanceRup certDb 48411 [(46556,126), (35075,512)] (by decide +kernel)
private theorem r48412 : OptReplay.Span certDb 48412 48413 :=
  OptReplay.advanceRup certDb 48412 [(38508,90), (34976,512)] (by decide +kernel)
private theorem r48413 : OptReplay.Span certDb 48413 48414 :=
  OptReplay.advanceRup certDb 48413 [(628,311), (39070,271), (7312,306), (7278,266), (22751,512)] (by decide +kernel)
private theorem r48414 : OptReplay.Span certDb 48414 48415 :=
  OptReplay.advanceRup certDb 48414 [(23487,11), (45446,19), (43593,512)] (by decide +kernel)
private theorem r48415 : OptReplay.Span certDb 48415 48416 :=
  OptReplay.advanceRup certDb 48415 [(646,339), (22751,267), (7328,342), (7278,270), (39070,512)] (by decide +kernel)
private theorem r48416 : OptReplay.Span certDb 48416 48417 :=
  OptReplay.advanceRup certDb 48416 [(7328,342), (30087,267), (39070,271), (7278,512)] (by decide +kernel)
private theorem r48417 : OptReplay.Span certDb 48417 48418 :=
  OptReplay.advanceRup certDb 48417 [(48415,307), (48416,338), (3967,371), (7481,290), (38407,267), (4373,347), (7278,270), (7333,350), (587,512)] (by decide +kernel)
private theorem r48418 : OptReplay.Span certDb 48418 48419 :=
  OptReplay.advanceRup certDb 48418 [(39297,180), (35127,512)] (by decide +kernel)
private theorem r48419 : OptReplay.Span certDb 48419 48420 :=
  OptReplay.advanceRup certDb 48419 [(646,307), (4384,275), (3511,379), (3967,371), (36108,346), (7481,290), (4373,512)] (by decide +kernel)
private theorem r48420 : OptReplay.Span certDb 48420 48421 :=
  OptReplay.advanceRup certDb 48420 [(7312,310), (30087,267), (41986,512)] (by decide +kernel)
private theorem r48421 : OptReplay.Span certDb 48421 48422 :=
  OptReplay.advanceRup certDb 48421 [(528,299), (1087,23), (1086,55), (48419,339), (48420,306), (24265,346), (22751,267), (7278,270), (46262,258), (41986,311), (33499,287), (47683,512)] (by decide +kernel)
private theorem r48422 : OptReplay.Span certDb 48422 48423 :=
  OptReplay.advanceRup certDb 48422 [(48415,307), (48417,94), (48416,338), (46555,55), (1047,127), (6998,23), (4384,275), (3511,379), (3967,371), (24082,259), (48413,343), (7312,310), (7286,278), (7345,382), (41939,262), (3340,512)] (by decide +kernel)
private theorem r48423 : OptReplay.Span certDb 48423 48424 :=
  OptReplay.advanceRup certDb 48423 [(7507,334), (7329,114), (7336,98), (26565,19), (18102,58), (6621,27), (7321,70), (7339,362), (26652,323), (48411,15), (48422,86), (6538,63), (48421,512)] (by decide +kernel)
private theorem r48424 : OptReplay.Span certDb 48424 48425 :=
  OptReplay.advanceRup certDb 48424 [(6477,95), (37406,55), (1080,15), (42018,38), (6481,47), (6539,71), (7319,322), (607,347), (7333,350), (586,287), (587,271), (7278,266), (673,299), (7305,302), (663,311), (38226,512)] (by decide +kernel)
private theorem r48425 : OptReplay.Span certDb 48425 48426 :=
  OptReplay.advanceRup certDb 48425 [(645,339), (607,347), (7328,342), (7333,350), (583,512)] (by decide +kernel)
private theorem r48426 : OptReplay.Span certDb 48426 48427 :=
  OptReplay.advanceRup certDb 48426 [(7507,334), (48423,110), (6477,95), (1080,15), (37406,55), (48424,87), (48425,323), (48413,343), (48415,307), (7328,338), (7312,310), (25333,271), (7278,266), (4029,371), (5009,291), (7481,512)] (by decide +kernel)
private theorem r48427 : OptReplay.Span certDb 48427 48428 :=
  OptReplay.advanceRup certDb 48427 [(42894,63), (33493,127), (7330,94), (46560,15), (33554,39), (28972,71), (37796,111), (7321,512)] (by decide +kernel)
private theorem r48428 : OptReplay.Span certDb 48428 48429 :=
  OptReplay.advanceRup certDb 48428 [(25333,271), (663,303), (7278,266), (7305,298), (673,512)] (by decide +kernel)
private theorem r48429 : OptReplay.Span certDb 48429 48430 :=
  OptReplay.advanceRup certDb 48429 [(36784,23), (46560,15), (6974,55), (1151,71), (32550,63), (38291,47), (7319,322), (645,339), (48428,311), (7312,306), (45751,266), (671,299), (32336,315), (25619,378), (7305,302), (23815,275), (7286,278), (13961,286), (5099,512)] (by decide +kernel)
private theorem r48430 : OptReplay.Span certDb 48430 48431 :=
  OptReplay.advanceRup certDb 48430 [(586,287), (38226,512)] (by decide +kernel)
private theorem r48431 : OptReplay.Span certDb 48431 48432 :=
  OptReplay.advanceRup certDb 48431 [(674,283), (607,323), (24282,315), (32252,258), (22751,307), (7472,274), (24540,512)] (by decide +kernel)
private theorem r48432 : OptReplay.Span certDb 48432 48433 :=
  OptReplay.advanceRup certDb 48432 [(673,299), (48431,347), (7333,350), (586,287), (48430,303), (7305,46), (6728,71), (33425,55), (44270,63), (7319,322), (7312,306), (32336,315), (25619,378), (13961,274), (23815,512)] (by decide +kernel)
private theorem r48433 : OptReplay.Span certDb 48433 48434 :=
  OptReplay.advanceRup certDb 48433 [(587,351), (665,303), (7333,346), (607,323), (25780,299), (7319,70), (7305,46), (38700,512)] (by decide +kernel)
private theorem r48434 : OptReplay.Span certDb 48434 48435 :=
  OptReplay.advanceRup certDb 48434 [(7507,334), (48431,347), (48432,310), (7333,350), (22135,287), (40019,263), (47656,512)] (by decide +kernel)
private theorem r48435 : OptReplay.Span certDb 48435 48436 :=
  OptReplay.advanceRup certDb 48435 [(7507,334), (7329,114), (7336,98), (26565,19), (18102,58), (6621,27), (48426,119), (48427,86), (33537,127), (37951,38), (43495,110), (36784,23), (48429,95), (48433,271), (48434,267), (7278,14), (38791,71), (33951,55), (7319,322), (645,339), (607,347), (45751,307), (7333,350), (7312,310), (586,287), (40019,263), (47656,512)] (by decide +kernel)
private theorem r48436 : OptReplay.Span certDb 48436 48437 :=
  OptReplay.advanceRup certDb 48436 [(7336,98), (48414,91), (19685,43), (48412,83), (23487,11), (1068,123), (38302,107), (39203,51), (37808,67), (7507,334), (48406,330), (48435,31), (7273,126), (46259,39), (37950,87), (38662,70), (41954,111), (42663,95), (7339,362), (7282,14), (528,299), (48146,47), (7305,302), (44865,343), (663,311), (48430,351), (7328,338), (7333,346), (646,307), (48431,267), (4373,291), (29629,512)] (by decide +kernel)
private theorem r48437 : OptReplay.Span certDb 48437 48438 :=
  OptReplay.advanceRup certDb 48437 [(507,271), (27535,303), (7278,14), (7305,46), (46556,126), (48146,512)] (by decide +kernel)
private theorem r48438 : OptReplay.Span certDb 48438 48439 :=
  OptReplay.advanceRup certDb 48438 [(39560,230), (19114,512)] (by decide +kernel)
private theorem r48439 : OptReplay.Span certDb 48439 48440 :=
  OptReplay.advanceRup certDb 48439 [(7308,54), (1089,119), (41830,207), (1249,204), (32982,247), (1264,244), (48438,237), (1261,238), (37182,191), (38778,175), (43500,229), (42048,512)] (by decide +kernel)
private theorem r48440 : OptReplay.Span certDb 48440 48441 :=
  OptReplay.advanceRup certDb 48440 [(535,363), (4874,323), (7504,512)] (by decide +kernel)
private theorem r48441 : OptReplay.Span certDb 48441 48442 :=
  OptReplay.advanceRup certDb 48441 [(48440,267), (7278,270), (40809,383), (7345,378), (46272,363), (3560,323), (7504,512)] (by decide +kernel)
private theorem r48442 : OptReplay.Span certDb 48442 48443 :=
  OptReplay.advanceRup certDb 48442 [(40809,383), (23656,512)] (by decide +kernel)
private theorem r48443 : OptReplay.Span certDb 48443 48444 :=
  OptReplay.advanceRup certDb 48443 [(1264,246), (822,215), (44857,191), (814,239), (41269,174), (1246,188), (37318,197), (5633,167), (34390,221), (35945,165), (33412,229), (46601,181), (7386,512)] (by decide +kernel)
private theorem r48444 : OptReplay.Span certDb 48444 48445 :=
  OptReplay.advanceRup certDb 48444 [(36579,153), (7371,176), (967,209), (46813,249), (23959,137), (907,225), (983,169), (7443,376), (41771,232), (444,281), (5915,161), (41356,512)] (by decide +kernel)
private theorem r48445 : OptReplay.Span certDb 48445 48446 :=
  OptReplay.advanceRup certDb 48445 [(33575,329), (41299,128), (444,281), (3673,353), (14017,216), (41283,248), (47773,512)] (by decide +kernel)
private theorem r48446 : OptReplay.Span certDb 48446 48447 :=
  OptReplay.advanceRup certDb 48446 [(41326,257), (41299,128), (7405,312), (33575,329), (7416,200), (36579,153), (48444,144), (1044,137), (42015,225), (41523,233), (48445,377), (26477,305), (7443,248), (41271,176), (46813,512)] (by decide +kernel)
private theorem r48447 : OptReplay.Span certDb 48447 48448 :=
  OptReplay.advanceRup certDb 48447 [(7443,376), (40626,177), (35985,305), (41271,512)] (by decide +kernel)
private theorem r48448 : OptReplay.Span certDb 48448 48449 :=
  OptReplay.advanceRup certDb 48448 [(7360,264), (38966,361), (25752,305), (43276,241), (41271,176), (34317,145), (7361,232), (47776,217), (5505,153), (5502,201), (7362,512)] (by decide +kernel)
private theorem r48449 : OptReplay.Span certDb 48449 48450 :=
  OptReplay.advanceRup certDb 48449 [(6020,169), (47462,376), (13994,288), (3638,273), (26706,512)] (by decide +kernel)
private theorem r48450 : OptReplay.Span certDb 48450 48451 :=
  OptReplay.advanceRup certDb 48450 [(5287,273), (26706,377), (5285,281), (46790,336), (38043,512)] (by decide +kernel)
private theorem r48451 : OptReplay.Span certDb 48451 48452 :=
  OptReplay.advanceRup certDb 48451 [(23734,353), (19436,512)] (by decide +kernel)
private theorem r48452 : OptReplay.Span certDb 48452 48453 :=
  OptReplay.advanceRup certDb 48452 [(41778,469), (342,437), (40120,461), (2330,429), (7562,512)] (by decide +kernel)
private theorem r48453 : OptReplay.Span certDb 48453 48454 :=
  OptReplay.advanceRup certDb 48453 [(369,393), (7390,424), (13993,416), (3212,512)] (by decide +kernel)
private theorem r48454 : OptReplay.Span certDb 48454 48455 :=
  OptReplay.advanceRup certDb 48454 [(7369,404), (7470,402), (41778,469), (1251,466), (46308,490), (47615,474), (2357,512)] (by decide +kernel)
private theorem r48455 : OptReplay.Span certDb 48455 48456 :=
  OptReplay.advanceRup certDb 48455 [(32268,377), (40796,265), (7443,248), (7360,136), (47470,512)] (by decide +kernel)
private theorem r48456 : OptReplay.Span certDb 48456 48457 :=
  OptReplay.advanceRup certDb 48456 [(7360,136), (1030,169), (47470,249), (7443,376), (34481,361), (14055,312), (692,273), (45761,369), (7461,512)] (by decide +kernel)
private theorem r48457 : OptReplay.Span certDb 48457 48458 :=
  OptReplay.advanceRup certDb 48457 [(1255,222), (866,237), (831,165), (897,197), (7387,188), (7354,132), (8565,141), (16464,142), (8882,158), (925,512)] (by decide +kernel)
private theorem r48458 : OptReplay.Span certDb 48458 48459 :=
  OptReplay.advanceRup certDb 48458 [(997,145), (36684,361), (29417,329), (7416,200), (34420,137), (939,217), (41589,184), (46831,249), (14017,280), (6178,169), (7443,376), (444,313), (14055,512)] (by decide +kernel)
private theorem r48459 : OptReplay.Span certDb 48459 48460 :=
  OptReplay.advanceRup certDb 48459 [(41326,257), (41299,128), (48458,265), (7360,136), (21598,185), (34420,201), (7405,312), (7416,328), (33575,512)] (by decide +kernel)
private theorem r48460 : OptReplay.Span certDb 48460 48461 :=
  OptReplay.advanceRup certDb 48460 [(27696,465), (7510,466), (21868,507), (27415,427), (45027,512)] (by decide +kernel)
private theorem r48461 : OptReplay.Span certDb 48461 48462 :=
  OptReplay.advanceRup certDb 48461 [(7419,468), (7510,466), (41778,405), (1233,402), (46308,490), (47615,474), (2357,512)] (by decide +kernel)
private theorem r48462 : OptReplay.Span certDb 48462 48463 :=
  OptReplay.advanceRup certDb 48462 [(21868,507), (27415,427), (7488,424), (2436,489), (2965,441), (14116,512)] (by decide +kernel)
private theorem r48463 : OptReplay.Span certDb 48463 48464 :=
  OptReplay.advanceRup certDb 48463 [(276,457), (2975,409), (2974,417), (38552,474), (7476,410), (7478,418), (2809,512)] (by decide +kernel)
private theorem r48464 : OptReplay.Span certDb 48464 48465 :=
  OptReplay.advanceRup certDb 48464 [(38966,361), (25752,305), (18297,377), (41271,176), (7443,248), (48448,128), (910,225), (46813,201), (14073,512)] (by decide +kernel)
private theorem r48465 : OptReplay.Span certDb 48465 48466 :=
  OptReplay.advanceRup certDb 48465 [(7416,328), (14073,360), (540,512)] (by decide +kernel)
private theorem r48466 : OptReplay.Span certDb 48466 48467 :=
  OptReplay.advanceRup certDb 48466 [(38619,259), (24283,379), (7452,282), (28470,322), (4872,512)] (by decide +kernel)
private theorem r48467 : OptReplay.Span certDb 48467 48468 :=
  OptReplay.advanceRup certDb 48467 [(36314,379), (4381,363), (32405,512)] (by decide +kernel)
private theorem r48468 : OptReplay.Span certDb 48468 48469 :=
  OptReplay.advanceRup certDb 48468 [(939,217), (46831,249), (7427,344), (7443,376), (41975,512)] (by decide +kernel)
private theorem r48469 : OptReplay.Span certDb 48469 48470 :=
  OptReplay.advanceRup certDb 48469 [(970,209), (910,225), (996,161), (48468,201), (7416,328), (39847,305), (677,297), (41271,176), (7391,168), (5769,241), (811,249), (43670,512)] (by decide +kernel)
private theorem r48470 : OptReplay.Span certDb 48470 48471 :=
  OptReplay.advanceRup certDb 48470 [(48469,129), (41299,256), (41326,321), (738,297), (24790,345), (18297,377), (7391,168), (7427,216), (7443,248), (5532,512)] (by decide +kernel)
private theorem r48471 : OptReplay.Span certDb 48471 48472 :=
  OptReplay.advanceRup certDb 48471 [(809,185), (5532,217), (6020,225), (7405,312), (7427,344), (7431,352), (4697,512)] (by decide +kernel)
private theorem r48472 : OptReplay.Span certDb 48472 48473 :=
  OptReplay.advanceRup certDb 48472 [(32516,329), (4925,313), (7416,200), (7405,184), (21747,512)] (by decide +kernel)
private theorem r48473 : OptReplay.Span certDb 48473 48474 :=
  OptReplay.advanceRup certDb 48473 [(7487,294), (41326,321), (42638,377), (7443,248), (48471,169), (7391,296), (661,337), (21890,281), (48472,345), (40332,272), (40333,512)] (by decide +kernel)
private theorem r48474 : OptReplay.Span certDb 48474 48475 :=
  OptReplay.advanceRup certDb 48474 [(48470,265), (7360,136), (48473,257), (41299,128), (910,225), (1030,169), (21598,185), (34420,201), (7431,352), (7391,296), (7405,312), (7416,328), (32640,345), (29729,512)] (by decide +kernel)
private theorem r48475 : OptReplay.Span certDb 48475 48476 :=
  OptReplay.advanceRup certDb 48475 [(47470,249), (1030,169), (21714,185), (7443,376), (7391,296), (7405,312), (443,512)] (by decide +kernel)
private theorem r48476 : OptReplay.Span certDb 48476 48477 :=
  OptReplay.advanceRup certDb 48476 [(40797,353), (34474,313), (7431,224), (7405,184), (5997,512)] (by decide +kernel)
private theorem r48477 : OptReplay.Span certDb 48477 48478 :=
  OptReplay.advanceRup certDb 48477 [(48474,193), (7409,320), (41326,257), (41299,128), (48455,345), (7427,216), (48475,137), (7360,264), (29417,329), (7416,200), (48476,297), (7391,168), (811,249), (880,233), (5742,241), (47055,512)] (by decide +kernel)
private theorem r48478 : OptReplay.Span certDb 48478 48479 :=
  OptReplay.advanceRup certDb 48478 [(31450,397), (143,405), (40256,477), (47445,469), (31448,509), (1233,402), (7572,500), (25661,512)] (by decide +kernel)
private theorem r48479 : OptReplay.Span certDb 48479 48480 :=
  OptReplay.advanceRup certDb 48479 [(1096,35), (40361,509), (38504,419), (1239,420), (20274,468), (28635,429), (24221,477), (36382,512)] (by decide +kernel)
private theorem r48480 : OptReplay.Span certDb 48480 48481 :=
  OptReplay.advanceRup certDb 48480 [(46308,490), (47615,474), (2357,512)] (by decide +kernel)
private theorem r48481 : OptReplay.Span certDb 48481 48482 :=
  OptReplay.advanceRup certDb 48481 [(7329,114), (26565,19), (18102,58), (6621,27), (1233,404), (34569,499), (41778,469), (48452,413), (1251,466), (1236,410), (27415,427), (38363,395), (27421,418), (1242,428), (7540,490), (24,509), (35385,437), (34294,512)] (by decide +kernel)
private theorem r48482 : OptReplay.Span certDb 48482 48483 :=
  OptReplay.advanceRup certDb 48482 [(46560,15), (23559,119), (1152,39), (24308,55), (25142,110), (23915,512)] (by decide +kernel)
private theorem r48483 : OptReplay.Span certDb 48483 48484 :=
  OptReplay.advanceRup certDb 48483 [(1264,244), (5670,149), (5668,173), (1234,22), (1243,46), (35810,39), (24876,512)] (by decide +kernel)
private theorem r48484 : OptReplay.Span certDb 48484 48485 :=
  OptReplay.advanceRup certDb 48484 [(7425,214), (45814,151), (33742,231), (41279,158), (1258,228), (858,175), (46560,15), (48482,63), (1246,188), (48483,118), (1047,127), (34619,87), (47637,39), (7273,30), (7271,46), (33494,70), (45000,111), (38055,55), (6998,23), (42181,205), (32398,221), (1234,148), (47012,213), (43539,157), (43644,180), (1007,512)] (by decide +kernel)
private theorem r48485 : OptReplay.Span certDb 48485 48486 :=
  OptReplay.advanceRup certDb 48485 [(41267,166), (47181,150), (45814,215), (47104,143), (40459,199), (41296,512)] (by decide +kernel)
private theorem r48486 : OptReplay.Span certDb 48486 48487 :=
  OptReplay.advanceRup certDb 48486 [(38662,30), (20164,87), (42526,512)] (by decide +kernel)
private theorem r48487 : OptReplay.Span certDb 48487 48488 :=
  OptReplay.advanceRup certDb 48487 [(48482,63), (1246,188), (47181,150), (41506,110), (46559,71), (48485,174), (48486,38), (47637,119), (33442,30), (46259,127), (35810,23), (39666,55), (38291,47), (33321,512)] (by decide +kernel)
private theorem r48488 : OptReplay.Span certDb 48488 48489 :=
  OptReplay.advanceRup certDb 48488 [(46559,71), (45000,31), (7273,126), (38662,38), (46259,512)] (by decide +kernel)
private theorem r48489 : OptReplay.Span certDb 48489 48490 :=
  OptReplay.advanceRup certDb 48489 [(47181,150), (48482,63), (1246,188), (48487,158), (6162,175), (48488,111), (7321,70), (41508,119), (41509,512)] (by decide +kernel)
private theorem r48490 : OptReplay.Span certDb 48490 48491 :=
  OptReplay.advanceRup certDb 48490 [(44983,148), (43539,157), (44989,31), (1237,512)] (by decide +kernel)
private theorem r48491 : OptReplay.Span certDb 48491 48492 :=
  OptReplay.advanceRup certDb 48491 [(47181,150), (45814,215), (48489,95), (1255,220), (47105,159), (48490,512)] (by decide +kernel)
private theorem r48492 : OptReplay.Span certDb 48492 48493 :=
  OptReplay.advanceRup certDb 48492 [(36429,39), (934,157), (787,253), (1237,30), (1055,127), (40465,111), (20164,87), (32964,212), (1261,236), (5849,512)] (by decide +kernel)
private theorem r48493 : OptReplay.Span certDb 48493 48494 :=
  OptReplay.advanceRup certDb 48493 [(7321,70), (1261,236), (24611,87), (46555,55), (1252,212), (5861,205), (5866,181), (8894,512)] (by decide +kernel)
private theorem r48494 : OptReplay.Span certDb 48494 48495 :=
  OptReplay.advanceRup certDb 48494 [(48482,63), (46560,15), (6477,119), (40357,23), (37796,38), (48427,86), (42970,47), (38624,512)] (by decide +kernel)
private theorem r48495 : OptReplay.Span certDb 48495 48496 :=
  OptReplay.advanceRup certDb 48495 [(46165,23), (48494,31), (41949,127), (7273,512)] (by decide +kernel)
private theorem r48496 : OptReplay.Span certDb 48496 48497 :=
  OptReplay.advanceRup certDb 48496 [(45880,239), (46163,231), (48482,63), (1246,188), (48495,111), (7321,70), (41508,119), (41509,512)] (by decide +kernel)
private theorem r48497 : OptReplay.Span certDb 48497 48498 :=
  OptReplay.advanceRup certDb 48497 [(417,363), (32436,315), (13979,512)] (by decide +kernel)
private theorem r48498 : OptReplay.Span certDb 48498 48499 :=
  OptReplay.advanceRup certDb 48498 [(1079,119), (35810,39), (23555,55), (7299,512)] (by decide +kernel)
private theorem r48499 : OptReplay.Span certDb 48499 48500 :=
  OptReplay.advanceRup certDb 48499 [(41269,214), (7399,238), (43504,512)] (by decide +kernel)
private theorem r48500 : OptReplay.Span certDb 48500 48501 :=
  OptReplay.advanceRup certDb 48500 [(45826,175), (865,239), (45819,512)] (by decide +kernel)
private theorem r48501 : OptReplay.Span certDb 48501 48502 :=
  OptReplay.advanceRup certDb 48501 [(593,287), (40776,512)] (by decide +kernel)
private theorem r48502 : OptReplay.Span certDb 48502 48503 :=
  OptReplay.advanceRup certDb 48502 [(44857,247), (33120,221), (41630,175), (37191,215), (41269,512)] (by decide +kernel)
private theorem r48503 : OptReplay.Span certDb 48503 48504 :=
  OptReplay.advanceRup certDb 48503 [(1249,204), (41269,214), (45819,238), (822,247), (5796,223), (5783,231), (35281,512)] (by decide +kernel)
private theorem r48504 : OptReplay.Span certDb 48504 48505 :=
  OptReplay.advanceRup certDb 48504 [(47498,159), (6115,167), (47522,239), (822,247), (951,199), (42833,512)] (by decide +kernel)
private theorem r48505 : OptReplay.Span certDb 48505 48506 :=
  OptReplay.advanceRup certDb 48505 [(27415,467), (34250,443), (28426,419), (2393,403), (41423,450), (2348,483), (1233,18), (47705,509), (48259,512)] (by decide +kernel)
private theorem r48506 : OptReplay.Span certDb 48506 48507 :=
  OptReplay.advanceRup certDb 48506 [(27415,467), (34250,443), (38362,507), (23233,459), (28426,419), (21383,402), (21382,482), (99,499), (47730,509), (47986,445), (1245,58), (36866,388), (38332,429), (7548,436), (45711,421), (41723,397), (39861,476), (1239,34), (45716,469), (34806,461), (22764,501), (38437,512)] (by decide +kernel)
private theorem r48507 : OptReplay.Span certDb 48507 48508 :=
  OptReplay.advanceRup certDb 48507 [(7386,180), (45689,212), (1006,189), (32959,512)] (by decide +kernel)
private theorem r48508 : OptReplay.Span certDb 48508 48509 :=
  OptReplay.advanceRup certDb 48508 [(26022,83), (27415,467), (34250,443), (21383,402), (31447,19), (47915,98), (1096,512)] (by decide +kernel)
private theorem r48509 : OptReplay.Span certDb 48509 48510 :=
  OptReplay.advanceRup certDb 48509 [(47322,433), (278,449), (2091,481), (31832,409), (34461,489), (7430,224), (27448,417), (5528,177), (41673,137), (34629,393), (7400,436), (7359,396), (45804,512)] (by decide +kernel)
private theorem r48510 : OptReplay.Span certDb 48510 48511 :=
  OptReplay.advanceRup certDb 48510 [(117,473), (7415,456), (14024,392), (2124,512)] (by decide +kernel)
private theorem r48511 : OptReplay.Span certDb 48511 48512 :=
  OptReplay.advanceRup certDb 48511 [(21816,241), (6089,177), (45498,512)] (by decide +kernel)
private theorem r48512 : OptReplay.Span certDb 48512 48513 :=
  OptReplay.advanceRup certDb 48512 [(28038,429), (36358,405), (7548,444), (45487,512)] (by decide +kernel)
private theorem r48513 : OptReplay.Span certDb 48513 48514 :=
  OptReplay.advanceRup certDb 48513 [(28426,419), (45577,512)] (by decide +kernel)
private theorem r48514 : OptReplay.Span certDb 48514 48515 :=
  OptReplay.advanceRup certDb 48514 [(1234,22), (35039,62), (40102,119), (39519,512)] (by decide +kernel)
private theorem r48515 : OptReplay.Span certDb 48515 48516 :=
  OptReplay.advanceRup certDb 48515 [(1234,22), (41792,159), (48514,79), (1249,206), (40725,247), (1264,118), (41797,63), (26753,46), (38055,55), (40292,102), (41289,30), (6500,512)] (by decide +kernel)
private theorem r48516 : OptReplay.Span certDb 48516 48517 :=
  OptReplay.advanceRup certDb 48516 [(1234,22), (48515,191), (1246,62), (41280,158), (44853,512)] (by decide +kernel)
private theorem r48517 : OptReplay.Span certDb 48517 48518 :=
  OptReplay.advanceRup certDb 48517 [(48516,150), (45814,207), (822,247), (1249,78), (1264,118), (44749,62), (6526,55), (6856,103), (1258,230), (8895,166), (5945,512)] (by decide +kernel)
private theorem r48518 : OptReplay.Span certDb 48518 48519 :=
  OptReplay.advanceRup certDb 48518 [(48517,95), (1255,222), (37191,191), (818,247), (915,207), (1246,62), (1264,118), (1249,78), (41797,23), (37002,87), (1234,150), (5796,239), (6035,167), (44934,159), (37437,39), (42843,512)] (by decide +kernel)
private theorem r48519 : OptReplay.Span certDb 48519 48520 :=
  OptReplay.advanceRup certDb 48519 [(7390,172), (14052,180), (40610,512)] (by decide +kernel)
private theorem r48520 : OptReplay.Span certDb 48520 48521 :=
  OptReplay.advanceRup certDb 48520 [(1044,137), (1041,153), (7362,200), (974,209), (811,249), (5765,241), (7421,512)] (by decide +kernel)
private theorem r48521 : OptReplay.Span certDb 48521 48522 :=
  OptReplay.advanceRup certDb 48521 [(7390,172), (869,205), (48519,468), (7415,460), (44827,512)] (by decide +kernel)
private theorem r48522 : OptReplay.Span certDb 48522 48523 :=
  OptReplay.advanceRup certDb 48522 [(41631,95), (39824,512)] (by decide +kernel)
private theorem r48523 : OptReplay.Span certDb 48523 48524 :=
  OptReplay.advanceRup certDb 48523 [(7381,288), (17288,313), (499,305), (32660,345), (45520,281), (16690,320), (34686,512)] (by decide +kernel)
private theorem r48524 : OptReplay.Span certDb 48524 48525 :=
  OptReplay.advanceRup certDb 48524 [(869,205), (40343,156), (7430,484), (5882,149), (32122,405), (7369,512)] (by decide +kernel)
private theorem r48525 : OptReplay.Span certDb 48525 48526 :=
  OptReplay.advanceRup certDb 48525 [(31451,397), (37049,469), (37303,512)] (by decide +kernel)
private theorem r48526 : OptReplay.Span certDb 48526 48527 :=
  OptReplay.advanceRup certDb 48526 [(21815,193), (48402,512)] (by decide +kernel)
private theorem r48527 : OptReplay.Span certDb 48527 48528 :=
  OptReplay.advanceRup certDb 48527 [(7345,126), (7443,254), (45662,87), (45001,215), (1252,512)] (by decide +kernel)
private theorem r48528 : OptReplay.Span certDb 48528 48529 :=
  OptReplay.advanceRup certDb 48528 [(40762,271), (4956,319), (4527,359), (7360,136), (7431,230), (21807,185), (5956,191), (7405,512)] (by decide +kernel)
private theorem r48529 : OptReplay.Span certDb 48529 48530 :=
  OptReplay.advanceRup certDb 48529 [(42847,223), (817,247), (14076,512)] (by decide +kernel)
private theorem r48530 : OptReplay.Span certDb 48530 48531 :=
  OptReplay.advanceRup certDb 48530 [(769,223), (5330,247), (14076,512)] (by decide +kernel)
private theorem r48531 : OptReplay.Span certDb 48531 48532 :=
  OptReplay.advanceRup certDb 48531 [(45001,215), (41269,206), (41495,143), (41292,166), (45817,150), (7382,240), (48528,343), (48529,231), (7431,358), (4550,319), (23553,366), (4187,303), (48530,191), (46466,271), (7391,168), (7405,184), (7360,136), (39424,512)] (by decide +kernel)
private theorem r48532 : OptReplay.Span certDb 48532 48533 :=
  OptReplay.advanceRup certDb 48532 [(45001,215), (41269,206), (45817,150), (987,191), (5392,159), (40459,512)] (by decide +kernel)
private theorem r48533 : OptReplay.Span certDb 48533 48534 :=
  OptReplay.advanceRup certDb 48533 [(40422,207), (41269,512)] (by decide +kernel)
private theorem r48534 : OptReplay.Span certDb 48534 48535 :=
  OptReplay.advanceRup certDb 48534 [(42167,205), (1249,78), (1008,189), (1246,62), (44870,71), (35215,181), (5992,157), (831,245), (5446,253), (900,197), (1264,118), (29578,110), (40102,23), (36983,39), (38395,55), (42031,31), (8886,512)] (by decide +kernel)
private theorem r48535 : OptReplay.Span certDb 48535 48536 :=
  OptReplay.advanceRup certDb 48535 [(915,207), (42167,205), (1008,189), (1249,78), (1246,62), (48534,229), (40354,156), (17266,221), (43535,149), (36936,23), (1234,512)] (by decide +kernel)
private theorem r48536 : OptReplay.Span certDb 48536 48537 :=
  OptReplay.advanceRup certDb 48536 [(35955,181), (38859,253), (7396,204), (7397,188), (6174,512)] (by decide +kernel)
private theorem r48537 : OptReplay.Span certDb 48537 48538 :=
  OptReplay.advanceRup certDb 48537 [(34845,39), (1234,22), (35101,111), (47548,15), (40326,119), (8901,70), (38292,94), (34277,31), (46555,55), (8886,512)] (by decide +kernel)
private theorem r48538 : OptReplay.Span certDb 48538 48539 :=
  OptReplay.advanceRup certDb 48538 [(25749,497), (1649,393), (14022,512)] (by decide +kernel)
private theorem r48539 : OptReplay.Span certDb 48539 48540 :=
  OptReplay.advanceRup certDb 48539 [(2348,427), (2352,403), (38363,395), (45723,451), (28547,499), (45023,459), (45711,421), (44719,429), (40406,413), (23919,445), (40785,405), (1242,42), (7548,436), (20086,58), (1233,18), (39861,476), (22764,501), (23366,74), (1211,27), (32697,512)] (by decide +kernel)
private theorem r48540 : OptReplay.Span certDb 48540 48541 :=
  OptReplay.advanceRup certDb 48540 [(1193,71), (1057,127), (23558,31), (47544,512)] (by decide +kernel)
private theorem r48541 : OptReplay.Span certDb 48541 48542 :=
  OptReplay.advanceRup certDb 48541 [(14016,156), (7426,220), (47084,512)] (by decide +kernel)
private theorem r48542 : OptReplay.Span certDb 48542 48543 :=
  OptReplay.advanceRup certDb 48542 [(23609,489), (26688,441), (40587,512)] (by decide +kernel)
private theorem r48543 : OptReplay.Span certDb 48543 48544 :=
  OptReplay.advanceRup certDb 48543 [(36480,118), (36489,62), (43580,512)] (by decide +kernel)
private theorem r48544 : OptReplay.Span certDb 48544 48545 :=
  OptReplay.advanceRup certDb 48544 [(7416,328), (7496,342), (44819,256), (32516,512)] (by decide +kernel)
private theorem r48545 : OptReplay.Span certDb 48545 48546 :=
  OptReplay.advanceRup certDb 48545 [(32449,377), (28468,321), (21890,281), (39996,369), (7439,374), (3829,287), (3807,343), (3827,303), (23568,263), (451,359), (7377,158), (41336,353), (42712,150), (7431,230), (5793,239), (44934,512)] (by decide +kernel)
private theorem r48546 : OptReplay.Span certDb 48546 48547 :=
  OptReplay.advanceRup certDb 48546 [(28468,321), (48545,297), (7391,302), (44865,343), (3827,375), (32175,263), (4764,351), (23495,359), (5098,287), (7439,368), (45073,281), (4098,353), (4130,273), (7377,158), (7431,230), (13996,150), (5793,239), (44934,512)] (by decide +kernel)
private theorem r48547 : OptReplay.Span certDb 48547 48548 :=
  OptReplay.advanceRup certDb 48547 [(45001,255), (48546,257), (41299,262), (554,359), (23568,375), (5102,287), (7439,368), (41282,376), (431,512)] (by decide +kernel)
private theorem r48548 : OptReplay.Span certDb 48548 48549 :=
  OptReplay.advanceRup certDb 48548 [(45001,255), (7399,190), (1261,236), (37191,220), (5636,245), (48418,119), (1264,512)] (by decide +kernel)
private theorem r48549 : OptReplay.Span certDb 48549 48550 :=
  OptReplay.advanceRup certDb 48549 [(5636,245), (48418,119), (1264,512)] (by decide +kernel)
private theorem r48550 : OptReplay.Span certDb 48550 48551 :=
  OptReplay.advanceRup certDb 48550 [(1264,244), (5674,173), (43606,22), (1243,46), (47548,15), (38292,512)] (by decide +kernel)
private theorem r48551 : OptReplay.Span certDb 48551 48552 :=
  OptReplay.advanceRup certDb 48551 [(574,329), (40797,265), (4723,305), (7360,270), (41270,342), (39070,512)] (by decide +kernel)
private theorem r48552 : OptReplay.Span certDb 48552 48553 :=
  OptReplay.advanceRup certDb 48552 [(39070,343), (33499,287), (41337,377), (41282,256), (41336,512)] (by decide +kernel)
private theorem r48553 : OptReplay.Span certDb 48553 48554 :=
  OptReplay.advanceRup certDb 48553 [(7391,296), (7431,352), (48551,321), (48552,271), (7360,264), (677,329), (43360,305), (42794,369), (41270,342), (7439,374), (3807,512)] (by decide +kernel)
private theorem r48554 : OptReplay.Span certDb 48554 48555 :=
  OptReplay.advanceRup certDb 48554 [(7391,296), (48553,358), (451,375), (34515,271), (4521,343), (7439,368), (7360,264), (677,329), (4164,305), (41270,512)] (by decide +kernel)
private theorem r48555 : OptReplay.Span certDb 48555 48556 :=
  OptReplay.advanceRup certDb 48555 [(48554,302), (665,271), (3827,375), (4764,351), (23495,359), (5098,287), (7360,264), (7439,368), (7431,352), (4117,257), (430,377), (41282,512)] (by decide +kernel)
private theorem r48556 : OptReplay.Span certDb 48556 48557 :=
  OptReplay.advanceRup certDb 48556 [(36878,216), (23759,512)] (by decide +kernel)
private theorem r48557 : OptReplay.Span certDb 48557 48558 :=
  OptReplay.advanceRup certDb 48557 [(25298,379), (4876,315), (23352,512)] (by decide +kernel)
private theorem r48558 : OptReplay.Span certDb 48558 48559 :=
  OptReplay.advanceRup certDb 48558 [(1261,238), (8901,230), (42318,247), (763,255), (34118,150), (7425,214), (5783,512)] (by decide +kernel)
private theorem r48559 : OptReplay.Span certDb 48559 48560 :=
  OptReplay.advanceRup certDb 48559 [(1261,238), (931,189), (927,213), (1252,214), (45001,255), (47522,175), (1243,172), (5449,253), (8904,246), (16477,190), (5568,512)] (by decide +kernel)
private theorem r48560 : OptReplay.Span certDb 48560 48561 :=
  OptReplay.advanceRup certDb 48560 [(1261,238), (36486,191), (858,175), (7425,214), (45814,151), (1234,148), (34086,252), (43487,512)] (by decide +kernel)
private theorem r48561 : OptReplay.Span certDb 48561 48562 :=
  OptReplay.advanceRup certDb 48561 [(37054,39), (1128,71), (32408,6), (7300,62), (28600,47), (1261,238), (39270,223), (48559,197), (42318,247), (48558,206), (858,175), (36486,191), (33742,231), (48560,254), (45001,215), (35490,159), (39480,512)] (by decide +kernel)
private theorem r48562 : OptReplay.Span certDb 48562 48563 :=
  OptReplay.advanceRup certDb 48562 [(36624,321), (5061,313), (31801,512)] (by decide +kernel)
private theorem r48563 : OptReplay.Span certDb 48563 48564 :=
  OptReplay.advanceRup certDb 48563 [(48562,257), (21378,384), (34670,456), (42302,441), (1624,505), (36926,512)] (by decide +kernel)
private theorem r48564 : OptReplay.Span certDb 48564 48565 :=
  OptReplay.advanceRup certDb 48564 [(42302,441), (7500,312), (444,377), (5050,321), (42315,457), (37259,329), (7508,512)] (by decide +kernel)
private theorem r48565 : OptReplay.Span certDb 48565 48566 :=
  OptReplay.advanceRup certDb 48565 [(48564,256), (36624,321), (31834,329), (5061,313), (5065,305), (7508,456), (31154,417), (7500,440), (42287,512)] (by decide +kernel)
private theorem r48566 : OptReplay.Span certDb 48566 48567 :=
  OptReplay.advanceRup certDb 48566 [(48563,393), (48565,385), (21378,256), (31834,329), (5061,313), (7508,456), (7500,440), (19274,449), (19348,512)] (by decide +kernel)
private theorem r48567 : OptReplay.Span certDb 48567 48568 :=
  OptReplay.advanceRup certDb 48567 [(48566,368), (48313,257), (21378,384), (48564,512)] (by decide +kernel)
private theorem r48568 : OptReplay.Span certDb 48568 48569 :=
  OptReplay.advanceRup certDb 48568 [(32043,441), (23297,457), (48564,256), (204,481), (7508,328), (47032,321), (14123,360), (36564,512)] (by decide +kernel)
private theorem r48569 : OptReplay.Span certDb 48569 48570 :=
  OptReplay.advanceRup certDb 48569 [(31833,408), (497,305), (48568,385), (21378,256), (40833,288), (23662,328), (38038,512)] (by decide +kernel)
private theorem r48570 : OptReplay.Span certDb 48570 48571 :=
  OptReplay.advanceRup certDb 48570 [(48569,369), (48565,385), (21378,256), (36624,321), (31834,329), (5061,313), (5065,305), (7508,456), (7500,440), (42281,401), (47658,489), (42287,416), (7538,392), (3085,512)] (by decide +kernel)
private theorem r48571 : OptReplay.Span certDb 48571 48572 :=
  OptReplay.advanceRup certDb 48571 [(371,393), (370,401), (7359,136), (7369,144), (1040,512)] (by decide +kernel)
private theorem r48572 : OptReplay.Span certDb 48572 48573 :=
  OptReplay.advanceRup certDb 48572 [(278,449), (27696,401), (7408,192), (7369,144), (969,512)] (by decide +kernel)
private theorem r48573 : OptReplay.Span certDb 48573 48574 :=
  OptReplay.advanceRup certDb 48573 [(46127,388), (35316,43), (46235,469), (27411,512)] (by decide +kernel)
private theorem r48574 : OptReplay.Span certDb 48574 48575 :=
  OptReplay.advanceRup certDb 48574 [(41778,469), (324,437), (40162,429), (21394,512)] (by decide +kernel)
private theorem r48575 : OptReplay.Span certDb 48575 48576 :=
  OptReplay.advanceRup certDb 48575 [(40833,288), (5061,313), (47454,369), (38038,329), (7500,440), (7522,496), (7508,456), (41923,505), (42286,409), (23608,481), (7528,512)] (by decide +kernel)
private theorem r48576 : OptReplay.Span certDb 48576 48577 :=
  OptReplay.advanceRup certDb 48576 [(26552,377), (38043,289), (7443,248), (7381,160), (5554,512)] (by decide +kernel)
private theorem r48577 : OptReplay.Span certDb 48577 48578 :=
  OptReplay.advanceRup certDb 48577 [(36692,469), (43680,437), (36567,485), (47541,512)] (by decide +kernel)
private theorem r48578 : OptReplay.Span certDb 48578 48579 :=
  OptReplay.advanceRup certDb 48578 [(1041,145), (1042,137), (7369,400), (7359,392), (27380,512)] (by decide +kernel)
private theorem r48579 : OptReplay.Span certDb 48579 48580 :=
  OptReplay.advanceRup certDb 48579 [(7365,236), (8883,14), (44856,253), (866,205), (42964,189), (5835,173), (5829,221), (46560,95), (1246,62), (47539,512)] (by decide +kernel)
private theorem r48580 : OptReplay.Span certDb 48580 48581 :=
  OptReplay.advanceRup certDb 48580 [(48579,244), (832,221), (42045,512)] (by decide +kernel)
private theorem r48581 : OptReplay.Span certDb 48581 48582 :=
  OptReplay.advanceRup certDb 48581 [(1258,102), (41269,174), (38784,239), (40106,119), (46155,212), (832,221), (44164,95), (44231,63), (47490,31), (42048,38), (35088,87), (1246,188), (34845,47), (35810,78), (44919,111), (41848,71), (33032,205), (47550,512)] (by decide +kernel)
private theorem r48582 : OptReplay.Span certDb 48582 48583 :=
  OptReplay.advanceRup certDb 48582 [(41269,174), (41280,158), (1234,22), (45870,246), (46155,212), (40106,119), (38784,239), (46618,231), (46617,222), (48580,229), (1258,102), (48581,245), (8883,14), (46560,95), (27738,111), (42033,127), (37900,47), (44231,63), (7309,512)] (by decide +kernel)
private theorem r48583 : OptReplay.Span certDb 48583 48584 :=
  OptReplay.advanceRup certDb 48583 [(754,265), (446,377), (33969,289), (7443,248), (7381,160), (13994,168), (5492,241), (5537,217), (14081,512)] (by decide +kernel)
private theorem r48584 : OptReplay.Span certDb 48584 48585 :=
  OptReplay.advanceRup certDb 48584 [(7377,152), (38747,321), (1040,137), (1021,177), (7409,192), (969,209), (883,233), (5555,249), (44064,377), (7443,512)] (by decide +kernel)
private theorem r48585 : OptReplay.Span certDb 48585 48586 :=
  OptReplay.advanceRup certDb 48585 [(754,265), (446,377), (33969,289), (7443,248), (7381,160), (41917,185), (46775,177), (7371,152), (812,129), (5560,169), (13994,512)] (by decide +kernel)
private theorem r48586 : OptReplay.Span certDb 48586 48587 :=
  OptReplay.advanceRup certDb 48586 [(806,217), (5554,161), (5505,233), (7381,288), (14040,312), (7435,360), (23617,512)] (by decide +kernel)
private theorem r48587 : OptReplay.Span certDb 48587 48588 :=
  OptReplay.advanceRup certDb 48587 [(7377,152), (38747,321), (7409,192), (48586,249), (7443,376), (32449,345), (18297,265), (35985,305), (41653,361), (7435,232), (879,201), (5903,217), (5921,137), (16668,512)] (by decide +kernel)
private theorem r48588 : OptReplay.Span certDb 48588 48589 :=
  OptReplay.advanceRup certDb 48588 [(812,249), (32084,329), (27420,304), (34481,361), (7416,200), (38941,313), (14055,168), (46974,512)] (by decide +kernel)
private theorem r48589 : OptReplay.Span certDb 48589 48590 :=
  OptReplay.advanceRup certDb 48589 [(1041,145), (43420,233), (812,249), (914,225), (41290,192), (7435,360), (41642,161), (43683,217), (7443,376), (434,313), (34481,321), (14040,512)] (by decide +kernel)
private theorem r48590 : OptReplay.Span certDb 48590 48591 :=
  OptReplay.advanceRup certDb 48590 [(795,241), (41913,145), (44021,161), (41910,216), (41290,192), (41930,512)] (by decide +kernel)
private theorem r48591 : OptReplay.Span certDb 48591 48592 :=
  OptReplay.advanceRup certDb 48591 [(46502,238), (759,512)] (by decide +kernel)
private theorem r48592 : OptReplay.Span certDb 48592 48593 :=
  OptReplay.advanceRup certDb 48592 [(23672,329), (31445,512)] (by decide +kernel)
private theorem r48593 : OptReplay.Span certDb 48593 48594 :=
  OptReplay.advanceRup certDb 48593 [(652,299), (4390,315), (41376,267), (480,347), (3967,331), (41941,512)] (by decide +kernel)
private theorem r48594 : OptReplay.Span certDb 48594 48595 :=
  OptReplay.advanceRup certDb 48594 [(7377,152), (48587,257), (41299,128), (812,249), (7443,376), (48592,361), (48588,321), (7435,232), (7409,192), (39282,512)] (by decide +kernel)
private theorem r48595 : OptReplay.Span certDb 48595 48596 :=
  OptReplay.advanceRup certDb 48595 [(48583,145), (48585,512)] (by decide +kernel)
private theorem r48596 : OptReplay.Span certDb 48596 48597 :=
  OptReplay.advanceRup certDb 48596 [(41299,256), (48595,512)] (by decide +kernel)
private theorem r48597 : OptReplay.Span certDb 48597 48598 :=
  OptReplay.advanceRup certDb 48597 [(48596,128), (48585,144), (997,193), (41913,233), (7409,320), (7435,360), (44873,512)] (by decide +kernel)
private theorem r48598 : OptReplay.Span certDb 48598 48599 :=
  OptReplay.advanceRup certDb 48598 [(47682,283), (4864,299), (13940,354), (17734,512)] (by decide +kernel)
private theorem r48599 : OptReplay.Span certDb 48599 48600 :=
  OptReplay.advanceRup certDb 48599 [(38690,74), (7186,512)] (by decide +kernel)
private theorem r48600 : OptReplay.Span certDb 48600 48601 :=
  OptReplay.advanceRup certDb 48600 [(476,275), (3962,331), (7472,314), (42197,512)] (by decide +kernel)
private theorem r48601 : OptReplay.Span certDb 48601 48602 :=
  OptReplay.advanceRup certDb 48601 [(1042,137), (6146,177), (33971,185), (7360,264), (41271,304), (36579,201), (39847,329), (7416,512)] (by decide +kernel)
private theorem r48602 : OptReplay.Span certDb 48602 48603 :=
  OptReplay.advanceRup certDb 48602 [(23222,99), (44591,107), (32780,115), (7279,512)] (by decide +kernel)
private theorem r48603 : OptReplay.Span certDb 48603 48604 :=
  OptReplay.advanceRup certDb 48603 [(44533,363), (13979,314), (40781,259), (3574,339), (13944,512)] (by decide +kernel)
private theorem r48604 : OptReplay.Span certDb 48604 48605 :=
  OptReplay.advanceRup certDb 48604 [(6797,35), (42022,58), (6796,512)] (by decide +kernel)
private theorem r48605 : OptReplay.Span certDb 48605 48606 :=
  OptReplay.advanceRup certDb 48605 [(47582,27), (21515,512)] (by decide +kernel)
private theorem r48606 : OptReplay.Span certDb 48606 48607 :=
  OptReplay.advanceRup certDb 48606 [(42470,167), (6117,165), (1240,512)] (by decide +kernel)
private theorem r48607 : OptReplay.Span certDb 48607 48608 :=
  OptReplay.advanceRup certDb 48607 [(47012,149), (959,173), (958,181), (957,197), (926,221), (48606,189), (7374,156), (7387,164), (46221,141), (899,229), (5456,253), (5685,245), (7365,236), (1258,230), (1264,246), (19028,239), (5594,191), (8889,512)] (by decide +kernel)
private theorem r48608 : OptReplay.Span certDb 48608 48609 :=
  OptReplay.advanceRup certDb 48608 [(1249,204), (48607,213), (1252,214), (40024,158), (47498,512)] (by decide +kernel)
private theorem r48609 : OptReplay.Span certDb 48609 48610 :=
  OptReplay.advanceRup certDb 48609 [(973,169), (6078,185), (7393,512)] (by decide +kernel)
private theorem r48610 : OptReplay.Span certDb 48610 48611 :=
  OptReplay.advanceRup certDb 48610 [(30923,345), (35985,257), (714,289), (22096,320), (38844,264), (3730,273), (3673,353), (46188,329), (7370,144), (7431,224), (7416,200), (42015,512)] (by decide +kernel)
private theorem r48611 : OptReplay.Span certDb 48611 48612 :=
  OptReplay.advanceRup certDb 48611 [(41271,304), (35985,257), (30923,345), (41299,128), (7427,216), (48610,313), (7405,184), (46948,145), (17541,200), (5997,225), (7370,272), (7431,352), (3680,512)] (by decide +kernel)
private theorem r48612 : OptReplay.Span certDb 48612 48613 :=
  OptReplay.advanceRup certDb 48612 [(46624,297), (26701,321), (23534,377), (44624,512)] (by decide +kernel)
private theorem r48613 : OptReplay.Span certDb 48613 48614 :=
  OptReplay.advanceRup certDb 48613 [(809,169), (800,233), (41917,161), (7348,136), (7382,240), (5551,201), (798,209), (5483,193), (21792,512)] (by decide +kernel)
private theorem r48614 : OptReplay.Span certDb 48614 48615 :=
  OptReplay.advanceRup certDb 48614 [(45827,201), (7392,208), (7410,192), (6141,512)] (by decide +kernel)
private theorem r48615 : OptReplay.Span certDb 48615 48616 :=
  OptReplay.advanceRup certDb 48615 [(48613,185), (7371,152), (48614,137), (7348,160), (7361,240), (5493,512)] (by decide +kernel)
private theorem r48616 : OptReplay.Span certDb 48616 48617 :=
  OptReplay.advanceRup certDb 48616 [(47104,143), (7420,342), (7360,270), (40762,512)] (by decide +kernel)
private theorem r48617 : OptReplay.Span certDb 48617 48618 :=
  OptReplay.advanceRup certDb 48617 [(7360,142), (45826,175), (1034,159), (44227,319), (41297,294), (41281,278), (5295,512)] (by decide +kernel)
private theorem r48618 : OptReplay.Span certDb 48618 48619 :=
  OptReplay.advanceRup certDb 48618 [(48613,185), (7371,152), (41299,262), (807,209), (48394,192), (5560,161), (39429,240), (8536,137), (48616,214), (951,199), (48617,270), (34704,319), (28024,335), (44102,359), (7405,190), (43276,238), (863,512)] (by decide +kernel)
private theorem r48619 : OptReplay.Span certDb 48619 48620 :=
  OptReplay.advanceRup certDb 48619 [(34704,319), (28024,335), (7405,190), (36509,375), (44857,247), (7439,512)] (by decide +kernel)
private theorem r48620 : OptReplay.Span certDb 48620 48621 :=
  OptReplay.advanceRup certDb 48620 [(430,369), (3684,265), (3678,313), (3675,321), (48619,271), (7360,142), (47104,214), (826,247), (951,199), (7439,374), (7409,326), (33942,512)] (by decide +kernel)
private theorem r48621 : OptReplay.Span certDb 48621 48622 :=
  OptReplay.advanceRup certDb 48621 [(45814,207), (6113,191), (47498,159), (7405,318), (14017,350), (3798,512)] (by decide +kernel)
private theorem r48622 : OptReplay.Span certDb 48622 48623 :=
  OptReplay.advanceRup certDb 48622 [(812,129), (41299,262), (7348,160), (5554,193), (806,217), (810,185), (3843,303), (33942,327), (27624,279), (7391,174), (48621,215), (41290,144), (5509,233), (40346,209), (7420,342), (4956,319), (34709,366), (47500,512)] (by decide +kernel)
private theorem r48623 : OptReplay.Span certDb 48623 48624 :=
  OptReplay.advanceRup certDb 48623 [(433,361), (430,369), (810,185), (812,129), (7348,160), (5554,193), (5493,241), (34914,257), (41299,262), (48620,273), (7461,264), (3683,289), (26474,329), (32297,345), (22758,297), (37521,281), (35411,337), (48622,375), (7439,246), (822,215), (44857,191), (7405,318), (4956,343), (44966,327), (698,279), (7420,208), (41290,144), (5547,512)] (by decide +kernel)
private theorem r48624 : OptReplay.Span certDb 48624 48625 :=
  OptReplay.advanceRup certDb 48624 [(812,129), (7348,160), (5554,193), (5493,241), (7409,198), (7439,246), (5621,207), (41270,208), (7416,200), (5547,145), (47768,512)] (by decide +kernel)
private theorem r48625 : OptReplay.Span certDb 48625 48626 :=
  OptReplay.advanceRup certDb 48625 [(47104,143), (696,295), (695,303), (4956,343), (44966,327), (698,279), (40540,366), (4225,335), (48624,168), (807,209), (5557,177), (5560,161), (801,233), (5552,201), (5561,145), (41276,174), (7381,166), (7416,206), (5623,247), (5826,239), (16665,512)] (by decide +kernel)
private theorem r48626 : OptReplay.Span certDb 48626 48627 :=
  OptReplay.advanceRup certDb 48626 [(47104,143), (41276,174), (858,239), (6153,199), (43008,359), (14073,512)] (by decide +kernel)
private theorem r48627 : OptReplay.Span certDb 48627 48628 :=
  OptReplay.advanceRup certDb 48627 [(443,297), (48626,334), (4227,295), (46189,158), (7381,166), (41297,174), (6161,512)] (by decide +kernel)
private theorem r48628 : OptReplay.Span certDb 48628 48629 :=
  OptReplay.advanceRup certDb 48628 [(41269,174), (7416,334), (4227,295), (46189,158), (7381,166), (6207,512)] (by decide +kernel)
private theorem r48629 : OptReplay.Span certDb 48629 48630 :=
  OptReplay.advanceRup certDb 48629 [(443,297), (45814,215), (48626,334), (48627,270), (507,512)] (by decide +kernel)
private theorem r48630 : OptReplay.Span certDb 48630 48631 :=
  OptReplay.advanceRup certDb 48630 [(443,297), (7416,334), (48628,214), (4227,295), (507,271), (7381,166), (41297,174), (6115,512)] (by decide +kernel)
private theorem r48631 : OptReplay.Span certDb 48631 48632 :=
  OptReplay.advanceRup certDb 48631 [(48630,206), (45814,215), (47104,143), (443,297), (48629,302), (729,271), (5291,279), (41340,174), (16665,238), (858,512)] (by decide +kernel)
private theorem r48632 : OptReplay.Span certDb 48632 48633 :=
  OptReplay.advanceRup certDb 48632 [(48630,206), (45814,215), (443,297), (48631,246), (5624,175), (5626,159), (41340,303), (41276,334), (46189,512)] (by decide +kernel)
private theorem r48633 : OptReplay.Span certDb 48633 48634 :=
  OptReplay.advanceRup certDb 48633 [(443,297), (48630,206), (48632,342), (40762,271), (633,279), (4963,295), (41281,158), (7381,166), (41297,174), (6161,512)] (by decide +kernel)
private theorem r48634 : OptReplay.Span certDb 48634 48635 :=
  OptReplay.advanceRup certDb 48634 [(25226,345), (812,129), (41299,262), (806,217), (802,225), (810,185), (807,209), (5557,177), (5560,161), (801,233), (5552,201), (5561,145), (48633,367), (7435,238), (40019,351), (27463,295), (7427,222), (7381,166), (5796,215), (35486,512)] (by decide +kernel)
private theorem r48635 : OptReplay.Span certDb 48635 48636 :=
  OptReplay.advanceRup certDb 48635 [(40019,351), (40540,326), (7427,222), (682,279), (5610,159), (41281,512)] (by decide +kernel)
private theorem r48636 : OptReplay.Span certDb 48636 48637 :=
  OptReplay.advanceRup certDb 48636 [(5602,207), (5604,199), (7416,334), (7409,326), (38692,512)] (by decide +kernel)
private theorem r48637 : OptReplay.Span certDb 48637 48638 :=
  OptReplay.advanceRup certDb 48637 [(822,215), (810,185), (5482,241), (45827,137), (47232,160), (5554,193), (7409,198), (5604,223), (47501,167), (14050,318), (47111,271), (48625,512)] (by decide +kernel)
private theorem r48638 : OptReplay.Span certDb 48638 48639 :=
  OptReplay.advanceRup certDb 48638 [(810,185), (5621,207), (5604,223), (47501,167), (7416,334), (4227,295), (25994,319), (7381,160), (14050,192), (5554,512)] (by decide +kernel)
private theorem r48639 : OptReplay.Span certDb 48639 48640 :=
  OptReplay.advanceRup certDb 48639 [(44857,191), (822,215), (25226,345), (48628,206), (33863,223), (5626,159), (16695,294), (41281,278), (5295,512)] (by decide +kernel)
private theorem r48640 : OptReplay.Span certDb 48640 48641 :=
  OptReplay.advanceRup certDb 48640 [(42173,350), (25226,345), (443,297), (806,217), (802,225), (810,185), (814,239), (48637,201), (48638,199), (7409,192), (5555,145), (5541,209), (5554,161), (48639,318), (4550,359), (4225,335), (14073,512)] (by decide +kernel)
private theorem r48641 : OptReplay.Span certDb 48641 48642 :=
  OptReplay.advanceRup certDb 48641 [(443,297), (812,129), (41299,262), (806,217), (810,185), (5493,161), (5490,177), (5482,201), (798,209), (7383,192), (7392,168), (21818,137), (48634,318), (34704,271), (4225,335), (48625,214), (7416,206), (45814,512)] (by decide +kernel)
private theorem r48642 : OptReplay.Span certDb 48642 48643 :=
  OptReplay.advanceRup certDb 48642 [(814,239), (7416,206), (14073,198), (5621,512)] (by decide +kernel)
private theorem r48643 : OptReplay.Span certDb 48643 48644 :=
  OptReplay.advanceRup certDb 48643 [(7448,336), (443,297), (812,129), (41299,262), (802,225), (48641,241), (7439,246), (48640,326), (24431,359), (631,343), (40384,303), (505,335), (48642,200), (5539,209), (5552,169), (44206,206), (7391,174), (5624,512)] (by decide +kernel)
private theorem r48644 : OptReplay.Span certDb 48644 48645 :=
  OptReplay.advanceRup certDb 48644 [(40540,326), (44966,319), (806,217), (810,185), (814,239), (48635,144), (7435,232), (5509,512)] (by decide +kernel)
private theorem r48645 : OptReplay.Span certDb 48645 48646 :=
  OptReplay.advanceRup certDb 48645 [(25226,345), (812,129), (41299,262), (806,217), (48643,367), (40019,351), (27463,295), (7427,222), (48644,247), (7439,240), (5493,161), (795,233), (7381,166), (7435,238), (6035,215), (35486,512)] (by decide +kernel)
private theorem r48646 : OptReplay.Span certDb 48646 48647 :=
  OptReplay.advanceRup certDb 48646 [(861,199), (5796,215), (35486,167), (7409,192), (7381,160), (5554,512)] (by decide +kernel)
private theorem r48647 : OptReplay.Span certDb 48647 48648 :=
  OptReplay.advanceRup certDb 48647 [(806,217), (812,129), (3843,303), (33942,327), (457,295), (22245,351), (23018,334), (7427,222), (25333,271), (48646,239), (7435,232), (5505,193), (801,169), (47468,137), (7409,198), (7391,174), (6153,207), (6044,159), (14017,512)] (by decide +kernel)
private theorem r48648 : OptReplay.Span certDb 48648 48649 :=
  OptReplay.advanceRup certDb 48648 [(42061,207), (5796,215), (35486,167), (7416,334), (7381,294), (32175,303), (3851,279), (5102,287), (32314,343), (41270,512)] (by decide +kernel)
private theorem r48649 : OptReplay.Span certDb 48649 48650 :=
  OptReplay.advanceRup certDb 48649 [(806,217), (48647,311), (41271,176), (5546,209), (5507,233), (5557,169), (984,201), (5559,161), (7435,238), (48648,223), (7427,350), (21804,175), (3803,303), (7391,512)] (by decide +kernel)
private theorem r48650 : OptReplay.Span certDb 48650 48651 :=
  OptReplay.advanceRup certDb 48650 [(806,217), (810,185), (863,191), (861,199), (48646,223), (7409,192), (7427,350), (5554,161), (3744,319), (16695,512)] (by decide +kernel)
private theorem r48651 : OptReplay.Span certDb 48651 48652 :=
  OptReplay.advanceRup certDb 48651 [(806,217), (810,185), (7383,192), (7381,166), (5555,145), (41281,158), (6194,199), (5634,247), (44934,215), (40029,191), (16695,512)] (by decide +kernel)
private theorem r48652 : OptReplay.Span certDb 48652 48653 :=
  OptReplay.advanceRup certDb 48652 [(810,185), (48651,160), (5554,193), (5560,169), (7409,198), (14050,166), (7391,174), (6193,512)] (by decide +kernel)
private theorem r48653 : OptReplay.Span certDb 48653 48654 :=
  OptReplay.advanceRup certDb 48653 [(443,297), (5554,193), (5560,169), (7409,198), (7391,174), (6153,207), (7416,200), (44206,208), (5539,512)] (by decide +kernel)
private theorem r48654 : OptReplay.Span certDb 48654 48655 :=
  OptReplay.advanceRup certDb 48654 [(25226,345), (3765,295), (3764,303), (19279,327), (48650,239), (26668,279), (3751,343), (443,297), (806,217), (810,185), (23819,335), (3744,319), (48652,222), (48653,161), (7383,192), (7381,166), (5555,145), (6049,159), (41281,512)] (by decide +kernel)
private theorem r48655 : OptReplay.Span certDb 48655 48656 :=
  OptReplay.advanceRup certDb 48655 [(25226,345), (443,297), (806,217), (48649,366), (3751,343), (3764,303), (32522,271), (3765,295), (48654,351), (26671,311), (7427,222), (41271,176), (5546,209), (5557,169), (5559,161), (41270,206), (7391,174), (7381,166), (6041,512)] (by decide +kernel)
private theorem r48656 : OptReplay.Span certDb 48656 48657 :=
  OptReplay.advanceRup certDb 48656 [(812,129), (34914,257), (41299,262), (37521,281), (433,361), (430,369), (802,225), (3677,289), (3673,321), (3676,305), (3678,273), (33560,329), (7448,336), (48655,375), (48645,311), (41271,176), (5507,233), (5557,169), (984,201), (39049,241), (7439,246), (814,239), (7435,366), (42320,279), (35439,359), (43837,351), (7486,294), (48642,334), (24506,383), (5102,287), (32314,343), (32022,512)] (by decide +kernel)
private theorem r48657 : OptReplay.Span certDb 48657 48658 :=
  OptReplay.advanceRup certDb 48657 [(48656,313), (812,129), (34914,257), (41299,262), (430,369), (806,217), (802,225), (810,185), (42173,311), (24506,383), (42320,279), (35439,359), (7515,342), (4216,335), (4221,319), (7405,190), (44857,247), (988,199), (863,239), (7439,240), (5490,177), (5482,201), (795,233), (43907,222), (35391,329), (45690,207), (7416,512)] (by decide +kernel)
private theorem r48658 : OptReplay.Span certDb 48658 48659 :=
  OptReplay.advanceRup certDb 48658 [(5503,201), (5505,193), (5509,145), (7416,206), (45815,512)] (by decide +kernel)
private theorem r48659 : OptReplay.Span certDb 48659 48660 :=
  OptReplay.advanceRup certDb 48659 [(812,129), (34914,257), (41299,262), (48657,367), (635,279), (34753,335), (34709,318), (4960,295), (631,327), (47319,289), (48656,313), (35411,337), (433,361), (430,369), (806,217), (3680,273), (30923,345), (7427,222), (48658,233), (7435,238), (814,247), (5796,215), (35486,167), (7439,240), (7381,160), (5493,512)] (by decide +kernel)
private theorem r48660 : OptReplay.Span certDb 48660 48661 :=
  OptReplay.advanceRup certDb 48660 [(48657,367), (48656,313), (812,129), (34914,257), (41299,262), (37521,281), (433,361), (430,369), (33943,311), (635,279), (48659,305), (7471,272), (41271,176), (3684,265), (1021,145), (5507,233), (35864,239), (7435,512)] (by decide +kernel)
private theorem r48661 : OptReplay.Span certDb 48661 48662 :=
  OptReplay.advanceRup certDb 48661 [(34848,295), (32320,334), (38702,512)] (by decide +kernel)
private theorem r48662 : OptReplay.Span certDb 48662 48663 :=
  OptReplay.advanceRup certDb 48662 [(44857,247), (863,239), (7439,240), (7435,232), (795,512)] (by decide +kernel)
private theorem r48663 : OptReplay.Span certDb 48663 48664 :=
  OptReplay.advanceRup certDb 48663 [(7515,382), (48661,512)] (by decide +kernel)
private theorem r48664 : OptReplay.Span certDb 48664 48665 :=
  OptReplay.advanceRup certDb 48664 [(48656,313), (812,129), (34914,257), (41299,262), (433,361), (430,369), (810,185), (48657,367), (48662,191), (7405,318), (48663,342), (33943,311), (635,279), (48660,328), (575,305), (39048,265), (41271,176), (1021,145), (5507,233), (7435,238), (35864,512)] (by decide +kernel)
private theorem r48665 : OptReplay.Span certDb 48665 48666 :=
  OptReplay.advanceRup certDb 48665 [(48662,191), (40019,311), (7405,318), (40474,327), (4517,359), (25994,335), (7507,512)] (by decide +kernel)
private theorem r48666 : OptReplay.Span certDb 48666 48667 :=
  OptReplay.advanceRup certDb 48666 [(812,129), (41299,262), (806,217), (810,185), (814,247), (865,143), (7439,240), (5493,161), (5490,177), (5482,201), (798,209), (7383,192), (7420,214), (21818,137), (45814,207), (47522,175), (7360,264), (7416,328), (44227,296), (677,512)] (by decide +kernel)
private theorem r48667 : OptReplay.Span certDb 48667 48668 :=
  OptReplay.advanceRup certDb 48667 [(48656,313), (35411,337), (812,129), (34914,257), (41299,262), (37521,281), (802,225), (810,185), (575,305), (3661,345), (29729,297), (574,321), (39048,265), (41789,192), (5541,209), (5554,161), (7420,214), (48617,136), (951,199), (45827,201), (35391,512)] (by decide +kernel)
private theorem r48668 : OptReplay.Span certDb 48668 48669 :=
  OptReplay.advanceRup certDb 48668 [(5541,209), (5554,161), (7420,214), (7381,166), (45001,255), (6115,175), (7399,512)] (by decide +kernel)
private theorem r48669 : OptReplay.Span certDb 48669 48670 :=
  OptReplay.advanceRup certDb 48669 [(48656,313), (35411,337), (806,217), (810,185), (812,129), (48667,329), (47319,289), (48668,193), (48394,169), (7383,160), (7349,208), (48623,136), (47422,512)] (by decide +kernel)
private theorem r48670 : OptReplay.Span certDb 48670 48671 :=
  OptReplay.advanceRup certDb 48670 [(48656,313), (1040,137), (5561,169), (48623,512)] (by decide +kernel)
private theorem r48671 : OptReplay.Span certDb 48671 48672 :=
  OptReplay.advanceRup certDb 48671 [(48664,350), (812,129), (34914,257), (41299,262), (810,185), (430,369), (433,361), (48656,313), (48665,366), (43837,310), (35411,337), (4242,271), (34848,295), (511,279), (4186,359), (4221,343), (46166,335), (48340,327), (48666,239), (48670,145), (48667,329), (48669,190), (47319,289), (44857,247), (7439,240), (5493,161), (5482,201), (798,209), (7381,166), (7416,206), (7420,214), (6101,512)] (by decide +kernel)
private theorem r48672 : OptReplay.Span certDb 48672 48673 :=
  OptReplay.advanceRup certDb 48672 [(35411,337), (34914,257), (37521,281), (433,361), (575,305), (3661,345), (29729,297), (574,321), (39048,265), (48618,512)] (by decide +kernel)
private theorem r48673 : OptReplay.Span certDb 48673 48674 :=
  OptReplay.advanceRup certDb 48673 [(863,239), (44857,247), (35411,337), (45814,215), (47112,166), (35392,143), (7420,342), (635,279), (4222,271), (35473,512)] (by decide +kernel)
private theorem r48674 : OptReplay.Span certDb 48674 48675 :=
  OptReplay.advanceRup certDb 48674 [(48656,313), (812,129), (34914,257), (41299,262), (433,361), (430,369), (806,217), (802,225), (810,185), (48664,350), (48665,366), (43837,310), (48671,319), (7405,190), (44857,247), (988,199), (863,239), (7439,240), (5493,161), (5490,177), (5482,201), (795,233), (5494,145), (798,209), (7383,192), (7392,168), (21818,137), (48672,329), (47319,289), (48673,207), (7416,334), (7414,230), (4227,295), (5956,167), (7381,512)] (by decide +kernel)
private theorem r48675 : OptReplay.Span certDb 48675 48676 :=
  OptReplay.advanceRup certDb 48675 [(812,129), (7349,192), (7420,214), (5554,161), (6114,167), (7381,512)] (by decide +kernel)
private theorem r48676 : OptReplay.Span certDb 48676 48677 :=
  OptReplay.advanceRup certDb 48676 [(48674,374), (447,359), (812,129), (34914,257), (41299,262), (3764,303), (19279,327), (26668,279), (3765,295), (32522,271), (3751,343), (48656,313), (35411,337), (802,225), (810,185), (3758,319), (3752,335), (48670,145), (7405,190), (863,239), (48667,329), (47319,289), (48675,208), (47768,201), (807,169), (5541,193), (7410,232), (48623,136), (47468,512)] (by decide +kernel)
private theorem r48677 : OptReplay.Span certDb 48677 48678 :=
  OptReplay.advanceRup certDb 48677 [(812,129), (41299,262), (3766,287), (26668,279), (7475,318), (447,359), (3764,303), (19279,327), (806,217), (802,225), (5541,193), (5546,177), (41290,214), (46168,222), (822,247), (6035,167), (14049,512)] (by decide +kernel)
private theorem r48678 : OptReplay.Span certDb 48678 48679 :=
  OptReplay.advanceRup certDb 48678 [(812,129), (41299,262), (43837,351), (3765,295), (3751,343), (806,217), (48677,209), (7349,192), (7420,214), (48675,191), (5554,161), (951,199), (48668,238), (14040,320), (5796,223), (32268,345), (7427,512)] (by decide +kernel)
private theorem r48679 : OptReplay.Span certDb 48679 48680 :=
  OptReplay.advanceRup certDb 48679 [(812,129), (34914,257), (41299,262), (48676,311), (43837,351), (48674,374), (3765,295), (3751,343), (48656,313), (35411,337), (806,217), (3663,345), (47319,328), (48256,305), (7427,222), (574,321), (41271,176), (5546,209), (5559,161), (7420,214), (951,199), (6029,191), (14040,512)] (by decide +kernel)
private theorem r48680 : OptReplay.Span certDb 48680 48681 :=
  OptReplay.advanceRup certDb 48680 [(48674,374), (48656,313), (35411,337), (812,129), (34914,257), (41299,262), (430,369), (806,217), (802,225), (3751,343), (26668,279), (3766,287), (447,359), (48676,311), (7475,318), (48679,289), (48678,144), (1021,177), (5509,233), (40346,209), (46168,222), (7420,214), (822,247), (6035,167), (14049,512)] (by decide +kernel)
private theorem r48681 : OptReplay.Span certDb 48681 48682 :=
  OptReplay.advanceRup certDb 48681 [(865,143), (861,199), (863,191), (45814,207), (5796,223), (47522,175), (47520,303), (42075,343), (41337,512)] (by decide +kernel)
private theorem r48682 : OptReplay.Span certDb 48682 48683 :=
  OptReplay.advanceRup certDb 48682 [(48680,367), (48674,374), (48656,313), (35411,337), (812,129), (34914,257), (41299,262), (433,361), (430,369), (806,217), (802,225), (810,185), (1040,137), (1021,177), (5561,169), (5555,193), (5509,233), (40346,209), (41271,304), (7435,238), (48256,289), (575,329), (27347,264), (814,247), (863,191), (861,199), (865,143), (48681,215), (7420,342), (3776,359), (42075,174), (14049,166), (5826,512)] (by decide +kernel)
private theorem r48683 : OptReplay.Span certDb 48683 48684 :=
  OptReplay.advanceRup certDb 48683 [(433,361), (7435,238), (430,369), (7420,342), (34919,351), (635,279), (3818,295), (35864,264), (41975,345), (3683,289), (7427,222), (7381,166), (35486,512)] (by decide +kernel)
private theorem r48684 : OptReplay.Span certDb 48684 48685 :=
  OptReplay.advanceRup certDb 48684 [(861,199), (863,191), (34919,351), (635,279), (3818,295), (7427,344), (35864,264), (14040,320), (40796,512)] (by decide +kernel)
private theorem r48685 : OptReplay.Span certDb 48685 48686 :=
  OptReplay.advanceRup certDb 48685 [(5554,161), (812,129), (34914,257), (41299,262), (806,217), (802,225), (41975,345), (3684,273), (26826,297), (7427,350), (454,271), (3803,303), (45590,295), (41297,136), (41337,168), (5557,177), (39429,240), (8536,512)] (by decide +kernel)
private theorem r48686 : OptReplay.Span certDb 48686 48687 :=
  OptReplay.advanceRup certDb 48686 [(48682,145), (48680,367), (48674,374), (48656,313), (35411,337), (812,129), (34914,257), (41299,262), (433,361), (430,369), (806,217), (810,185), (7349,192), (5554,161), (5505,233), (7435,238), (863,191), (861,199), (7405,318), (48683,214), (45814,207), (5796,223), (47522,175), (48684,343), (32320,334), (48685,265), (7461,272), (35864,278), (3675,321), (4767,351), (3851,295), (14040,512)] (by decide +kernel)
private theorem r48687 : OptReplay.Span certDb 48687 48688 :=
  OptReplay.advanceRup certDb 48687 [(5796,223), (47522,175), (47520,303), (7391,512)] (by decide +kernel)
private theorem r48688 : OptReplay.Span certDb 48688 48689 :=
  OptReplay.advanceRup certDb 48688 [(45814,207), (822,247), (951,199), (7416,334), (48687,239), (44934,159), (7414,230), (5945,167), (14049,358), (4539,279), (3779,271), (22272,351), (14017,512)] (by decide +kernel)
private theorem r48689 : OptReplay.Span certDb 48689 48690 :=
  OptReplay.advanceRup certDb 48689 [(812,129), (41299,262), (806,217), (802,225), (41269,174), (7416,334), (14017,158), (6207,167), (923,191), (5610,247), (14049,358), (554,295), (4539,279), (547,327), (3777,303), (28685,383), (43447,512)] (by decide +kernel)
private theorem r48690 : OptReplay.Span certDb 48690 48691 :=
  OptReplay.advanceRup certDb 48690 [(24431,359), (5072,303), (14049,166), (7391,174), (40422,254), (5372,512)] (by decide +kernel)
private theorem r48691 : OptReplay.Span certDb 48691 48692 :=
  OptReplay.advanceRup certDb 48691 [(812,129), (41299,262), (46619,271), (44713,343), (802,225), (7410,232), (47468,137), (806,217), (810,185), (7427,222), (48689,206), (5602,247), (6038,191), (7405,318), (32320,334), (48690,327), (45815,278), (5089,303), (4534,359), (7391,174), (14049,166), (6041,512)] (by decide +kernel)
private theorem r48692 : OptReplay.Span certDb 48692 48693 :=
  OptReplay.advanceRup certDb 48692 [(3806,279), (3803,303), (27882,327), (41290,512)] (by decide +kernel)
private theorem r48693 : OptReplay.Span certDb 48693 48694 :=
  OptReplay.advanceRup certDb 48693 [(48680,367), (48674,374), (48656,313), (35411,337), (812,129), (34914,257), (41299,262), (37521,281), (433,361), (430,369), (806,217), (802,225), (48682,145), (48686,208), (47768,201), (807,169), (5541,193), (5546,177), (7410,232), (41271,304), (47468,137), (48256,289), (575,329), (3680,273), (30923,345), (24301,297), (44183,264), (48688,215), (46619,271), (48692,351), (7427,222), (48691,238), (42061,207), (5807,159), (14017,512)] (by decide +kernel)
private theorem r48694 : OptReplay.Span certDb 48694 48695 :=
  OptReplay.advanceRup certDb 48694 [(7420,208), (41290,192), (5541,512)] (by decide +kernel)
private theorem r48695 : OptReplay.Span certDb 48695 48696 :=
  OptReplay.advanceRup certDb 48695 [(48693,310), (48674,374), (812,129), (34914,257), (41299,262), (48680,367), (23018,334), (33942,327), (25333,271), (48670,145), (48656,313), (802,225), (47768,201), (807,169), (5541,193), (7410,232), (48623,136), (47468,512)] (by decide +kernel)
private theorem r48696 : OptReplay.Span certDb 48696 48697 :=
  OptReplay.advanceRup certDb 48696 [(806,217), (812,129), (430,369), (433,361), (34914,257), (41299,262), (48656,313), (35411,337), (48674,374), (48680,367), (48693,310), (33942,327), (27624,279), (22245,351), (23018,334), (33943,343), (25333,271), (48670,145), (48694,214), (48695,209), (7349,192), (5505,233), (7435,238), (35864,264), (5796,223), (41975,345), (7427,512)] (by decide +kernel)
private theorem r48697 : OptReplay.Span certDb 48697 48698 :=
  OptReplay.advanceRup certDb 48697 [(36684,321), (37700,345), (4447,289), (7480,512)] (by decide +kernel)
private theorem r48698 : OptReplay.Span certDb 48698 48699 :=
  OptReplay.advanceRup certDb 48698 [(5490,177), (21818,512)] (by decide +kernel)
private theorem r48699 : OptReplay.Span certDb 48699 48700 :=
  OptReplay.advanceRup certDb 48699 [(696,295), (695,303), (38703,383), (7457,262), (7515,342), (33943,512)] (by decide +kernel)
private theorem r48700 : OptReplay.Span certDb 48700 48701 :=
  OptReplay.advanceRup certDb 48700 [(35212,289), (25761,304), (48257,512)] (by decide +kernel)
private theorem r48701 : OptReplay.Span certDb 48701 48702 :=
  OptReplay.advanceRup certDb 48701 [(48700,257), (23531,321), (48256,289), (19541,361), (25732,273), (36585,345), (7480,512)] (by decide +kernel)
private theorem r48702 : OptReplay.Span certDb 48702 48703 :=
  OptReplay.advanceRup certDb 48702 [(7345,122), (26703,291), (7296,34), (23652,75), (47164,512)] (by decide +kernel)
private theorem r48703 : OptReplay.Span certDb 48703 48704 :=
  OptReplay.advanceRup certDb 48703 [(16550,26), (18210,499), (44179,512)] (by decide +kernel)
private theorem r48704 : OptReplay.Span certDb 48704 48705 :=
  OptReplay.advanceRup certDb 48704 [(42777,83), (41463,122), (43463,67), (23655,461), (47164,74), (33938,115), (6375,27), (44774,501), (24941,444), (18404,453), (33932,512)] (by decide +kernel)
private theorem r48705 : OptReplay.Span certDb 48705 48706 :=
  OptReplay.advanceRup certDb 48705 [(46256,275), (4412,363), (13950,512)] (by decide +kernel)
private theorem r48706 : OptReplay.Span certDb 48706 48707 :=
  OptReplay.advanceRup certDb 48706 [(1242,426), (7390,424), (27415,467), (38362,507), (7510,464), (7524,504), (34723,512)] (by decide +kernel)
private theorem r48707 : OptReplay.Span certDb 48707 48708 :=
  OptReplay.advanceRup certDb 48707 [(1242,426), (7390,424), (27415,467), (279,465), (7510,512)] (by decide +kernel)
private theorem r48708 : OptReplay.Span certDb 48708 48709 :=
  OptReplay.advanceRup certDb 48708 [(44255,11), (1163,35), (34519,43), (7268,512)] (by decide +kernel)
private theorem r48709 : OptReplay.Span certDb 48709 48710 :=
  OptReplay.advanceRup certDb 48709 [(45446,91), (41886,123), (48341,512)] (by decide +kernel)
private theorem r48710 : OptReplay.Span certDb 48710 48711 :=
  OptReplay.advanceRup certDb 48710 [(1118,107), (34509,11), (6617,115), (7279,512)] (by decide +kernel)
private theorem r48711 : OptReplay.Span certDb 48711 48712 :=
  OptReplay.advanceRup certDb 48711 [(38067,51), (23542,27), (7287,512)] (by decide +kernel)
private theorem r48712 : OptReplay.Span certDb 48712 48713 :=
  OptReplay.advanceRup certDb 48712 [(674,283), (24540,259), (45700,512)] (by decide +kernel)
private theorem r48713 : OptReplay.Span certDb 48713 48714 :=
  OptReplay.advanceRup certDb 48713 [(48712,275), (24937,347), (674,283), (32315,338), (32573,291), (4383,363), (7296,34), (13950,114), (31447,512)] (by decide +kernel)
private theorem r48714 : OptReplay.Span certDb 48714 48715 :=
  OptReplay.advanceRup certDb 48714 [(24937,347), (48713,258), (25125,291), (32608,370), (7296,34), (20045,114), (31447,512)] (by decide +kernel)
private theorem r48715 : OptReplay.Span certDb 48715 48716 :=
  OptReplay.advanceRup certDb 48715 [(23636,347), (24540,275), (22674,363), (13950,512)] (by decide +kernel)
private theorem r48716 : OptReplay.Span certDb 48716 48717 :=
  OptReplay.advanceRup certDb 48716 [(27313,379), (24206,323), (7345,122), (25218,354), (43463,67), (4363,291), (13973,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 45837 48717 :=
  (OptReplay.join certDb 45837 47277 48717 (OptReplay.join certDb 45837 46557 47277 (OptReplay.join certDb 45837 46197 46557 (OptReplay.join certDb 45837 46017 46197 (OptReplay.join certDb 45837 45927 46017 (OptReplay.join certDb 45837 45882 45927 (OptReplay.join certDb 45837 45859 45882 (OptReplay.join certDb 45837 45848 45859 (OptReplay.join certDb 45837 45842 45848 (OptReplay.join certDb 45837 45839 45842 (OptReplay.join certDb 45837 45838 45839 r45837 r45838) (OptReplay.join certDb 45839 45840 45842 r45839 (OptReplay.join certDb 45840 45841 45842 r45840 r45841))) (OptReplay.join certDb 45842 45845 45848 (OptReplay.join certDb 45842 45843 45845 r45842 (OptReplay.join certDb 45843 45844 45845 r45843 r45844)) (OptReplay.join certDb 45845 45846 45848 r45845 (OptReplay.join certDb 45846 45847 45848 r45846 r45847)))) (OptReplay.join certDb 45848 45853 45859 (OptReplay.join certDb 45848 45850 45853 (OptReplay.join certDb 45848 45849 45850 r45848 r45849) (OptReplay.join certDb 45850 45851 45853 r45850 (OptReplay.join certDb 45851 45852 45853 r45851 r45852))) (OptReplay.join certDb 45853 45856 45859 (OptReplay.join certDb 45853 45854 45856 r45853 (OptReplay.join certDb 45854 45855 45856 r45854 r45855)) (OptReplay.join certDb 45856 45857 45859 r45856 (OptReplay.join certDb 45857 45858 45859 r45857 r45858))))) (OptReplay.join certDb 45859 45870 45882 (OptReplay.join certDb 45859 45864 45870 (OptReplay.join certDb 45859 45861 45864 (OptReplay.join certDb 45859 45860 45861 r45859 r45860) (OptReplay.join certDb 45861 45862 45864 r45861 (OptReplay.join certDb 45862 45863 45864 r45862 r45863))) (OptReplay.join certDb 45864 45867 45870 (OptReplay.join certDb 45864 45865 45867 r45864 (OptReplay.join certDb 45865 45866 45867 r45865 r45866)) (OptReplay.join certDb 45867 45868 45870 r45867 (OptReplay.join certDb 45868 45869 45870 r45868 r45869)))) (OptReplay.join certDb 45870 45876 45882 (OptReplay.join certDb 45870 45873 45876 (OptReplay.join certDb 45870 45871 45873 r45870 (OptReplay.join certDb 45871 45872 45873 r45871 r45872)) (OptReplay.join certDb 45873 45874 45876 r45873 (OptReplay.join certDb 45874 45875 45876 r45874 r45875))) (OptReplay.join certDb 45876 45879 45882 (OptReplay.join certDb 45876 45877 45879 r45876 (OptReplay.join certDb 45877 45878 45879 r45877 r45878)) (OptReplay.join certDb 45879 45880 45882 r45879 (OptReplay.join certDb 45880 45881 45882 r45880 r45881)))))) (OptReplay.join certDb 45882 45904 45927 (OptReplay.join certDb 45882 45893 45904 (OptReplay.join certDb 45882 45887 45893 (OptReplay.join certDb 45882 45884 45887 (OptReplay.join certDb 45882 45883 45884 r45882 r45883) (OptReplay.join certDb 45884 45885 45887 r45884 (OptReplay.join certDb 45885 45886 45887 r45885 r45886))) (OptReplay.join certDb 45887 45890 45893 (OptReplay.join certDb 45887 45888 45890 r45887 (OptReplay.join certDb 45888 45889 45890 r45888 r45889)) (OptReplay.join certDb 45890 45891 45893 r45890 (OptReplay.join certDb 45891 45892 45893 r45891 r45892)))) (OptReplay.join certDb 45893 45898 45904 (OptReplay.join certDb 45893 45895 45898 (OptReplay.join certDb 45893 45894 45895 r45893 r45894) (OptReplay.join certDb 45895 45896 45898 r45895 (OptReplay.join certDb 45896 45897 45898 r45896 r45897))) (OptReplay.join certDb 45898 45901 45904 (OptReplay.join certDb 45898 45899 45901 r45898 (OptReplay.join certDb 45899 45900 45901 r45899 r45900)) (OptReplay.join certDb 45901 45902 45904 r45901 (OptReplay.join certDb 45902 45903 45904 r45902 r45903))))) (OptReplay.join certDb 45904 45915 45927 (OptReplay.join certDb 45904 45909 45915 (OptReplay.join certDb 45904 45906 45909 (OptReplay.join certDb 45904 45905 45906 r45904 r45905) (OptReplay.join certDb 45906 45907 45909 r45906 (OptReplay.join certDb 45907 45908 45909 r45907 r45908))) (OptReplay.join certDb 45909 45912 45915 (OptReplay.join certDb 45909 45910 45912 r45909 (OptReplay.join certDb 45910 45911 45912 r45910 r45911)) (OptReplay.join certDb 45912 45913 45915 r45912 (OptReplay.join certDb 45913 45914 45915 r45913 r45914)))) (OptReplay.join certDb 45915 45921 45927 (OptReplay.join certDb 45915 45918 45921 (OptReplay.join certDb 45915 45916 45918 r45915 (OptReplay.join certDb 45916 45917 45918 r45916 r45917)) (OptReplay.join certDb 45918 45919 45921 r45918 (OptReplay.join certDb 45919 45920 45921 r45919 r45920))) (OptReplay.join certDb 45921 45924 45927 (OptReplay.join certDb 45921 45922 45924 r45921 (OptReplay.join certDb 45922 45923 45924 r45922 r45923)) (OptReplay.join certDb 45924 45925 45927 r45924 (OptReplay.join certDb 45925 45926 45927 r45925 r45926))))))) (OptReplay.join certDb 45927 45972 46017 (OptReplay.join certDb 45927 45949 45972 (OptReplay.join certDb 45927 45938 45949 (OptReplay.join certDb 45927 45932 45938 (OptReplay.join certDb 45927 45929 45932 (OptReplay.join certDb 45927 45928 45929 r45927 r45928) (OptReplay.join certDb 45929 45930 45932 r45929 (OptReplay.join certDb 45930 45931 45932 r45930 r45931))) (OptReplay.join certDb 45932 45935 45938 (OptReplay.join certDb 45932 45933 45935 r45932 (OptReplay.join certDb 45933 45934 45935 r45933 r45934)) (OptReplay.join certDb 45935 45936 45938 r45935 (OptReplay.join certDb 45936 45937 45938 r45936 r45937)))) (OptReplay.join certDb 45938 45943 45949 (OptReplay.join certDb 45938 45940 45943 (OptReplay.join certDb 45938 45939 45940 r45938 r45939) (OptReplay.join certDb 45940 45941 45943 r45940 (OptReplay.join certDb 45941 45942 45943 r45941 r45942))) (OptReplay.join certDb 45943 45946 45949 (OptReplay.join certDb 45943 45944 45946 r45943 (OptReplay.join certDb 45944 45945 45946 r45944 r45945)) (OptReplay.join certDb 45946 45947 45949 r45946 (OptReplay.join certDb 45947 45948 45949 r45947 r45948))))) (OptReplay.join certDb 45949 45960 45972 (OptReplay.join certDb 45949 45954 45960 (OptReplay.join certDb 45949 45951 45954 (OptReplay.join certDb 45949 45950 45951 r45949 r45950) (OptReplay.join certDb 45951 45952 45954 r45951 (OptReplay.join certDb 45952 45953 45954 r45952 r45953))) (OptReplay.join certDb 45954 45957 45960 (OptReplay.join certDb 45954 45955 45957 r45954 (OptReplay.join certDb 45955 45956 45957 r45955 r45956)) (OptReplay.join certDb 45957 45958 45960 r45957 (OptReplay.join certDb 45958 45959 45960 r45958 r45959)))) (OptReplay.join certDb 45960 45966 45972 (OptReplay.join certDb 45960 45963 45966 (OptReplay.join certDb 45960 45961 45963 r45960 (OptReplay.join certDb 45961 45962 45963 r45961 r45962)) (OptReplay.join certDb 45963 45964 45966 r45963 (OptReplay.join certDb 45964 45965 45966 r45964 r45965))) (OptReplay.join certDb 45966 45969 45972 (OptReplay.join certDb 45966 45967 45969 r45966 (OptReplay.join certDb 45967 45968 45969 r45967 r45968)) (OptReplay.join certDb 45969 45970 45972 r45969 (OptReplay.join certDb 45970 45971 45972 r45970 r45971)))))) (OptReplay.join certDb 45972 45994 46017 (OptReplay.join certDb 45972 45983 45994 (OptReplay.join certDb 45972 45977 45983 (OptReplay.join certDb 45972 45974 45977 (OptReplay.join certDb 45972 45973 45974 r45972 r45973) (OptReplay.join certDb 45974 45975 45977 r45974 (OptReplay.join certDb 45975 45976 45977 r45975 r45976))) (OptReplay.join certDb 45977 45980 45983 (OptReplay.join certDb 45977 45978 45980 r45977 (OptReplay.join certDb 45978 45979 45980 r45978 r45979)) (OptReplay.join certDb 45980 45981 45983 r45980 (OptReplay.join certDb 45981 45982 45983 r45981 r45982)))) (OptReplay.join certDb 45983 45988 45994 (OptReplay.join certDb 45983 45985 45988 (OptReplay.join certDb 45983 45984 45985 r45983 r45984) (OptReplay.join certDb 45985 45986 45988 r45985 (OptReplay.join certDb 45986 45987 45988 r45986 r45987))) (OptReplay.join certDb 45988 45991 45994 (OptReplay.join certDb 45988 45989 45991 r45988 (OptReplay.join certDb 45989 45990 45991 r45989 r45990)) (OptReplay.join certDb 45991 45992 45994 r45991 (OptReplay.join certDb 45992 45993 45994 r45992 r45993))))) (OptReplay.join certDb 45994 46005 46017 (OptReplay.join certDb 45994 45999 46005 (OptReplay.join certDb 45994 45996 45999 (OptReplay.join certDb 45994 45995 45996 r45994 r45995) (OptReplay.join certDb 45996 45997 45999 r45996 (OptReplay.join certDb 45997 45998 45999 r45997 r45998))) (OptReplay.join certDb 45999 46002 46005 (OptReplay.join certDb 45999 46000 46002 r45999 (OptReplay.join certDb 46000 46001 46002 r46000 r46001)) (OptReplay.join certDb 46002 46003 46005 r46002 (OptReplay.join certDb 46003 46004 46005 r46003 r46004)))) (OptReplay.join certDb 46005 46011 46017 (OptReplay.join certDb 46005 46008 46011 (OptReplay.join certDb 46005 46006 46008 r46005 (OptReplay.join certDb 46006 46007 46008 r46006 r46007)) (OptReplay.join certDb 46008 46009 46011 r46008 (OptReplay.join certDb 46009 46010 46011 r46009 r46010))) (OptReplay.join certDb 46011 46014 46017 (OptReplay.join certDb 46011 46012 46014 r46011 (OptReplay.join certDb 46012 46013 46014 r46012 r46013)) (OptReplay.join certDb 46014 46015 46017 r46014 (OptReplay.join certDb 46015 46016 46017 r46015 r46016)))))))) (OptReplay.join certDb 46017 46107 46197 (OptReplay.join certDb 46017 46062 46107 (OptReplay.join certDb 46017 46039 46062 (OptReplay.join certDb 46017 46028 46039 (OptReplay.join certDb 46017 46022 46028 (OptReplay.join certDb 46017 46019 46022 (OptReplay.join certDb 46017 46018 46019 r46017 r46018) (OptReplay.join certDb 46019 46020 46022 r46019 (OptReplay.join certDb 46020 46021 46022 r46020 r46021))) (OptReplay.join certDb 46022 46025 46028 (OptReplay.join certDb 46022 46023 46025 r46022 (OptReplay.join certDb 46023 46024 46025 r46023 r46024)) (OptReplay.join certDb 46025 46026 46028 r46025 (OptReplay.join certDb 46026 46027 46028 r46026 r46027)))) (OptReplay.join certDb 46028 46033 46039 (OptReplay.join certDb 46028 46030 46033 (OptReplay.join certDb 46028 46029 46030 r46028 r46029) (OptReplay.join certDb 46030 46031 46033 r46030 (OptReplay.join certDb 46031 46032 46033 r46031 r46032))) (OptReplay.join certDb 46033 46036 46039 (OptReplay.join certDb 46033 46034 46036 r46033 (OptReplay.join certDb 46034 46035 46036 r46034 r46035)) (OptReplay.join certDb 46036 46037 46039 r46036 (OptReplay.join certDb 46037 46038 46039 r46037 r46038))))) (OptReplay.join certDb 46039 46050 46062 (OptReplay.join certDb 46039 46044 46050 (OptReplay.join certDb 46039 46041 46044 (OptReplay.join certDb 46039 46040 46041 r46039 r46040) (OptReplay.join certDb 46041 46042 46044 r46041 (OptReplay.join certDb 46042 46043 46044 r46042 r46043))) (OptReplay.join certDb 46044 46047 46050 (OptReplay.join certDb 46044 46045 46047 r46044 (OptReplay.join certDb 46045 46046 46047 r46045 r46046)) (OptReplay.join certDb 46047 46048 46050 r46047 (OptReplay.join certDb 46048 46049 46050 r46048 r46049)))) (OptReplay.join certDb 46050 46056 46062 (OptReplay.join certDb 46050 46053 46056 (OptReplay.join certDb 46050 46051 46053 r46050 (OptReplay.join certDb 46051 46052 46053 r46051 r46052)) (OptReplay.join certDb 46053 46054 46056 r46053 (OptReplay.join certDb 46054 46055 46056 r46054 r46055))) (OptReplay.join certDb 46056 46059 46062 (OptReplay.join certDb 46056 46057 46059 r46056 (OptReplay.join certDb 46057 46058 46059 r46057 r46058)) (OptReplay.join certDb 46059 46060 46062 r46059 (OptReplay.join certDb 46060 46061 46062 r46060 r46061)))))) (OptReplay.join certDb 46062 46084 46107 (OptReplay.join certDb 46062 46073 46084 (OptReplay.join certDb 46062 46067 46073 (OptReplay.join certDb 46062 46064 46067 (OptReplay.join certDb 46062 46063 46064 r46062 r46063) (OptReplay.join certDb 46064 46065 46067 r46064 (OptReplay.join certDb 46065 46066 46067 r46065 r46066))) (OptReplay.join certDb 46067 46070 46073 (OptReplay.join certDb 46067 46068 46070 r46067 (OptReplay.join certDb 46068 46069 46070 r46068 r46069)) (OptReplay.join certDb 46070 46071 46073 r46070 (OptReplay.join certDb 46071 46072 46073 r46071 r46072)))) (OptReplay.join certDb 46073 46078 46084 (OptReplay.join certDb 46073 46075 46078 (OptReplay.join certDb 46073 46074 46075 r46073 r46074) (OptReplay.join certDb 46075 46076 46078 r46075 (OptReplay.join certDb 46076 46077 46078 r46076 r46077))) (OptReplay.join certDb 46078 46081 46084 (OptReplay.join certDb 46078 46079 46081 r46078 (OptReplay.join certDb 46079 46080 46081 r46079 r46080)) (OptReplay.join certDb 46081 46082 46084 r46081 (OptReplay.join certDb 46082 46083 46084 r46082 r46083))))) (OptReplay.join certDb 46084 46095 46107 (OptReplay.join certDb 46084 46089 46095 (OptReplay.join certDb 46084 46086 46089 (OptReplay.join certDb 46084 46085 46086 r46084 r46085) (OptReplay.join certDb 46086 46087 46089 r46086 (OptReplay.join certDb 46087 46088 46089 r46087 r46088))) (OptReplay.join certDb 46089 46092 46095 (OptReplay.join certDb 46089 46090 46092 r46089 (OptReplay.join certDb 46090 46091 46092 r46090 r46091)) (OptReplay.join certDb 46092 46093 46095 r46092 (OptReplay.join certDb 46093 46094 46095 r46093 r46094)))) (OptReplay.join certDb 46095 46101 46107 (OptReplay.join certDb 46095 46098 46101 (OptReplay.join certDb 46095 46096 46098 r46095 (OptReplay.join certDb 46096 46097 46098 r46096 r46097)) (OptReplay.join certDb 46098 46099 46101 r46098 (OptReplay.join certDb 46099 46100 46101 r46099 r46100))) (OptReplay.join certDb 46101 46104 46107 (OptReplay.join certDb 46101 46102 46104 r46101 (OptReplay.join certDb 46102 46103 46104 r46102 r46103)) (OptReplay.join certDb 46104 46105 46107 r46104 (OptReplay.join certDb 46105 46106 46107 r46105 r46106))))))) (OptReplay.join certDb 46107 46152 46197 (OptReplay.join certDb 46107 46129 46152 (OptReplay.join certDb 46107 46118 46129 (OptReplay.join certDb 46107 46112 46118 (OptReplay.join certDb 46107 46109 46112 (OptReplay.join certDb 46107 46108 46109 r46107 r46108) (OptReplay.join certDb 46109 46110 46112 r46109 (OptReplay.join certDb 46110 46111 46112 r46110 r46111))) (OptReplay.join certDb 46112 46115 46118 (OptReplay.join certDb 46112 46113 46115 r46112 (OptReplay.join certDb 46113 46114 46115 r46113 r46114)) (OptReplay.join certDb 46115 46116 46118 r46115 (OptReplay.join certDb 46116 46117 46118 r46116 r46117)))) (OptReplay.join certDb 46118 46123 46129 (OptReplay.join certDb 46118 46120 46123 (OptReplay.join certDb 46118 46119 46120 r46118 r46119) (OptReplay.join certDb 46120 46121 46123 r46120 (OptReplay.join certDb 46121 46122 46123 r46121 r46122))) (OptReplay.join certDb 46123 46126 46129 (OptReplay.join certDb 46123 46124 46126 r46123 (OptReplay.join certDb 46124 46125 46126 r46124 r46125)) (OptReplay.join certDb 46126 46127 46129 r46126 (OptReplay.join certDb 46127 46128 46129 r46127 r46128))))) (OptReplay.join certDb 46129 46140 46152 (OptReplay.join certDb 46129 46134 46140 (OptReplay.join certDb 46129 46131 46134 (OptReplay.join certDb 46129 46130 46131 r46129 r46130) (OptReplay.join certDb 46131 46132 46134 r46131 (OptReplay.join certDb 46132 46133 46134 r46132 r46133))) (OptReplay.join certDb 46134 46137 46140 (OptReplay.join certDb 46134 46135 46137 r46134 (OptReplay.join certDb 46135 46136 46137 r46135 r46136)) (OptReplay.join certDb 46137 46138 46140 r46137 (OptReplay.join certDb 46138 46139 46140 r46138 r46139)))) (OptReplay.join certDb 46140 46146 46152 (OptReplay.join certDb 46140 46143 46146 (OptReplay.join certDb 46140 46141 46143 r46140 (OptReplay.join certDb 46141 46142 46143 r46141 r46142)) (OptReplay.join certDb 46143 46144 46146 r46143 (OptReplay.join certDb 46144 46145 46146 r46144 r46145))) (OptReplay.join certDb 46146 46149 46152 (OptReplay.join certDb 46146 46147 46149 r46146 (OptReplay.join certDb 46147 46148 46149 r46147 r46148)) (OptReplay.join certDb 46149 46150 46152 r46149 (OptReplay.join certDb 46150 46151 46152 r46150 r46151)))))) (OptReplay.join certDb 46152 46174 46197 (OptReplay.join certDb 46152 46163 46174 (OptReplay.join certDb 46152 46157 46163 (OptReplay.join certDb 46152 46154 46157 (OptReplay.join certDb 46152 46153 46154 r46152 r46153) (OptReplay.join certDb 46154 46155 46157 r46154 (OptReplay.join certDb 46155 46156 46157 r46155 r46156))) (OptReplay.join certDb 46157 46160 46163 (OptReplay.join certDb 46157 46158 46160 r46157 (OptReplay.join certDb 46158 46159 46160 r46158 r46159)) (OptReplay.join certDb 46160 46161 46163 r46160 (OptReplay.join certDb 46161 46162 46163 r46161 r46162)))) (OptReplay.join certDb 46163 46168 46174 (OptReplay.join certDb 46163 46165 46168 (OptReplay.join certDb 46163 46164 46165 r46163 r46164) (OptReplay.join certDb 46165 46166 46168 r46165 (OptReplay.join certDb 46166 46167 46168 r46166 r46167))) (OptReplay.join certDb 46168 46171 46174 (OptReplay.join certDb 46168 46169 46171 r46168 (OptReplay.join certDb 46169 46170 46171 r46169 r46170)) (OptReplay.join certDb 46171 46172 46174 r46171 (OptReplay.join certDb 46172 46173 46174 r46172 r46173))))) (OptReplay.join certDb 46174 46185 46197 (OptReplay.join certDb 46174 46179 46185 (OptReplay.join certDb 46174 46176 46179 (OptReplay.join certDb 46174 46175 46176 r46174 r46175) (OptReplay.join certDb 46176 46177 46179 r46176 (OptReplay.join certDb 46177 46178 46179 r46177 r46178))) (OptReplay.join certDb 46179 46182 46185 (OptReplay.join certDb 46179 46180 46182 r46179 (OptReplay.join certDb 46180 46181 46182 r46180 r46181)) (OptReplay.join certDb 46182 46183 46185 r46182 (OptReplay.join certDb 46183 46184 46185 r46183 r46184)))) (OptReplay.join certDb 46185 46191 46197 (OptReplay.join certDb 46185 46188 46191 (OptReplay.join certDb 46185 46186 46188 r46185 (OptReplay.join certDb 46186 46187 46188 r46186 r46187)) (OptReplay.join certDb 46188 46189 46191 r46188 (OptReplay.join certDb 46189 46190 46191 r46189 r46190))) (OptReplay.join certDb 46191 46194 46197 (OptReplay.join certDb 46191 46192 46194 r46191 (OptReplay.join certDb 46192 46193 46194 r46192 r46193)) (OptReplay.join certDb 46194 46195 46197 r46194 (OptReplay.join certDb 46195 46196 46197 r46195 r46196))))))))) (OptReplay.join certDb 46197 46377 46557 (OptReplay.join certDb 46197 46287 46377 (OptReplay.join certDb 46197 46242 46287 (OptReplay.join certDb 46197 46219 46242 (OptReplay.join certDb 46197 46208 46219 (OptReplay.join certDb 46197 46202 46208 (OptReplay.join certDb 46197 46199 46202 (OptReplay.join certDb 46197 46198 46199 r46197 r46198) (OptReplay.join certDb 46199 46200 46202 r46199 (OptReplay.join certDb 46200 46201 46202 r46200 r46201))) (OptReplay.join certDb 46202 46205 46208 (OptReplay.join certDb 46202 46203 46205 r46202 (OptReplay.join certDb 46203 46204 46205 r46203 r46204)) (OptReplay.join certDb 46205 46206 46208 r46205 (OptReplay.join certDb 46206 46207 46208 r46206 r46207)))) (OptReplay.join certDb 46208 46213 46219 (OptReplay.join certDb 46208 46210 46213 (OptReplay.join certDb 46208 46209 46210 r46208 r46209) (OptReplay.join certDb 46210 46211 46213 r46210 (OptReplay.join certDb 46211 46212 46213 r46211 r46212))) (OptReplay.join certDb 46213 46216 46219 (OptReplay.join certDb 46213 46214 46216 r46213 (OptReplay.join certDb 46214 46215 46216 r46214 r46215)) (OptReplay.join certDb 46216 46217 46219 r46216 (OptReplay.join certDb 46217 46218 46219 r46217 r46218))))) (OptReplay.join certDb 46219 46230 46242 (OptReplay.join certDb 46219 46224 46230 (OptReplay.join certDb 46219 46221 46224 (OptReplay.join certDb 46219 46220 46221 r46219 r46220) (OptReplay.join certDb 46221 46222 46224 r46221 (OptReplay.join certDb 46222 46223 46224 r46222 r46223))) (OptReplay.join certDb 46224 46227 46230 (OptReplay.join certDb 46224 46225 46227 r46224 (OptReplay.join certDb 46225 46226 46227 r46225 r46226)) (OptReplay.join certDb 46227 46228 46230 r46227 (OptReplay.join certDb 46228 46229 46230 r46228 r46229)))) (OptReplay.join certDb 46230 46236 46242 (OptReplay.join certDb 46230 46233 46236 (OptReplay.join certDb 46230 46231 46233 r46230 (OptReplay.join certDb 46231 46232 46233 r46231 r46232)) (OptReplay.join certDb 46233 46234 46236 r46233 (OptReplay.join certDb 46234 46235 46236 r46234 r46235))) (OptReplay.join certDb 46236 46239 46242 (OptReplay.join certDb 46236 46237 46239 r46236 (OptReplay.join certDb 46237 46238 46239 r46237 r46238)) (OptReplay.join certDb 46239 46240 46242 r46239 (OptReplay.join certDb 46240 46241 46242 r46240 r46241)))))) (OptReplay.join certDb 46242 46264 46287 (OptReplay.join certDb 46242 46253 46264 (OptReplay.join certDb 46242 46247 46253 (OptReplay.join certDb 46242 46244 46247 (OptReplay.join certDb 46242 46243 46244 r46242 r46243) (OptReplay.join certDb 46244 46245 46247 r46244 (OptReplay.join certDb 46245 46246 46247 r46245 r46246))) (OptReplay.join certDb 46247 46250 46253 (OptReplay.join certDb 46247 46248 46250 r46247 (OptReplay.join certDb 46248 46249 46250 r46248 r46249)) (OptReplay.join certDb 46250 46251 46253 r46250 (OptReplay.join certDb 46251 46252 46253 r46251 r46252)))) (OptReplay.join certDb 46253 46258 46264 (OptReplay.join certDb 46253 46255 46258 (OptReplay.join certDb 46253 46254 46255 r46253 r46254) (OptReplay.join certDb 46255 46256 46258 r46255 (OptReplay.join certDb 46256 46257 46258 r46256 r46257))) (OptReplay.join certDb 46258 46261 46264 (OptReplay.join certDb 46258 46259 46261 r46258 (OptReplay.join certDb 46259 46260 46261 r46259 r46260)) (OptReplay.join certDb 46261 46262 46264 r46261 (OptReplay.join certDb 46262 46263 46264 r46262 r46263))))) (OptReplay.join certDb 46264 46275 46287 (OptReplay.join certDb 46264 46269 46275 (OptReplay.join certDb 46264 46266 46269 (OptReplay.join certDb 46264 46265 46266 r46264 r46265) (OptReplay.join certDb 46266 46267 46269 r46266 (OptReplay.join certDb 46267 46268 46269 r46267 r46268))) (OptReplay.join certDb 46269 46272 46275 (OptReplay.join certDb 46269 46270 46272 r46269 (OptReplay.join certDb 46270 46271 46272 r46270 r46271)) (OptReplay.join certDb 46272 46273 46275 r46272 (OptReplay.join certDb 46273 46274 46275 r46273 r46274)))) (OptReplay.join certDb 46275 46281 46287 (OptReplay.join certDb 46275 46278 46281 (OptReplay.join certDb 46275 46276 46278 r46275 (OptReplay.join certDb 46276 46277 46278 r46276 r46277)) (OptReplay.join certDb 46278 46279 46281 r46278 (OptReplay.join certDb 46279 46280 46281 r46279 r46280))) (OptReplay.join certDb 46281 46284 46287 (OptReplay.join certDb 46281 46282 46284 r46281 (OptReplay.join certDb 46282 46283 46284 r46282 r46283)) (OptReplay.join certDb 46284 46285 46287 r46284 (OptReplay.join certDb 46285 46286 46287 r46285 r46286))))))) (OptReplay.join certDb 46287 46332 46377 (OptReplay.join certDb 46287 46309 46332 (OptReplay.join certDb 46287 46298 46309 (OptReplay.join certDb 46287 46292 46298 (OptReplay.join certDb 46287 46289 46292 (OptReplay.join certDb 46287 46288 46289 r46287 r46288) (OptReplay.join certDb 46289 46290 46292 r46289 (OptReplay.join certDb 46290 46291 46292 r46290 r46291))) (OptReplay.join certDb 46292 46295 46298 (OptReplay.join certDb 46292 46293 46295 r46292 (OptReplay.join certDb 46293 46294 46295 r46293 r46294)) (OptReplay.join certDb 46295 46296 46298 r46295 (OptReplay.join certDb 46296 46297 46298 r46296 r46297)))) (OptReplay.join certDb 46298 46303 46309 (OptReplay.join certDb 46298 46300 46303 (OptReplay.join certDb 46298 46299 46300 r46298 r46299) (OptReplay.join certDb 46300 46301 46303 r46300 (OptReplay.join certDb 46301 46302 46303 r46301 r46302))) (OptReplay.join certDb 46303 46306 46309 (OptReplay.join certDb 46303 46304 46306 r46303 (OptReplay.join certDb 46304 46305 46306 r46304 r46305)) (OptReplay.join certDb 46306 46307 46309 r46306 (OptReplay.join certDb 46307 46308 46309 r46307 r46308))))) (OptReplay.join certDb 46309 46320 46332 (OptReplay.join certDb 46309 46314 46320 (OptReplay.join certDb 46309 46311 46314 (OptReplay.join certDb 46309 46310 46311 r46309 r46310) (OptReplay.join certDb 46311 46312 46314 r46311 (OptReplay.join certDb 46312 46313 46314 r46312 r46313))) (OptReplay.join certDb 46314 46317 46320 (OptReplay.join certDb 46314 46315 46317 r46314 (OptReplay.join certDb 46315 46316 46317 r46315 r46316)) (OptReplay.join certDb 46317 46318 46320 r46317 (OptReplay.join certDb 46318 46319 46320 r46318 r46319)))) (OptReplay.join certDb 46320 46326 46332 (OptReplay.join certDb 46320 46323 46326 (OptReplay.join certDb 46320 46321 46323 r46320 (OptReplay.join certDb 46321 46322 46323 r46321 r46322)) (OptReplay.join certDb 46323 46324 46326 r46323 (OptReplay.join certDb 46324 46325 46326 r46324 r46325))) (OptReplay.join certDb 46326 46329 46332 (OptReplay.join certDb 46326 46327 46329 r46326 (OptReplay.join certDb 46327 46328 46329 r46327 r46328)) (OptReplay.join certDb 46329 46330 46332 r46329 (OptReplay.join certDb 46330 46331 46332 r46330 r46331)))))) (OptReplay.join certDb 46332 46354 46377 (OptReplay.join certDb 46332 46343 46354 (OptReplay.join certDb 46332 46337 46343 (OptReplay.join certDb 46332 46334 46337 (OptReplay.join certDb 46332 46333 46334 r46332 r46333) (OptReplay.join certDb 46334 46335 46337 r46334 (OptReplay.join certDb 46335 46336 46337 r46335 r46336))) (OptReplay.join certDb 46337 46340 46343 (OptReplay.join certDb 46337 46338 46340 r46337 (OptReplay.join certDb 46338 46339 46340 r46338 r46339)) (OptReplay.join certDb 46340 46341 46343 r46340 (OptReplay.join certDb 46341 46342 46343 r46341 r46342)))) (OptReplay.join certDb 46343 46348 46354 (OptReplay.join certDb 46343 46345 46348 (OptReplay.join certDb 46343 46344 46345 r46343 r46344) (OptReplay.join certDb 46345 46346 46348 r46345 (OptReplay.join certDb 46346 46347 46348 r46346 r46347))) (OptReplay.join certDb 46348 46351 46354 (OptReplay.join certDb 46348 46349 46351 r46348 (OptReplay.join certDb 46349 46350 46351 r46349 r46350)) (OptReplay.join certDb 46351 46352 46354 r46351 (OptReplay.join certDb 46352 46353 46354 r46352 r46353))))) (OptReplay.join certDb 46354 46365 46377 (OptReplay.join certDb 46354 46359 46365 (OptReplay.join certDb 46354 46356 46359 (OptReplay.join certDb 46354 46355 46356 r46354 r46355) (OptReplay.join certDb 46356 46357 46359 r46356 (OptReplay.join certDb 46357 46358 46359 r46357 r46358))) (OptReplay.join certDb 46359 46362 46365 (OptReplay.join certDb 46359 46360 46362 r46359 (OptReplay.join certDb 46360 46361 46362 r46360 r46361)) (OptReplay.join certDb 46362 46363 46365 r46362 (OptReplay.join certDb 46363 46364 46365 r46363 r46364)))) (OptReplay.join certDb 46365 46371 46377 (OptReplay.join certDb 46365 46368 46371 (OptReplay.join certDb 46365 46366 46368 r46365 (OptReplay.join certDb 46366 46367 46368 r46366 r46367)) (OptReplay.join certDb 46368 46369 46371 r46368 (OptReplay.join certDb 46369 46370 46371 r46369 r46370))) (OptReplay.join certDb 46371 46374 46377 (OptReplay.join certDb 46371 46372 46374 r46371 (OptReplay.join certDb 46372 46373 46374 r46372 r46373)) (OptReplay.join certDb 46374 46375 46377 r46374 (OptReplay.join certDb 46375 46376 46377 r46375 r46376)))))))) (OptReplay.join certDb 46377 46467 46557 (OptReplay.join certDb 46377 46422 46467 (OptReplay.join certDb 46377 46399 46422 (OptReplay.join certDb 46377 46388 46399 (OptReplay.join certDb 46377 46382 46388 (OptReplay.join certDb 46377 46379 46382 (OptReplay.join certDb 46377 46378 46379 r46377 r46378) (OptReplay.join certDb 46379 46380 46382 r46379 (OptReplay.join certDb 46380 46381 46382 r46380 r46381))) (OptReplay.join certDb 46382 46385 46388 (OptReplay.join certDb 46382 46383 46385 r46382 (OptReplay.join certDb 46383 46384 46385 r46383 r46384)) (OptReplay.join certDb 46385 46386 46388 r46385 (OptReplay.join certDb 46386 46387 46388 r46386 r46387)))) (OptReplay.join certDb 46388 46393 46399 (OptReplay.join certDb 46388 46390 46393 (OptReplay.join certDb 46388 46389 46390 r46388 r46389) (OptReplay.join certDb 46390 46391 46393 r46390 (OptReplay.join certDb 46391 46392 46393 r46391 r46392))) (OptReplay.join certDb 46393 46396 46399 (OptReplay.join certDb 46393 46394 46396 r46393 (OptReplay.join certDb 46394 46395 46396 r46394 r46395)) (OptReplay.join certDb 46396 46397 46399 r46396 (OptReplay.join certDb 46397 46398 46399 r46397 r46398))))) (OptReplay.join certDb 46399 46410 46422 (OptReplay.join certDb 46399 46404 46410 (OptReplay.join certDb 46399 46401 46404 (OptReplay.join certDb 46399 46400 46401 r46399 r46400) (OptReplay.join certDb 46401 46402 46404 r46401 (OptReplay.join certDb 46402 46403 46404 r46402 r46403))) (OptReplay.join certDb 46404 46407 46410 (OptReplay.join certDb 46404 46405 46407 r46404 (OptReplay.join certDb 46405 46406 46407 r46405 r46406)) (OptReplay.join certDb 46407 46408 46410 r46407 (OptReplay.join certDb 46408 46409 46410 r46408 r46409)))) (OptReplay.join certDb 46410 46416 46422 (OptReplay.join certDb 46410 46413 46416 (OptReplay.join certDb 46410 46411 46413 r46410 (OptReplay.join certDb 46411 46412 46413 r46411 r46412)) (OptReplay.join certDb 46413 46414 46416 r46413 (OptReplay.join certDb 46414 46415 46416 r46414 r46415))) (OptReplay.join certDb 46416 46419 46422 (OptReplay.join certDb 46416 46417 46419 r46416 (OptReplay.join certDb 46417 46418 46419 r46417 r46418)) (OptReplay.join certDb 46419 46420 46422 r46419 (OptReplay.join certDb 46420 46421 46422 r46420 r46421)))))) (OptReplay.join certDb 46422 46444 46467 (OptReplay.join certDb 46422 46433 46444 (OptReplay.join certDb 46422 46427 46433 (OptReplay.join certDb 46422 46424 46427 (OptReplay.join certDb 46422 46423 46424 r46422 r46423) (OptReplay.join certDb 46424 46425 46427 r46424 (OptReplay.join certDb 46425 46426 46427 r46425 r46426))) (OptReplay.join certDb 46427 46430 46433 (OptReplay.join certDb 46427 46428 46430 r46427 (OptReplay.join certDb 46428 46429 46430 r46428 r46429)) (OptReplay.join certDb 46430 46431 46433 r46430 (OptReplay.join certDb 46431 46432 46433 r46431 r46432)))) (OptReplay.join certDb 46433 46438 46444 (OptReplay.join certDb 46433 46435 46438 (OptReplay.join certDb 46433 46434 46435 r46433 r46434) (OptReplay.join certDb 46435 46436 46438 r46435 (OptReplay.join certDb 46436 46437 46438 r46436 r46437))) (OptReplay.join certDb 46438 46441 46444 (OptReplay.join certDb 46438 46439 46441 r46438 (OptReplay.join certDb 46439 46440 46441 r46439 r46440)) (OptReplay.join certDb 46441 46442 46444 r46441 (OptReplay.join certDb 46442 46443 46444 r46442 r46443))))) (OptReplay.join certDb 46444 46455 46467 (OptReplay.join certDb 46444 46449 46455 (OptReplay.join certDb 46444 46446 46449 (OptReplay.join certDb 46444 46445 46446 r46444 r46445) (OptReplay.join certDb 46446 46447 46449 r46446 (OptReplay.join certDb 46447 46448 46449 r46447 r46448))) (OptReplay.join certDb 46449 46452 46455 (OptReplay.join certDb 46449 46450 46452 r46449 (OptReplay.join certDb 46450 46451 46452 r46450 r46451)) (OptReplay.join certDb 46452 46453 46455 r46452 (OptReplay.join certDb 46453 46454 46455 r46453 r46454)))) (OptReplay.join certDb 46455 46461 46467 (OptReplay.join certDb 46455 46458 46461 (OptReplay.join certDb 46455 46456 46458 r46455 (OptReplay.join certDb 46456 46457 46458 r46456 r46457)) (OptReplay.join certDb 46458 46459 46461 r46458 (OptReplay.join certDb 46459 46460 46461 r46459 r46460))) (OptReplay.join certDb 46461 46464 46467 (OptReplay.join certDb 46461 46462 46464 r46461 (OptReplay.join certDb 46462 46463 46464 r46462 r46463)) (OptReplay.join certDb 46464 46465 46467 r46464 (OptReplay.join certDb 46465 46466 46467 r46465 r46466))))))) (OptReplay.join certDb 46467 46512 46557 (OptReplay.join certDb 46467 46489 46512 (OptReplay.join certDb 46467 46478 46489 (OptReplay.join certDb 46467 46472 46478 (OptReplay.join certDb 46467 46469 46472 (OptReplay.join certDb 46467 46468 46469 r46467 r46468) (OptReplay.join certDb 46469 46470 46472 r46469 (OptReplay.join certDb 46470 46471 46472 r46470 r46471))) (OptReplay.join certDb 46472 46475 46478 (OptReplay.join certDb 46472 46473 46475 r46472 (OptReplay.join certDb 46473 46474 46475 r46473 r46474)) (OptReplay.join certDb 46475 46476 46478 r46475 (OptReplay.join certDb 46476 46477 46478 r46476 r46477)))) (OptReplay.join certDb 46478 46483 46489 (OptReplay.join certDb 46478 46480 46483 (OptReplay.join certDb 46478 46479 46480 r46478 r46479) (OptReplay.join certDb 46480 46481 46483 r46480 (OptReplay.join certDb 46481 46482 46483 r46481 r46482))) (OptReplay.join certDb 46483 46486 46489 (OptReplay.join certDb 46483 46484 46486 r46483 (OptReplay.join certDb 46484 46485 46486 r46484 r46485)) (OptReplay.join certDb 46486 46487 46489 r46486 (OptReplay.join certDb 46487 46488 46489 r46487 r46488))))) (OptReplay.join certDb 46489 46500 46512 (OptReplay.join certDb 46489 46494 46500 (OptReplay.join certDb 46489 46491 46494 (OptReplay.join certDb 46489 46490 46491 r46489 r46490) (OptReplay.join certDb 46491 46492 46494 r46491 (OptReplay.join certDb 46492 46493 46494 r46492 r46493))) (OptReplay.join certDb 46494 46497 46500 (OptReplay.join certDb 46494 46495 46497 r46494 (OptReplay.join certDb 46495 46496 46497 r46495 r46496)) (OptReplay.join certDb 46497 46498 46500 r46497 (OptReplay.join certDb 46498 46499 46500 r46498 r46499)))) (OptReplay.join certDb 46500 46506 46512 (OptReplay.join certDb 46500 46503 46506 (OptReplay.join certDb 46500 46501 46503 r46500 (OptReplay.join certDb 46501 46502 46503 r46501 r46502)) (OptReplay.join certDb 46503 46504 46506 r46503 (OptReplay.join certDb 46504 46505 46506 r46504 r46505))) (OptReplay.join certDb 46506 46509 46512 (OptReplay.join certDb 46506 46507 46509 r46506 (OptReplay.join certDb 46507 46508 46509 r46507 r46508)) (OptReplay.join certDb 46509 46510 46512 r46509 (OptReplay.join certDb 46510 46511 46512 r46510 r46511)))))) (OptReplay.join certDb 46512 46534 46557 (OptReplay.join certDb 46512 46523 46534 (OptReplay.join certDb 46512 46517 46523 (OptReplay.join certDb 46512 46514 46517 (OptReplay.join certDb 46512 46513 46514 r46512 r46513) (OptReplay.join certDb 46514 46515 46517 r46514 (OptReplay.join certDb 46515 46516 46517 r46515 r46516))) (OptReplay.join certDb 46517 46520 46523 (OptReplay.join certDb 46517 46518 46520 r46517 (OptReplay.join certDb 46518 46519 46520 r46518 r46519)) (OptReplay.join certDb 46520 46521 46523 r46520 (OptReplay.join certDb 46521 46522 46523 r46521 r46522)))) (OptReplay.join certDb 46523 46528 46534 (OptReplay.join certDb 46523 46525 46528 (OptReplay.join certDb 46523 46524 46525 r46523 r46524) (OptReplay.join certDb 46525 46526 46528 r46525 (OptReplay.join certDb 46526 46527 46528 r46526 r46527))) (OptReplay.join certDb 46528 46531 46534 (OptReplay.join certDb 46528 46529 46531 r46528 (OptReplay.join certDb 46529 46530 46531 r46529 r46530)) (OptReplay.join certDb 46531 46532 46534 r46531 (OptReplay.join certDb 46532 46533 46534 r46532 r46533))))) (OptReplay.join certDb 46534 46545 46557 (OptReplay.join certDb 46534 46539 46545 (OptReplay.join certDb 46534 46536 46539 (OptReplay.join certDb 46534 46535 46536 r46534 r46535) (OptReplay.join certDb 46536 46537 46539 r46536 (OptReplay.join certDb 46537 46538 46539 r46537 r46538))) (OptReplay.join certDb 46539 46542 46545 (OptReplay.join certDb 46539 46540 46542 r46539 (OptReplay.join certDb 46540 46541 46542 r46540 r46541)) (OptReplay.join certDb 46542 46543 46545 r46542 (OptReplay.join certDb 46543 46544 46545 r46543 r46544)))) (OptReplay.join certDb 46545 46551 46557 (OptReplay.join certDb 46545 46548 46551 (OptReplay.join certDb 46545 46546 46548 r46545 (OptReplay.join certDb 46546 46547 46548 r46546 r46547)) (OptReplay.join certDb 46548 46549 46551 r46548 (OptReplay.join certDb 46549 46550 46551 r46549 r46550))) (OptReplay.join certDb 46551 46554 46557 (OptReplay.join certDb 46551 46552 46554 r46551 (OptReplay.join certDb 46552 46553 46554 r46552 r46553)) (OptReplay.join certDb 46554 46555 46557 r46554 (OptReplay.join certDb 46555 46556 46557 r46555 r46556)))))))))) (OptReplay.join certDb 46557 46917 47277 (OptReplay.join certDb 46557 46737 46917 (OptReplay.join certDb 46557 46647 46737 (OptReplay.join certDb 46557 46602 46647 (OptReplay.join certDb 46557 46579 46602 (OptReplay.join certDb 46557 46568 46579 (OptReplay.join certDb 46557 46562 46568 (OptReplay.join certDb 46557 46559 46562 (OptReplay.join certDb 46557 46558 46559 r46557 r46558) (OptReplay.join certDb 46559 46560 46562 r46559 (OptReplay.join certDb 46560 46561 46562 r46560 r46561))) (OptReplay.join certDb 46562 46565 46568 (OptReplay.join certDb 46562 46563 46565 r46562 (OptReplay.join certDb 46563 46564 46565 r46563 r46564)) (OptReplay.join certDb 46565 46566 46568 r46565 (OptReplay.join certDb 46566 46567 46568 r46566 r46567)))) (OptReplay.join certDb 46568 46573 46579 (OptReplay.join certDb 46568 46570 46573 (OptReplay.join certDb 46568 46569 46570 r46568 r46569) (OptReplay.join certDb 46570 46571 46573 r46570 (OptReplay.join certDb 46571 46572 46573 r46571 r46572))) (OptReplay.join certDb 46573 46576 46579 (OptReplay.join certDb 46573 46574 46576 r46573 (OptReplay.join certDb 46574 46575 46576 r46574 r46575)) (OptReplay.join certDb 46576 46577 46579 r46576 (OptReplay.join certDb 46577 46578 46579 r46577 r46578))))) (OptReplay.join certDb 46579 46590 46602 (OptReplay.join certDb 46579 46584 46590 (OptReplay.join certDb 46579 46581 46584 (OptReplay.join certDb 46579 46580 46581 r46579 r46580) (OptReplay.join certDb 46581 46582 46584 r46581 (OptReplay.join certDb 46582 46583 46584 r46582 r46583))) (OptReplay.join certDb 46584 46587 46590 (OptReplay.join certDb 46584 46585 46587 r46584 (OptReplay.join certDb 46585 46586 46587 r46585 r46586)) (OptReplay.join certDb 46587 46588 46590 r46587 (OptReplay.join certDb 46588 46589 46590 r46588 r46589)))) (OptReplay.join certDb 46590 46596 46602 (OptReplay.join certDb 46590 46593 46596 (OptReplay.join certDb 46590 46591 46593 r46590 (OptReplay.join certDb 46591 46592 46593 r46591 r46592)) (OptReplay.join certDb 46593 46594 46596 r46593 (OptReplay.join certDb 46594 46595 46596 r46594 r46595))) (OptReplay.join certDb 46596 46599 46602 (OptReplay.join certDb 46596 46597 46599 r46596 (OptReplay.join certDb 46597 46598 46599 r46597 r46598)) (OptReplay.join certDb 46599 46600 46602 r46599 (OptReplay.join certDb 46600 46601 46602 r46600 r46601)))))) (OptReplay.join certDb 46602 46624 46647 (OptReplay.join certDb 46602 46613 46624 (OptReplay.join certDb 46602 46607 46613 (OptReplay.join certDb 46602 46604 46607 (OptReplay.join certDb 46602 46603 46604 r46602 r46603) (OptReplay.join certDb 46604 46605 46607 r46604 (OptReplay.join certDb 46605 46606 46607 r46605 r46606))) (OptReplay.join certDb 46607 46610 46613 (OptReplay.join certDb 46607 46608 46610 r46607 (OptReplay.join certDb 46608 46609 46610 r46608 r46609)) (OptReplay.join certDb 46610 46611 46613 r46610 (OptReplay.join certDb 46611 46612 46613 r46611 r46612)))) (OptReplay.join certDb 46613 46618 46624 (OptReplay.join certDb 46613 46615 46618 (OptReplay.join certDb 46613 46614 46615 r46613 r46614) (OptReplay.join certDb 46615 46616 46618 r46615 (OptReplay.join certDb 46616 46617 46618 r46616 r46617))) (OptReplay.join certDb 46618 46621 46624 (OptReplay.join certDb 46618 46619 46621 r46618 (OptReplay.join certDb 46619 46620 46621 r46619 r46620)) (OptReplay.join certDb 46621 46622 46624 r46621 (OptReplay.join certDb 46622 46623 46624 r46622 r46623))))) (OptReplay.join certDb 46624 46635 46647 (OptReplay.join certDb 46624 46629 46635 (OptReplay.join certDb 46624 46626 46629 (OptReplay.join certDb 46624 46625 46626 r46624 r46625) (OptReplay.join certDb 46626 46627 46629 r46626 (OptReplay.join certDb 46627 46628 46629 r46627 r46628))) (OptReplay.join certDb 46629 46632 46635 (OptReplay.join certDb 46629 46630 46632 r46629 (OptReplay.join certDb 46630 46631 46632 r46630 r46631)) (OptReplay.join certDb 46632 46633 46635 r46632 (OptReplay.join certDb 46633 46634 46635 r46633 r46634)))) (OptReplay.join certDb 46635 46641 46647 (OptReplay.join certDb 46635 46638 46641 (OptReplay.join certDb 46635 46636 46638 r46635 (OptReplay.join certDb 46636 46637 46638 r46636 r46637)) (OptReplay.join certDb 46638 46639 46641 r46638 (OptReplay.join certDb 46639 46640 46641 r46639 r46640))) (OptReplay.join certDb 46641 46644 46647 (OptReplay.join certDb 46641 46642 46644 r46641 (OptReplay.join certDb 46642 46643 46644 r46642 r46643)) (OptReplay.join certDb 46644 46645 46647 r46644 (OptReplay.join certDb 46645 46646 46647 r46645 r46646))))))) (OptReplay.join certDb 46647 46692 46737 (OptReplay.join certDb 46647 46669 46692 (OptReplay.join certDb 46647 46658 46669 (OptReplay.join certDb 46647 46652 46658 (OptReplay.join certDb 46647 46649 46652 (OptReplay.join certDb 46647 46648 46649 r46647 r46648) (OptReplay.join certDb 46649 46650 46652 r46649 (OptReplay.join certDb 46650 46651 46652 r46650 r46651))) (OptReplay.join certDb 46652 46655 46658 (OptReplay.join certDb 46652 46653 46655 r46652 (OptReplay.join certDb 46653 46654 46655 r46653 r46654)) (OptReplay.join certDb 46655 46656 46658 r46655 (OptReplay.join certDb 46656 46657 46658 r46656 r46657)))) (OptReplay.join certDb 46658 46663 46669 (OptReplay.join certDb 46658 46660 46663 (OptReplay.join certDb 46658 46659 46660 r46658 r46659) (OptReplay.join certDb 46660 46661 46663 r46660 (OptReplay.join certDb 46661 46662 46663 r46661 r46662))) (OptReplay.join certDb 46663 46666 46669 (OptReplay.join certDb 46663 46664 46666 r46663 (OptReplay.join certDb 46664 46665 46666 r46664 r46665)) (OptReplay.join certDb 46666 46667 46669 r46666 (OptReplay.join certDb 46667 46668 46669 r46667 r46668))))) (OptReplay.join certDb 46669 46680 46692 (OptReplay.join certDb 46669 46674 46680 (OptReplay.join certDb 46669 46671 46674 (OptReplay.join certDb 46669 46670 46671 r46669 r46670) (OptReplay.join certDb 46671 46672 46674 r46671 (OptReplay.join certDb 46672 46673 46674 r46672 r46673))) (OptReplay.join certDb 46674 46677 46680 (OptReplay.join certDb 46674 46675 46677 r46674 (OptReplay.join certDb 46675 46676 46677 r46675 r46676)) (OptReplay.join certDb 46677 46678 46680 r46677 (OptReplay.join certDb 46678 46679 46680 r46678 r46679)))) (OptReplay.join certDb 46680 46686 46692 (OptReplay.join certDb 46680 46683 46686 (OptReplay.join certDb 46680 46681 46683 r46680 (OptReplay.join certDb 46681 46682 46683 r46681 r46682)) (OptReplay.join certDb 46683 46684 46686 r46683 (OptReplay.join certDb 46684 46685 46686 r46684 r46685))) (OptReplay.join certDb 46686 46689 46692 (OptReplay.join certDb 46686 46687 46689 r46686 (OptReplay.join certDb 46687 46688 46689 r46687 r46688)) (OptReplay.join certDb 46689 46690 46692 r46689 (OptReplay.join certDb 46690 46691 46692 r46690 r46691)))))) (OptReplay.join certDb 46692 46714 46737 (OptReplay.join certDb 46692 46703 46714 (OptReplay.join certDb 46692 46697 46703 (OptReplay.join certDb 46692 46694 46697 (OptReplay.join certDb 46692 46693 46694 r46692 r46693) (OptReplay.join certDb 46694 46695 46697 r46694 (OptReplay.join certDb 46695 46696 46697 r46695 r46696))) (OptReplay.join certDb 46697 46700 46703 (OptReplay.join certDb 46697 46698 46700 r46697 (OptReplay.join certDb 46698 46699 46700 r46698 r46699)) (OptReplay.join certDb 46700 46701 46703 r46700 (OptReplay.join certDb 46701 46702 46703 r46701 r46702)))) (OptReplay.join certDb 46703 46708 46714 (OptReplay.join certDb 46703 46705 46708 (OptReplay.join certDb 46703 46704 46705 r46703 r46704) (OptReplay.join certDb 46705 46706 46708 r46705 (OptReplay.join certDb 46706 46707 46708 r46706 r46707))) (OptReplay.join certDb 46708 46711 46714 (OptReplay.join certDb 46708 46709 46711 r46708 (OptReplay.join certDb 46709 46710 46711 r46709 r46710)) (OptReplay.join certDb 46711 46712 46714 r46711 (OptReplay.join certDb 46712 46713 46714 r46712 r46713))))) (OptReplay.join certDb 46714 46725 46737 (OptReplay.join certDb 46714 46719 46725 (OptReplay.join certDb 46714 46716 46719 (OptReplay.join certDb 46714 46715 46716 r46714 r46715) (OptReplay.join certDb 46716 46717 46719 r46716 (OptReplay.join certDb 46717 46718 46719 r46717 r46718))) (OptReplay.join certDb 46719 46722 46725 (OptReplay.join certDb 46719 46720 46722 r46719 (OptReplay.join certDb 46720 46721 46722 r46720 r46721)) (OptReplay.join certDb 46722 46723 46725 r46722 (OptReplay.join certDb 46723 46724 46725 r46723 r46724)))) (OptReplay.join certDb 46725 46731 46737 (OptReplay.join certDb 46725 46728 46731 (OptReplay.join certDb 46725 46726 46728 r46725 (OptReplay.join certDb 46726 46727 46728 r46726 r46727)) (OptReplay.join certDb 46728 46729 46731 r46728 (OptReplay.join certDb 46729 46730 46731 r46729 r46730))) (OptReplay.join certDb 46731 46734 46737 (OptReplay.join certDb 46731 46732 46734 r46731 (OptReplay.join certDb 46732 46733 46734 r46732 r46733)) (OptReplay.join certDb 46734 46735 46737 r46734 (OptReplay.join certDb 46735 46736 46737 r46735 r46736)))))))) (OptReplay.join certDb 46737 46827 46917 (OptReplay.join certDb 46737 46782 46827 (OptReplay.join certDb 46737 46759 46782 (OptReplay.join certDb 46737 46748 46759 (OptReplay.join certDb 46737 46742 46748 (OptReplay.join certDb 46737 46739 46742 (OptReplay.join certDb 46737 46738 46739 r46737 r46738) (OptReplay.join certDb 46739 46740 46742 r46739 (OptReplay.join certDb 46740 46741 46742 r46740 r46741))) (OptReplay.join certDb 46742 46745 46748 (OptReplay.join certDb 46742 46743 46745 r46742 (OptReplay.join certDb 46743 46744 46745 r46743 r46744)) (OptReplay.join certDb 46745 46746 46748 r46745 (OptReplay.join certDb 46746 46747 46748 r46746 r46747)))) (OptReplay.join certDb 46748 46753 46759 (OptReplay.join certDb 46748 46750 46753 (OptReplay.join certDb 46748 46749 46750 r46748 r46749) (OptReplay.join certDb 46750 46751 46753 r46750 (OptReplay.join certDb 46751 46752 46753 r46751 r46752))) (OptReplay.join certDb 46753 46756 46759 (OptReplay.join certDb 46753 46754 46756 r46753 (OptReplay.join certDb 46754 46755 46756 r46754 r46755)) (OptReplay.join certDb 46756 46757 46759 r46756 (OptReplay.join certDb 46757 46758 46759 r46757 r46758))))) (OptReplay.join certDb 46759 46770 46782 (OptReplay.join certDb 46759 46764 46770 (OptReplay.join certDb 46759 46761 46764 (OptReplay.join certDb 46759 46760 46761 r46759 r46760) (OptReplay.join certDb 46761 46762 46764 r46761 (OptReplay.join certDb 46762 46763 46764 r46762 r46763))) (OptReplay.join certDb 46764 46767 46770 (OptReplay.join certDb 46764 46765 46767 r46764 (OptReplay.join certDb 46765 46766 46767 r46765 r46766)) (OptReplay.join certDb 46767 46768 46770 r46767 (OptReplay.join certDb 46768 46769 46770 r46768 r46769)))) (OptReplay.join certDb 46770 46776 46782 (OptReplay.join certDb 46770 46773 46776 (OptReplay.join certDb 46770 46771 46773 r46770 (OptReplay.join certDb 46771 46772 46773 r46771 r46772)) (OptReplay.join certDb 46773 46774 46776 r46773 (OptReplay.join certDb 46774 46775 46776 r46774 r46775))) (OptReplay.join certDb 46776 46779 46782 (OptReplay.join certDb 46776 46777 46779 r46776 (OptReplay.join certDb 46777 46778 46779 r46777 r46778)) (OptReplay.join certDb 46779 46780 46782 r46779 (OptReplay.join certDb 46780 46781 46782 r46780 r46781)))))) (OptReplay.join certDb 46782 46804 46827 (OptReplay.join certDb 46782 46793 46804 (OptReplay.join certDb 46782 46787 46793 (OptReplay.join certDb 46782 46784 46787 (OptReplay.join certDb 46782 46783 46784 r46782 r46783) (OptReplay.join certDb 46784 46785 46787 r46784 (OptReplay.join certDb 46785 46786 46787 r46785 r46786))) (OptReplay.join certDb 46787 46790 46793 (OptReplay.join certDb 46787 46788 46790 r46787 (OptReplay.join certDb 46788 46789 46790 r46788 r46789)) (OptReplay.join certDb 46790 46791 46793 r46790 (OptReplay.join certDb 46791 46792 46793 r46791 r46792)))) (OptReplay.join certDb 46793 46798 46804 (OptReplay.join certDb 46793 46795 46798 (OptReplay.join certDb 46793 46794 46795 r46793 r46794) (OptReplay.join certDb 46795 46796 46798 r46795 (OptReplay.join certDb 46796 46797 46798 r46796 r46797))) (OptReplay.join certDb 46798 46801 46804 (OptReplay.join certDb 46798 46799 46801 r46798 (OptReplay.join certDb 46799 46800 46801 r46799 r46800)) (OptReplay.join certDb 46801 46802 46804 r46801 (OptReplay.join certDb 46802 46803 46804 r46802 r46803))))) (OptReplay.join certDb 46804 46815 46827 (OptReplay.join certDb 46804 46809 46815 (OptReplay.join certDb 46804 46806 46809 (OptReplay.join certDb 46804 46805 46806 r46804 r46805) (OptReplay.join certDb 46806 46807 46809 r46806 (OptReplay.join certDb 46807 46808 46809 r46807 r46808))) (OptReplay.join certDb 46809 46812 46815 (OptReplay.join certDb 46809 46810 46812 r46809 (OptReplay.join certDb 46810 46811 46812 r46810 r46811)) (OptReplay.join certDb 46812 46813 46815 r46812 (OptReplay.join certDb 46813 46814 46815 r46813 r46814)))) (OptReplay.join certDb 46815 46821 46827 (OptReplay.join certDb 46815 46818 46821 (OptReplay.join certDb 46815 46816 46818 r46815 (OptReplay.join certDb 46816 46817 46818 r46816 r46817)) (OptReplay.join certDb 46818 46819 46821 r46818 (OptReplay.join certDb 46819 46820 46821 r46819 r46820))) (OptReplay.join certDb 46821 46824 46827 (OptReplay.join certDb 46821 46822 46824 r46821 (OptReplay.join certDb 46822 46823 46824 r46822 r46823)) (OptReplay.join certDb 46824 46825 46827 r46824 (OptReplay.join certDb 46825 46826 46827 r46825 r46826))))))) (OptReplay.join certDb 46827 46872 46917 (OptReplay.join certDb 46827 46849 46872 (OptReplay.join certDb 46827 46838 46849 (OptReplay.join certDb 46827 46832 46838 (OptReplay.join certDb 46827 46829 46832 (OptReplay.join certDb 46827 46828 46829 r46827 r46828) (OptReplay.join certDb 46829 46830 46832 r46829 (OptReplay.join certDb 46830 46831 46832 r46830 r46831))) (OptReplay.join certDb 46832 46835 46838 (OptReplay.join certDb 46832 46833 46835 r46832 (OptReplay.join certDb 46833 46834 46835 r46833 r46834)) (OptReplay.join certDb 46835 46836 46838 r46835 (OptReplay.join certDb 46836 46837 46838 r46836 r46837)))) (OptReplay.join certDb 46838 46843 46849 (OptReplay.join certDb 46838 46840 46843 (OptReplay.join certDb 46838 46839 46840 r46838 r46839) (OptReplay.join certDb 46840 46841 46843 r46840 (OptReplay.join certDb 46841 46842 46843 r46841 r46842))) (OptReplay.join certDb 46843 46846 46849 (OptReplay.join certDb 46843 46844 46846 r46843 (OptReplay.join certDb 46844 46845 46846 r46844 r46845)) (OptReplay.join certDb 46846 46847 46849 r46846 (OptReplay.join certDb 46847 46848 46849 r46847 r46848))))) (OptReplay.join certDb 46849 46860 46872 (OptReplay.join certDb 46849 46854 46860 (OptReplay.join certDb 46849 46851 46854 (OptReplay.join certDb 46849 46850 46851 r46849 r46850) (OptReplay.join certDb 46851 46852 46854 r46851 (OptReplay.join certDb 46852 46853 46854 r46852 r46853))) (OptReplay.join certDb 46854 46857 46860 (OptReplay.join certDb 46854 46855 46857 r46854 (OptReplay.join certDb 46855 46856 46857 r46855 r46856)) (OptReplay.join certDb 46857 46858 46860 r46857 (OptReplay.join certDb 46858 46859 46860 r46858 r46859)))) (OptReplay.join certDb 46860 46866 46872 (OptReplay.join certDb 46860 46863 46866 (OptReplay.join certDb 46860 46861 46863 r46860 (OptReplay.join certDb 46861 46862 46863 r46861 r46862)) (OptReplay.join certDb 46863 46864 46866 r46863 (OptReplay.join certDb 46864 46865 46866 r46864 r46865))) (OptReplay.join certDb 46866 46869 46872 (OptReplay.join certDb 46866 46867 46869 r46866 (OptReplay.join certDb 46867 46868 46869 r46867 r46868)) (OptReplay.join certDb 46869 46870 46872 r46869 (OptReplay.join certDb 46870 46871 46872 r46870 r46871)))))) (OptReplay.join certDb 46872 46894 46917 (OptReplay.join certDb 46872 46883 46894 (OptReplay.join certDb 46872 46877 46883 (OptReplay.join certDb 46872 46874 46877 (OptReplay.join certDb 46872 46873 46874 r46872 r46873) (OptReplay.join certDb 46874 46875 46877 r46874 (OptReplay.join certDb 46875 46876 46877 r46875 r46876))) (OptReplay.join certDb 46877 46880 46883 (OptReplay.join certDb 46877 46878 46880 r46877 (OptReplay.join certDb 46878 46879 46880 r46878 r46879)) (OptReplay.join certDb 46880 46881 46883 r46880 (OptReplay.join certDb 46881 46882 46883 r46881 r46882)))) (OptReplay.join certDb 46883 46888 46894 (OptReplay.join certDb 46883 46885 46888 (OptReplay.join certDb 46883 46884 46885 r46883 r46884) (OptReplay.join certDb 46885 46886 46888 r46885 (OptReplay.join certDb 46886 46887 46888 r46886 r46887))) (OptReplay.join certDb 46888 46891 46894 (OptReplay.join certDb 46888 46889 46891 r46888 (OptReplay.join certDb 46889 46890 46891 r46889 r46890)) (OptReplay.join certDb 46891 46892 46894 r46891 (OptReplay.join certDb 46892 46893 46894 r46892 r46893))))) (OptReplay.join certDb 46894 46905 46917 (OptReplay.join certDb 46894 46899 46905 (OptReplay.join certDb 46894 46896 46899 (OptReplay.join certDb 46894 46895 46896 r46894 r46895) (OptReplay.join certDb 46896 46897 46899 r46896 (OptReplay.join certDb 46897 46898 46899 r46897 r46898))) (OptReplay.join certDb 46899 46902 46905 (OptReplay.join certDb 46899 46900 46902 r46899 (OptReplay.join certDb 46900 46901 46902 r46900 r46901)) (OptReplay.join certDb 46902 46903 46905 r46902 (OptReplay.join certDb 46903 46904 46905 r46903 r46904)))) (OptReplay.join certDb 46905 46911 46917 (OptReplay.join certDb 46905 46908 46911 (OptReplay.join certDb 46905 46906 46908 r46905 (OptReplay.join certDb 46906 46907 46908 r46906 r46907)) (OptReplay.join certDb 46908 46909 46911 r46908 (OptReplay.join certDb 46909 46910 46911 r46909 r46910))) (OptReplay.join certDb 46911 46914 46917 (OptReplay.join certDb 46911 46912 46914 r46911 (OptReplay.join certDb 46912 46913 46914 r46912 r46913)) (OptReplay.join certDb 46914 46915 46917 r46914 (OptReplay.join certDb 46915 46916 46917 r46915 r46916))))))))) (OptReplay.join certDb 46917 47097 47277 (OptReplay.join certDb 46917 47007 47097 (OptReplay.join certDb 46917 46962 47007 (OptReplay.join certDb 46917 46939 46962 (OptReplay.join certDb 46917 46928 46939 (OptReplay.join certDb 46917 46922 46928 (OptReplay.join certDb 46917 46919 46922 (OptReplay.join certDb 46917 46918 46919 r46917 r46918) (OptReplay.join certDb 46919 46920 46922 r46919 (OptReplay.join certDb 46920 46921 46922 r46920 r46921))) (OptReplay.join certDb 46922 46925 46928 (OptReplay.join certDb 46922 46923 46925 r46922 (OptReplay.join certDb 46923 46924 46925 r46923 r46924)) (OptReplay.join certDb 46925 46926 46928 r46925 (OptReplay.join certDb 46926 46927 46928 r46926 r46927)))) (OptReplay.join certDb 46928 46933 46939 (OptReplay.join certDb 46928 46930 46933 (OptReplay.join certDb 46928 46929 46930 r46928 r46929) (OptReplay.join certDb 46930 46931 46933 r46930 (OptReplay.join certDb 46931 46932 46933 r46931 r46932))) (OptReplay.join certDb 46933 46936 46939 (OptReplay.join certDb 46933 46934 46936 r46933 (OptReplay.join certDb 46934 46935 46936 r46934 r46935)) (OptReplay.join certDb 46936 46937 46939 r46936 (OptReplay.join certDb 46937 46938 46939 r46937 r46938))))) (OptReplay.join certDb 46939 46950 46962 (OptReplay.join certDb 46939 46944 46950 (OptReplay.join certDb 46939 46941 46944 (OptReplay.join certDb 46939 46940 46941 r46939 r46940) (OptReplay.join certDb 46941 46942 46944 r46941 (OptReplay.join certDb 46942 46943 46944 r46942 r46943))) (OptReplay.join certDb 46944 46947 46950 (OptReplay.join certDb 46944 46945 46947 r46944 (OptReplay.join certDb 46945 46946 46947 r46945 r46946)) (OptReplay.join certDb 46947 46948 46950 r46947 (OptReplay.join certDb 46948 46949 46950 r46948 r46949)))) (OptReplay.join certDb 46950 46956 46962 (OptReplay.join certDb 46950 46953 46956 (OptReplay.join certDb 46950 46951 46953 r46950 (OptReplay.join certDb 46951 46952 46953 r46951 r46952)) (OptReplay.join certDb 46953 46954 46956 r46953 (OptReplay.join certDb 46954 46955 46956 r46954 r46955))) (OptReplay.join certDb 46956 46959 46962 (OptReplay.join certDb 46956 46957 46959 r46956 (OptReplay.join certDb 46957 46958 46959 r46957 r46958)) (OptReplay.join certDb 46959 46960 46962 r46959 (OptReplay.join certDb 46960 46961 46962 r46960 r46961)))))) (OptReplay.join certDb 46962 46984 47007 (OptReplay.join certDb 46962 46973 46984 (OptReplay.join certDb 46962 46967 46973 (OptReplay.join certDb 46962 46964 46967 (OptReplay.join certDb 46962 46963 46964 r46962 r46963) (OptReplay.join certDb 46964 46965 46967 r46964 (OptReplay.join certDb 46965 46966 46967 r46965 r46966))) (OptReplay.join certDb 46967 46970 46973 (OptReplay.join certDb 46967 46968 46970 r46967 (OptReplay.join certDb 46968 46969 46970 r46968 r46969)) (OptReplay.join certDb 46970 46971 46973 r46970 (OptReplay.join certDb 46971 46972 46973 r46971 r46972)))) (OptReplay.join certDb 46973 46978 46984 (OptReplay.join certDb 46973 46975 46978 (OptReplay.join certDb 46973 46974 46975 r46973 r46974) (OptReplay.join certDb 46975 46976 46978 r46975 (OptReplay.join certDb 46976 46977 46978 r46976 r46977))) (OptReplay.join certDb 46978 46981 46984 (OptReplay.join certDb 46978 46979 46981 r46978 (OptReplay.join certDb 46979 46980 46981 r46979 r46980)) (OptReplay.join certDb 46981 46982 46984 r46981 (OptReplay.join certDb 46982 46983 46984 r46982 r46983))))) (OptReplay.join certDb 46984 46995 47007 (OptReplay.join certDb 46984 46989 46995 (OptReplay.join certDb 46984 46986 46989 (OptReplay.join certDb 46984 46985 46986 r46984 r46985) (OptReplay.join certDb 46986 46987 46989 r46986 (OptReplay.join certDb 46987 46988 46989 r46987 r46988))) (OptReplay.join certDb 46989 46992 46995 (OptReplay.join certDb 46989 46990 46992 r46989 (OptReplay.join certDb 46990 46991 46992 r46990 r46991)) (OptReplay.join certDb 46992 46993 46995 r46992 (OptReplay.join certDb 46993 46994 46995 r46993 r46994)))) (OptReplay.join certDb 46995 47001 47007 (OptReplay.join certDb 46995 46998 47001 (OptReplay.join certDb 46995 46996 46998 r46995 (OptReplay.join certDb 46996 46997 46998 r46996 r46997)) (OptReplay.join certDb 46998 46999 47001 r46998 (OptReplay.join certDb 46999 47000 47001 r46999 r47000))) (OptReplay.join certDb 47001 47004 47007 (OptReplay.join certDb 47001 47002 47004 r47001 (OptReplay.join certDb 47002 47003 47004 r47002 r47003)) (OptReplay.join certDb 47004 47005 47007 r47004 (OptReplay.join certDb 47005 47006 47007 r47005 r47006))))))) (OptReplay.join certDb 47007 47052 47097 (OptReplay.join certDb 47007 47029 47052 (OptReplay.join certDb 47007 47018 47029 (OptReplay.join certDb 47007 47012 47018 (OptReplay.join certDb 47007 47009 47012 (OptReplay.join certDb 47007 47008 47009 r47007 r47008) (OptReplay.join certDb 47009 47010 47012 r47009 (OptReplay.join certDb 47010 47011 47012 r47010 r47011))) (OptReplay.join certDb 47012 47015 47018 (OptReplay.join certDb 47012 47013 47015 r47012 (OptReplay.join certDb 47013 47014 47015 r47013 r47014)) (OptReplay.join certDb 47015 47016 47018 r47015 (OptReplay.join certDb 47016 47017 47018 r47016 r47017)))) (OptReplay.join certDb 47018 47023 47029 (OptReplay.join certDb 47018 47020 47023 (OptReplay.join certDb 47018 47019 47020 r47018 r47019) (OptReplay.join certDb 47020 47021 47023 r47020 (OptReplay.join certDb 47021 47022 47023 r47021 r47022))) (OptReplay.join certDb 47023 47026 47029 (OptReplay.join certDb 47023 47024 47026 r47023 (OptReplay.join certDb 47024 47025 47026 r47024 r47025)) (OptReplay.join certDb 47026 47027 47029 r47026 (OptReplay.join certDb 47027 47028 47029 r47027 r47028))))) (OptReplay.join certDb 47029 47040 47052 (OptReplay.join certDb 47029 47034 47040 (OptReplay.join certDb 47029 47031 47034 (OptReplay.join certDb 47029 47030 47031 r47029 r47030) (OptReplay.join certDb 47031 47032 47034 r47031 (OptReplay.join certDb 47032 47033 47034 r47032 r47033))) (OptReplay.join certDb 47034 47037 47040 (OptReplay.join certDb 47034 47035 47037 r47034 (OptReplay.join certDb 47035 47036 47037 r47035 r47036)) (OptReplay.join certDb 47037 47038 47040 r47037 (OptReplay.join certDb 47038 47039 47040 r47038 r47039)))) (OptReplay.join certDb 47040 47046 47052 (OptReplay.join certDb 47040 47043 47046 (OptReplay.join certDb 47040 47041 47043 r47040 (OptReplay.join certDb 47041 47042 47043 r47041 r47042)) (OptReplay.join certDb 47043 47044 47046 r47043 (OptReplay.join certDb 47044 47045 47046 r47044 r47045))) (OptReplay.join certDb 47046 47049 47052 (OptReplay.join certDb 47046 47047 47049 r47046 (OptReplay.join certDb 47047 47048 47049 r47047 r47048)) (OptReplay.join certDb 47049 47050 47052 r47049 (OptReplay.join certDb 47050 47051 47052 r47050 r47051)))))) (OptReplay.join certDb 47052 47074 47097 (OptReplay.join certDb 47052 47063 47074 (OptReplay.join certDb 47052 47057 47063 (OptReplay.join certDb 47052 47054 47057 (OptReplay.join certDb 47052 47053 47054 r47052 r47053) (OptReplay.join certDb 47054 47055 47057 r47054 (OptReplay.join certDb 47055 47056 47057 r47055 r47056))) (OptReplay.join certDb 47057 47060 47063 (OptReplay.join certDb 47057 47058 47060 r47057 (OptReplay.join certDb 47058 47059 47060 r47058 r47059)) (OptReplay.join certDb 47060 47061 47063 r47060 (OptReplay.join certDb 47061 47062 47063 r47061 r47062)))) (OptReplay.join certDb 47063 47068 47074 (OptReplay.join certDb 47063 47065 47068 (OptReplay.join certDb 47063 47064 47065 r47063 r47064) (OptReplay.join certDb 47065 47066 47068 r47065 (OptReplay.join certDb 47066 47067 47068 r47066 r47067))) (OptReplay.join certDb 47068 47071 47074 (OptReplay.join certDb 47068 47069 47071 r47068 (OptReplay.join certDb 47069 47070 47071 r47069 r47070)) (OptReplay.join certDb 47071 47072 47074 r47071 (OptReplay.join certDb 47072 47073 47074 r47072 r47073))))) (OptReplay.join certDb 47074 47085 47097 (OptReplay.join certDb 47074 47079 47085 (OptReplay.join certDb 47074 47076 47079 (OptReplay.join certDb 47074 47075 47076 r47074 r47075) (OptReplay.join certDb 47076 47077 47079 r47076 (OptReplay.join certDb 47077 47078 47079 r47077 r47078))) (OptReplay.join certDb 47079 47082 47085 (OptReplay.join certDb 47079 47080 47082 r47079 (OptReplay.join certDb 47080 47081 47082 r47080 r47081)) (OptReplay.join certDb 47082 47083 47085 r47082 (OptReplay.join certDb 47083 47084 47085 r47083 r47084)))) (OptReplay.join certDb 47085 47091 47097 (OptReplay.join certDb 47085 47088 47091 (OptReplay.join certDb 47085 47086 47088 r47085 (OptReplay.join certDb 47086 47087 47088 r47086 r47087)) (OptReplay.join certDb 47088 47089 47091 r47088 (OptReplay.join certDb 47089 47090 47091 r47089 r47090))) (OptReplay.join certDb 47091 47094 47097 (OptReplay.join certDb 47091 47092 47094 r47091 (OptReplay.join certDb 47092 47093 47094 r47092 r47093)) (OptReplay.join certDb 47094 47095 47097 r47094 (OptReplay.join certDb 47095 47096 47097 r47095 r47096)))))))) (OptReplay.join certDb 47097 47187 47277 (OptReplay.join certDb 47097 47142 47187 (OptReplay.join certDb 47097 47119 47142 (OptReplay.join certDb 47097 47108 47119 (OptReplay.join certDb 47097 47102 47108 (OptReplay.join certDb 47097 47099 47102 (OptReplay.join certDb 47097 47098 47099 r47097 r47098) (OptReplay.join certDb 47099 47100 47102 r47099 (OptReplay.join certDb 47100 47101 47102 r47100 r47101))) (OptReplay.join certDb 47102 47105 47108 (OptReplay.join certDb 47102 47103 47105 r47102 (OptReplay.join certDb 47103 47104 47105 r47103 r47104)) (OptReplay.join certDb 47105 47106 47108 r47105 (OptReplay.join certDb 47106 47107 47108 r47106 r47107)))) (OptReplay.join certDb 47108 47113 47119 (OptReplay.join certDb 47108 47110 47113 (OptReplay.join certDb 47108 47109 47110 r47108 r47109) (OptReplay.join certDb 47110 47111 47113 r47110 (OptReplay.join certDb 47111 47112 47113 r47111 r47112))) (OptReplay.join certDb 47113 47116 47119 (OptReplay.join certDb 47113 47114 47116 r47113 (OptReplay.join certDb 47114 47115 47116 r47114 r47115)) (OptReplay.join certDb 47116 47117 47119 r47116 (OptReplay.join certDb 47117 47118 47119 r47117 r47118))))) (OptReplay.join certDb 47119 47130 47142 (OptReplay.join certDb 47119 47124 47130 (OptReplay.join certDb 47119 47121 47124 (OptReplay.join certDb 47119 47120 47121 r47119 r47120) (OptReplay.join certDb 47121 47122 47124 r47121 (OptReplay.join certDb 47122 47123 47124 r47122 r47123))) (OptReplay.join certDb 47124 47127 47130 (OptReplay.join certDb 47124 47125 47127 r47124 (OptReplay.join certDb 47125 47126 47127 r47125 r47126)) (OptReplay.join certDb 47127 47128 47130 r47127 (OptReplay.join certDb 47128 47129 47130 r47128 r47129)))) (OptReplay.join certDb 47130 47136 47142 (OptReplay.join certDb 47130 47133 47136 (OptReplay.join certDb 47130 47131 47133 r47130 (OptReplay.join certDb 47131 47132 47133 r47131 r47132)) (OptReplay.join certDb 47133 47134 47136 r47133 (OptReplay.join certDb 47134 47135 47136 r47134 r47135))) (OptReplay.join certDb 47136 47139 47142 (OptReplay.join certDb 47136 47137 47139 r47136 (OptReplay.join certDb 47137 47138 47139 r47137 r47138)) (OptReplay.join certDb 47139 47140 47142 r47139 (OptReplay.join certDb 47140 47141 47142 r47140 r47141)))))) (OptReplay.join certDb 47142 47164 47187 (OptReplay.join certDb 47142 47153 47164 (OptReplay.join certDb 47142 47147 47153 (OptReplay.join certDb 47142 47144 47147 (OptReplay.join certDb 47142 47143 47144 r47142 r47143) (OptReplay.join certDb 47144 47145 47147 r47144 (OptReplay.join certDb 47145 47146 47147 r47145 r47146))) (OptReplay.join certDb 47147 47150 47153 (OptReplay.join certDb 47147 47148 47150 r47147 (OptReplay.join certDb 47148 47149 47150 r47148 r47149)) (OptReplay.join certDb 47150 47151 47153 r47150 (OptReplay.join certDb 47151 47152 47153 r47151 r47152)))) (OptReplay.join certDb 47153 47158 47164 (OptReplay.join certDb 47153 47155 47158 (OptReplay.join certDb 47153 47154 47155 r47153 r47154) (OptReplay.join certDb 47155 47156 47158 r47155 (OptReplay.join certDb 47156 47157 47158 r47156 r47157))) (OptReplay.join certDb 47158 47161 47164 (OptReplay.join certDb 47158 47159 47161 r47158 (OptReplay.join certDb 47159 47160 47161 r47159 r47160)) (OptReplay.join certDb 47161 47162 47164 r47161 (OptReplay.join certDb 47162 47163 47164 r47162 r47163))))) (OptReplay.join certDb 47164 47175 47187 (OptReplay.join certDb 47164 47169 47175 (OptReplay.join certDb 47164 47166 47169 (OptReplay.join certDb 47164 47165 47166 r47164 r47165) (OptReplay.join certDb 47166 47167 47169 r47166 (OptReplay.join certDb 47167 47168 47169 r47167 r47168))) (OptReplay.join certDb 47169 47172 47175 (OptReplay.join certDb 47169 47170 47172 r47169 (OptReplay.join certDb 47170 47171 47172 r47170 r47171)) (OptReplay.join certDb 47172 47173 47175 r47172 (OptReplay.join certDb 47173 47174 47175 r47173 r47174)))) (OptReplay.join certDb 47175 47181 47187 (OptReplay.join certDb 47175 47178 47181 (OptReplay.join certDb 47175 47176 47178 r47175 (OptReplay.join certDb 47176 47177 47178 r47176 r47177)) (OptReplay.join certDb 47178 47179 47181 r47178 (OptReplay.join certDb 47179 47180 47181 r47179 r47180))) (OptReplay.join certDb 47181 47184 47187 (OptReplay.join certDb 47181 47182 47184 r47181 (OptReplay.join certDb 47182 47183 47184 r47182 r47183)) (OptReplay.join certDb 47184 47185 47187 r47184 (OptReplay.join certDb 47185 47186 47187 r47185 r47186))))))) (OptReplay.join certDb 47187 47232 47277 (OptReplay.join certDb 47187 47209 47232 (OptReplay.join certDb 47187 47198 47209 (OptReplay.join certDb 47187 47192 47198 (OptReplay.join certDb 47187 47189 47192 (OptReplay.join certDb 47187 47188 47189 r47187 r47188) (OptReplay.join certDb 47189 47190 47192 r47189 (OptReplay.join certDb 47190 47191 47192 r47190 r47191))) (OptReplay.join certDb 47192 47195 47198 (OptReplay.join certDb 47192 47193 47195 r47192 (OptReplay.join certDb 47193 47194 47195 r47193 r47194)) (OptReplay.join certDb 47195 47196 47198 r47195 (OptReplay.join certDb 47196 47197 47198 r47196 r47197)))) (OptReplay.join certDb 47198 47203 47209 (OptReplay.join certDb 47198 47200 47203 (OptReplay.join certDb 47198 47199 47200 r47198 r47199) (OptReplay.join certDb 47200 47201 47203 r47200 (OptReplay.join certDb 47201 47202 47203 r47201 r47202))) (OptReplay.join certDb 47203 47206 47209 (OptReplay.join certDb 47203 47204 47206 r47203 (OptReplay.join certDb 47204 47205 47206 r47204 r47205)) (OptReplay.join certDb 47206 47207 47209 r47206 (OptReplay.join certDb 47207 47208 47209 r47207 r47208))))) (OptReplay.join certDb 47209 47220 47232 (OptReplay.join certDb 47209 47214 47220 (OptReplay.join certDb 47209 47211 47214 (OptReplay.join certDb 47209 47210 47211 r47209 r47210) (OptReplay.join certDb 47211 47212 47214 r47211 (OptReplay.join certDb 47212 47213 47214 r47212 r47213))) (OptReplay.join certDb 47214 47217 47220 (OptReplay.join certDb 47214 47215 47217 r47214 (OptReplay.join certDb 47215 47216 47217 r47215 r47216)) (OptReplay.join certDb 47217 47218 47220 r47217 (OptReplay.join certDb 47218 47219 47220 r47218 r47219)))) (OptReplay.join certDb 47220 47226 47232 (OptReplay.join certDb 47220 47223 47226 (OptReplay.join certDb 47220 47221 47223 r47220 (OptReplay.join certDb 47221 47222 47223 r47221 r47222)) (OptReplay.join certDb 47223 47224 47226 r47223 (OptReplay.join certDb 47224 47225 47226 r47224 r47225))) (OptReplay.join certDb 47226 47229 47232 (OptReplay.join certDb 47226 47227 47229 r47226 (OptReplay.join certDb 47227 47228 47229 r47227 r47228)) (OptReplay.join certDb 47229 47230 47232 r47229 (OptReplay.join certDb 47230 47231 47232 r47230 r47231)))))) (OptReplay.join certDb 47232 47254 47277 (OptReplay.join certDb 47232 47243 47254 (OptReplay.join certDb 47232 47237 47243 (OptReplay.join certDb 47232 47234 47237 (OptReplay.join certDb 47232 47233 47234 r47232 r47233) (OptReplay.join certDb 47234 47235 47237 r47234 (OptReplay.join certDb 47235 47236 47237 r47235 r47236))) (OptReplay.join certDb 47237 47240 47243 (OptReplay.join certDb 47237 47238 47240 r47237 (OptReplay.join certDb 47238 47239 47240 r47238 r47239)) (OptReplay.join certDb 47240 47241 47243 r47240 (OptReplay.join certDb 47241 47242 47243 r47241 r47242)))) (OptReplay.join certDb 47243 47248 47254 (OptReplay.join certDb 47243 47245 47248 (OptReplay.join certDb 47243 47244 47245 r47243 r47244) (OptReplay.join certDb 47245 47246 47248 r47245 (OptReplay.join certDb 47246 47247 47248 r47246 r47247))) (OptReplay.join certDb 47248 47251 47254 (OptReplay.join certDb 47248 47249 47251 r47248 (OptReplay.join certDb 47249 47250 47251 r47249 r47250)) (OptReplay.join certDb 47251 47252 47254 r47251 (OptReplay.join certDb 47252 47253 47254 r47252 r47253))))) (OptReplay.join certDb 47254 47265 47277 (OptReplay.join certDb 47254 47259 47265 (OptReplay.join certDb 47254 47256 47259 (OptReplay.join certDb 47254 47255 47256 r47254 r47255) (OptReplay.join certDb 47256 47257 47259 r47256 (OptReplay.join certDb 47257 47258 47259 r47257 r47258))) (OptReplay.join certDb 47259 47262 47265 (OptReplay.join certDb 47259 47260 47262 r47259 (OptReplay.join certDb 47260 47261 47262 r47260 r47261)) (OptReplay.join certDb 47262 47263 47265 r47262 (OptReplay.join certDb 47263 47264 47265 r47263 r47264)))) (OptReplay.join certDb 47265 47271 47277 (OptReplay.join certDb 47265 47268 47271 (OptReplay.join certDb 47265 47266 47268 r47265 (OptReplay.join certDb 47266 47267 47268 r47266 r47267)) (OptReplay.join certDb 47268 47269 47271 r47268 (OptReplay.join certDb 47269 47270 47271 r47269 r47270))) (OptReplay.join certDb 47271 47274 47277 (OptReplay.join certDb 47271 47272 47274 r47271 (OptReplay.join certDb 47272 47273 47274 r47272 r47273)) (OptReplay.join certDb 47274 47275 47277 r47274 (OptReplay.join certDb 47275 47276 47277 r47275 r47276))))))))))) (OptReplay.join certDb 47277 47997 48717 (OptReplay.join certDb 47277 47637 47997 (OptReplay.join certDb 47277 47457 47637 (OptReplay.join certDb 47277 47367 47457 (OptReplay.join certDb 47277 47322 47367 (OptReplay.join certDb 47277 47299 47322 (OptReplay.join certDb 47277 47288 47299 (OptReplay.join certDb 47277 47282 47288 (OptReplay.join certDb 47277 47279 47282 (OptReplay.join certDb 47277 47278 47279 r47277 r47278) (OptReplay.join certDb 47279 47280 47282 r47279 (OptReplay.join certDb 47280 47281 47282 r47280 r47281))) (OptReplay.join certDb 47282 47285 47288 (OptReplay.join certDb 47282 47283 47285 r47282 (OptReplay.join certDb 47283 47284 47285 r47283 r47284)) (OptReplay.join certDb 47285 47286 47288 r47285 (OptReplay.join certDb 47286 47287 47288 r47286 r47287)))) (OptReplay.join certDb 47288 47293 47299 (OptReplay.join certDb 47288 47290 47293 (OptReplay.join certDb 47288 47289 47290 r47288 r47289) (OptReplay.join certDb 47290 47291 47293 r47290 (OptReplay.join certDb 47291 47292 47293 r47291 r47292))) (OptReplay.join certDb 47293 47296 47299 (OptReplay.join certDb 47293 47294 47296 r47293 (OptReplay.join certDb 47294 47295 47296 r47294 r47295)) (OptReplay.join certDb 47296 47297 47299 r47296 (OptReplay.join certDb 47297 47298 47299 r47297 r47298))))) (OptReplay.join certDb 47299 47310 47322 (OptReplay.join certDb 47299 47304 47310 (OptReplay.join certDb 47299 47301 47304 (OptReplay.join certDb 47299 47300 47301 r47299 r47300) (OptReplay.join certDb 47301 47302 47304 r47301 (OptReplay.join certDb 47302 47303 47304 r47302 r47303))) (OptReplay.join certDb 47304 47307 47310 (OptReplay.join certDb 47304 47305 47307 r47304 (OptReplay.join certDb 47305 47306 47307 r47305 r47306)) (OptReplay.join certDb 47307 47308 47310 r47307 (OptReplay.join certDb 47308 47309 47310 r47308 r47309)))) (OptReplay.join certDb 47310 47316 47322 (OptReplay.join certDb 47310 47313 47316 (OptReplay.join certDb 47310 47311 47313 r47310 (OptReplay.join certDb 47311 47312 47313 r47311 r47312)) (OptReplay.join certDb 47313 47314 47316 r47313 (OptReplay.join certDb 47314 47315 47316 r47314 r47315))) (OptReplay.join certDb 47316 47319 47322 (OptReplay.join certDb 47316 47317 47319 r47316 (OptReplay.join certDb 47317 47318 47319 r47317 r47318)) (OptReplay.join certDb 47319 47320 47322 r47319 (OptReplay.join certDb 47320 47321 47322 r47320 r47321)))))) (OptReplay.join certDb 47322 47344 47367 (OptReplay.join certDb 47322 47333 47344 (OptReplay.join certDb 47322 47327 47333 (OptReplay.join certDb 47322 47324 47327 (OptReplay.join certDb 47322 47323 47324 r47322 r47323) (OptReplay.join certDb 47324 47325 47327 r47324 (OptReplay.join certDb 47325 47326 47327 r47325 r47326))) (OptReplay.join certDb 47327 47330 47333 (OptReplay.join certDb 47327 47328 47330 r47327 (OptReplay.join certDb 47328 47329 47330 r47328 r47329)) (OptReplay.join certDb 47330 47331 47333 r47330 (OptReplay.join certDb 47331 47332 47333 r47331 r47332)))) (OptReplay.join certDb 47333 47338 47344 (OptReplay.join certDb 47333 47335 47338 (OptReplay.join certDb 47333 47334 47335 r47333 r47334) (OptReplay.join certDb 47335 47336 47338 r47335 (OptReplay.join certDb 47336 47337 47338 r47336 r47337))) (OptReplay.join certDb 47338 47341 47344 (OptReplay.join certDb 47338 47339 47341 r47338 (OptReplay.join certDb 47339 47340 47341 r47339 r47340)) (OptReplay.join certDb 47341 47342 47344 r47341 (OptReplay.join certDb 47342 47343 47344 r47342 r47343))))) (OptReplay.join certDb 47344 47355 47367 (OptReplay.join certDb 47344 47349 47355 (OptReplay.join certDb 47344 47346 47349 (OptReplay.join certDb 47344 47345 47346 r47344 r47345) (OptReplay.join certDb 47346 47347 47349 r47346 (OptReplay.join certDb 47347 47348 47349 r47347 r47348))) (OptReplay.join certDb 47349 47352 47355 (OptReplay.join certDb 47349 47350 47352 r47349 (OptReplay.join certDb 47350 47351 47352 r47350 r47351)) (OptReplay.join certDb 47352 47353 47355 r47352 (OptReplay.join certDb 47353 47354 47355 r47353 r47354)))) (OptReplay.join certDb 47355 47361 47367 (OptReplay.join certDb 47355 47358 47361 (OptReplay.join certDb 47355 47356 47358 r47355 (OptReplay.join certDb 47356 47357 47358 r47356 r47357)) (OptReplay.join certDb 47358 47359 47361 r47358 (OptReplay.join certDb 47359 47360 47361 r47359 r47360))) (OptReplay.join certDb 47361 47364 47367 (OptReplay.join certDb 47361 47362 47364 r47361 (OptReplay.join certDb 47362 47363 47364 r47362 r47363)) (OptReplay.join certDb 47364 47365 47367 r47364 (OptReplay.join certDb 47365 47366 47367 r47365 r47366))))))) (OptReplay.join certDb 47367 47412 47457 (OptReplay.join certDb 47367 47389 47412 (OptReplay.join certDb 47367 47378 47389 (OptReplay.join certDb 47367 47372 47378 (OptReplay.join certDb 47367 47369 47372 (OptReplay.join certDb 47367 47368 47369 r47367 r47368) (OptReplay.join certDb 47369 47370 47372 r47369 (OptReplay.join certDb 47370 47371 47372 r47370 r47371))) (OptReplay.join certDb 47372 47375 47378 (OptReplay.join certDb 47372 47373 47375 r47372 (OptReplay.join certDb 47373 47374 47375 r47373 r47374)) (OptReplay.join certDb 47375 47376 47378 r47375 (OptReplay.join certDb 47376 47377 47378 r47376 r47377)))) (OptReplay.join certDb 47378 47383 47389 (OptReplay.join certDb 47378 47380 47383 (OptReplay.join certDb 47378 47379 47380 r47378 r47379) (OptReplay.join certDb 47380 47381 47383 r47380 (OptReplay.join certDb 47381 47382 47383 r47381 r47382))) (OptReplay.join certDb 47383 47386 47389 (OptReplay.join certDb 47383 47384 47386 r47383 (OptReplay.join certDb 47384 47385 47386 r47384 r47385)) (OptReplay.join certDb 47386 47387 47389 r47386 (OptReplay.join certDb 47387 47388 47389 r47387 r47388))))) (OptReplay.join certDb 47389 47400 47412 (OptReplay.join certDb 47389 47394 47400 (OptReplay.join certDb 47389 47391 47394 (OptReplay.join certDb 47389 47390 47391 r47389 r47390) (OptReplay.join certDb 47391 47392 47394 r47391 (OptReplay.join certDb 47392 47393 47394 r47392 r47393))) (OptReplay.join certDb 47394 47397 47400 (OptReplay.join certDb 47394 47395 47397 r47394 (OptReplay.join certDb 47395 47396 47397 r47395 r47396)) (OptReplay.join certDb 47397 47398 47400 r47397 (OptReplay.join certDb 47398 47399 47400 r47398 r47399)))) (OptReplay.join certDb 47400 47406 47412 (OptReplay.join certDb 47400 47403 47406 (OptReplay.join certDb 47400 47401 47403 r47400 (OptReplay.join certDb 47401 47402 47403 r47401 r47402)) (OptReplay.join certDb 47403 47404 47406 r47403 (OptReplay.join certDb 47404 47405 47406 r47404 r47405))) (OptReplay.join certDb 47406 47409 47412 (OptReplay.join certDb 47406 47407 47409 r47406 (OptReplay.join certDb 47407 47408 47409 r47407 r47408)) (OptReplay.join certDb 47409 47410 47412 r47409 (OptReplay.join certDb 47410 47411 47412 r47410 r47411)))))) (OptReplay.join certDb 47412 47434 47457 (OptReplay.join certDb 47412 47423 47434 (OptReplay.join certDb 47412 47417 47423 (OptReplay.join certDb 47412 47414 47417 (OptReplay.join certDb 47412 47413 47414 r47412 r47413) (OptReplay.join certDb 47414 47415 47417 r47414 (OptReplay.join certDb 47415 47416 47417 r47415 r47416))) (OptReplay.join certDb 47417 47420 47423 (OptReplay.join certDb 47417 47418 47420 r47417 (OptReplay.join certDb 47418 47419 47420 r47418 r47419)) (OptReplay.join certDb 47420 47421 47423 r47420 (OptReplay.join certDb 47421 47422 47423 r47421 r47422)))) (OptReplay.join certDb 47423 47428 47434 (OptReplay.join certDb 47423 47425 47428 (OptReplay.join certDb 47423 47424 47425 r47423 r47424) (OptReplay.join certDb 47425 47426 47428 r47425 (OptReplay.join certDb 47426 47427 47428 r47426 r47427))) (OptReplay.join certDb 47428 47431 47434 (OptReplay.join certDb 47428 47429 47431 r47428 (OptReplay.join certDb 47429 47430 47431 r47429 r47430)) (OptReplay.join certDb 47431 47432 47434 r47431 (OptReplay.join certDb 47432 47433 47434 r47432 r47433))))) (OptReplay.join certDb 47434 47445 47457 (OptReplay.join certDb 47434 47439 47445 (OptReplay.join certDb 47434 47436 47439 (OptReplay.join certDb 47434 47435 47436 r47434 r47435) (OptReplay.join certDb 47436 47437 47439 r47436 (OptReplay.join certDb 47437 47438 47439 r47437 r47438))) (OptReplay.join certDb 47439 47442 47445 (OptReplay.join certDb 47439 47440 47442 r47439 (OptReplay.join certDb 47440 47441 47442 r47440 r47441)) (OptReplay.join certDb 47442 47443 47445 r47442 (OptReplay.join certDb 47443 47444 47445 r47443 r47444)))) (OptReplay.join certDb 47445 47451 47457 (OptReplay.join certDb 47445 47448 47451 (OptReplay.join certDb 47445 47446 47448 r47445 (OptReplay.join certDb 47446 47447 47448 r47446 r47447)) (OptReplay.join certDb 47448 47449 47451 r47448 (OptReplay.join certDb 47449 47450 47451 r47449 r47450))) (OptReplay.join certDb 47451 47454 47457 (OptReplay.join certDb 47451 47452 47454 r47451 (OptReplay.join certDb 47452 47453 47454 r47452 r47453)) (OptReplay.join certDb 47454 47455 47457 r47454 (OptReplay.join certDb 47455 47456 47457 r47455 r47456)))))))) (OptReplay.join certDb 47457 47547 47637 (OptReplay.join certDb 47457 47502 47547 (OptReplay.join certDb 47457 47479 47502 (OptReplay.join certDb 47457 47468 47479 (OptReplay.join certDb 47457 47462 47468 (OptReplay.join certDb 47457 47459 47462 (OptReplay.join certDb 47457 47458 47459 r47457 r47458) (OptReplay.join certDb 47459 47460 47462 r47459 (OptReplay.join certDb 47460 47461 47462 r47460 r47461))) (OptReplay.join certDb 47462 47465 47468 (OptReplay.join certDb 47462 47463 47465 r47462 (OptReplay.join certDb 47463 47464 47465 r47463 r47464)) (OptReplay.join certDb 47465 47466 47468 r47465 (OptReplay.join certDb 47466 47467 47468 r47466 r47467)))) (OptReplay.join certDb 47468 47473 47479 (OptReplay.join certDb 47468 47470 47473 (OptReplay.join certDb 47468 47469 47470 r47468 r47469) (OptReplay.join certDb 47470 47471 47473 r47470 (OptReplay.join certDb 47471 47472 47473 r47471 r47472))) (OptReplay.join certDb 47473 47476 47479 (OptReplay.join certDb 47473 47474 47476 r47473 (OptReplay.join certDb 47474 47475 47476 r47474 r47475)) (OptReplay.join certDb 47476 47477 47479 r47476 (OptReplay.join certDb 47477 47478 47479 r47477 r47478))))) (OptReplay.join certDb 47479 47490 47502 (OptReplay.join certDb 47479 47484 47490 (OptReplay.join certDb 47479 47481 47484 (OptReplay.join certDb 47479 47480 47481 r47479 r47480) (OptReplay.join certDb 47481 47482 47484 r47481 (OptReplay.join certDb 47482 47483 47484 r47482 r47483))) (OptReplay.join certDb 47484 47487 47490 (OptReplay.join certDb 47484 47485 47487 r47484 (OptReplay.join certDb 47485 47486 47487 r47485 r47486)) (OptReplay.join certDb 47487 47488 47490 r47487 (OptReplay.join certDb 47488 47489 47490 r47488 r47489)))) (OptReplay.join certDb 47490 47496 47502 (OptReplay.join certDb 47490 47493 47496 (OptReplay.join certDb 47490 47491 47493 r47490 (OptReplay.join certDb 47491 47492 47493 r47491 r47492)) (OptReplay.join certDb 47493 47494 47496 r47493 (OptReplay.join certDb 47494 47495 47496 r47494 r47495))) (OptReplay.join certDb 47496 47499 47502 (OptReplay.join certDb 47496 47497 47499 r47496 (OptReplay.join certDb 47497 47498 47499 r47497 r47498)) (OptReplay.join certDb 47499 47500 47502 r47499 (OptReplay.join certDb 47500 47501 47502 r47500 r47501)))))) (OptReplay.join certDb 47502 47524 47547 (OptReplay.join certDb 47502 47513 47524 (OptReplay.join certDb 47502 47507 47513 (OptReplay.join certDb 47502 47504 47507 (OptReplay.join certDb 47502 47503 47504 r47502 r47503) (OptReplay.join certDb 47504 47505 47507 r47504 (OptReplay.join certDb 47505 47506 47507 r47505 r47506))) (OptReplay.join certDb 47507 47510 47513 (OptReplay.join certDb 47507 47508 47510 r47507 (OptReplay.join certDb 47508 47509 47510 r47508 r47509)) (OptReplay.join certDb 47510 47511 47513 r47510 (OptReplay.join certDb 47511 47512 47513 r47511 r47512)))) (OptReplay.join certDb 47513 47518 47524 (OptReplay.join certDb 47513 47515 47518 (OptReplay.join certDb 47513 47514 47515 r47513 r47514) (OptReplay.join certDb 47515 47516 47518 r47515 (OptReplay.join certDb 47516 47517 47518 r47516 r47517))) (OptReplay.join certDb 47518 47521 47524 (OptReplay.join certDb 47518 47519 47521 r47518 (OptReplay.join certDb 47519 47520 47521 r47519 r47520)) (OptReplay.join certDb 47521 47522 47524 r47521 (OptReplay.join certDb 47522 47523 47524 r47522 r47523))))) (OptReplay.join certDb 47524 47535 47547 (OptReplay.join certDb 47524 47529 47535 (OptReplay.join certDb 47524 47526 47529 (OptReplay.join certDb 47524 47525 47526 r47524 r47525) (OptReplay.join certDb 47526 47527 47529 r47526 (OptReplay.join certDb 47527 47528 47529 r47527 r47528))) (OptReplay.join certDb 47529 47532 47535 (OptReplay.join certDb 47529 47530 47532 r47529 (OptReplay.join certDb 47530 47531 47532 r47530 r47531)) (OptReplay.join certDb 47532 47533 47535 r47532 (OptReplay.join certDb 47533 47534 47535 r47533 r47534)))) (OptReplay.join certDb 47535 47541 47547 (OptReplay.join certDb 47535 47538 47541 (OptReplay.join certDb 47535 47536 47538 r47535 (OptReplay.join certDb 47536 47537 47538 r47536 r47537)) (OptReplay.join certDb 47538 47539 47541 r47538 (OptReplay.join certDb 47539 47540 47541 r47539 r47540))) (OptReplay.join certDb 47541 47544 47547 (OptReplay.join certDb 47541 47542 47544 r47541 (OptReplay.join certDb 47542 47543 47544 r47542 r47543)) (OptReplay.join certDb 47544 47545 47547 r47544 (OptReplay.join certDb 47545 47546 47547 r47545 r47546))))))) (OptReplay.join certDb 47547 47592 47637 (OptReplay.join certDb 47547 47569 47592 (OptReplay.join certDb 47547 47558 47569 (OptReplay.join certDb 47547 47552 47558 (OptReplay.join certDb 47547 47549 47552 (OptReplay.join certDb 47547 47548 47549 r47547 r47548) (OptReplay.join certDb 47549 47550 47552 r47549 (OptReplay.join certDb 47550 47551 47552 r47550 r47551))) (OptReplay.join certDb 47552 47555 47558 (OptReplay.join certDb 47552 47553 47555 r47552 (OptReplay.join certDb 47553 47554 47555 r47553 r47554)) (OptReplay.join certDb 47555 47556 47558 r47555 (OptReplay.join certDb 47556 47557 47558 r47556 r47557)))) (OptReplay.join certDb 47558 47563 47569 (OptReplay.join certDb 47558 47560 47563 (OptReplay.join certDb 47558 47559 47560 r47558 r47559) (OptReplay.join certDb 47560 47561 47563 r47560 (OptReplay.join certDb 47561 47562 47563 r47561 r47562))) (OptReplay.join certDb 47563 47566 47569 (OptReplay.join certDb 47563 47564 47566 r47563 (OptReplay.join certDb 47564 47565 47566 r47564 r47565)) (OptReplay.join certDb 47566 47567 47569 r47566 (OptReplay.join certDb 47567 47568 47569 r47567 r47568))))) (OptReplay.join certDb 47569 47580 47592 (OptReplay.join certDb 47569 47574 47580 (OptReplay.join certDb 47569 47571 47574 (OptReplay.join certDb 47569 47570 47571 r47569 r47570) (OptReplay.join certDb 47571 47572 47574 r47571 (OptReplay.join certDb 47572 47573 47574 r47572 r47573))) (OptReplay.join certDb 47574 47577 47580 (OptReplay.join certDb 47574 47575 47577 r47574 (OptReplay.join certDb 47575 47576 47577 r47575 r47576)) (OptReplay.join certDb 47577 47578 47580 r47577 (OptReplay.join certDb 47578 47579 47580 r47578 r47579)))) (OptReplay.join certDb 47580 47586 47592 (OptReplay.join certDb 47580 47583 47586 (OptReplay.join certDb 47580 47581 47583 r47580 (OptReplay.join certDb 47581 47582 47583 r47581 r47582)) (OptReplay.join certDb 47583 47584 47586 r47583 (OptReplay.join certDb 47584 47585 47586 r47584 r47585))) (OptReplay.join certDb 47586 47589 47592 (OptReplay.join certDb 47586 47587 47589 r47586 (OptReplay.join certDb 47587 47588 47589 r47587 r47588)) (OptReplay.join certDb 47589 47590 47592 r47589 (OptReplay.join certDb 47590 47591 47592 r47590 r47591)))))) (OptReplay.join certDb 47592 47614 47637 (OptReplay.join certDb 47592 47603 47614 (OptReplay.join certDb 47592 47597 47603 (OptReplay.join certDb 47592 47594 47597 (OptReplay.join certDb 47592 47593 47594 r47592 r47593) (OptReplay.join certDb 47594 47595 47597 r47594 (OptReplay.join certDb 47595 47596 47597 r47595 r47596))) (OptReplay.join certDb 47597 47600 47603 (OptReplay.join certDb 47597 47598 47600 r47597 (OptReplay.join certDb 47598 47599 47600 r47598 r47599)) (OptReplay.join certDb 47600 47601 47603 r47600 (OptReplay.join certDb 47601 47602 47603 r47601 r47602)))) (OptReplay.join certDb 47603 47608 47614 (OptReplay.join certDb 47603 47605 47608 (OptReplay.join certDb 47603 47604 47605 r47603 r47604) (OptReplay.join certDb 47605 47606 47608 r47605 (OptReplay.join certDb 47606 47607 47608 r47606 r47607))) (OptReplay.join certDb 47608 47611 47614 (OptReplay.join certDb 47608 47609 47611 r47608 (OptReplay.join certDb 47609 47610 47611 r47609 r47610)) (OptReplay.join certDb 47611 47612 47614 r47611 (OptReplay.join certDb 47612 47613 47614 r47612 r47613))))) (OptReplay.join certDb 47614 47625 47637 (OptReplay.join certDb 47614 47619 47625 (OptReplay.join certDb 47614 47616 47619 (OptReplay.join certDb 47614 47615 47616 r47614 r47615) (OptReplay.join certDb 47616 47617 47619 r47616 (OptReplay.join certDb 47617 47618 47619 r47617 r47618))) (OptReplay.join certDb 47619 47622 47625 (OptReplay.join certDb 47619 47620 47622 r47619 (OptReplay.join certDb 47620 47621 47622 r47620 r47621)) (OptReplay.join certDb 47622 47623 47625 r47622 (OptReplay.join certDb 47623 47624 47625 r47623 r47624)))) (OptReplay.join certDb 47625 47631 47637 (OptReplay.join certDb 47625 47628 47631 (OptReplay.join certDb 47625 47626 47628 r47625 (OptReplay.join certDb 47626 47627 47628 r47626 r47627)) (OptReplay.join certDb 47628 47629 47631 r47628 (OptReplay.join certDb 47629 47630 47631 r47629 r47630))) (OptReplay.join certDb 47631 47634 47637 (OptReplay.join certDb 47631 47632 47634 r47631 (OptReplay.join certDb 47632 47633 47634 r47632 r47633)) (OptReplay.join certDb 47634 47635 47637 r47634 (OptReplay.join certDb 47635 47636 47637 r47635 r47636))))))))) (OptReplay.join certDb 47637 47817 47997 (OptReplay.join certDb 47637 47727 47817 (OptReplay.join certDb 47637 47682 47727 (OptReplay.join certDb 47637 47659 47682 (OptReplay.join certDb 47637 47648 47659 (OptReplay.join certDb 47637 47642 47648 (OptReplay.join certDb 47637 47639 47642 (OptReplay.join certDb 47637 47638 47639 r47637 r47638) (OptReplay.join certDb 47639 47640 47642 r47639 (OptReplay.join certDb 47640 47641 47642 r47640 r47641))) (OptReplay.join certDb 47642 47645 47648 (OptReplay.join certDb 47642 47643 47645 r47642 (OptReplay.join certDb 47643 47644 47645 r47643 r47644)) (OptReplay.join certDb 47645 47646 47648 r47645 (OptReplay.join certDb 47646 47647 47648 r47646 r47647)))) (OptReplay.join certDb 47648 47653 47659 (OptReplay.join certDb 47648 47650 47653 (OptReplay.join certDb 47648 47649 47650 r47648 r47649) (OptReplay.join certDb 47650 47651 47653 r47650 (OptReplay.join certDb 47651 47652 47653 r47651 r47652))) (OptReplay.join certDb 47653 47656 47659 (OptReplay.join certDb 47653 47654 47656 r47653 (OptReplay.join certDb 47654 47655 47656 r47654 r47655)) (OptReplay.join certDb 47656 47657 47659 r47656 (OptReplay.join certDb 47657 47658 47659 r47657 r47658))))) (OptReplay.join certDb 47659 47670 47682 (OptReplay.join certDb 47659 47664 47670 (OptReplay.join certDb 47659 47661 47664 (OptReplay.join certDb 47659 47660 47661 r47659 r47660) (OptReplay.join certDb 47661 47662 47664 r47661 (OptReplay.join certDb 47662 47663 47664 r47662 r47663))) (OptReplay.join certDb 47664 47667 47670 (OptReplay.join certDb 47664 47665 47667 r47664 (OptReplay.join certDb 47665 47666 47667 r47665 r47666)) (OptReplay.join certDb 47667 47668 47670 r47667 (OptReplay.join certDb 47668 47669 47670 r47668 r47669)))) (OptReplay.join certDb 47670 47676 47682 (OptReplay.join certDb 47670 47673 47676 (OptReplay.join certDb 47670 47671 47673 r47670 (OptReplay.join certDb 47671 47672 47673 r47671 r47672)) (OptReplay.join certDb 47673 47674 47676 r47673 (OptReplay.join certDb 47674 47675 47676 r47674 r47675))) (OptReplay.join certDb 47676 47679 47682 (OptReplay.join certDb 47676 47677 47679 r47676 (OptReplay.join certDb 47677 47678 47679 r47677 r47678)) (OptReplay.join certDb 47679 47680 47682 r47679 (OptReplay.join certDb 47680 47681 47682 r47680 r47681)))))) (OptReplay.join certDb 47682 47704 47727 (OptReplay.join certDb 47682 47693 47704 (OptReplay.join certDb 47682 47687 47693 (OptReplay.join certDb 47682 47684 47687 (OptReplay.join certDb 47682 47683 47684 r47682 r47683) (OptReplay.join certDb 47684 47685 47687 r47684 (OptReplay.join certDb 47685 47686 47687 r47685 r47686))) (OptReplay.join certDb 47687 47690 47693 (OptReplay.join certDb 47687 47688 47690 r47687 (OptReplay.join certDb 47688 47689 47690 r47688 r47689)) (OptReplay.join certDb 47690 47691 47693 r47690 (OptReplay.join certDb 47691 47692 47693 r47691 r47692)))) (OptReplay.join certDb 47693 47698 47704 (OptReplay.join certDb 47693 47695 47698 (OptReplay.join certDb 47693 47694 47695 r47693 r47694) (OptReplay.join certDb 47695 47696 47698 r47695 (OptReplay.join certDb 47696 47697 47698 r47696 r47697))) (OptReplay.join certDb 47698 47701 47704 (OptReplay.join certDb 47698 47699 47701 r47698 (OptReplay.join certDb 47699 47700 47701 r47699 r47700)) (OptReplay.join certDb 47701 47702 47704 r47701 (OptReplay.join certDb 47702 47703 47704 r47702 r47703))))) (OptReplay.join certDb 47704 47715 47727 (OptReplay.join certDb 47704 47709 47715 (OptReplay.join certDb 47704 47706 47709 (OptReplay.join certDb 47704 47705 47706 r47704 r47705) (OptReplay.join certDb 47706 47707 47709 r47706 (OptReplay.join certDb 47707 47708 47709 r47707 r47708))) (OptReplay.join certDb 47709 47712 47715 (OptReplay.join certDb 47709 47710 47712 r47709 (OptReplay.join certDb 47710 47711 47712 r47710 r47711)) (OptReplay.join certDb 47712 47713 47715 r47712 (OptReplay.join certDb 47713 47714 47715 r47713 r47714)))) (OptReplay.join certDb 47715 47721 47727 (OptReplay.join certDb 47715 47718 47721 (OptReplay.join certDb 47715 47716 47718 r47715 (OptReplay.join certDb 47716 47717 47718 r47716 r47717)) (OptReplay.join certDb 47718 47719 47721 r47718 (OptReplay.join certDb 47719 47720 47721 r47719 r47720))) (OptReplay.join certDb 47721 47724 47727 (OptReplay.join certDb 47721 47722 47724 r47721 (OptReplay.join certDb 47722 47723 47724 r47722 r47723)) (OptReplay.join certDb 47724 47725 47727 r47724 (OptReplay.join certDb 47725 47726 47727 r47725 r47726))))))) (OptReplay.join certDb 47727 47772 47817 (OptReplay.join certDb 47727 47749 47772 (OptReplay.join certDb 47727 47738 47749 (OptReplay.join certDb 47727 47732 47738 (OptReplay.join certDb 47727 47729 47732 (OptReplay.join certDb 47727 47728 47729 r47727 r47728) (OptReplay.join certDb 47729 47730 47732 r47729 (OptReplay.join certDb 47730 47731 47732 r47730 r47731))) (OptReplay.join certDb 47732 47735 47738 (OptReplay.join certDb 47732 47733 47735 r47732 (OptReplay.join certDb 47733 47734 47735 r47733 r47734)) (OptReplay.join certDb 47735 47736 47738 r47735 (OptReplay.join certDb 47736 47737 47738 r47736 r47737)))) (OptReplay.join certDb 47738 47743 47749 (OptReplay.join certDb 47738 47740 47743 (OptReplay.join certDb 47738 47739 47740 r47738 r47739) (OptReplay.join certDb 47740 47741 47743 r47740 (OptReplay.join certDb 47741 47742 47743 r47741 r47742))) (OptReplay.join certDb 47743 47746 47749 (OptReplay.join certDb 47743 47744 47746 r47743 (OptReplay.join certDb 47744 47745 47746 r47744 r47745)) (OptReplay.join certDb 47746 47747 47749 r47746 (OptReplay.join certDb 47747 47748 47749 r47747 r47748))))) (OptReplay.join certDb 47749 47760 47772 (OptReplay.join certDb 47749 47754 47760 (OptReplay.join certDb 47749 47751 47754 (OptReplay.join certDb 47749 47750 47751 r47749 r47750) (OptReplay.join certDb 47751 47752 47754 r47751 (OptReplay.join certDb 47752 47753 47754 r47752 r47753))) (OptReplay.join certDb 47754 47757 47760 (OptReplay.join certDb 47754 47755 47757 r47754 (OptReplay.join certDb 47755 47756 47757 r47755 r47756)) (OptReplay.join certDb 47757 47758 47760 r47757 (OptReplay.join certDb 47758 47759 47760 r47758 r47759)))) (OptReplay.join certDb 47760 47766 47772 (OptReplay.join certDb 47760 47763 47766 (OptReplay.join certDb 47760 47761 47763 r47760 (OptReplay.join certDb 47761 47762 47763 r47761 r47762)) (OptReplay.join certDb 47763 47764 47766 r47763 (OptReplay.join certDb 47764 47765 47766 r47764 r47765))) (OptReplay.join certDb 47766 47769 47772 (OptReplay.join certDb 47766 47767 47769 r47766 (OptReplay.join certDb 47767 47768 47769 r47767 r47768)) (OptReplay.join certDb 47769 47770 47772 r47769 (OptReplay.join certDb 47770 47771 47772 r47770 r47771)))))) (OptReplay.join certDb 47772 47794 47817 (OptReplay.join certDb 47772 47783 47794 (OptReplay.join certDb 47772 47777 47783 (OptReplay.join certDb 47772 47774 47777 (OptReplay.join certDb 47772 47773 47774 r47772 r47773) (OptReplay.join certDb 47774 47775 47777 r47774 (OptReplay.join certDb 47775 47776 47777 r47775 r47776))) (OptReplay.join certDb 47777 47780 47783 (OptReplay.join certDb 47777 47778 47780 r47777 (OptReplay.join certDb 47778 47779 47780 r47778 r47779)) (OptReplay.join certDb 47780 47781 47783 r47780 (OptReplay.join certDb 47781 47782 47783 r47781 r47782)))) (OptReplay.join certDb 47783 47788 47794 (OptReplay.join certDb 47783 47785 47788 (OptReplay.join certDb 47783 47784 47785 r47783 r47784) (OptReplay.join certDb 47785 47786 47788 r47785 (OptReplay.join certDb 47786 47787 47788 r47786 r47787))) (OptReplay.join certDb 47788 47791 47794 (OptReplay.join certDb 47788 47789 47791 r47788 (OptReplay.join certDb 47789 47790 47791 r47789 r47790)) (OptReplay.join certDb 47791 47792 47794 r47791 (OptReplay.join certDb 47792 47793 47794 r47792 r47793))))) (OptReplay.join certDb 47794 47805 47817 (OptReplay.join certDb 47794 47799 47805 (OptReplay.join certDb 47794 47796 47799 (OptReplay.join certDb 47794 47795 47796 r47794 r47795) (OptReplay.join certDb 47796 47797 47799 r47796 (OptReplay.join certDb 47797 47798 47799 r47797 r47798))) (OptReplay.join certDb 47799 47802 47805 (OptReplay.join certDb 47799 47800 47802 r47799 (OptReplay.join certDb 47800 47801 47802 r47800 r47801)) (OptReplay.join certDb 47802 47803 47805 r47802 (OptReplay.join certDb 47803 47804 47805 r47803 r47804)))) (OptReplay.join certDb 47805 47811 47817 (OptReplay.join certDb 47805 47808 47811 (OptReplay.join certDb 47805 47806 47808 r47805 (OptReplay.join certDb 47806 47807 47808 r47806 r47807)) (OptReplay.join certDb 47808 47809 47811 r47808 (OptReplay.join certDb 47809 47810 47811 r47809 r47810))) (OptReplay.join certDb 47811 47814 47817 (OptReplay.join certDb 47811 47812 47814 r47811 (OptReplay.join certDb 47812 47813 47814 r47812 r47813)) (OptReplay.join certDb 47814 47815 47817 r47814 (OptReplay.join certDb 47815 47816 47817 r47815 r47816)))))))) (OptReplay.join certDb 47817 47907 47997 (OptReplay.join certDb 47817 47862 47907 (OptReplay.join certDb 47817 47839 47862 (OptReplay.join certDb 47817 47828 47839 (OptReplay.join certDb 47817 47822 47828 (OptReplay.join certDb 47817 47819 47822 (OptReplay.join certDb 47817 47818 47819 r47817 r47818) (OptReplay.join certDb 47819 47820 47822 r47819 (OptReplay.join certDb 47820 47821 47822 r47820 r47821))) (OptReplay.join certDb 47822 47825 47828 (OptReplay.join certDb 47822 47823 47825 r47822 (OptReplay.join certDb 47823 47824 47825 r47823 r47824)) (OptReplay.join certDb 47825 47826 47828 r47825 (OptReplay.join certDb 47826 47827 47828 r47826 r47827)))) (OptReplay.join certDb 47828 47833 47839 (OptReplay.join certDb 47828 47830 47833 (OptReplay.join certDb 47828 47829 47830 r47828 r47829) (OptReplay.join certDb 47830 47831 47833 r47830 (OptReplay.join certDb 47831 47832 47833 r47831 r47832))) (OptReplay.join certDb 47833 47836 47839 (OptReplay.join certDb 47833 47834 47836 r47833 (OptReplay.join certDb 47834 47835 47836 r47834 r47835)) (OptReplay.join certDb 47836 47837 47839 r47836 (OptReplay.join certDb 47837 47838 47839 r47837 r47838))))) (OptReplay.join certDb 47839 47850 47862 (OptReplay.join certDb 47839 47844 47850 (OptReplay.join certDb 47839 47841 47844 (OptReplay.join certDb 47839 47840 47841 r47839 r47840) (OptReplay.join certDb 47841 47842 47844 r47841 (OptReplay.join certDb 47842 47843 47844 r47842 r47843))) (OptReplay.join certDb 47844 47847 47850 (OptReplay.join certDb 47844 47845 47847 r47844 (OptReplay.join certDb 47845 47846 47847 r47845 r47846)) (OptReplay.join certDb 47847 47848 47850 r47847 (OptReplay.join certDb 47848 47849 47850 r47848 r47849)))) (OptReplay.join certDb 47850 47856 47862 (OptReplay.join certDb 47850 47853 47856 (OptReplay.join certDb 47850 47851 47853 r47850 (OptReplay.join certDb 47851 47852 47853 r47851 r47852)) (OptReplay.join certDb 47853 47854 47856 r47853 (OptReplay.join certDb 47854 47855 47856 r47854 r47855))) (OptReplay.join certDb 47856 47859 47862 (OptReplay.join certDb 47856 47857 47859 r47856 (OptReplay.join certDb 47857 47858 47859 r47857 r47858)) (OptReplay.join certDb 47859 47860 47862 r47859 (OptReplay.join certDb 47860 47861 47862 r47860 r47861)))))) (OptReplay.join certDb 47862 47884 47907 (OptReplay.join certDb 47862 47873 47884 (OptReplay.join certDb 47862 47867 47873 (OptReplay.join certDb 47862 47864 47867 (OptReplay.join certDb 47862 47863 47864 r47862 r47863) (OptReplay.join certDb 47864 47865 47867 r47864 (OptReplay.join certDb 47865 47866 47867 r47865 r47866))) (OptReplay.join certDb 47867 47870 47873 (OptReplay.join certDb 47867 47868 47870 r47867 (OptReplay.join certDb 47868 47869 47870 r47868 r47869)) (OptReplay.join certDb 47870 47871 47873 r47870 (OptReplay.join certDb 47871 47872 47873 r47871 r47872)))) (OptReplay.join certDb 47873 47878 47884 (OptReplay.join certDb 47873 47875 47878 (OptReplay.join certDb 47873 47874 47875 r47873 r47874) (OptReplay.join certDb 47875 47876 47878 r47875 (OptReplay.join certDb 47876 47877 47878 r47876 r47877))) (OptReplay.join certDb 47878 47881 47884 (OptReplay.join certDb 47878 47879 47881 r47878 (OptReplay.join certDb 47879 47880 47881 r47879 r47880)) (OptReplay.join certDb 47881 47882 47884 r47881 (OptReplay.join certDb 47882 47883 47884 r47882 r47883))))) (OptReplay.join certDb 47884 47895 47907 (OptReplay.join certDb 47884 47889 47895 (OptReplay.join certDb 47884 47886 47889 (OptReplay.join certDb 47884 47885 47886 r47884 r47885) (OptReplay.join certDb 47886 47887 47889 r47886 (OptReplay.join certDb 47887 47888 47889 r47887 r47888))) (OptReplay.join certDb 47889 47892 47895 (OptReplay.join certDb 47889 47890 47892 r47889 (OptReplay.join certDb 47890 47891 47892 r47890 r47891)) (OptReplay.join certDb 47892 47893 47895 r47892 (OptReplay.join certDb 47893 47894 47895 r47893 r47894)))) (OptReplay.join certDb 47895 47901 47907 (OptReplay.join certDb 47895 47898 47901 (OptReplay.join certDb 47895 47896 47898 r47895 (OptReplay.join certDb 47896 47897 47898 r47896 r47897)) (OptReplay.join certDb 47898 47899 47901 r47898 (OptReplay.join certDb 47899 47900 47901 r47899 r47900))) (OptReplay.join certDb 47901 47904 47907 (OptReplay.join certDb 47901 47902 47904 r47901 (OptReplay.join certDb 47902 47903 47904 r47902 r47903)) (OptReplay.join certDb 47904 47905 47907 r47904 (OptReplay.join certDb 47905 47906 47907 r47905 r47906))))))) (OptReplay.join certDb 47907 47952 47997 (OptReplay.join certDb 47907 47929 47952 (OptReplay.join certDb 47907 47918 47929 (OptReplay.join certDb 47907 47912 47918 (OptReplay.join certDb 47907 47909 47912 (OptReplay.join certDb 47907 47908 47909 r47907 r47908) (OptReplay.join certDb 47909 47910 47912 r47909 (OptReplay.join certDb 47910 47911 47912 r47910 r47911))) (OptReplay.join certDb 47912 47915 47918 (OptReplay.join certDb 47912 47913 47915 r47912 (OptReplay.join certDb 47913 47914 47915 r47913 r47914)) (OptReplay.join certDb 47915 47916 47918 r47915 (OptReplay.join certDb 47916 47917 47918 r47916 r47917)))) (OptReplay.join certDb 47918 47923 47929 (OptReplay.join certDb 47918 47920 47923 (OptReplay.join certDb 47918 47919 47920 r47918 r47919) (OptReplay.join certDb 47920 47921 47923 r47920 (OptReplay.join certDb 47921 47922 47923 r47921 r47922))) (OptReplay.join certDb 47923 47926 47929 (OptReplay.join certDb 47923 47924 47926 r47923 (OptReplay.join certDb 47924 47925 47926 r47924 r47925)) (OptReplay.join certDb 47926 47927 47929 r47926 (OptReplay.join certDb 47927 47928 47929 r47927 r47928))))) (OptReplay.join certDb 47929 47940 47952 (OptReplay.join certDb 47929 47934 47940 (OptReplay.join certDb 47929 47931 47934 (OptReplay.join certDb 47929 47930 47931 r47929 r47930) (OptReplay.join certDb 47931 47932 47934 r47931 (OptReplay.join certDb 47932 47933 47934 r47932 r47933))) (OptReplay.join certDb 47934 47937 47940 (OptReplay.join certDb 47934 47935 47937 r47934 (OptReplay.join certDb 47935 47936 47937 r47935 r47936)) (OptReplay.join certDb 47937 47938 47940 r47937 (OptReplay.join certDb 47938 47939 47940 r47938 r47939)))) (OptReplay.join certDb 47940 47946 47952 (OptReplay.join certDb 47940 47943 47946 (OptReplay.join certDb 47940 47941 47943 r47940 (OptReplay.join certDb 47941 47942 47943 r47941 r47942)) (OptReplay.join certDb 47943 47944 47946 r47943 (OptReplay.join certDb 47944 47945 47946 r47944 r47945))) (OptReplay.join certDb 47946 47949 47952 (OptReplay.join certDb 47946 47947 47949 r47946 (OptReplay.join certDb 47947 47948 47949 r47947 r47948)) (OptReplay.join certDb 47949 47950 47952 r47949 (OptReplay.join certDb 47950 47951 47952 r47950 r47951)))))) (OptReplay.join certDb 47952 47974 47997 (OptReplay.join certDb 47952 47963 47974 (OptReplay.join certDb 47952 47957 47963 (OptReplay.join certDb 47952 47954 47957 (OptReplay.join certDb 47952 47953 47954 r47952 r47953) (OptReplay.join certDb 47954 47955 47957 r47954 (OptReplay.join certDb 47955 47956 47957 r47955 r47956))) (OptReplay.join certDb 47957 47960 47963 (OptReplay.join certDb 47957 47958 47960 r47957 (OptReplay.join certDb 47958 47959 47960 r47958 r47959)) (OptReplay.join certDb 47960 47961 47963 r47960 (OptReplay.join certDb 47961 47962 47963 r47961 r47962)))) (OptReplay.join certDb 47963 47968 47974 (OptReplay.join certDb 47963 47965 47968 (OptReplay.join certDb 47963 47964 47965 r47963 r47964) (OptReplay.join certDb 47965 47966 47968 r47965 (OptReplay.join certDb 47966 47967 47968 r47966 r47967))) (OptReplay.join certDb 47968 47971 47974 (OptReplay.join certDb 47968 47969 47971 r47968 (OptReplay.join certDb 47969 47970 47971 r47969 r47970)) (OptReplay.join certDb 47971 47972 47974 r47971 (OptReplay.join certDb 47972 47973 47974 r47972 r47973))))) (OptReplay.join certDb 47974 47985 47997 (OptReplay.join certDb 47974 47979 47985 (OptReplay.join certDb 47974 47976 47979 (OptReplay.join certDb 47974 47975 47976 r47974 r47975) (OptReplay.join certDb 47976 47977 47979 r47976 (OptReplay.join certDb 47977 47978 47979 r47977 r47978))) (OptReplay.join certDb 47979 47982 47985 (OptReplay.join certDb 47979 47980 47982 r47979 (OptReplay.join certDb 47980 47981 47982 r47980 r47981)) (OptReplay.join certDb 47982 47983 47985 r47982 (OptReplay.join certDb 47983 47984 47985 r47983 r47984)))) (OptReplay.join certDb 47985 47991 47997 (OptReplay.join certDb 47985 47988 47991 (OptReplay.join certDb 47985 47986 47988 r47985 (OptReplay.join certDb 47986 47987 47988 r47986 r47987)) (OptReplay.join certDb 47988 47989 47991 r47988 (OptReplay.join certDb 47989 47990 47991 r47989 r47990))) (OptReplay.join certDb 47991 47994 47997 (OptReplay.join certDb 47991 47992 47994 r47991 (OptReplay.join certDb 47992 47993 47994 r47992 r47993)) (OptReplay.join certDb 47994 47995 47997 r47994 (OptReplay.join certDb 47995 47996 47997 r47995 r47996)))))))))) (OptReplay.join certDb 47997 48357 48717 (OptReplay.join certDb 47997 48177 48357 (OptReplay.join certDb 47997 48087 48177 (OptReplay.join certDb 47997 48042 48087 (OptReplay.join certDb 47997 48019 48042 (OptReplay.join certDb 47997 48008 48019 (OptReplay.join certDb 47997 48002 48008 (OptReplay.join certDb 47997 47999 48002 (OptReplay.join certDb 47997 47998 47999 r47997 r47998) (OptReplay.join certDb 47999 48000 48002 r47999 (OptReplay.join certDb 48000 48001 48002 r48000 r48001))) (OptReplay.join certDb 48002 48005 48008 (OptReplay.join certDb 48002 48003 48005 r48002 (OptReplay.join certDb 48003 48004 48005 r48003 r48004)) (OptReplay.join certDb 48005 48006 48008 r48005 (OptReplay.join certDb 48006 48007 48008 r48006 r48007)))) (OptReplay.join certDb 48008 48013 48019 (OptReplay.join certDb 48008 48010 48013 (OptReplay.join certDb 48008 48009 48010 r48008 r48009) (OptReplay.join certDb 48010 48011 48013 r48010 (OptReplay.join certDb 48011 48012 48013 r48011 r48012))) (OptReplay.join certDb 48013 48016 48019 (OptReplay.join certDb 48013 48014 48016 r48013 (OptReplay.join certDb 48014 48015 48016 r48014 r48015)) (OptReplay.join certDb 48016 48017 48019 r48016 (OptReplay.join certDb 48017 48018 48019 r48017 r48018))))) (OptReplay.join certDb 48019 48030 48042 (OptReplay.join certDb 48019 48024 48030 (OptReplay.join certDb 48019 48021 48024 (OptReplay.join certDb 48019 48020 48021 r48019 r48020) (OptReplay.join certDb 48021 48022 48024 r48021 (OptReplay.join certDb 48022 48023 48024 r48022 r48023))) (OptReplay.join certDb 48024 48027 48030 (OptReplay.join certDb 48024 48025 48027 r48024 (OptReplay.join certDb 48025 48026 48027 r48025 r48026)) (OptReplay.join certDb 48027 48028 48030 r48027 (OptReplay.join certDb 48028 48029 48030 r48028 r48029)))) (OptReplay.join certDb 48030 48036 48042 (OptReplay.join certDb 48030 48033 48036 (OptReplay.join certDb 48030 48031 48033 r48030 (OptReplay.join certDb 48031 48032 48033 r48031 r48032)) (OptReplay.join certDb 48033 48034 48036 r48033 (OptReplay.join certDb 48034 48035 48036 r48034 r48035))) (OptReplay.join certDb 48036 48039 48042 (OptReplay.join certDb 48036 48037 48039 r48036 (OptReplay.join certDb 48037 48038 48039 r48037 r48038)) (OptReplay.join certDb 48039 48040 48042 r48039 (OptReplay.join certDb 48040 48041 48042 r48040 r48041)))))) (OptReplay.join certDb 48042 48064 48087 (OptReplay.join certDb 48042 48053 48064 (OptReplay.join certDb 48042 48047 48053 (OptReplay.join certDb 48042 48044 48047 (OptReplay.join certDb 48042 48043 48044 r48042 r48043) (OptReplay.join certDb 48044 48045 48047 r48044 (OptReplay.join certDb 48045 48046 48047 r48045 r48046))) (OptReplay.join certDb 48047 48050 48053 (OptReplay.join certDb 48047 48048 48050 r48047 (OptReplay.join certDb 48048 48049 48050 r48048 r48049)) (OptReplay.join certDb 48050 48051 48053 r48050 (OptReplay.join certDb 48051 48052 48053 r48051 r48052)))) (OptReplay.join certDb 48053 48058 48064 (OptReplay.join certDb 48053 48055 48058 (OptReplay.join certDb 48053 48054 48055 r48053 r48054) (OptReplay.join certDb 48055 48056 48058 r48055 (OptReplay.join certDb 48056 48057 48058 r48056 r48057))) (OptReplay.join certDb 48058 48061 48064 (OptReplay.join certDb 48058 48059 48061 r48058 (OptReplay.join certDb 48059 48060 48061 r48059 r48060)) (OptReplay.join certDb 48061 48062 48064 r48061 (OptReplay.join certDb 48062 48063 48064 r48062 r48063))))) (OptReplay.join certDb 48064 48075 48087 (OptReplay.join certDb 48064 48069 48075 (OptReplay.join certDb 48064 48066 48069 (OptReplay.join certDb 48064 48065 48066 r48064 r48065) (OptReplay.join certDb 48066 48067 48069 r48066 (OptReplay.join certDb 48067 48068 48069 r48067 r48068))) (OptReplay.join certDb 48069 48072 48075 (OptReplay.join certDb 48069 48070 48072 r48069 (OptReplay.join certDb 48070 48071 48072 r48070 r48071)) (OptReplay.join certDb 48072 48073 48075 r48072 (OptReplay.join certDb 48073 48074 48075 r48073 r48074)))) (OptReplay.join certDb 48075 48081 48087 (OptReplay.join certDb 48075 48078 48081 (OptReplay.join certDb 48075 48076 48078 r48075 (OptReplay.join certDb 48076 48077 48078 r48076 r48077)) (OptReplay.join certDb 48078 48079 48081 r48078 (OptReplay.join certDb 48079 48080 48081 r48079 r48080))) (OptReplay.join certDb 48081 48084 48087 (OptReplay.join certDb 48081 48082 48084 r48081 (OptReplay.join certDb 48082 48083 48084 r48082 r48083)) (OptReplay.join certDb 48084 48085 48087 r48084 (OptReplay.join certDb 48085 48086 48087 r48085 r48086))))))) (OptReplay.join certDb 48087 48132 48177 (OptReplay.join certDb 48087 48109 48132 (OptReplay.join certDb 48087 48098 48109 (OptReplay.join certDb 48087 48092 48098 (OptReplay.join certDb 48087 48089 48092 (OptReplay.join certDb 48087 48088 48089 r48087 r48088) (OptReplay.join certDb 48089 48090 48092 r48089 (OptReplay.join certDb 48090 48091 48092 r48090 r48091))) (OptReplay.join certDb 48092 48095 48098 (OptReplay.join certDb 48092 48093 48095 r48092 (OptReplay.join certDb 48093 48094 48095 r48093 r48094)) (OptReplay.join certDb 48095 48096 48098 r48095 (OptReplay.join certDb 48096 48097 48098 r48096 r48097)))) (OptReplay.join certDb 48098 48103 48109 (OptReplay.join certDb 48098 48100 48103 (OptReplay.join certDb 48098 48099 48100 r48098 r48099) (OptReplay.join certDb 48100 48101 48103 r48100 (OptReplay.join certDb 48101 48102 48103 r48101 r48102))) (OptReplay.join certDb 48103 48106 48109 (OptReplay.join certDb 48103 48104 48106 r48103 (OptReplay.join certDb 48104 48105 48106 r48104 r48105)) (OptReplay.join certDb 48106 48107 48109 r48106 (OptReplay.join certDb 48107 48108 48109 r48107 r48108))))) (OptReplay.join certDb 48109 48120 48132 (OptReplay.join certDb 48109 48114 48120 (OptReplay.join certDb 48109 48111 48114 (OptReplay.join certDb 48109 48110 48111 r48109 r48110) (OptReplay.join certDb 48111 48112 48114 r48111 (OptReplay.join certDb 48112 48113 48114 r48112 r48113))) (OptReplay.join certDb 48114 48117 48120 (OptReplay.join certDb 48114 48115 48117 r48114 (OptReplay.join certDb 48115 48116 48117 r48115 r48116)) (OptReplay.join certDb 48117 48118 48120 r48117 (OptReplay.join certDb 48118 48119 48120 r48118 r48119)))) (OptReplay.join certDb 48120 48126 48132 (OptReplay.join certDb 48120 48123 48126 (OptReplay.join certDb 48120 48121 48123 r48120 (OptReplay.join certDb 48121 48122 48123 r48121 r48122)) (OptReplay.join certDb 48123 48124 48126 r48123 (OptReplay.join certDb 48124 48125 48126 r48124 r48125))) (OptReplay.join certDb 48126 48129 48132 (OptReplay.join certDb 48126 48127 48129 r48126 (OptReplay.join certDb 48127 48128 48129 r48127 r48128)) (OptReplay.join certDb 48129 48130 48132 r48129 (OptReplay.join certDb 48130 48131 48132 r48130 r48131)))))) (OptReplay.join certDb 48132 48154 48177 (OptReplay.join certDb 48132 48143 48154 (OptReplay.join certDb 48132 48137 48143 (OptReplay.join certDb 48132 48134 48137 (OptReplay.join certDb 48132 48133 48134 r48132 r48133) (OptReplay.join certDb 48134 48135 48137 r48134 (OptReplay.join certDb 48135 48136 48137 r48135 r48136))) (OptReplay.join certDb 48137 48140 48143 (OptReplay.join certDb 48137 48138 48140 r48137 (OptReplay.join certDb 48138 48139 48140 r48138 r48139)) (OptReplay.join certDb 48140 48141 48143 r48140 (OptReplay.join certDb 48141 48142 48143 r48141 r48142)))) (OptReplay.join certDb 48143 48148 48154 (OptReplay.join certDb 48143 48145 48148 (OptReplay.join certDb 48143 48144 48145 r48143 r48144) (OptReplay.join certDb 48145 48146 48148 r48145 (OptReplay.join certDb 48146 48147 48148 r48146 r48147))) (OptReplay.join certDb 48148 48151 48154 (OptReplay.join certDb 48148 48149 48151 r48148 (OptReplay.join certDb 48149 48150 48151 r48149 r48150)) (OptReplay.join certDb 48151 48152 48154 r48151 (OptReplay.join certDb 48152 48153 48154 r48152 r48153))))) (OptReplay.join certDb 48154 48165 48177 (OptReplay.join certDb 48154 48159 48165 (OptReplay.join certDb 48154 48156 48159 (OptReplay.join certDb 48154 48155 48156 r48154 r48155) (OptReplay.join certDb 48156 48157 48159 r48156 (OptReplay.join certDb 48157 48158 48159 r48157 r48158))) (OptReplay.join certDb 48159 48162 48165 (OptReplay.join certDb 48159 48160 48162 r48159 (OptReplay.join certDb 48160 48161 48162 r48160 r48161)) (OptReplay.join certDb 48162 48163 48165 r48162 (OptReplay.join certDb 48163 48164 48165 r48163 r48164)))) (OptReplay.join certDb 48165 48171 48177 (OptReplay.join certDb 48165 48168 48171 (OptReplay.join certDb 48165 48166 48168 r48165 (OptReplay.join certDb 48166 48167 48168 r48166 r48167)) (OptReplay.join certDb 48168 48169 48171 r48168 (OptReplay.join certDb 48169 48170 48171 r48169 r48170))) (OptReplay.join certDb 48171 48174 48177 (OptReplay.join certDb 48171 48172 48174 r48171 (OptReplay.join certDb 48172 48173 48174 r48172 r48173)) (OptReplay.join certDb 48174 48175 48177 r48174 (OptReplay.join certDb 48175 48176 48177 r48175 r48176)))))))) (OptReplay.join certDb 48177 48267 48357 (OptReplay.join certDb 48177 48222 48267 (OptReplay.join certDb 48177 48199 48222 (OptReplay.join certDb 48177 48188 48199 (OptReplay.join certDb 48177 48182 48188 (OptReplay.join certDb 48177 48179 48182 (OptReplay.join certDb 48177 48178 48179 r48177 r48178) (OptReplay.join certDb 48179 48180 48182 r48179 (OptReplay.join certDb 48180 48181 48182 r48180 r48181))) (OptReplay.join certDb 48182 48185 48188 (OptReplay.join certDb 48182 48183 48185 r48182 (OptReplay.join certDb 48183 48184 48185 r48183 r48184)) (OptReplay.join certDb 48185 48186 48188 r48185 (OptReplay.join certDb 48186 48187 48188 r48186 r48187)))) (OptReplay.join certDb 48188 48193 48199 (OptReplay.join certDb 48188 48190 48193 (OptReplay.join certDb 48188 48189 48190 r48188 r48189) (OptReplay.join certDb 48190 48191 48193 r48190 (OptReplay.join certDb 48191 48192 48193 r48191 r48192))) (OptReplay.join certDb 48193 48196 48199 (OptReplay.join certDb 48193 48194 48196 r48193 (OptReplay.join certDb 48194 48195 48196 r48194 r48195)) (OptReplay.join certDb 48196 48197 48199 r48196 (OptReplay.join certDb 48197 48198 48199 r48197 r48198))))) (OptReplay.join certDb 48199 48210 48222 (OptReplay.join certDb 48199 48204 48210 (OptReplay.join certDb 48199 48201 48204 (OptReplay.join certDb 48199 48200 48201 r48199 r48200) (OptReplay.join certDb 48201 48202 48204 r48201 (OptReplay.join certDb 48202 48203 48204 r48202 r48203))) (OptReplay.join certDb 48204 48207 48210 (OptReplay.join certDb 48204 48205 48207 r48204 (OptReplay.join certDb 48205 48206 48207 r48205 r48206)) (OptReplay.join certDb 48207 48208 48210 r48207 (OptReplay.join certDb 48208 48209 48210 r48208 r48209)))) (OptReplay.join certDb 48210 48216 48222 (OptReplay.join certDb 48210 48213 48216 (OptReplay.join certDb 48210 48211 48213 r48210 (OptReplay.join certDb 48211 48212 48213 r48211 r48212)) (OptReplay.join certDb 48213 48214 48216 r48213 (OptReplay.join certDb 48214 48215 48216 r48214 r48215))) (OptReplay.join certDb 48216 48219 48222 (OptReplay.join certDb 48216 48217 48219 r48216 (OptReplay.join certDb 48217 48218 48219 r48217 r48218)) (OptReplay.join certDb 48219 48220 48222 r48219 (OptReplay.join certDb 48220 48221 48222 r48220 r48221)))))) (OptReplay.join certDb 48222 48244 48267 (OptReplay.join certDb 48222 48233 48244 (OptReplay.join certDb 48222 48227 48233 (OptReplay.join certDb 48222 48224 48227 (OptReplay.join certDb 48222 48223 48224 r48222 r48223) (OptReplay.join certDb 48224 48225 48227 r48224 (OptReplay.join certDb 48225 48226 48227 r48225 r48226))) (OptReplay.join certDb 48227 48230 48233 (OptReplay.join certDb 48227 48228 48230 r48227 (OptReplay.join certDb 48228 48229 48230 r48228 r48229)) (OptReplay.join certDb 48230 48231 48233 r48230 (OptReplay.join certDb 48231 48232 48233 r48231 r48232)))) (OptReplay.join certDb 48233 48238 48244 (OptReplay.join certDb 48233 48235 48238 (OptReplay.join certDb 48233 48234 48235 r48233 r48234) (OptReplay.join certDb 48235 48236 48238 r48235 (OptReplay.join certDb 48236 48237 48238 r48236 r48237))) (OptReplay.join certDb 48238 48241 48244 (OptReplay.join certDb 48238 48239 48241 r48238 (OptReplay.join certDb 48239 48240 48241 r48239 r48240)) (OptReplay.join certDb 48241 48242 48244 r48241 (OptReplay.join certDb 48242 48243 48244 r48242 r48243))))) (OptReplay.join certDb 48244 48255 48267 (OptReplay.join certDb 48244 48249 48255 (OptReplay.join certDb 48244 48246 48249 (OptReplay.join certDb 48244 48245 48246 r48244 r48245) (OptReplay.join certDb 48246 48247 48249 r48246 (OptReplay.join certDb 48247 48248 48249 r48247 r48248))) (OptReplay.join certDb 48249 48252 48255 (OptReplay.join certDb 48249 48250 48252 r48249 (OptReplay.join certDb 48250 48251 48252 r48250 r48251)) (OptReplay.join certDb 48252 48253 48255 r48252 (OptReplay.join certDb 48253 48254 48255 r48253 r48254)))) (OptReplay.join certDb 48255 48261 48267 (OptReplay.join certDb 48255 48258 48261 (OptReplay.join certDb 48255 48256 48258 r48255 (OptReplay.join certDb 48256 48257 48258 r48256 r48257)) (OptReplay.join certDb 48258 48259 48261 r48258 (OptReplay.join certDb 48259 48260 48261 r48259 r48260))) (OptReplay.join certDb 48261 48264 48267 (OptReplay.join certDb 48261 48262 48264 r48261 (OptReplay.join certDb 48262 48263 48264 r48262 r48263)) (OptReplay.join certDb 48264 48265 48267 r48264 (OptReplay.join certDb 48265 48266 48267 r48265 r48266))))))) (OptReplay.join certDb 48267 48312 48357 (OptReplay.join certDb 48267 48289 48312 (OptReplay.join certDb 48267 48278 48289 (OptReplay.join certDb 48267 48272 48278 (OptReplay.join certDb 48267 48269 48272 (OptReplay.join certDb 48267 48268 48269 r48267 r48268) (OptReplay.join certDb 48269 48270 48272 r48269 (OptReplay.join certDb 48270 48271 48272 r48270 r48271))) (OptReplay.join certDb 48272 48275 48278 (OptReplay.join certDb 48272 48273 48275 r48272 (OptReplay.join certDb 48273 48274 48275 r48273 r48274)) (OptReplay.join certDb 48275 48276 48278 r48275 (OptReplay.join certDb 48276 48277 48278 r48276 r48277)))) (OptReplay.join certDb 48278 48283 48289 (OptReplay.join certDb 48278 48280 48283 (OptReplay.join certDb 48278 48279 48280 r48278 r48279) (OptReplay.join certDb 48280 48281 48283 r48280 (OptReplay.join certDb 48281 48282 48283 r48281 r48282))) (OptReplay.join certDb 48283 48286 48289 (OptReplay.join certDb 48283 48284 48286 r48283 (OptReplay.join certDb 48284 48285 48286 r48284 r48285)) (OptReplay.join certDb 48286 48287 48289 r48286 (OptReplay.join certDb 48287 48288 48289 r48287 r48288))))) (OptReplay.join certDb 48289 48300 48312 (OptReplay.join certDb 48289 48294 48300 (OptReplay.join certDb 48289 48291 48294 (OptReplay.join certDb 48289 48290 48291 r48289 r48290) (OptReplay.join certDb 48291 48292 48294 r48291 (OptReplay.join certDb 48292 48293 48294 r48292 r48293))) (OptReplay.join certDb 48294 48297 48300 (OptReplay.join certDb 48294 48295 48297 r48294 (OptReplay.join certDb 48295 48296 48297 r48295 r48296)) (OptReplay.join certDb 48297 48298 48300 r48297 (OptReplay.join certDb 48298 48299 48300 r48298 r48299)))) (OptReplay.join certDb 48300 48306 48312 (OptReplay.join certDb 48300 48303 48306 (OptReplay.join certDb 48300 48301 48303 r48300 (OptReplay.join certDb 48301 48302 48303 r48301 r48302)) (OptReplay.join certDb 48303 48304 48306 r48303 (OptReplay.join certDb 48304 48305 48306 r48304 r48305))) (OptReplay.join certDb 48306 48309 48312 (OptReplay.join certDb 48306 48307 48309 r48306 (OptReplay.join certDb 48307 48308 48309 r48307 r48308)) (OptReplay.join certDb 48309 48310 48312 r48309 (OptReplay.join certDb 48310 48311 48312 r48310 r48311)))))) (OptReplay.join certDb 48312 48334 48357 (OptReplay.join certDb 48312 48323 48334 (OptReplay.join certDb 48312 48317 48323 (OptReplay.join certDb 48312 48314 48317 (OptReplay.join certDb 48312 48313 48314 r48312 r48313) (OptReplay.join certDb 48314 48315 48317 r48314 (OptReplay.join certDb 48315 48316 48317 r48315 r48316))) (OptReplay.join certDb 48317 48320 48323 (OptReplay.join certDb 48317 48318 48320 r48317 (OptReplay.join certDb 48318 48319 48320 r48318 r48319)) (OptReplay.join certDb 48320 48321 48323 r48320 (OptReplay.join certDb 48321 48322 48323 r48321 r48322)))) (OptReplay.join certDb 48323 48328 48334 (OptReplay.join certDb 48323 48325 48328 (OptReplay.join certDb 48323 48324 48325 r48323 r48324) (OptReplay.join certDb 48325 48326 48328 r48325 (OptReplay.join certDb 48326 48327 48328 r48326 r48327))) (OptReplay.join certDb 48328 48331 48334 (OptReplay.join certDb 48328 48329 48331 r48328 (OptReplay.join certDb 48329 48330 48331 r48329 r48330)) (OptReplay.join certDb 48331 48332 48334 r48331 (OptReplay.join certDb 48332 48333 48334 r48332 r48333))))) (OptReplay.join certDb 48334 48345 48357 (OptReplay.join certDb 48334 48339 48345 (OptReplay.join certDb 48334 48336 48339 (OptReplay.join certDb 48334 48335 48336 r48334 r48335) (OptReplay.join certDb 48336 48337 48339 r48336 (OptReplay.join certDb 48337 48338 48339 r48337 r48338))) (OptReplay.join certDb 48339 48342 48345 (OptReplay.join certDb 48339 48340 48342 r48339 (OptReplay.join certDb 48340 48341 48342 r48340 r48341)) (OptReplay.join certDb 48342 48343 48345 r48342 (OptReplay.join certDb 48343 48344 48345 r48343 r48344)))) (OptReplay.join certDb 48345 48351 48357 (OptReplay.join certDb 48345 48348 48351 (OptReplay.join certDb 48345 48346 48348 r48345 (OptReplay.join certDb 48346 48347 48348 r48346 r48347)) (OptReplay.join certDb 48348 48349 48351 r48348 (OptReplay.join certDb 48349 48350 48351 r48349 r48350))) (OptReplay.join certDb 48351 48354 48357 (OptReplay.join certDb 48351 48352 48354 r48351 (OptReplay.join certDb 48352 48353 48354 r48352 r48353)) (OptReplay.join certDb 48354 48355 48357 r48354 (OptReplay.join certDb 48355 48356 48357 r48355 r48356))))))))) (OptReplay.join certDb 48357 48537 48717 (OptReplay.join certDb 48357 48447 48537 (OptReplay.join certDb 48357 48402 48447 (OptReplay.join certDb 48357 48379 48402 (OptReplay.join certDb 48357 48368 48379 (OptReplay.join certDb 48357 48362 48368 (OptReplay.join certDb 48357 48359 48362 (OptReplay.join certDb 48357 48358 48359 r48357 r48358) (OptReplay.join certDb 48359 48360 48362 r48359 (OptReplay.join certDb 48360 48361 48362 r48360 r48361))) (OptReplay.join certDb 48362 48365 48368 (OptReplay.join certDb 48362 48363 48365 r48362 (OptReplay.join certDb 48363 48364 48365 r48363 r48364)) (OptReplay.join certDb 48365 48366 48368 r48365 (OptReplay.join certDb 48366 48367 48368 r48366 r48367)))) (OptReplay.join certDb 48368 48373 48379 (OptReplay.join certDb 48368 48370 48373 (OptReplay.join certDb 48368 48369 48370 r48368 r48369) (OptReplay.join certDb 48370 48371 48373 r48370 (OptReplay.join certDb 48371 48372 48373 r48371 r48372))) (OptReplay.join certDb 48373 48376 48379 (OptReplay.join certDb 48373 48374 48376 r48373 (OptReplay.join certDb 48374 48375 48376 r48374 r48375)) (OptReplay.join certDb 48376 48377 48379 r48376 (OptReplay.join certDb 48377 48378 48379 r48377 r48378))))) (OptReplay.join certDb 48379 48390 48402 (OptReplay.join certDb 48379 48384 48390 (OptReplay.join certDb 48379 48381 48384 (OptReplay.join certDb 48379 48380 48381 r48379 r48380) (OptReplay.join certDb 48381 48382 48384 r48381 (OptReplay.join certDb 48382 48383 48384 r48382 r48383))) (OptReplay.join certDb 48384 48387 48390 (OptReplay.join certDb 48384 48385 48387 r48384 (OptReplay.join certDb 48385 48386 48387 r48385 r48386)) (OptReplay.join certDb 48387 48388 48390 r48387 (OptReplay.join certDb 48388 48389 48390 r48388 r48389)))) (OptReplay.join certDb 48390 48396 48402 (OptReplay.join certDb 48390 48393 48396 (OptReplay.join certDb 48390 48391 48393 r48390 (OptReplay.join certDb 48391 48392 48393 r48391 r48392)) (OptReplay.join certDb 48393 48394 48396 r48393 (OptReplay.join certDb 48394 48395 48396 r48394 r48395))) (OptReplay.join certDb 48396 48399 48402 (OptReplay.join certDb 48396 48397 48399 r48396 (OptReplay.join certDb 48397 48398 48399 r48397 r48398)) (OptReplay.join certDb 48399 48400 48402 r48399 (OptReplay.join certDb 48400 48401 48402 r48400 r48401)))))) (OptReplay.join certDb 48402 48424 48447 (OptReplay.join certDb 48402 48413 48424 (OptReplay.join certDb 48402 48407 48413 (OptReplay.join certDb 48402 48404 48407 (OptReplay.join certDb 48402 48403 48404 r48402 r48403) (OptReplay.join certDb 48404 48405 48407 r48404 (OptReplay.join certDb 48405 48406 48407 r48405 r48406))) (OptReplay.join certDb 48407 48410 48413 (OptReplay.join certDb 48407 48408 48410 r48407 (OptReplay.join certDb 48408 48409 48410 r48408 r48409)) (OptReplay.join certDb 48410 48411 48413 r48410 (OptReplay.join certDb 48411 48412 48413 r48411 r48412)))) (OptReplay.join certDb 48413 48418 48424 (OptReplay.join certDb 48413 48415 48418 (OptReplay.join certDb 48413 48414 48415 r48413 r48414) (OptReplay.join certDb 48415 48416 48418 r48415 (OptReplay.join certDb 48416 48417 48418 r48416 r48417))) (OptReplay.join certDb 48418 48421 48424 (OptReplay.join certDb 48418 48419 48421 r48418 (OptReplay.join certDb 48419 48420 48421 r48419 r48420)) (OptReplay.join certDb 48421 48422 48424 r48421 (OptReplay.join certDb 48422 48423 48424 r48422 r48423))))) (OptReplay.join certDb 48424 48435 48447 (OptReplay.join certDb 48424 48429 48435 (OptReplay.join certDb 48424 48426 48429 (OptReplay.join certDb 48424 48425 48426 r48424 r48425) (OptReplay.join certDb 48426 48427 48429 r48426 (OptReplay.join certDb 48427 48428 48429 r48427 r48428))) (OptReplay.join certDb 48429 48432 48435 (OptReplay.join certDb 48429 48430 48432 r48429 (OptReplay.join certDb 48430 48431 48432 r48430 r48431)) (OptReplay.join certDb 48432 48433 48435 r48432 (OptReplay.join certDb 48433 48434 48435 r48433 r48434)))) (OptReplay.join certDb 48435 48441 48447 (OptReplay.join certDb 48435 48438 48441 (OptReplay.join certDb 48435 48436 48438 r48435 (OptReplay.join certDb 48436 48437 48438 r48436 r48437)) (OptReplay.join certDb 48438 48439 48441 r48438 (OptReplay.join certDb 48439 48440 48441 r48439 r48440))) (OptReplay.join certDb 48441 48444 48447 (OptReplay.join certDb 48441 48442 48444 r48441 (OptReplay.join certDb 48442 48443 48444 r48442 r48443)) (OptReplay.join certDb 48444 48445 48447 r48444 (OptReplay.join certDb 48445 48446 48447 r48445 r48446))))))) (OptReplay.join certDb 48447 48492 48537 (OptReplay.join certDb 48447 48469 48492 (OptReplay.join certDb 48447 48458 48469 (OptReplay.join certDb 48447 48452 48458 (OptReplay.join certDb 48447 48449 48452 (OptReplay.join certDb 48447 48448 48449 r48447 r48448) (OptReplay.join certDb 48449 48450 48452 r48449 (OptReplay.join certDb 48450 48451 48452 r48450 r48451))) (OptReplay.join certDb 48452 48455 48458 (OptReplay.join certDb 48452 48453 48455 r48452 (OptReplay.join certDb 48453 48454 48455 r48453 r48454)) (OptReplay.join certDb 48455 48456 48458 r48455 (OptReplay.join certDb 48456 48457 48458 r48456 r48457)))) (OptReplay.join certDb 48458 48463 48469 (OptReplay.join certDb 48458 48460 48463 (OptReplay.join certDb 48458 48459 48460 r48458 r48459) (OptReplay.join certDb 48460 48461 48463 r48460 (OptReplay.join certDb 48461 48462 48463 r48461 r48462))) (OptReplay.join certDb 48463 48466 48469 (OptReplay.join certDb 48463 48464 48466 r48463 (OptReplay.join certDb 48464 48465 48466 r48464 r48465)) (OptReplay.join certDb 48466 48467 48469 r48466 (OptReplay.join certDb 48467 48468 48469 r48467 r48468))))) (OptReplay.join certDb 48469 48480 48492 (OptReplay.join certDb 48469 48474 48480 (OptReplay.join certDb 48469 48471 48474 (OptReplay.join certDb 48469 48470 48471 r48469 r48470) (OptReplay.join certDb 48471 48472 48474 r48471 (OptReplay.join certDb 48472 48473 48474 r48472 r48473))) (OptReplay.join certDb 48474 48477 48480 (OptReplay.join certDb 48474 48475 48477 r48474 (OptReplay.join certDb 48475 48476 48477 r48475 r48476)) (OptReplay.join certDb 48477 48478 48480 r48477 (OptReplay.join certDb 48478 48479 48480 r48478 r48479)))) (OptReplay.join certDb 48480 48486 48492 (OptReplay.join certDb 48480 48483 48486 (OptReplay.join certDb 48480 48481 48483 r48480 (OptReplay.join certDb 48481 48482 48483 r48481 r48482)) (OptReplay.join certDb 48483 48484 48486 r48483 (OptReplay.join certDb 48484 48485 48486 r48484 r48485))) (OptReplay.join certDb 48486 48489 48492 (OptReplay.join certDb 48486 48487 48489 r48486 (OptReplay.join certDb 48487 48488 48489 r48487 r48488)) (OptReplay.join certDb 48489 48490 48492 r48489 (OptReplay.join certDb 48490 48491 48492 r48490 r48491)))))) (OptReplay.join certDb 48492 48514 48537 (OptReplay.join certDb 48492 48503 48514 (OptReplay.join certDb 48492 48497 48503 (OptReplay.join certDb 48492 48494 48497 (OptReplay.join certDb 48492 48493 48494 r48492 r48493) (OptReplay.join certDb 48494 48495 48497 r48494 (OptReplay.join certDb 48495 48496 48497 r48495 r48496))) (OptReplay.join certDb 48497 48500 48503 (OptReplay.join certDb 48497 48498 48500 r48497 (OptReplay.join certDb 48498 48499 48500 r48498 r48499)) (OptReplay.join certDb 48500 48501 48503 r48500 (OptReplay.join certDb 48501 48502 48503 r48501 r48502)))) (OptReplay.join certDb 48503 48508 48514 (OptReplay.join certDb 48503 48505 48508 (OptReplay.join certDb 48503 48504 48505 r48503 r48504) (OptReplay.join certDb 48505 48506 48508 r48505 (OptReplay.join certDb 48506 48507 48508 r48506 r48507))) (OptReplay.join certDb 48508 48511 48514 (OptReplay.join certDb 48508 48509 48511 r48508 (OptReplay.join certDb 48509 48510 48511 r48509 r48510)) (OptReplay.join certDb 48511 48512 48514 r48511 (OptReplay.join certDb 48512 48513 48514 r48512 r48513))))) (OptReplay.join certDb 48514 48525 48537 (OptReplay.join certDb 48514 48519 48525 (OptReplay.join certDb 48514 48516 48519 (OptReplay.join certDb 48514 48515 48516 r48514 r48515) (OptReplay.join certDb 48516 48517 48519 r48516 (OptReplay.join certDb 48517 48518 48519 r48517 r48518))) (OptReplay.join certDb 48519 48522 48525 (OptReplay.join certDb 48519 48520 48522 r48519 (OptReplay.join certDb 48520 48521 48522 r48520 r48521)) (OptReplay.join certDb 48522 48523 48525 r48522 (OptReplay.join certDb 48523 48524 48525 r48523 r48524)))) (OptReplay.join certDb 48525 48531 48537 (OptReplay.join certDb 48525 48528 48531 (OptReplay.join certDb 48525 48526 48528 r48525 (OptReplay.join certDb 48526 48527 48528 r48526 r48527)) (OptReplay.join certDb 48528 48529 48531 r48528 (OptReplay.join certDb 48529 48530 48531 r48529 r48530))) (OptReplay.join certDb 48531 48534 48537 (OptReplay.join certDb 48531 48532 48534 r48531 (OptReplay.join certDb 48532 48533 48534 r48532 r48533)) (OptReplay.join certDb 48534 48535 48537 r48534 (OptReplay.join certDb 48535 48536 48537 r48535 r48536)))))))) (OptReplay.join certDb 48537 48627 48717 (OptReplay.join certDb 48537 48582 48627 (OptReplay.join certDb 48537 48559 48582 (OptReplay.join certDb 48537 48548 48559 (OptReplay.join certDb 48537 48542 48548 (OptReplay.join certDb 48537 48539 48542 (OptReplay.join certDb 48537 48538 48539 r48537 r48538) (OptReplay.join certDb 48539 48540 48542 r48539 (OptReplay.join certDb 48540 48541 48542 r48540 r48541))) (OptReplay.join certDb 48542 48545 48548 (OptReplay.join certDb 48542 48543 48545 r48542 (OptReplay.join certDb 48543 48544 48545 r48543 r48544)) (OptReplay.join certDb 48545 48546 48548 r48545 (OptReplay.join certDb 48546 48547 48548 r48546 r48547)))) (OptReplay.join certDb 48548 48553 48559 (OptReplay.join certDb 48548 48550 48553 (OptReplay.join certDb 48548 48549 48550 r48548 r48549) (OptReplay.join certDb 48550 48551 48553 r48550 (OptReplay.join certDb 48551 48552 48553 r48551 r48552))) (OptReplay.join certDb 48553 48556 48559 (OptReplay.join certDb 48553 48554 48556 r48553 (OptReplay.join certDb 48554 48555 48556 r48554 r48555)) (OptReplay.join certDb 48556 48557 48559 r48556 (OptReplay.join certDb 48557 48558 48559 r48557 r48558))))) (OptReplay.join certDb 48559 48570 48582 (OptReplay.join certDb 48559 48564 48570 (OptReplay.join certDb 48559 48561 48564 (OptReplay.join certDb 48559 48560 48561 r48559 r48560) (OptReplay.join certDb 48561 48562 48564 r48561 (OptReplay.join certDb 48562 48563 48564 r48562 r48563))) (OptReplay.join certDb 48564 48567 48570 (OptReplay.join certDb 48564 48565 48567 r48564 (OptReplay.join certDb 48565 48566 48567 r48565 r48566)) (OptReplay.join certDb 48567 48568 48570 r48567 (OptReplay.join certDb 48568 48569 48570 r48568 r48569)))) (OptReplay.join certDb 48570 48576 48582 (OptReplay.join certDb 48570 48573 48576 (OptReplay.join certDb 48570 48571 48573 r48570 (OptReplay.join certDb 48571 48572 48573 r48571 r48572)) (OptReplay.join certDb 48573 48574 48576 r48573 (OptReplay.join certDb 48574 48575 48576 r48574 r48575))) (OptReplay.join certDb 48576 48579 48582 (OptReplay.join certDb 48576 48577 48579 r48576 (OptReplay.join certDb 48577 48578 48579 r48577 r48578)) (OptReplay.join certDb 48579 48580 48582 r48579 (OptReplay.join certDb 48580 48581 48582 r48580 r48581)))))) (OptReplay.join certDb 48582 48604 48627 (OptReplay.join certDb 48582 48593 48604 (OptReplay.join certDb 48582 48587 48593 (OptReplay.join certDb 48582 48584 48587 (OptReplay.join certDb 48582 48583 48584 r48582 r48583) (OptReplay.join certDb 48584 48585 48587 r48584 (OptReplay.join certDb 48585 48586 48587 r48585 r48586))) (OptReplay.join certDb 48587 48590 48593 (OptReplay.join certDb 48587 48588 48590 r48587 (OptReplay.join certDb 48588 48589 48590 r48588 r48589)) (OptReplay.join certDb 48590 48591 48593 r48590 (OptReplay.join certDb 48591 48592 48593 r48591 r48592)))) (OptReplay.join certDb 48593 48598 48604 (OptReplay.join certDb 48593 48595 48598 (OptReplay.join certDb 48593 48594 48595 r48593 r48594) (OptReplay.join certDb 48595 48596 48598 r48595 (OptReplay.join certDb 48596 48597 48598 r48596 r48597))) (OptReplay.join certDb 48598 48601 48604 (OptReplay.join certDb 48598 48599 48601 r48598 (OptReplay.join certDb 48599 48600 48601 r48599 r48600)) (OptReplay.join certDb 48601 48602 48604 r48601 (OptReplay.join certDb 48602 48603 48604 r48602 r48603))))) (OptReplay.join certDb 48604 48615 48627 (OptReplay.join certDb 48604 48609 48615 (OptReplay.join certDb 48604 48606 48609 (OptReplay.join certDb 48604 48605 48606 r48604 r48605) (OptReplay.join certDb 48606 48607 48609 r48606 (OptReplay.join certDb 48607 48608 48609 r48607 r48608))) (OptReplay.join certDb 48609 48612 48615 (OptReplay.join certDb 48609 48610 48612 r48609 (OptReplay.join certDb 48610 48611 48612 r48610 r48611)) (OptReplay.join certDb 48612 48613 48615 r48612 (OptReplay.join certDb 48613 48614 48615 r48613 r48614)))) (OptReplay.join certDb 48615 48621 48627 (OptReplay.join certDb 48615 48618 48621 (OptReplay.join certDb 48615 48616 48618 r48615 (OptReplay.join certDb 48616 48617 48618 r48616 r48617)) (OptReplay.join certDb 48618 48619 48621 r48618 (OptReplay.join certDb 48619 48620 48621 r48619 r48620))) (OptReplay.join certDb 48621 48624 48627 (OptReplay.join certDb 48621 48622 48624 r48621 (OptReplay.join certDb 48622 48623 48624 r48622 r48623)) (OptReplay.join certDb 48624 48625 48627 r48624 (OptReplay.join certDb 48625 48626 48627 r48625 r48626))))))) (OptReplay.join certDb 48627 48672 48717 (OptReplay.join certDb 48627 48649 48672 (OptReplay.join certDb 48627 48638 48649 (OptReplay.join certDb 48627 48632 48638 (OptReplay.join certDb 48627 48629 48632 (OptReplay.join certDb 48627 48628 48629 r48627 r48628) (OptReplay.join certDb 48629 48630 48632 r48629 (OptReplay.join certDb 48630 48631 48632 r48630 r48631))) (OptReplay.join certDb 48632 48635 48638 (OptReplay.join certDb 48632 48633 48635 r48632 (OptReplay.join certDb 48633 48634 48635 r48633 r48634)) (OptReplay.join certDb 48635 48636 48638 r48635 (OptReplay.join certDb 48636 48637 48638 r48636 r48637)))) (OptReplay.join certDb 48638 48643 48649 (OptReplay.join certDb 48638 48640 48643 (OptReplay.join certDb 48638 48639 48640 r48638 r48639) (OptReplay.join certDb 48640 48641 48643 r48640 (OptReplay.join certDb 48641 48642 48643 r48641 r48642))) (OptReplay.join certDb 48643 48646 48649 (OptReplay.join certDb 48643 48644 48646 r48643 (OptReplay.join certDb 48644 48645 48646 r48644 r48645)) (OptReplay.join certDb 48646 48647 48649 r48646 (OptReplay.join certDb 48647 48648 48649 r48647 r48648))))) (OptReplay.join certDb 48649 48660 48672 (OptReplay.join certDb 48649 48654 48660 (OptReplay.join certDb 48649 48651 48654 (OptReplay.join certDb 48649 48650 48651 r48649 r48650) (OptReplay.join certDb 48651 48652 48654 r48651 (OptReplay.join certDb 48652 48653 48654 r48652 r48653))) (OptReplay.join certDb 48654 48657 48660 (OptReplay.join certDb 48654 48655 48657 r48654 (OptReplay.join certDb 48655 48656 48657 r48655 r48656)) (OptReplay.join certDb 48657 48658 48660 r48657 (OptReplay.join certDb 48658 48659 48660 r48658 r48659)))) (OptReplay.join certDb 48660 48666 48672 (OptReplay.join certDb 48660 48663 48666 (OptReplay.join certDb 48660 48661 48663 r48660 (OptReplay.join certDb 48661 48662 48663 r48661 r48662)) (OptReplay.join certDb 48663 48664 48666 r48663 (OptReplay.join certDb 48664 48665 48666 r48664 r48665))) (OptReplay.join certDb 48666 48669 48672 (OptReplay.join certDb 48666 48667 48669 r48666 (OptReplay.join certDb 48667 48668 48669 r48667 r48668)) (OptReplay.join certDb 48669 48670 48672 r48669 (OptReplay.join certDb 48670 48671 48672 r48670 r48671)))))) (OptReplay.join certDb 48672 48694 48717 (OptReplay.join certDb 48672 48683 48694 (OptReplay.join certDb 48672 48677 48683 (OptReplay.join certDb 48672 48674 48677 (OptReplay.join certDb 48672 48673 48674 r48672 r48673) (OptReplay.join certDb 48674 48675 48677 r48674 (OptReplay.join certDb 48675 48676 48677 r48675 r48676))) (OptReplay.join certDb 48677 48680 48683 (OptReplay.join certDb 48677 48678 48680 r48677 (OptReplay.join certDb 48678 48679 48680 r48678 r48679)) (OptReplay.join certDb 48680 48681 48683 r48680 (OptReplay.join certDb 48681 48682 48683 r48681 r48682)))) (OptReplay.join certDb 48683 48688 48694 (OptReplay.join certDb 48683 48685 48688 (OptReplay.join certDb 48683 48684 48685 r48683 r48684) (OptReplay.join certDb 48685 48686 48688 r48685 (OptReplay.join certDb 48686 48687 48688 r48686 r48687))) (OptReplay.join certDb 48688 48691 48694 (OptReplay.join certDb 48688 48689 48691 r48688 (OptReplay.join certDb 48689 48690 48691 r48689 r48690)) (OptReplay.join certDb 48691 48692 48694 r48691 (OptReplay.join certDb 48692 48693 48694 r48692 r48693))))) (OptReplay.join certDb 48694 48705 48717 (OptReplay.join certDb 48694 48699 48705 (OptReplay.join certDb 48694 48696 48699 (OptReplay.join certDb 48694 48695 48696 r48694 r48695) (OptReplay.join certDb 48696 48697 48699 r48696 (OptReplay.join certDb 48697 48698 48699 r48697 r48698))) (OptReplay.join certDb 48699 48702 48705 (OptReplay.join certDb 48699 48700 48702 r48699 (OptReplay.join certDb 48700 48701 48702 r48700 r48701)) (OptReplay.join certDb 48702 48703 48705 r48702 (OptReplay.join certDb 48703 48704 48705 r48703 r48704)))) (OptReplay.join certDb 48705 48711 48717 (OptReplay.join certDb 48705 48708 48711 (OptReplay.join certDb 48705 48706 48708 r48705 (OptReplay.join certDb 48706 48707 48708 r48706 r48707)) (OptReplay.join certDb 48708 48709 48711 r48708 (OptReplay.join certDb 48709 48710 48711 r48709 r48710))) (OptReplay.join certDb 48711 48714 48717 (OptReplay.join certDb 48711 48712 48714 r48711 (OptReplay.join certDb 48712 48713 48714 r48712 r48713)) (OptReplay.join certDb 48714 48715 48717 r48714 (OptReplay.join certDb 48715 48716 48717 r48715 r48716))))))))))))

example : OptReplay.Span certDb 45837 48717 := @solution

#print axioms solution
