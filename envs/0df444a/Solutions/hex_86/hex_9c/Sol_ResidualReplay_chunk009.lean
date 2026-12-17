-- Prove2me | solution 1 for ResidualReplay.chunk009
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T17:19:06.109654+00:00
-- url     : https://prove2.me/submissions/8f4a449f-a360-4334-a11f-1b65bdde005d

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r48717 : OptReplay.Span certDb 48717 48718 :=
  OptReplay.advanceRup certDb 48717 [(48705,307), (20045,371), (48716,363), (13950,274), (23548,323), (7504,354), (3549,379), (42143,291), (7345,122), (13973,66), (43463,512)] (by decide +kernel)
private theorem r48718 : OptReplay.Span certDb 48718 48719 :=
  OptReplay.advanceRup certDb 48718 [(7278,266), (48714,331), (7324,74), (38776,115), (48705,307), (48715,259), (48717,346), (4879,275), (23039,363), (13950,512)] (by decide +kernel)
private theorem r48719 : OptReplay.Span certDb 48719 48720 :=
  OptReplay.advanceRup certDb 48719 [(43201,107), (41850,512)] (by decide +kernel)
private theorem r48720 : OptReplay.Span certDb 48720 48721 :=
  OptReplay.advanceRup certDb 48720 [(7315,314), (48718,512)] (by decide +kernel)
private theorem r48721 : OptReplay.Span certDb 48721 48722 :=
  OptReplay.advanceRup certDb 48721 [(5482,241), (47232,512)] (by decide +kernel)
private theorem r48722 : OptReplay.Span certDb 48722 48723 :=
  OptReplay.advanceRup certDb 48722 [(23674,368), (4103,512)] (by decide +kernel)
private theorem r48723 : OptReplay.Span certDb 48723 48724 :=
  OptReplay.advanceRup certDb 48723 [(42061,239), (917,199), (41600,327), (7435,366), (25330,287), (38837,512)] (by decide +kernel)
private theorem r48724 : OptReplay.Span certDb 48724 48725 :=
  OptReplay.advanceRup certDb 48724 [(865,143), (632,303), (7391,174), (5826,167), (7381,294), (13994,262), (4963,512)] (by decide +kernel)
private theorem r48725 : OptReplay.Span certDb 48725 48726 :=
  OptReplay.advanceRup certDb 48725 [(1090,15), (47637,95), (18587,30), (1088,55), (37949,103), (37002,79), (37969,110), (6539,71), (6481,47), (34561,62), (6480,512)] (by decide +kernel)
private theorem r48726 : OptReplay.Span certDb 48726 48727 :=
  OptReplay.advanceRup certDb 48726 [(5793,231), (5807,223), (863,191), (814,247), (47637,95), (1090,15), (18587,30), (1255,220), (48725,87), (37054,103), (37957,79), (1258,228), (1249,204), (35284,512)] (by decide +kernel)
private theorem r48727 : OptReplay.Span certDb 48727 48728 :=
  OptReplay.advanceRup certDb 48727 [(814,247), (1264,244), (5793,231), (5827,175), (863,191), (39544,86), (39339,63), (37949,103), (45684,110), (1246,188), (1258,228), (45000,95), (35865,79), (48503,512)] (by decide +kernel)
private theorem r48728 : OptReplay.Span certDb 48728 48729 :=
  OptReplay.advanceRup certDb 48728 [(5827,175), (41269,214), (814,247), (48726,119), (1264,244), (48727,31), (39655,62), (47544,47), (33582,55), (33724,71), (7273,102), (1152,95), (6878,79), (36453,86), (37699,111), (41810,512)] (by decide +kernel)
private theorem r48729 : OptReplay.Span certDb 48729 48730 :=
  OptReplay.advanceRup certDb 48729 [(5793,231), (48728,6), (45746,71), (34627,87), (1217,47), (38304,95), (44452,111), (27225,103), (25741,15), (38356,55), (34831,31), (34094,237), (34095,512)] (by decide +kernel)
private theorem r48730 : OptReplay.Span certDb 48730 48731 :=
  OptReplay.advanceRup certDb 48730 [(45746,71), (36206,118), (1255,220), (24374,78), (35293,110), (37059,512)] (by decide +kernel)
private theorem r48731 : OptReplay.Span certDb 48731 48732 :=
  OptReplay.advanceRup certDb 48731 [(5793,231), (5807,223), (5827,175), (863,191), (814,247), (35261,78), (44845,512)] (by decide +kernel)
private theorem r48732 : OptReplay.Span certDb 48732 48733 :=
  OptReplay.advanceRup certDb 48732 [(5827,175), (814,247), (1264,244), (778,253), (34074,212), (5660,205), (5662,173), (1249,78), (1243,46), (23484,512)] (by decide +kernel)
private theorem r48733 : OptReplay.Span certDb 48733 48734 :=
  OptReplay.advanceRup certDb 48733 [(45746,71), (5793,231), (5807,223), (5827,175), (814,247), (48730,94), (48732,118), (6531,47), (48731,111), (1243,172), (36660,236), (35293,221), (33704,213), (33008,512)] (by decide +kernel)
private theorem r48734 : OptReplay.Span certDb 48734 48735 :=
  OptReplay.advanceRup certDb 48734 [(5793,231), (5807,223), (5827,175), (814,247), (48733,229), (1258,102), (48310,95), (46573,55), (36206,118), (33556,47), (1255,220), (24374,78), (48731,111), (29161,15), (1243,172), (48561,236), (17538,512)] (by decide +kernel)
private theorem r48735 : OptReplay.Span certDb 48735 48736 :=
  OptReplay.advanceRup certDb 48735 [(37514,79), (20463,103), (26561,47), (38393,119), (1249,204), (1258,228), (1243,172), (1264,244), (5664,512)] (by decide +kernel)
private theorem r48736 : OptReplay.Span certDb 48736 48737 :=
  OptReplay.advanceRup certDb 48736 [(5793,231), (5807,223), (5827,175), (814,247), (45746,71), (48735,87), (48734,30), (1135,103), (1258,228), (48732,118), (38003,55), (46341,78), (38487,111), (1148,95), (35293,221), (1255,512)] (by decide +kernel)
private theorem r48737 : OptReplay.Span certDb 48737 48738 :=
  OptReplay.advanceRup certDb 48737 [(46556,15), (7271,46), (1147,95), (44870,63), (1185,55), (34197,512)] (by decide +kernel)
private theorem r48738 : OptReplay.Span certDb 48738 48739 :=
  OptReplay.advanceRup certDb 48738 [(48736,7), (7272,70), (48729,39), (5793,231), (5807,223), (863,191), (814,247), (1258,228), (48737,79), (1249,204), (35284,221), (1255,94), (32550,63), (46555,55), (1246,188), (42181,512)] (by decide +kernel)
private theorem r48739 : OptReplay.Span certDb 48739 48740 :=
  OptReplay.advanceRup certDb 48739 [(7272,70), (48310,95), (37792,79), (34982,63), (1255,220), (1249,204), (1246,188), (33281,512)] (by decide +kernel)
private theorem r48740 : OptReplay.Span certDb 48740 48741 :=
  OptReplay.advanceRup certDb 48740 [(48736,7), (5793,231), (5807,223), (863,191), (814,247), (48739,103), (1258,228), (48738,119), (48732,512)] (by decide +kernel)
private theorem r48741 : OptReplay.Span certDb 48741 48742 :=
  OptReplay.advanceRup certDb 48741 [(48736,7), (48729,39), (5793,231), (5807,223), (863,191), (814,247), (48740,86), (20164,95), (37949,103), (37951,118), (1255,220), (1258,228), (37002,79), (35284,205), (1249,512)] (by decide +kernel)
private theorem r48742 : OptReplay.Span certDb 48742 48743 :=
  OptReplay.advanceRup certDb 48742 [(7273,102), (48310,95), (18587,14), (46556,71), (7300,62), (7272,86), (6515,47), (1086,55), (37002,79), (35354,245), (36683,157), (37000,512)] (by decide +kernel)
private theorem r48743 : OptReplay.Span certDb 48743 48744 :=
  OptReplay.advanceRup certDb 48743 [(48549,237), (33774,512)] (by decide +kernel)
private theorem r48744 : OptReplay.Span certDb 48744 48745 :=
  OptReplay.advanceRup certDb 48744 [(865,143), (5827,175), (41292,166), (41269,214), (5793,231), (5807,223), (5351,255), (863,191), (814,247), (48729,39), (48736,7), (48741,31), (7273,102), (48310,95), (18587,14), (1255,220), (46556,71), (7300,62), (47370,111), (48742,119), (1264,244), (36480,253), (48743,205), (1249,78), (23484,47), (35307,189), (35310,237), (16477,512)] (by decide +kernel)
private theorem r48745 : OptReplay.Span certDb 48745 48746 :=
  OptReplay.advanceRup certDb 48745 [(42192,39), (865,143), (5827,175), (41292,166), (5807,223), (863,191), (814,247), (41563,94), (37959,7), (35813,87), (23639,111), (1128,71), (6856,63), (1246,188), (39520,197), (33253,236), (5652,157), (42694,205), (44799,512)] (by decide +kernel)
private theorem r48746 : OptReplay.Span certDb 48746 48747 :=
  OptReplay.advanceRup certDb 48746 [(41855,82), (48719,19), (48711,512)] (by decide +kernel)
private theorem r48747 : OptReplay.Span certDb 48747 48748 :=
  OptReplay.advanceRup certDb 48747 [(280,401), (279,425), (7369,404), (7488,426), (41778,469), (27415,467), (1251,512)] (by decide +kernel)
private theorem r48748 : OptReplay.Span certDb 48748 48749 :=
  OptReplay.advanceRup certDb 48748 [(27317,451), (7488,424), (44123,449), (7502,512)] (by decide +kernel)
private theorem r48749 : OptReplay.Span certDb 48749 48750 :=
  OptReplay.advanceRup certDb 48749 [(674,267), (43398,347), (672,307), (39134,370), (3481,512)] (by decide +kernel)
private theorem r48750 : OptReplay.Span certDb 48750 48751 :=
  OptReplay.advanceRup certDb 48750 [(7342,114), (13979,122), (1065,107), (32779,19), (16569,512)] (by decide +kernel)
private theorem r48751 : OptReplay.Span certDb 48751 48752 :=
  OptReplay.advanceRup certDb 48751 [(7278,266), (25076,275), (426,315), (3584,339), (3613,299), (20058,363), (23113,371), (7342,114), (48750,42), (1124,107), (32744,19), (16569,512)] (by decide +kernel)
private theorem r48752 : OptReplay.Span certDb 48752 48753 :=
  OptReplay.advanceRup certDb 48752 [(45711,421), (46743,444), (44830,460), (25292,477), (40786,453), (352,397), (44143,413), (40162,405), (2575,485), (37457,469), (37843,512)] (by decide +kernel)
private theorem r48753 : OptReplay.Span certDb 48753 48754 :=
  OptReplay.advanceRup certDb 48753 [(1254,474), (38508,3), (34818,411), (47679,10), (1236,26), (40774,512)] (by decide +kernel)
private theorem r48754 : OptReplay.Span certDb 48754 48755 :=
  OptReplay.advanceRup certDb 48754 [(1251,82), (48753,90), (44651,123), (38485,115), (26201,512)] (by decide +kernel)
private theorem r48755 : OptReplay.Span certDb 48755 48756 :=
  OptReplay.advanceRup certDb 48755 [(33436,74), (41803,512)] (by decide +kernel)
private theorem r48756 : OptReplay.Span certDb 48756 48757 :=
  OptReplay.advanceRup certDb 48756 [(48752,429), (1242,426), (27415,467), (1251,82), (48755,19), (45723,451), (48754,461), (46013,397), (7543,512)] (by decide +kernel)
private theorem r48757 : OptReplay.Span certDb 48757 48758 :=
  OptReplay.advanceRup certDb 48757 [(48752,429), (1242,426), (27415,467), (45711,421), (1251,82), (48755,19), (48756,412), (323,437), (33449,500), (40406,493), (1905,485), (35997,115), (40493,75), (38742,26), (37271,512)] (by decide +kernel)
private theorem r48758 : OptReplay.Span certDb 48758 48759 :=
  OptReplay.advanceRup certDb 48758 [(45723,451), (27415,467), (21381,402), (48752,429), (45711,421), (32761,493), (46235,397), (1260,490), (24943,413), (7543,460), (28426,419), (32679,459), (2393,411), (1239,34), (1236,26), (24641,19), (23374,115), (40774,11), (7279,512)] (by decide +kernel)
private theorem r48759 : OptReplay.Span certDb 48759 48760 :=
  OptReplay.advanceRup certDb 48759 [(45723,451), (48752,429), (1242,426), (27415,467), (21381,402), (48758,469), (1251,82), (48757,404), (48755,19), (367,413), (42776,493), (22430,460), (1260,490), (48753,90), (100,499), (38485,115), (37905,75), (20403,98), (37834,58), (34538,512)] (by decide +kernel)
private theorem r48760 : OptReplay.Span certDb 48760 48761 :=
  OptReplay.advanceRup certDb 48760 [(48752,429), (1242,426), (27415,467), (48759,476), (23624,405), (38361,509), (2735,469), (1251,82), (48755,19), (37906,91), (38508,3), (47679,10), (40774,27), (38521,493), (38742,114), (35997,512)] (by decide +kernel)
private theorem r48761 : OptReplay.Span certDb 48761 48762 :=
  OptReplay.advanceRup certDb 48761 [(27415,467), (21381,402), (3211,419), (332,443), (34808,475), (7553,512)] (by decide +kernel)
private theorem r48762 : OptReplay.Span certDb 48762 48763 :=
  OptReplay.advanceRup certDb 48762 [(45723,451), (45711,421), (48752,429), (1242,426), (27415,467), (38362,507), (21381,402), (48760,445), (41729,492), (39782,509), (40785,405), (40406,413), (7548,436), (39861,476), (48761,411), (1236,26), (21382,482), (40774,11), (37271,74), (46253,499), (41993,83), (47582,91), (44179,123), (7329,114), (1251,468), (32782,459), (45716,512)] (by decide +kernel)
private theorem r48763 : OptReplay.Span certDb 48763 48764 :=
  OptReplay.advanceRup certDb 48763 [(36206,118), (24374,30), (46341,512)] (by decide +kernel)
private theorem r48764 : OptReplay.Span certDb 48764 48765 :=
  OptReplay.advanceRup certDb 48764 [(41778,469), (40157,429), (36569,512)] (by decide +kernel)
private theorem r48765 : OptReplay.Span certDb 48765 48766 :=
  OptReplay.advanceRup certDb 48765 [(34689,27), (36817,99), (26333,123), (41898,19), (47672,410), (23602,491), (34466,512)] (by decide +kernel)
private theorem r48766 : OptReplay.Span certDb 48766 48767 :=
  OptReplay.advanceRup certDb 48766 [(3211,427), (2809,475), (37976,466), (47627,512)] (by decide +kernel)
private theorem r48767 : OptReplay.Span certDb 48767 48768 :=
  OptReplay.advanceRup certDb 48767 [(46595,395), (34689,27), (35847,11), (36817,99), (26333,123), (41898,19), (22665,501), (22389,507), (32613,443), (48766,411), (45655,467), (7541,474), (1251,468), (47668,512)] (by decide +kernel)
private theorem r48768 : OptReplay.Span certDb 48768 48769 :=
  OptReplay.advanceRup certDb 48768 [(36817,99), (26333,123), (41898,19), (45049,67), (7269,2), (34689,27), (48767,458), (47672,410), (2047,499), (48765,512)] (by decide +kernel)
private theorem r48769 : OptReplay.Span certDb 48769 48770 :=
  OptReplay.advanceRup certDb 48769 [(818,215), (36328,239), (33310,191), (1252,212), (1261,236), (1246,188), (41773,512)] (by decide +kernel)
private theorem r48770 : OptReplay.Span certDb 48770 48771 :=
  OptReplay.advanceRup certDb 48770 [(46159,207), (48769,223), (1255,220), (47593,157), (1237,158), (46618,231), (1258,228), (33221,236), (47058,149), (5829,213), (47090,512)] (by decide +kernel)
private theorem r48771 : OptReplay.Span certDb 48771 48772 :=
  OptReplay.advanceRup certDb 48771 [(37182,191), (5796,151), (5776,231), (1246,188), (41280,158), (1258,228), (41839,512)] (by decide +kernel)
private theorem r48772 : OptReplay.Span certDb 48772 48773 :=
  OptReplay.advanceRup certDb 48772 [(1261,236), (38798,221), (22851,512)] (by decide +kernel)
private theorem r48773 : OptReplay.Span certDb 48773 48774 :=
  OptReplay.advanceRup certDb 48773 [(38778,175), (35486,167), (42160,512)] (by decide +kernel)
private theorem r48774 : OptReplay.Span certDb 48774 48775 :=
  OptReplay.advanceRup certDb 48774 [(1252,212), (48773,239), (1261,236), (48772,245), (38798,221), (22855,173), (1264,246), (44191,207), (38799,191), (41269,174), (1246,188), (32459,181), (22842,140), (40076,158), (44163,157), (5610,151), (8886,512)] (by decide +kernel)
private theorem r48775 : OptReplay.Span certDb 48775 48776 :=
  OptReplay.advanceRup certDb 48775 [(48774,214), (818,247), (48771,239), (1264,244), (48772,512)] (by decide +kernel)
private theorem r48776 : OptReplay.Span certDb 48776 48777 :=
  OptReplay.advanceRup certDb 48776 [(45001,255), (1109,111), (41368,95), (1169,87), (1185,55), (38397,15), (34845,103), (48540,63), (47544,126), (40779,119), (32079,22), (48775,223), (1255,220), (42189,71), (1261,236), (44910,245), (44934,159), (38989,189), (1264,246), (43519,207), (1237,156), (33309,196), (5856,512)] (by decide +kernel)
private theorem r48777 : OptReplay.Span certDb 48777 48778 :=
  OptReplay.advanceRup certDb 48777 [(46159,207), (814,151), (5568,191), (815,143), (47518,231), (1246,188), (41280,158), (1258,228), (38989,237), (33221,512)] (by decide +kernel)
private theorem r48778 : OptReplay.Span certDb 48778 48779 :=
  OptReplay.advanceRup certDb 48778 [(47544,126), (40779,119), (1109,111), (41368,95), (1169,87), (1185,55), (38397,15), (34845,103), (48540,63), (32079,22), (48775,223), (1255,220), (36480,253), (42189,71), (48776,238), (48777,247), (1264,244), (38796,237), (44194,190), (863,151), (36486,207), (44195,189), (7397,172), (22860,196), (5681,181), (5657,229), (40069,158), (1258,230), (5786,512)] (by decide +kernel)
private theorem r48779 : OptReplay.Span certDb 48779 48780 :=
  OptReplay.advanceRup certDb 48779 [(35889,207), (48744,159), (5806,223), (7368,512)] (by decide +kernel)
private theorem r48780 : OptReplay.Span certDb 48780 48781 :=
  OptReplay.advanceRup certDb 48780 [(1243,172), (1252,214), (45001,255), (17537,190), (5446,253), (43686,512)] (by decide +kernel)
private theorem r48781 : OptReplay.Span certDb 48781 48782 :=
  OptReplay.advanceRup certDb 48781 [(7570,496), (7558,456), (2144,512)] (by decide +kernel)
private theorem r48782 : OptReplay.Span certDb 48782 48783 :=
  OptReplay.advanceRup certDb 48782 [(864,175), (865,151), (859,207), (37408,223), (815,247), (1243,172), (1234,148), (1255,220), (35293,230), (47012,213), (34884,159), (33967,252), (41280,190), (5446,165), (41094,167), (1240,512)] (by decide +kernel)
private theorem r48783 : OptReplay.Span certDb 48783 48784 :=
  OptReplay.advanceRup certDb 48783 [(1029,169), (44821,225), (48601,209), (41642,232), (44824,201), (43484,512)] (by decide +kernel)
private theorem r48784 : OptReplay.Span certDb 48784 48785 :=
  OptReplay.advanceRup certDb 48784 [(43484,168), (5895,225), (5560,249), (5725,241), (44220,512)] (by decide +kernel)
private theorem r48785 : OptReplay.Span certDb 48785 48786 :=
  OptReplay.advanceRup certDb 48785 [(357,425), (362,393), (204,409), (116,497), (23726,441), (34717,401), (7546,512)] (by decide +kernel)
private theorem r48786 : OptReplay.Span certDb 48786 48787 :=
  OptReplay.advanceRup certDb 48786 [(26803,339), (7512,512)] (by decide +kernel)
private theorem r48787 : OptReplay.Span certDb 48787 48788 :=
  OptReplay.advanceRup certDb 48787 [(40383,232), (5915,512)] (by decide +kernel)
private theorem r48788 : OptReplay.Span certDb 48788 48789 :=
  OptReplay.advanceRup certDb 48788 [(18297,320), (28492,512)] (by decide +kernel)
private theorem r48789 : OptReplay.Span certDb 48789 48790 :=
  OptReplay.advanceRup certDb 48789 [(38774,323), (31812,291), (7319,70), (7296,38), (42189,512)] (by decide +kernel)
private theorem r48790 : OptReplay.Span certDb 48790 48791 :=
  OptReplay.advanceRup certDb 48790 [(47592,133), (7353,140), (936,221), (5848,229), (829,245), (48507,512)] (by decide +kernel)
private theorem r48791 : OptReplay.Span certDb 48791 48792 :=
  OptReplay.advanceRup certDb 48791 [(47522,215), (765,255), (44883,119), (38985,7), (38778,223), (7272,22), (7425,246), (38784,512)] (by decide +kernel)
private theorem r48792 : OptReplay.Span certDb 48792 48793 :=
  OptReplay.advanceRup certDb 48792 [(38794,23), (37950,102), (26813,7), (1053,95), (24483,62), (1168,55), (24260,14), (6316,512)] (by decide +kernel)
private theorem r48793 : OptReplay.Span certDb 48793 48794 :=
  OptReplay.advanceRup certDb 48793 [(8612,213), (35934,512)] (by decide +kernel)
private theorem r48794 : OptReplay.Span certDb 48794 48795 :=
  OptReplay.advanceRup certDb 48794 [(43535,149), (6073,221), (5843,229), (5655,245), (40610,181), (5877,197), (48518,512)] (by decide +kernel)
private theorem r48795 : OptReplay.Span certDb 48795 48796 :=
  OptReplay.advanceRup certDb 48795 [(23622,55), (6316,15), (7312,306), (7278,266), (25079,512)] (by decide +kernel)
private theorem r48796 : OptReplay.Span certDb 48796 48797 :=
  OptReplay.advanceRup certDb 48796 [(40516,255), (44883,119), (46560,95), (36317,103), (34861,55), (42591,174), (44193,207), (38988,223), (41623,150), (7425,214), (6113,512)] (by decide +kernel)
private theorem r48797 : OptReplay.Span certDb 48797 48798 :=
  OptReplay.advanceRup certDb 48797 [(48788,265), (35985,305), (434,361), (7360,136), (41271,176), (7435,232), (39801,512)] (by decide +kernel)
private theorem r48798 : OptReplay.Span certDb 48798 48799 :=
  OptReplay.advanceRup certDb 48798 [(812,153), (7377,280), (3726,321), (444,313), (7409,192), (7405,184), (23607,241), (38842,512)] (by decide +kernel)
private theorem r48799 : OptReplay.Span certDb 48799 48800 :=
  OptReplay.advanceRup certDb 48799 [(48785,432), (201,512)] (by decide +kernel)
private theorem r48800 : OptReplay.Span certDb 48800 48801 :=
  OptReplay.advanceRup certDb 48800 [(33537,31), (48792,512)] (by decide +kernel)
private theorem r48801 : OptReplay.Span certDb 48801 48802 :=
  OptReplay.advanceRup certDb 48801 [(6714,95), (44452,39), (13973,512)] (by decide +kernel)
private theorem r48802 : OptReplay.Span certDb 48802 48803 :=
  OptReplay.advanceRup certDb 48802 [(582,281), (34914,377), (578,321), (7377,152), (7443,248), (7409,192), (5554,512)] (by decide +kernel)
private theorem r48803 : OptReplay.Span certDb 48803 48804 :=
  OptReplay.advanceRup certDb 48803 [(28486,451), (28552,490), (25785,512)] (by decide +kernel)
private theorem r48804 : OptReplay.Span certDb 48804 48805 :=
  OptReplay.advanceRup certDb 48804 [(28486,451), (21381,466), (48803,394), (2358,475), (33475,419), (46328,512)] (by decide +kernel)
private theorem r48805 : OptReplay.Span certDb 48805 48806 :=
  OptReplay.advanceRup certDb 48805 [(742,265), (7360,136), (33969,281), (7420,208), (45608,512)] (by decide +kernel)
private theorem r48806 : OptReplay.Span certDb 48806 48807 :=
  OptReplay.advanceRup certDb 48806 [(742,265), (693,321), (7360,136), (7409,192), (48805,336), (38043,280), (5061,313), (38038,329), (23662,369), (7405,184), (7439,240), (21807,512)] (by decide +kernel)
private theorem r48807 : OptReplay.Span certDb 48807 48808 :=
  OptReplay.advanceRup certDb 48807 [(45685,22), (34843,512)] (by decide +kernel)
private theorem r48808 : OptReplay.Span certDb 48808 48809 :=
  OptReplay.advanceRup certDb 48808 [(43126,19), (34678,75), (38690,512)] (by decide +kernel)
private theorem r48809 : OptReplay.Span certDb 48809 48810 :=
  OptReplay.advanceRup certDb 48809 [(1220,43), (39267,107), (48808,83), (48709,19), (48599,51), (7306,74), (1260,492), (1251,468), (7194,27), (40349,413), (1236,512)] (by decide +kernel)
private theorem r48810 : OptReplay.Span certDb 48810 48811 :=
  OptReplay.advanceRup certDb 48810 [(23652,51), (7269,66), (28449,11), (45049,107), (1158,91), (47679,42), (41472,512)] (by decide +kernel)
private theorem r48811 : OptReplay.Span certDb 48811 48812 :=
  OptReplay.advanceRup certDb 48811 [(48807,39), (37514,79), (20463,103), (1249,204), (42830,189), (44419,63), (1246,512)] (by decide +kernel)
private theorem r48812 : OptReplay.Span certDb 48812 48813 :=
  OptReplay.advanceRup certDb 48812 [(45746,71), (5845,237), (5990,189), (900,197), (1261,110), (44692,62), (6755,512)] (by decide +kernel)
private theorem r48813 : OptReplay.Span certDb 48813 48814 :=
  OptReplay.advanceRup certDb 48813 [(32550,95), (23558,47), (33702,512)] (by decide +kernel)
private theorem r48814 : OptReplay.Span certDb 48814 48815 :=
  OptReplay.advanceRup certDb 48814 [(48807,39), (45746,71), (47012,213), (1059,127), (29335,15), (1225,23), (1135,103), (33939,87), (1252,214), (45001,255), (41279,230), (48813,63), (20454,79), (33494,119), (29020,110), (7300,94), (1264,244), (17251,173), (33395,205), (838,181), (7396,512)] (by decide +kernel)
private theorem r48815 : OptReplay.Span certDb 48815 48816 :=
  OptReplay.advanceRup certDb 48815 [(47012,213), (43539,78), (43544,95), (21801,237), (36206,118), (32498,62), (1261,110), (47013,512)] (by decide +kernel)
private theorem r48816 : OptReplay.Span certDb 48816 48817 :=
  OptReplay.advanceRup certDb 48816 [(47012,213), (48815,157), (1252,214), (1237,158), (44934,512)] (by decide +kernel)
private theorem r48817 : OptReplay.Span certDb 48817 48818 :=
  OptReplay.advanceRup certDb 48817 [(44934,215), (1261,236), (40029,191), (47105,207), (41269,174), (33815,167), (41267,230), (1240,164), (43677,188), (39628,228), (21600,512)] (by decide +kernel)
private theorem r48818 : OptReplay.Span certDb 48818 48819 :=
  OptReplay.advanceRup certDb 48818 [(48817,246), (5610,223), (5634,167), (1255,220), (1240,164), (39639,512)] (by decide +kernel)
private theorem r48819 : OptReplay.Span certDb 48819 48820 :=
  OptReplay.advanceRup certDb 48819 [(48763,78), (36206,118), (37002,87), (44934,215), (1252,212), (42552,23), (48816,149), (1234,150), (48807,39), (44857,191), (5599,231), (5610,223), (5634,167), (5626,207), (7414,198), (1255,220), (1240,164), (19227,229), (786,253), (6056,173), (1258,102), (34721,127), (33556,47), (8889,512)] (by decide +kernel)
private theorem r48820 : OptReplay.Span certDb 48820 48821 :=
  OptReplay.advanceRup certDb 48820 [(1185,55), (6897,103), (8895,512)] (by decide +kernel)
private theorem r48821 : OptReplay.Span certDb 48821 48822 :=
  OptReplay.advanceRup certDb 48821 [(48807,39), (42552,23), (48763,78), (36206,118), (37002,87), (48816,149), (1234,150), (44934,215), (47013,111), (1261,236), (48819,247), (40029,191), (47105,207), (33815,167), (1240,164), (41267,230), (1252,212), (48818,156), (786,253), (37442,181), (6056,173), (5968,229), (48820,47), (8889,126), (45589,55), (34721,103), (8895,512)] (by decide +kernel)
private theorem r48822 : OptReplay.Span certDb 48822 48823 :=
  OptReplay.advanceRup certDb 48822 [(44226,190), (38605,214), (6113,151), (5630,247), (41623,512)] (by decide +kernel)
private theorem r48823 : OptReplay.Span certDb 48823 48824 :=
  OptReplay.advanceRup certDb 48823 [(48822,175), (42774,246), (41495,255), (41269,206), (43521,512)] (by decide +kernel)
private theorem r48824 : OptReplay.Span certDb 48824 48825 :=
  OptReplay.advanceRup certDb 48824 [(48348,129), (7348,168), (5558,177), (5492,241), (7382,512)] (by decide +kernel)
private theorem r48825 : OptReplay.Span certDb 48825 48826 :=
  OptReplay.advanceRup certDb 48825 [(719,295), (695,319), (632,343), (7487,350), (3801,375), (4783,287), (7468,366), (7458,262), (4192,359), (42633,512)] (by decide +kernel)
private theorem r48826 : OptReplay.Span certDb 48826 48827 :=
  OptReplay.advanceRup certDb 48826 [(40365,217), (7383,512)] (by decide +kernel)
private theorem r48827 : OptReplay.Span certDb 48827 48828 :=
  OptReplay.advanceRup certDb 48827 [(35186,449), (34903,480), (116,512)] (by decide +kernel)
private theorem r48828 : OptReplay.Span certDb 48828 48829 :=
  OptReplay.advanceRup certDb 48828 [(690,275), (27415,467), (46540,395), (38362,507), (7522,370), (42251,267), (3489,379), (3977,363), (31725,505), (7524,512)] (by decide +kernel)
private theorem r48829 : OptReplay.Span certDb 48829 48830 :=
  OptReplay.advanceRup certDb 48829 [(41778,469), (48452,493), (40120,461), (46489,421), (26567,512)] (by decide +kernel)
private theorem r48830 : OptReplay.Span certDb 48830 48831 :=
  OptReplay.advanceRup certDb 48830 [(42029,19), (42337,99), (23629,43), (47679,106), (27426,115), (34470,75), (7342,118), (7324,78), (40102,512)] (by decide +kernel)
private theorem r48831 : OptReplay.Span certDb 48831 48832 :=
  OptReplay.advanceRup certDb 48831 [(48823,214), (48822,175), (45001,255), (865,239), (7399,190), (6114,167), (6029,223), (45814,207), (44923,127), (826,247), (24439,79), (39588,63), (40357,111), (42192,39), (1249,204), (1261,236), (1240,164), (48548,94), (19356,70), (6998,512)] (by decide +kernel)
private theorem r48832 : OptReplay.Span certDb 48832 48833 :=
  OptReplay.advanceRup certDb 48832 [(47069,237), (47526,512)] (by decide +kernel)
private theorem r48833 : OptReplay.Span certDb 48833 48834 :=
  OptReplay.advanceRup certDb 48833 [(45711,421), (41729,492), (46253,512)] (by decide +kernel)
private theorem r48834 : OptReplay.Span certDb 48834 48835 :=
  OptReplay.advanceRup certDb 48834 [(1237,156), (35467,87), (1079,119), (47829,244), (44284,71), (45665,127), (42192,39), (35264,205), (7330,94), (39566,7), (1249,78), (23639,512)] (by decide +kernel)
private theorem r48835 : OptReplay.Span certDb 48835 48836 :=
  OptReplay.advanceRup certDb 48835 [(47012,213), (48823,214), (48822,175), (45001,255), (865,239), (7399,190), (6114,167), (6029,223), (1034,159), (41279,230), (45814,207), (826,247), (828,245), (876,141), (40718,181), (872,197), (21801,157), (1264,118), (1237,30), (35725,63), (48831,23), (44253,221), (48405,55), (8898,70), (36922,94), (33008,229), (8895,102), (35084,512)] (by decide +kernel)
private theorem r48836 : OptReplay.Span certDb 48836 48837 :=
  OptReplay.advanceRup certDb 48836 [(37795,103), (47013,63), (37059,79), (6477,95), (37406,55), (1249,204), (1255,220), (928,197), (37405,38), (8898,70), (34823,86), (6539,512)] (by decide +kernel)
private theorem r48837 : OptReplay.Span certDb 48837 48838 :=
  OptReplay.advanceRup certDb 48837 [(7330,86), (1255,220), (39339,63), (5675,205), (5677,197), (1249,78), (8898,70), (1108,512)] (by decide +kernel)
private theorem r48838 : OptReplay.Span certDb 48838 48839 :=
  OptReplay.advanceRup certDb 48838 [(48837,94), (1148,79), (32550,63), (46559,71), (1249,204), (8898,196), (5694,512)] (by decide +kernel)
private theorem r48839 : OptReplay.Span certDb 48839 48840 :=
  OptReplay.advanceRup certDb 48839 [(41949,127), (48836,119), (1264,244), (48838,512)] (by decide +kernel)
private theorem r48840 : OptReplay.Span certDb 48840 48841 :=
  OptReplay.advanceRup certDb 48840 [(48839,31), (1237,156), (37361,71), (43539,78), (43544,95), (48815,7), (7272,86), (45839,63), (46436,512)] (by decide +kernel)
private theorem r48841 : OptReplay.Span certDb 48841 48842 :=
  OptReplay.advanceRup certDb 48841 [(48823,214), (48822,175), (45001,255), (865,239), (7399,190), (6114,167), (6029,223), (45814,207), (826,247), (1034,159), (48835,237), (1261,110), (48840,22), (48831,31), (48834,512)] (by decide +kernel)
private theorem r48842 : OptReplay.Span certDb 48842 48843 :=
  OptReplay.advanceRup certDb 48842 [(1034,159), (826,247), (48823,214), (45814,207), (48822,175), (45001,255), (865,239), (7399,190), (6029,223), (48831,31), (48834,111), (1237,156), (6114,167), (35810,39), (39398,212), (1249,204), (1240,164), (39438,46), (5684,245), (957,197), (48548,94), (1264,118), (6531,7), (23559,63), (25097,71), (8898,512)] (by decide +kernel)
private theorem r48843 : OptReplay.Span certDb 48843 48844 :=
  OptReplay.advanceRup certDb 48843 [(48823,214), (48822,175), (45001,255), (865,239), (7399,190), (6114,167), (48841,149), (45814,207), (826,247), (1034,159), (48831,31), (48842,78), (1237,156), (40102,119), (35813,87), (1264,244), (827,229), (777,253), (5654,181), (5640,221), (36922,94), (1147,71), (39519,63), (39711,39), (24024,127), (45674,164), (8904,212), (33078,512)] (by decide +kernel)
private theorem r48844 : OptReplay.Span certDb 48844 48845 :=
  OptReplay.advanceRup certDb 48844 [(41629,47), (5858,173), (1243,512)] (by decide +kernel)
private theorem r48845 : OptReplay.Span certDb 48845 48846 :=
  OptReplay.advanceRup certDb 48845 [(1255,220), (48844,157), (7374,180), (40610,173), (37417,205), (37442,86), (1243,46), (1249,78), (1169,512)] (by decide +kernel)
private theorem r48846 : OptReplay.Span certDb 48846 48847 :=
  OptReplay.advanceRup certDb 48846 [(1255,220), (37417,181), (929,157), (7374,512)] (by decide +kernel)
private theorem r48847 : OptReplay.Span certDb 48847 48848 :=
  OptReplay.advanceRup certDb 48847 [(31838,307), (44596,512)] (by decide +kernel)
private theorem r48848 : OptReplay.Span certDb 48848 48849 :=
  OptReplay.advanceRup certDb 48848 [(1261,236), (48822,175), (48823,214), (45001,255), (7399,190), (44934,159), (1145,95), (1169,47), (1167,71), (37191,220), (1243,172), (46591,31), (5858,157), (1237,512)] (by decide +kernel)
private theorem r48849 : OptReplay.Span certDb 48849 48850 :=
  OptReplay.advanceRup certDb 48849 [(48823,214), (48822,175), (1243,172), (5858,221), (37191,94), (48310,22), (25385,512)] (by decide +kernel)
private theorem r48850 : OptReplay.Span certDb 48850 48851 :=
  OptReplay.advanceRup certDb 48850 [(32167,7), (37949,103), (46591,70), (45684,39), (33537,127), (30098,55), (32130,15), (43495,118), (24611,95), (7271,46), (47595,220), (6538,63), (48418,205), (36759,149), (1249,206), (48409,512)] (by decide +kernel)
private theorem r48851 : OptReplay.Span certDb 48851 48852 :=
  OptReplay.advanceRup certDb 48851 [(34439,71), (7321,102), (37117,63), (37196,244), (33276,512)] (by decide +kernel)
private theorem r48852 : OptReplay.Span certDb 48852 48853 :=
  OptReplay.advanceRup certDb 48852 [(1261,236), (48823,214), (45001,255), (44934,159), (41279,230), (48822,175), (7399,190), (48848,79), (32167,7), (48850,31), (34439,71), (1237,156), (7321,102), (48849,46), (34845,39), (1172,55), (40667,119), (48851,95), (7282,14), (46436,62), (37900,23), (45642,512)] (by decide +kernel)
private theorem r48853 : OptReplay.Span certDb 48853 48854 :=
  OptReplay.advanceRup certDb 48853 [(48822,175), (48823,214), (45001,255), (7399,190), (44934,159), (46577,70), (31332,55), (33276,245), (1264,246), (33845,204), (826,151), (33788,512)] (by decide +kernel)
private theorem r48854 : OptReplay.Span certDb 48854 48855 :=
  OptReplay.advanceRup certDb 48854 [(424,259), (44269,355), (48290,266), (3515,512)] (by decide +kernel)
private theorem r48855 : OptReplay.Span certDb 48855 48856 :=
  OptReplay.advanceRup certDb 48855 [(6590,75), (38469,512)] (by decide +kernel)
private theorem r48856 : OptReplay.Span certDb 48856 48857 :=
  OptReplay.advanceRup certDb 48856 [(43025,50), (45500,512)] (by decide +kernel)
private theorem r48857 : OptReplay.Span certDb 48857 48858 :=
  OptReplay.advanceRup certDb 48857 [(43962,305), (36684,321), (41271,176), (7409,192), (34317,512)] (by decide +kernel)
private theorem r48858 : OptReplay.Span certDb 48858 48859 :=
  OptReplay.advanceRup certDb 48858 [(5528,225), (1021,153), (41282,512)] (by decide +kernel)
private theorem r48859 : OptReplay.Span certDb 48859 48860 :=
  OptReplay.advanceRup certDb 48859 [(37361,22), (44284,512)] (by decide +kernel)
private theorem r48860 : OptReplay.Span certDb 48860 48861 :=
  OptReplay.advanceRup certDb 48860 [(39384,165), (1240,512)] (by decide +kernel)
private theorem r48861 : OptReplay.Span certDb 48861 48862 :=
  OptReplay.advanceRup certDb 48861 [(42507,217), (39288,512)] (by decide +kernel)
private theorem r48862 : OptReplay.Span certDb 48862 48863 :=
  OptReplay.advanceRup certDb 48862 [(7329,90), (48856,35), (1263,498), (38363,395), (28547,483), (34958,475), (26496,403), (45503,427), (22399,507), (1233,404), (1242,428), (22579,459), (46597,461), (1248,512)] (by decide +kernel)
private theorem r48863 : OptReplay.Span certDb 48863 48864 :=
  OptReplay.advanceRup certDb 48863 [(7329,90), (48856,35), (36667,444), (41451,512)] (by decide +kernel)
private theorem r48864 : OptReplay.Span certDb 48864 48865 :=
  OptReplay.advanceRup certDb 48864 [(7279,10), (40774,512)] (by decide +kernel)
private theorem r48865 : OptReplay.Span certDb 48865 48866 :=
  OptReplay.advanceRup certDb 48865 [(1263,498), (27717,458), (23491,512)] (by decide +kernel)
private theorem r48866 : OptReplay.Span certDb 48866 48867 :=
  OptReplay.advanceRup certDb 48866 [(5557,153), (5527,225), (41282,512)] (by decide +kernel)
private theorem r48867 : OptReplay.Span certDb 48867 48868 :=
  OptReplay.advanceRup certDb 48867 [(370,409), (34703,481), (25294,512)] (by decide +kernel)
private theorem r48868 : OptReplay.Span certDb 48868 48869 :=
  OptReplay.advanceRup certDb 48868 [(36020,383), (631,327), (24342,303), (635,279), (7443,248), (7409,192), (7391,168), (7370,144), (5553,512)] (by decide +kernel)
private theorem r48869 : OptReplay.Span certDb 48869 48870 :=
  OptReplay.advanceRup certDb 48869 [(35353,499), (23230,491), (7522,370), (7520,362), (43511,512)] (by decide +kernel)
private theorem r48870 : OptReplay.Span certDb 48870 48871 :=
  OptReplay.advanceRup certDb 48870 [(43511,363), (413,347), (7520,490), (7516,474), (27828,512)] (by decide +kernel)
private theorem r48871 : OptReplay.Span certDb 48871 48872 :=
  OptReplay.advanceRup certDb 48871 [(39062,267), (43398,512)] (by decide +kernel)
private theorem r48872 : OptReplay.Span certDb 48872 48873 :=
  OptReplay.advanceRup certDb 48872 [(3560,275), (25399,512)] (by decide +kernel)
private theorem r48873 : OptReplay.Span certDb 48873 48874 :=
  OptReplay.advanceRup certDb 48873 [(2604,403), (48803,443), (14103,512)] (by decide +kernel)
private theorem r48874 : OptReplay.Span certDb 48874 48875 :=
  OptReplay.advanceRup certDb 48874 [(46595,395), (28552,490), (19967,459), (2340,483), (100,499), (7508,456), (7518,480), (7522,496), (23608,512)] (by decide +kernel)
private theorem r48875 : OptReplay.Span certDb 48875 48876 :=
  OptReplay.advanceRup certDb 48875 [(7510,464), (31752,512)] (by decide +kernel)
private theorem r48876 : OptReplay.Span certDb 48876 48877 :=
  OptReplay.advanceRup certDb 48876 [(1131,103), (42189,79), (46259,127), (42192,23), (1193,63), (1249,204), (36747,512)] (by decide +kernel)
private theorem r48877 : OptReplay.Span certDb 48877 48878 :=
  OptReplay.advanceRup certDb 48877 [(47681,127), (46556,512)] (by decide +kernel)
private theorem r48878 : OptReplay.Span certDb 48878 48879 :=
  OptReplay.advanceRup certDb 48878 [(48877,71), (46560,95), (7300,62), (13971,118), (45066,31), (23785,7), (38507,512)] (by decide +kernel)
private theorem r48879 : OptReplay.Span certDb 48879 48880 :=
  OptReplay.advanceRup certDb 48879 [(1090,119), (27225,7), (48877,71), (46560,95), (22561,79), (42192,23), (13952,30), (35279,87), (7272,512)] (by decide +kernel)
private theorem r48880 : OptReplay.Span certDb 48880 48881 :=
  OptReplay.advanceRup certDb 48880 [(48878,38), (1132,55), (37699,111), (48879,126), (6910,23), (37967,31), (46259,78), (6316,63), (7288,512)] (by decide +kernel)
private theorem r48881 : OptReplay.Span certDb 48881 48882 :=
  OptReplay.advanceRup certDb 48881 [(39795,123), (1181,43), (43107,91), (1177,75), (47025,426), (1208,59), (1100,115), (41959,11), (41963,419), (37271,106), (27415,467), (38362,507), (41968,429), (41969,512)] (by decide +kernel)
private theorem r48882 : OptReplay.Span certDb 48882 48883 :=
  OptReplay.advanceRup certDb 48882 [(38508,3), (7268,34), (42777,19), (37630,66), (38491,445), (34084,443), (1245,512)] (by decide +kernel)
private theorem r48883 : OptReplay.Span certDb 48883 48884 :=
  OptReplay.advanceRup certDb 48883 [(38362,507), (27415,467), (7571,498), (37931,419), (42777,19), (6585,107), (6648,35), (1239,420), (25943,492), (21563,459), (21950,512)] (by decide +kernel)
private theorem r48884 : OptReplay.Span certDb 48884 48885 :=
  OptReplay.advanceRup certDb 48884 [(38362,507), (27415,467), (7571,498), (1254,476), (42777,19), (48883,115), (48864,106), (35077,43), (48882,512)] (by decide +kernel)
private theorem r48885 : OptReplay.Span certDb 48885 48886 :=
  OptReplay.advanceRup certDb 48885 [(47089,34), (45049,107), (23235,512)] (by decide +kernel)
private theorem r48886 : OptReplay.Span certDb 48886 48887 :=
  OptReplay.advanceRup certDb 48886 [(37699,111), (41374,95), (27225,7), (6878,79), (24309,14), (44239,23), (1249,204), (1090,119), (17270,245), (1264,512)] (by decide +kernel)
private theorem r48887 : OptReplay.Span certDb 48887 48888 :=
  OptReplay.advanceRup certDb 48887 [(7419,208), (970,193), (974,145), (14004,512)] (by decide +kernel)
private theorem r48888 : OptReplay.Span certDb 48888 48889 :=
  OptReplay.advanceRup certDb 48888 [(148,491), (25628,499), (2607,419), (2608,403), (39800,427), (26809,475), (28597,507), (37526,509), (1239,420), (1233,404), (23291,476), (34323,492), (25673,512)] (by decide +kernel)
private theorem r48889 : OptReplay.Span certDb 48889 48890 :=
  OptReplay.advanceRup certDb 48889 [(37976,466), (26742,497), (19984,499), (7522,512)] (by decide +kernel)
private theorem r48890 : OptReplay.Span certDb 48890 48891 :=
  OptReplay.advanceRup certDb 48890 [(24841,272), (36559,512)] (by decide +kernel)
private theorem r48891 : OptReplay.Span certDb 48891 48892 :=
  OptReplay.advanceRup certDb 48891 [(66,505), (281,425), (22399,402), (22389,458), (7500,442), (7559,488), (2608,483), (47514,481), (7518,512)] (by decide +kernel)
private theorem r48892 : OptReplay.Span certDb 48892 48893 :=
  OptReplay.advanceRup certDb 48892 [(871,189), (43682,253), (47085,221), (7424,512)] (by decide +kernel)
private theorem r48893 : OptReplay.Span certDb 48893 48894 :=
  OptReplay.advanceRup certDb 48893 [(872,149), (5864,213), (5648,245), (40721,140), (48892,512)] (by decide +kernel)
private theorem r48894 : OptReplay.Span certDb 48894 48895 :=
  OptReplay.advanceRup certDb 48894 [(47589,253), (47085,188), (47028,512)] (by decide +kernel)
private theorem r48895 : OptReplay.Span certDb 48895 48896 :=
  OptReplay.advanceRup certDb 48895 [(969,209), (854,241), (23900,512)] (by decide +kernel)
private theorem r48896 : OptReplay.Span certDb 48896 48897 :=
  OptReplay.advanceRup certDb 48896 [(6020,169), (36842,512)] (by decide +kernel)
private theorem r48897 : OptReplay.Span certDb 48897 48898 :=
  OptReplay.advanceRup certDb 48897 [(23624,445), (35159,397), (7532,388), (40785,493), (41729,512)] (by decide +kernel)
private theorem r48898 : OptReplay.Span certDb 48898 48899 :=
  OptReplay.advanceRup certDb 48898 [(31122,337), (7448,272), (43780,296), (42725,512)] (by decide +kernel)
private theorem r48899 : OptReplay.Span certDb 48899 48900 :=
  OptReplay.advanceRup certDb 48899 [(40357,31), (35467,87), (1237,158), (44797,512)] (by decide +kernel)
private theorem r48900 : OptReplay.Span certDb 48900 48901 :=
  OptReplay.advanceRup certDb 48900 [(1529,413), (28348,114), (28343,512)] (by decide +kernel)
private theorem r48901 : OptReplay.Span certDb 48901 48902 :=
  OptReplay.advanceRup certDb 48901 [(27317,451), (7502,322), (48898,369), (38774,371), (7522,512)] (by decide +kernel)
private theorem r48902 : OptReplay.Span certDb 48902 48903 :=
  OptReplay.advanceRup certDb 48902 [(48711,58), (17095,35), (36817,115), (38632,43), (39265,75), (20127,512)] (by decide +kernel)
private theorem r48903 : OptReplay.Span certDb 48903 48904 :=
  OptReplay.advanceRup certDb 48903 [(47561,75), (37350,512)] (by decide +kernel)
private theorem r48904 : OptReplay.Span certDb 48904 48905 :=
  OptReplay.advanceRup certDb 48904 [(45099,43), (47954,512)] (by decide +kernel)
private theorem r48905 : OptReplay.Span certDb 48905 48906 :=
  OptReplay.advanceRup certDb 48905 [(37808,67), (7319,70), (46556,126), (38791,87), (37347,111), (35075,31), (7328,82), (7291,26), (42111,512)] (by decide +kernel)
private theorem r48906 : OptReplay.Span certDb 48906 48907 :=
  OptReplay.advanceRup certDb 48906 [(48710,99), (44278,107), (41375,115), (7279,512)] (by decide +kernel)
private theorem r48907 : OptReplay.Span certDb 48907 48908 :=
  OptReplay.advanceRup certDb 48907 [(1038,149), (47592,237), (1039,141), (7365,512)] (by decide +kernel)
private theorem r48908 : OptReplay.Span certDb 48908 48909 :=
  OptReplay.advanceRup certDb 48908 [(47012,213), (1009,189), (37122,512)] (by decide +kernel)
private theorem r48909 : OptReplay.Span certDb 48909 48910 :=
  OptReplay.advanceRup certDb 48909 [(1012,153), (882,233), (7377,158), (7435,238), (35490,255), (5807,223), (814,247), (7425,512)] (by decide +kernel)
private theorem r48910 : OptReplay.Span certDb 48910 48911 :=
  OptReplay.advanceRup certDb 48910 [(26517,477), (37725,512)] (by decide +kernel)
private theorem r48911 : OptReplay.Span certDb 48911 48912 :=
  OptReplay.advanceRup certDb 48911 [(41778,469), (143,493), (36060,501), (26557,461), (1514,509), (44768,512)] (by decide +kernel)
private theorem r48912 : OptReplay.Span certDb 48912 48913 :=
  OptReplay.advanceRup certDb 48912 [(27415,427), (27317,451), (37733,475), (47627,90), (46308,490), (156,443), (46595,395), (19967,459), (2340,483), (100,499), (48910,445), (1245,58), (1070,123), (1163,35), (7541,410), (25871,484), (1248,74), (17127,83), (45785,114), (44650,51), (6915,99), (20169,512)] (by decide +kernel)
private theorem r48913 : OptReplay.Span certDb 48913 48914 :=
  OptReplay.advanceRup certDb 48913 [(27415,427), (27317,451), (46595,395), (19967,459), (46308,490), (2340,483), (37733,475), (156,443), (100,499), (47627,90), (7541,410), (48910,445), (1245,58), (1161,67), (48911,453), (7555,476), (48912,460), (40120,413), (28038,509), (39024,493), (1949,501), (27357,437), (8900,106), (1263,114), (35196,512)] (by decide +kernel)
private theorem r48914 : OptReplay.Span certDb 48914 48915 :=
  OptReplay.advanceRup certDb 48914 [(38611,83), (23276,123), (8903,512)] (by decide +kernel)
private theorem r48915 : OptReplay.Span certDb 48915 48916 :=
  OptReplay.advanceRup certDb 48915 [(5067,337), (19162,345), (7511,512)] (by decide +kernel)
private theorem r48916 : OptReplay.Span certDb 48916 48917 :=
  OptReplay.advanceRup certDb 48916 [(1263,114), (7572,476), (17780,123), (26022,83), (8903,512)] (by decide +kernel)
private theorem r48917 : OptReplay.Span certDb 48917 48918 :=
  OptReplay.advanceRup certDb 48917 [(42167,173), (48536,236), (42775,512)] (by decide +kernel)
private theorem r48918 : OptReplay.Span certDb 48918 48919 :=
  OptReplay.advanceRup certDb 48918 [(48832,149), (35185,181), (7374,512)] (by decide +kernel)
private theorem r48919 : OptReplay.Span certDb 48919 48920 :=
  OptReplay.advanceRup certDb 48919 [(6118,157), (5861,237), (7376,152), (7434,232), (5920,512)] (by decide +kernel)
private theorem r48920 : OptReplay.Span certDb 48920 48921 :=
  OptReplay.advanceRup certDb 48920 [(5909,233), (6139,153), (7434,236), (7376,156), (42775,512)] (by decide +kernel)
private theorem r48921 : OptReplay.Span certDb 48921 48922 :=
  OptReplay.advanceRup certDb 48921 [(25749,489), (54,481), (7566,456), (56,465), (39227,385), (123,401), (7527,512)] (by decide +kernel)
private theorem r48922 : OptReplay.Span certDb 48922 48923 :=
  OptReplay.advanceRup certDb 48922 [(7400,180), (958,213), (979,173), (14060,512)] (by decide +kernel)
private theorem r48923 : OptReplay.Span certDb 48923 48924 :=
  OptReplay.advanceRup certDb 48923 [(45785,114), (47628,58), (37905,83), (6796,107), (1099,11), (7035,19), (48480,512)] (by decide +kernel)
private theorem r48924 : OptReplay.Span certDb 48924 48925 :=
  OptReplay.advanceRup certDb 48924 [(1248,460), (22634,501), (27817,123), (23437,59), (1245,444), (17708,453), (47629,42), (23575,493), (38425,107), (36959,67), (8900,512)] (by decide +kernel)
private theorem r48925 : OptReplay.Span certDb 48925 48926 :=
  OptReplay.advanceRup certDb 48925 [(1070,123), (1161,67), (48327,493), (8900,452), (36060,405), (258,469), (42928,509), (36867,421), (36334,42), (8903,82), (7052,11), (23629,512)] (by decide +kernel)
private theorem r48926 : OptReplay.Span certDb 48926 48927 :=
  OptReplay.advanceRup certDb 48926 [(1248,460), (46127,445), (1245,58), (1070,123), (48925,106), (6768,99), (41819,83), (21515,50), (26675,19), (35335,512)] (by decide +kernel)
private theorem r48927 : OptReplay.Span certDb 48927 48928 :=
  OptReplay.advanceRup certDb 48927 [(26759,2), (1124,43), (34406,512)] (by decide +kernel)
private theorem r48928 : OptReplay.Span certDb 48928 48929 :=
  OptReplay.advanceRup certDb 48928 [(23079,493), (41729,512)] (by decide +kernel)
private theorem r48929 : OptReplay.Span certDb 48929 48930 :=
  OptReplay.advanceRup certDb 48929 [(34542,99), (34519,512)] (by decide +kernel)
private theorem r48930 : OptReplay.Span certDb 48930 48931 :=
  OptReplay.advanceRup certDb 48930 [(37861,477), (1257,484), (32391,19), (43613,509), (20282,468), (31982,512)] (by decide +kernel)
private theorem r48931 : OptReplay.Span certDb 48931 48932 :=
  OptReplay.advanceRup certDb 48931 [(47012,149), (7369,144), (6200,169), (1021,153), (6019,225), (7390,172), (7376,156), (7430,228), (5975,512)] (by decide +kernel)
private theorem r48932 : OptReplay.Span certDb 48932 48933 :=
  OptReplay.advanceRup certDb 48932 [(7369,148), (7371,184), (43535,165), (994,161), (7380,512)] (by decide +kernel)
private theorem r48933 : OptReplay.Span certDb 48933 48934 :=
  OptReplay.advanceRup certDb 48933 [(48893,237), (7397,172), (7355,228), (5986,512)] (by decide +kernel)
private theorem r48934 : OptReplay.Span certDb 48934 48935 :=
  OptReplay.advanceRup certDb 48934 [(42502,137), (914,153), (47066,149), (907,201), (7362,216), (7369,144), (35371,512)] (by decide +kernel)
private theorem r48935 : OptReplay.Span certDb 48935 48936 :=
  OptReplay.advanceRup certDb 48935 [(19818,492), (85,512)] (by decide +kernel)
private theorem r48936 : OptReplay.Span certDb 48936 48937 :=
  OptReplay.advanceRup certDb 48936 [(900,229), (992,133), (7376,152), (7355,252), (5458,213), (5470,173), (7419,208), (7390,168), (6008,512)] (by decide +kernel)
private theorem r48937 : OptReplay.Span certDb 48937 48938 :=
  OptReplay.advanceRup certDb 48937 [(7369,144), (6026,153), (6009,209), (14034,188), (7419,212), (47538,512)] (by decide +kernel)
private theorem r48938 : OptReplay.Span certDb 48938 48939 :=
  OptReplay.advanceRup certDb 48938 [(5389,175), (48532,512)] (by decide +kernel)
private theorem r48939 : OptReplay.Span certDb 48939 48940 :=
  OptReplay.advanceRup certDb 48939 [(47498,206), (950,512)] (by decide +kernel)
private theorem r48940 : OptReplay.Span certDb 48940 48941 :=
  OptReplay.advanceRup certDb 48940 [(934,157), (5680,245), (43580,119), (1264,512)] (by decide +kernel)
private theorem r48941 : OptReplay.Span certDb 48941 48942 :=
  OptReplay.advanceRup certDb 48941 [(6023,185), (44225,512)] (by decide +kernel)
private theorem r48942 : OptReplay.Span certDb 48942 48943 :=
  OptReplay.advanceRup certDb 48942 [(32622,449), (48921,512)] (by decide +kernel)
private theorem r48943 : OptReplay.Span certDb 48943 48944 :=
  OptReplay.advanceRup certDb 48943 [(7543,460), (38464,469), (7532,428), (28038,509), (24097,405), (25282,445), (38332,512)] (by decide +kernel)
private theorem r48944 : OptReplay.Span certDb 48944 48945 :=
  OptReplay.advanceRup certDb 48944 [(1246,62), (48377,159), (45662,127), (37117,95), (43580,119), (41280,150), (1237,30), (1264,246), (36206,7), (44248,79), (33835,207), (1249,512)] (by decide +kernel)
private theorem r48945 : OptReplay.Span certDb 48945 48946 :=
  OptReplay.advanceRup certDb 48945 [(44870,71), (32968,110), (818,223), (815,143), (47289,15), (6714,95), (16465,512)] (by decide +kernel)
private theorem r48946 : OptReplay.Span certDb 48946 48947 :=
  OptReplay.advanceRup certDb 48946 [(31210,345), (44624,376), (31091,369), (4724,353), (32294,297), (7439,374), (7431,358), (7391,302), (3777,512)] (by decide +kernel)
private theorem r48947 : OptReplay.Span certDb 48947 48948 :=
  OptReplay.advanceRup certDb 48947 [(28524,329), (7416,334), (48946,273), (7370,278), (4539,359), (5101,303), (7431,352), (7391,296), (4723,512)] (by decide +kernel)
private theorem r48948 : OptReplay.Span certDb 48948 48949 :=
  OptReplay.advanceRup certDb 48948 [(41271,304), (35985,377), (42072,321), (7443,382), (7409,326), (36699,359), (20197,319), (7431,352), (7405,312), (4727,512)] (by decide +kernel)
private theorem r48949 : OptReplay.Span certDb 48949 48950 :=
  OptReplay.advanceRup certDb 48949 [(34854,369), (4736,273), (7439,374), (7370,278), (27624,512)] (by decide +kernel)
private theorem r48950 : OptReplay.Span certDb 48950 48951 :=
  OptReplay.advanceRup certDb 48950 [(582,281), (7370,278), (7471,312), (41529,335), (44736,303), (4697,345), (7416,328), (7391,296), (29729,512)] (by decide +kernel)
private theorem r48951 : OptReplay.Span certDb 48951 48952 :=
  OptReplay.advanceRup certDb 48951 [(34914,377), (7443,382), (38708,270), (48949,305), (48950,272), (4719,329), (4732,313), (7416,334), (7405,318), (23667,512)] (by decide +kernel)
private theorem r48952 : OptReplay.Span certDb 48952 48953 :=
  OptReplay.advanceRup certDb 48952 [(35056,126), (43583,54), (45589,512)] (by decide +kernel)
private theorem r48953 : OptReplay.Span certDb 48953 48954 :=
  OptReplay.advanceRup certDb 48953 [(7518,354), (7431,358), (568,323), (17709,326), (7502,320), (44949,512)] (by decide +kernel)
private theorem r48954 : OptReplay.Span certDb 48954 48955 :=
  OptReplay.advanceRup certDb 48954 [(31210,345), (4724,273), (4720,313), (7427,350), (7370,278), (7405,318), (4781,512)] (by decide +kernel)
private theorem r48955 : OptReplay.Span certDb 48955 48956 :=
  OptReplay.advanceRup certDb 48955 [(41285,214), (7370,272), (45001,255), (3680,377), (7443,512)] (by decide +kernel)
private theorem r48956 : OptReplay.Span certDb 48956 48957 :=
  OptReplay.advanceRup certDb 48956 [(41269,174), (765,239), (47459,166), (7414,230), (5367,512)] (by decide +kernel)
private theorem r48957 : OptReplay.Span certDb 48957 48958 :=
  OptReplay.advanceRup certDb 48957 [(14055,312), (7391,296), (27844,512)] (by decide +kernel)
private theorem r48958 : OptReplay.Span certDb 48958 48959 :=
  OptReplay.advanceRup certDb 48958 [(46260,35), (36817,115), (32116,51), (37853,512)] (by decide +kernel)
private theorem r48959 : OptReplay.Span certDb 48959 48960 :=
  OptReplay.advanceRup certDb 48959 [(535,275), (532,315), (26894,307), (7472,512)] (by decide +kernel)
private theorem r48960 : OptReplay.Span certDb 48960 48961 :=
  OptReplay.advanceRup certDb 48960 [(5257,303), (3334,383), (14055,512)] (by decide +kernel)
private theorem r48961 : OptReplay.Span certDb 48961 48962 :=
  OptReplay.advanceRup certDb 48961 [(5783,231), (5796,223), (7431,358), (7427,350), (22272,512)] (by decide +kernel)
private theorem r48962 : OptReplay.Span certDb 48962 48963 :=
  OptReplay.advanceRup certDb 48962 [(37699,103), (48540,47), (1201,55), (1152,95), (1114,23), (1050,127), (47370,15), (45839,79), (47013,119), (33728,512)] (by decide +kernel)
private theorem r48963 : OptReplay.Span certDb 48963 48964 :=
  OptReplay.advanceRup certDb 48963 [(1246,188), (44452,7), (37699,103), (1249,204), (35810,23), (46259,127), (39655,30), (38597,221), (34823,86), (40374,55), (42833,47), (8889,172), (33418,181), (5978,229), (8895,512)] (by decide +kernel)
private theorem r48964 : OptReplay.Span certDb 48964 48965 :=
  OptReplay.advanceRup certDb 48964 [(822,247), (48962,63), (48963,78), (1108,71), (42835,87), (37786,95), (44845,119), (45665,127), (7330,512)] (by decide +kernel)
private theorem r48965 : OptReplay.Span certDb 48965 48966 :=
  OptReplay.advanceRup certDb 48965 [(829,237), (840,149), (47568,204), (33345,512)] (by decide +kernel)
private theorem r48966 : OptReplay.Span certDb 48966 48967 :=
  OptReplay.advanceRup certDb 48966 [(45001,255), (7399,174), (822,247), (48962,63), (48964,140), (1246,188), (834,221), (46227,157), (1237,30), (34823,86), (47757,127), (42835,79), (48504,47), (1249,204), (8889,172), (981,512)] (by decide +kernel)
private theorem r48967 : OptReplay.Span certDb 48967 48968 :=
  OptReplay.advanceRup certDb 48967 [(40357,31), (1114,63), (1237,156), (1246,188), (5697,205), (34053,236), (5652,512)] (by decide +kernel)
private theorem r48968 : OptReplay.Span certDb 48968 48969 :=
  OptReplay.advanceRup certDb 48968 [(990,197), (5651,237), (14071,512)] (by decide +kernel)
private theorem r48969 : OptReplay.Span certDb 48969 48970 :=
  OptReplay.advanceRup certDb 48969 [(44934,159), (48967,23), (41949,127), (839,141), (44270,47), (47370,15), (47013,119), (38601,31), (7271,6), (17620,237), (16464,148), (41802,87), (48816,512)] (by decide +kernel)
private theorem r48970 : OptReplay.Span certDb 48970 48971 :=
  OptReplay.advanceRup certDb 48970 [(35945,94), (16464,118), (6477,512)] (by decide +kernel)
private theorem r48971 : OptReplay.Span certDb 48971 48972 :=
  OptReplay.advanceRup certDb 48971 [(45814,207), (48500,143), (45001,255), (44934,159), (41279,230), (5945,167), (1240,164), (822,247), (839,141), (48967,23), (48969,63), (1246,188), (5702,149), (5651,237), (1008,173), (5689,213), (5701,157), (1237,30), (48970,14), (5405,253), (37313,512)] (by decide +kernel)
private theorem r48972 : OptReplay.Span certDb 48972 48973 :=
  OptReplay.advanceRup certDb 48972 [(45001,255), (44934,159), (41279,230), (5945,167), (1240,164), (45814,207), (822,247), (48971,245), (1264,118), (44845,79), (47013,63), (1079,23), (44557,103), (1045,127), (1080,15), (1249,204), (1246,188), (32738,87), (6117,213), (40024,30), (35945,94), (6477,512)] (by decide +kernel)
private theorem r48973 : OptReplay.Span certDb 48973 48974 :=
  OptReplay.advanceRup certDb 48973 [(42167,173), (933,221), (45504,141), (6174,157), (37193,512)] (by decide +kernel)
private theorem r48974 : OptReplay.Span certDb 48974 48975 :=
  OptReplay.advanceRup certDb 48974 [(48972,190), (6029,223), (45001,255), (44934,159), (41279,230), (5945,167), (1240,164), (45814,207), (822,247), (1264,118), (44845,79), (47013,63), (1079,23), (1249,204), (48973,189), (48836,31), (48859,71), (1237,156), (39307,512)] (by decide +kernel)
private theorem r48975 : OptReplay.Span certDb 48975 48976 :=
  OptReplay.advanceRup certDb 48975 [(1240,164), (837,181), (7368,142), (48841,149), (7374,156), (5697,205), (5411,253), (1249,78), (1108,71), (45839,63), (42031,31), (43588,15), (44845,119), (33078,213), (7300,94), (48834,23), (47562,127), (8904,86), (1145,512)] (by decide +kernel)
private theorem r48976 : OptReplay.Span certDb 48976 48977 :=
  OptReplay.advanceRup certDb 48976 [(45001,255), (44934,159), (41279,230), (5945,167), (45814,207), (822,247), (1240,164), (48972,190), (6029,223), (48974,244), (831,229), (839,141), (48975,188), (5702,149), (990,197), (933,221), (5651,237), (1008,173), (5701,157), (5405,253), (1255,94), (7413,204), (1237,30), (1055,127), (37192,119), (47605,87), (33850,512)] (by decide +kernel)
private theorem r48977 : OptReplay.Span certDb 48977 48978 :=
  OptReplay.advanceRup certDb 48977 [(44452,7), (37699,103), (1216,15), (1212,55), (34825,30), (1109,79), (22804,86), (1051,127), (6728,71), (48831,23), (1249,204), (6481,119), (6711,95), (33127,213), (48502,148), (33118,512)] (by decide +kernel)
private theorem r48978 : OptReplay.Span certDb 48978 48979 :=
  OptReplay.advanceRup certDb 48978 [(5668,229), (5679,221), (1004,181), (1255,94), (8895,54), (42406,512)] (by decide +kernel)
private theorem r48979 : OptReplay.Span certDb 48979 48980 :=
  OptReplay.advanceRup certDb 48979 [(44452,7), (37699,103), (34737,15), (34330,30), (42406,95), (47757,127), (33606,79), (33748,205), (1249,512)] (by decide +kernel)
private theorem r48980 : OptReplay.Span certDb 48980 48981 :=
  OptReplay.advanceRup certDb 48980 [(33109,229), (5681,181), (8895,512)] (by decide +kernel)
private theorem r48981 : OptReplay.Span certDb 48981 48982 :=
  OptReplay.advanceRup certDb 48981 [(48977,47), (44452,7), (37699,103), (48978,189), (48841,149), (48979,55), (48980,221), (1255,94), (46560,15), (37786,79), (47637,119), (35810,23), (32884,512)] (by decide +kernel)
private theorem r48982 : OptReplay.Span certDb 48982 48983 :=
  OptReplay.advanceRup certDb 48982 [(44452,7), (37699,103), (45001,255), (41279,230), (5945,167), (45814,207), (822,247), (6029,223), (6113,175), (7368,142), (48977,47), (1243,172), (48981,245), (1264,118), (44845,79), (47637,95), (1090,15), (1088,55), (1079,23), (1045,127), (25642,71), (34398,512)] (by decide +kernel)
private theorem r48983 : OptReplay.Span certDb 48983 48984 :=
  OptReplay.advanceRup certDb 48983 [(1246,188), (1264,118), (44845,79), (47637,95), (37393,165), (1249,204), (47633,86), (34390,221), (37318,197), (6539,71), (16480,512)] (by decide +kernel)
private theorem r48984 : OptReplay.Span certDb 48984 48985 :=
  OptReplay.advanceRup certDb 48984 [(45001,255), (44934,159), (41279,230), (5945,167), (45814,207), (822,247), (951,199), (48976,38), (37699,103), (48962,63), (48982,191), (1246,188), (48983,244), (48966,252), (792,157), (5404,181), (5401,197), (778,229), (33855,204), (5405,165), (1237,30), (44811,86), (8895,54), (40357,23), (42832,512)] (by decide +kernel)
private theorem r48985 : OptReplay.Span certDb 48985 48986 :=
  OptReplay.advanceRup certDb 48985 [(829,141), (5652,157), (5638,221), (7366,204), (1237,30), (45684,87), (37967,15), (33554,95), (44810,79), (36743,512)] (by decide +kernel)
private theorem r48986 : OptReplay.Span certDb 48986 48987 :=
  OptReplay.advanceRup certDb 48986 [(48984,111), (1261,236), (44934,159), (45814,207), (48807,7), (48985,189), (42057,205), (44799,156), (1249,78), (45001,255), (41279,230), (5945,167), (822,247), (7399,174), (1246,62), (1201,55), (1152,95), (47287,118), (26727,103), (17629,512)] (by decide +kernel)
private theorem r48987 : OptReplay.Span certDb 48987 48988 :=
  OptReplay.advanceRup certDb 48987 [(48807,7), (48984,111), (1261,236), (45001,255), (44934,159), (41279,230), (5945,167), (45814,207), (822,247), (48985,189), (42057,205), (1249,78), (44799,156), (48986,190), (5640,221), (6029,223), (6113,175), (1255,94), (1148,31), (39711,512)] (by decide +kernel)
private theorem r48988 : OptReplay.Span certDb 48988 48989 :=
  OptReplay.advanceRup certDb 48988 [(48984,111), (1261,236), (45814,207), (822,247), (45001,255), (44934,159), (41279,230), (48807,7), (48987,245), (1264,118), (47637,95), (1090,15), (1088,55), (47636,30), (45684,87), (37957,79), (23791,70), (1249,204), (36743,220), (1193,63), (5854,149), (48410,512)] (by decide +kernel)
private theorem r48989 : OptReplay.Span certDb 48989 48990 :=
  OptReplay.advanceRup certDb 48989 [(48984,111), (1261,236), (48988,39), (45814,207), (1249,204), (48418,221), (45001,255), (44934,159), (41279,230), (5945,167), (1240,164), (822,247), (34056,14), (1255,222), (36922,191), (30852,62), (42846,87), (45066,31), (37031,512)] (by decide +kernel)
private theorem r48990 : OptReplay.Span certDb 48990 48991 :=
  OptReplay.advanceRup certDb 48990 [(822,247), (1264,118), (45001,255), (44934,159), (41279,230), (5945,167), (48988,39), (1240,164), (48984,111), (1261,236), (45814,207), (1249,204), (34610,189), (866,229), (5871,181), (48989,94), (1047,127), (23559,63), (7309,46), (30852,223), (38055,55), (7368,142), (8895,102), (48843,23), (48310,512)] (by decide +kernel)
private theorem r48991 : OptReplay.Span certDb 48991 48992 :=
  OptReplay.advanceRup certDb 48991 [(822,247), (1264,118), (48990,78), (40102,23), (48988,39), (48984,111), (1261,236), (45001,255), (44934,159), (41279,230), (5945,167), (1047,127), (41631,47), (1148,31), (48310,103), (7309,62), (1237,156), (6526,55), (38684,190), (17519,173), (6113,175), (1243,512)] (by decide +kernel)
private theorem r48992 : OptReplay.Span certDb 48992 48993 :=
  OptReplay.advanceRup certDb 48992 [(45001,255), (44934,159), (41279,230), (5945,167), (45814,207), (48991,95), (822,247), (48990,78), (44986,31), (1237,156), (41629,47), (1264,118), (37002,87), (48988,39), (44870,71), (32408,6), (40102,23), (1240,164), (48984,111), (1261,236), (42842,127), (17563,190), (21709,221), (37191,512)] (by decide +kernel)
private theorem r48993 : OptReplay.Span certDb 48993 48994 :=
  OptReplay.advanceRup certDb 48993 [(45001,255), (44934,159), (41279,230), (5945,167), (45814,207), (48991,95), (822,247), (48990,78), (44986,31), (1237,156), (41629,47), (1264,118), (37002,87), (40102,23), (48988,39), (48984,111), (31853,15), (1046,127), (34106,512)] (by decide +kernel)
private theorem r48994 : OptReplay.Span certDb 48994 48995 :=
  OptReplay.advanceRup certDb 48994 [(48991,95), (822,247), (1264,118), (48990,78), (37002,87), (40102,23), (45001,255), (44934,159), (41279,230), (5945,167), (48988,39), (1240,164), (48984,111), (1261,236), (45814,207), (44870,71), (44986,31), (32408,6), (1237,156), (41629,47), (48993,103), (42842,127), (48992,54), (34106,14), (6563,512)] (by decide +kernel)
private theorem r48995 : OptReplay.Span certDb 48995 48996 :=
  OptReplay.advanceRup certDb 48995 [(44934,159), (45001,255), (41279,230), (5945,167), (48988,39), (1240,164), (48984,111), (1261,236), (45814,207), (48991,95), (822,247), (1264,118), (48990,78), (40102,23), (48994,63), (34606,30), (7300,70), (48411,15), (34078,149), (32498,7), (37792,103), (23457,55), (6029,223), (6113,175), (37191,220), (19359,189), (48845,512)] (by decide +kernel)
private theorem r48996 : OptReplay.Span certDb 48996 48997 :=
  OptReplay.advanceRup certDb 48996 [(45001,255), (44934,159), (41279,230), (5945,167), (48988,39), (1240,164), (48984,111), (1261,236), (822,247), (1264,118), (48990,78), (40102,23), (48991,95), (48994,63), (34606,30), (7300,70), (32498,7), (48411,15), (48995,191), (1246,188), (38648,213), (35945,512)] (by decide +kernel)
private theorem r48997 : OptReplay.Span certDb 48997 48998 :=
  OptReplay.advanceRup certDb 48997 [(48996,244), (45001,255), (44934,159), (41279,230), (5945,167), (48988,39), (1240,164), (48984,111), (1261,236), (5646,205), (5655,173), (837,181), (7396,212), (832,221), (45814,207), (1249,78), (5651,189), (822,247), (36922,191), (1246,62), (42843,512)] (by decide +kernel)
private theorem r48998 : OptReplay.Span certDb 48998 48999 :=
  OptReplay.advanceRup certDb 48998 [(45001,255), (44934,159), (41279,230), (45814,207), (5945,167), (48984,111), (1261,236), (48988,39), (1240,164), (48996,244), (828,149), (827,229), (777,253), (837,181), (5651,189), (5655,173), (5649,197), (5646,205), (7396,212), (1249,78), (832,221), (48997,94), (1147,71), (1145,87), (44691,119), (35043,62), (47530,22), (28826,103), (26757,512)] (by decide +kernel)
private theorem r48999 : OptReplay.Span certDb 48999 49000 :=
  OptReplay.advanceRup certDb 48999 [(41555,205), (1249,512)] (by decide +kernel)
private theorem r49000 : OptReplay.Span certDb 49000 49001 :=
  OptReplay.advanceRup certDb 49000 [(48525,421), (31992,477), (24642,453), (14039,216), (7408,192), (5496,249), (23604,512)] (by decide +kernel)
private theorem r49001 : OptReplay.Span certDb 49001 49002 :=
  OptReplay.advanceRup certDb 49001 [(7400,176), (39802,209), (39801,161), (886,169), (48525,421), (7554,500), (46127,388), (49000,469), (14052,428), (1924,477), (40786,453), (14039,216), (7408,192), (5496,249), (23604,512)] (by decide +kernel)
private theorem r49002 : OptReplay.Span certDb 49002 49003 :=
  OptReplay.advanceRup certDb 49002 [(7400,176), (39802,209), (886,169), (49001,508), (44827,469), (32,429), (14052,512)] (by decide +kernel)
private theorem r49003 : OptReplay.Span certDb 49003 49004 :=
  OptReplay.advanceRup certDb 49003 [(40406,493), (47441,453), (7568,512)] (by decide +kernel)
private theorem r49004 : OptReplay.Span certDb 49004 49005 :=
  OptReplay.advanceRup certDb 49004 [(25957,59), (37862,91), (44185,512)] (by decide +kernel)
private theorem r49005 : OptReplay.Span certDb 49005 49006 :=
  OptReplay.advanceRup certDb 49005 [(47162,123), (39784,512)] (by decide +kernel)
private theorem r49006 : OptReplay.Span certDb 49006 49007 :=
  OptReplay.advanceRup certDb 49006 [(7543,476), (38449,403), (21381,466), (27415,427), (1242,42), (49005,35), (1239,418), (49004,115), (1263,498), (8881,490), (28625,75), (24647,459), (1248,512)] (by decide +kernel)
private theorem r49007 : OptReplay.Span certDb 49007 49008 :=
  OptReplay.advanceRup certDb 49007 [(755,271), (682,327), (7278,266), (7319,322), (24540,275), (751,283), (42251,371), (4411,363), (32916,331), (7324,334), (45047,512)] (by decide +kernel)
private theorem r49008 : OptReplay.Span certDb 49008 49009 :=
  OptReplay.advanceRup certDb 49008 [(969,209), (6200,169), (14052,512)] (by decide +kernel)
private theorem r49009 : OptReplay.Span certDb 49009 49010 :=
  OptReplay.advanceRup certDb 49009 [(31607,443), (44727,512)] (by decide +kernel)
private theorem r49010 : OptReplay.Span certDb 49010 49011 :=
  OptReplay.advanceRup certDb 49010 [(221,453), (25132,421), (224,413), (39772,405), (20104,500), (37861,91), (31992,469), (31258,437), (26533,429), (22329,493), (31300,115), (1891,485), (24634,34), (24534,59), (25153,19), (23235,106), (1233,402), (23222,99), (23652,51), (44727,442), (1257,482), (24614,512)] (by decide +kernel)
private theorem r49011 : OptReplay.Span certDb 49011 49012 :=
  OptReplay.advanceRup certDb 49011 [(49010,461), (221,453), (7568,484), (19786,468), (22459,405), (23644,501), (1263,498), (41578,509), (20256,491), (1233,402), (1260,106), (22942,443), (27853,512)] (by decide +kernel)
private theorem r49012 : OptReplay.Span certDb 49012 49013 :=
  OptReplay.advanceRup certDb 49012 [(41269,214), (45819,190), (48998,151), (37191,94), (1234,22), (46560,15), (45493,245), (32550,63), (35810,39), (6998,71), (8883,118), (33494,512)] (by decide +kernel)
private theorem r49013 : OptReplay.Span certDb 49013 49014 :=
  OptReplay.advanceRup certDb 49013 [(726,305), (4483,329), (7489,512)] (by decide +kernel)
private theorem r49014 : OptReplay.Span certDb 49014 49015 :=
  OptReplay.advanceRup certDb 49014 [(4931,345), (34693,512)] (by decide +kernel)
private theorem r49015 : OptReplay.Span certDb 49015 49016 :=
  OptReplay.advanceRup certDb 49015 [(44131,286), (5289,512)] (by decide +kernel)
private theorem r49016 : OptReplay.Span certDb 49016 49017 :=
  OptReplay.advanceRup certDb 49016 [(391,263), (37322,327), (34972,374), (34628,343), (7458,512)] (by decide +kernel)
private theorem r49017 : OptReplay.Span certDb 49017 49018 :=
  OptReplay.advanceRup certDb 49017 [(21791,129), (40155,184), (798,249), (21787,153), (7350,512)] (by decide +kernel)
private theorem r49018 : OptReplay.Span certDb 49018 49019 :=
  OptReplay.advanceRup certDb 49018 [(49017,241), (970,193), (39276,233), (37387,201), (7410,512)] (by decide +kernel)
private theorem r49019 : OptReplay.Span certDb 49019 49020 :=
  OptReplay.advanceRup certDb 49019 [(759,239), (761,223), (45001,215), (773,191), (5325,207), (5335,151), (46617,512)] (by decide +kernel)
private theorem r49020 : OptReplay.Span certDb 49020 49021 :=
  OptReplay.advanceRup certDb 49020 [(45001,255), (42333,239), (5617,167), (7435,360), (7381,288), (26665,377), (4937,257), (48315,512)] (by decide +kernel)
private theorem r49021 : OptReplay.Span certDb 49021 49022 :=
  OptReplay.advanceRup certDb 49021 [(822,151), (45001,255), (5567,239), (40803,158), (44934,512)] (by decide +kernel)
private theorem r49022 : OptReplay.Span certDb 49022 49023 :=
  OptReplay.advanceRup certDb 49022 [(6139,177), (5541,249), (41271,304), (7443,376), (35985,512)] (by decide +kernel)
private theorem r49023 : OptReplay.Span certDb 49023 49024 :=
  OptReplay.advanceRup certDb 49023 [(1249,204), (1234,22), (49012,140), (40357,111), (870,237), (1261,512)] (by decide +kernel)
private theorem r49024 : OptReplay.Span certDb 49024 49025 :=
  OptReplay.advanceRup certDb 49024 [(37191,94), (876,237), (981,173), (1261,110), (1243,46), (37192,119), (40357,23), (6711,87), (39740,512)] (by decide +kernel)
private theorem r49025 : OptReplay.Span certDb 49025 49026 :=
  OptReplay.advanceRup certDb 49025 [(48310,103), (32550,63), (46560,15), (46559,71), (6477,119), (33395,38), (39740,86), (47641,7), (38291,47), (6974,55), (36593,512)] (by decide +kernel)
private theorem r49026 : OptReplay.Span certDb 49026 49027 :=
  OptReplay.advanceRup certDb 49026 [(41716,509), (40786,429), (262,469), (47491,437), (183,485), (7390,424), (46193,497), (7400,432), (7430,480), (67,505), (34882,512)] (by decide +kernel)
private theorem r49027 : OptReplay.Span certDb 49027 49028 :=
  OptReplay.advanceRup certDb 49027 [(24647,491), (25628,483), (36870,506), (1260,106), (23377,410), (22399,402), (28597,418), (2057,512)] (by decide +kernel)
private theorem r49028 : OptReplay.Span certDb 49028 49029 :=
  OptReplay.advanceRup certDb 49028 [(204,385), (7346,388), (46217,397), (38501,453), (7359,392), (7408,448), (2665,512)] (by decide +kernel)
private theorem r49029 : OptReplay.Span certDb 49029 49030 :=
  OptReplay.advanceRup certDb 49029 [(44143,429), (40406,493), (368,397), (7390,424), (47441,453), (7359,392), (7408,448), (2663,512)] (by decide +kernel)
private theorem r49030 : OptReplay.Span certDb 49030 49031 :=
  OptReplay.advanceRup certDb 49030 [(7404,440), (14030,432), (2963,465), (45013,496), (115,512)] (by decide +kernel)
private theorem r49031 : OptReplay.Span certDb 49031 49032 :=
  OptReplay.advanceRup certDb 49031 [(31181,437), (181,461), (44143,429), (45717,469), (7562,512)] (by decide +kernel)
private theorem r49032 : OptReplay.Span certDb 49032 49033 :=
  OptReplay.advanceRup certDb 49032 [(40106,119), (35088,87), (40357,111), (1224,15), (34277,71), (33479,512)] (by decide +kernel)
private theorem r49033 : OptReplay.Span certDb 49033 49034 :=
  OptReplay.advanceRup certDb 49033 [(928,197), (6062,189), (5854,237), (8898,70), (1261,110), (1108,512)] (by decide +kernel)
private theorem r49034 : OptReplay.Span certDb 49034 49035 :=
  OptReplay.advanceRup certDb 49034 [(822,151), (818,223), (40725,207), (1148,95), (44923,127), (1255,220), (24439,23), (38603,63), (1234,148), (49033,205), (44930,39), (1240,164), (42031,111), (17506,237), (1261,512)] (by decide +kernel)
private theorem r49035 : OptReplay.Span certDb 49035 49036 :=
  OptReplay.advanceRup certDb 49035 [(934,189), (47593,133), (788,253), (936,141), (47012,213), (21801,237), (5683,245), (6069,197), (37093,512)] (by decide +kernel)
private theorem r49036 : OptReplay.Span certDb 49036 49037 :=
  OptReplay.advanceRup certDb 49036 [(1261,110), (7365,244), (6716,95), (27738,15), (44284,71), (45665,127), (36206,7), (37460,512)] (by decide +kernel)
private theorem r49037 : OptReplay.Span certDb 49037 49038 :=
  OptReplay.advanceRup certDb 49037 [(5587,159), (34017,239), (817,167), (47518,142), (49034,31), (1237,156), (5586,175), (822,151), (40725,207), (936,141), (45481,119), (47593,133), (934,189), (49035,149), (1234,22), (39442,87), (49036,236), (5856,197), (5832,229), (5640,245), (7354,212), (46187,512)] (by decide +kernel)
private theorem r49038 : OptReplay.Span certDb 49038 49039 :=
  OptReplay.advanceRup certDb 49038 [(1237,156), (5654,181), (5652,189), (41289,512)] (by decide +kernel)
private theorem r49039 : OptReplay.Span certDb 49039 49040 :=
  OptReplay.advanceRup certDb 49039 [(43544,149), (37095,173), (44694,512)] (by decide +kernel)
private theorem r49040 : OptReplay.Span certDb 49040 49041 :=
  OptReplay.advanceRup certDb 49040 [(699,295), (695,311), (38789,279), (49016,512)] (by decide +kernel)
private theorem r49041 : OptReplay.Span certDb 49041 49042 :=
  OptReplay.advanceRup certDb 49041 [(818,223), (48939,159), (5616,191), (39483,512)] (by decide +kernel)
private theorem r49042 : OptReplay.Span certDb 49042 49043 :=
  OptReplay.advanceRup certDb 49042 [(3680,353), (22895,512)] (by decide +kernel)
private theorem r49043 : OptReplay.Span certDb 49043 49044 :=
  OptReplay.advanceRup certDb 49043 [(39271,185), (974,145), (6079,177), (8622,153), (7371,512)] (by decide +kernel)
private theorem r49044 : OptReplay.Span certDb 49044 49045 :=
  OptReplay.advanceRup certDb 49044 [(726,305), (490,369), (23887,353), (48915,289), (7479,512)] (by decide +kernel)
private theorem r49045 : OptReplay.Span certDb 49045 49046 :=
  OptReplay.advanceRup certDb 49045 [(40725,207), (822,151), (1234,22), (40106,119), (45001,255), (41279,230), (817,167), (34017,239), (41280,190), (818,223), (7368,142), (49034,31), (49037,221), (1237,156), (37191,94), (46560,15), (1147,71), (6716,111), (39519,63), (6988,55), (1261,236), (33020,229), (49038,245), (33486,205), (48507,164), (45689,212), (8883,140), (37095,173), (34114,253), (33085,181), (48793,189), (8611,197), (44694,512)] (by decide +kernel)
private theorem r49046 : OptReplay.Span certDb 49046 49047 :=
  OptReplay.advanceRup certDb 49046 [(870,141), (5646,245), (8883,512)] (by decide +kernel)
private theorem r49047 : OptReplay.Span certDb 49047 49048 :=
  OptReplay.advanceRup certDb 49047 [(45001,255), (41279,230), (817,167), (34017,239), (49041,175), (822,151), (818,223), (40725,207), (1234,22), (40106,119), (49045,79), (1249,204), (35810,39), (1240,164), (42167,173), (1243,46), (47548,15), (24876,102), (38292,94), (48999,63), (49046,237), (1261,110), (40357,31), (44284,71), (1237,156), (39307,512)] (by decide +kernel)
private theorem r49048 : OptReplay.Span certDb 49048 49049 :=
  OptReplay.advanceRup certDb 49048 [(40357,23), (33425,55), (32787,38), (22804,86), (35534,512)] (by decide +kernel)
private theorem r49049 : OptReplay.Span certDb 49049 49050 :=
  OptReplay.advanceRup certDb 49049 [(37795,103), (40357,23), (1249,204), (47012,213), (49048,47), (1243,172), (42167,165), (981,141), (6169,197), (6173,189), (5696,245), (1240,38), (8883,14), (7387,220), (44452,7), (38600,63), (36429,95), (34737,55), (38699,71), (34236,512)] (by decide +kernel)
private theorem r49050 : OptReplay.Span certDb 49050 49051 :=
  OptReplay.advanceRup certDb 49050 [(49047,148), (45001,255), (41279,230), (817,167), (34017,239), (822,151), (41280,190), (40725,207), (818,223), (7368,142), (49034,31), (49037,221), (1237,156), (37191,94), (43544,512)] (by decide +kernel)
private theorem r49051 : OptReplay.Span certDb 49051 49052 :=
  OptReplay.advanceRup certDb 49051 [(41745,492), (31448,512)] (by decide +kernel)
private theorem r49052 : OptReplay.Span certDb 49052 49053 :=
  OptReplay.advanceRup certDb 49052 [(41887,19), (31433,67), (42095,27), (38742,512)] (by decide +kernel)
private theorem r49053 : OptReplay.Span certDb 49053 49054 :=
  OptReplay.advanceRup certDb 49053 [(43762,115), (49052,83), (1251,466), (27415,427), (1242,42), (1066,107), (47689,90), (18152,512)] (by decide +kernel)
private theorem r49054 : OptReplay.Span certDb 49054 49055 :=
  OptReplay.advanceRup certDb 49054 [(1251,466), (7328,338), (27415,427), (423,299), (7488,512)] (by decide +kernel)
private theorem r49055 : OptReplay.Span certDb 49055 49056 :=
  OptReplay.advanceRup certDb 49055 [(828,237), (5675,221), (1261,110), (37191,94), (40357,23), (49025,512)] (by decide +kernel)
private theorem r49056 : OptReplay.Span certDb 49056 49057 :=
  OptReplay.advanceRup certDb 49056 [(930,221), (49024,512)] (by decide +kernel)
private theorem r49057 : OptReplay.Span certDb 49057 49058 :=
  OptReplay.advanceRup certDb 49057 [(1249,204), (866,237), (897,197), (5980,189), (1261,110), (49049,118), (47013,63), (37254,220), (8898,70), (5964,165), (25642,46), (1240,38), (6481,87), (22804,512)] (by decide +kernel)
private theorem r49058 : OptReplay.Span certDb 49058 49059 :=
  OptReplay.advanceRup certDb 49058 [(47069,237), (48832,188), (1261,110), (34390,221), (37193,512)] (by decide +kernel)
private theorem r49059 : OptReplay.Span certDb 49059 49060 :=
  OptReplay.advanceRup certDb 49059 [(6008,153), (973,129), (807,249), (971,177), (41271,304), (726,281), (7377,286), (38466,383), (7443,376), (43610,366), (35985,257), (4246,263), (41299,512)] (by decide +kernel)
private theorem r49060 : OptReplay.Span certDb 49060 49061 :=
  OptReplay.advanceRup certDb 49060 [(970,129), (7348,136), (7382,240), (6141,153), (45614,512)] (by decide +kernel)
private theorem r49061 : OptReplay.Span certDb 49061 49062 :=
  OptReplay.advanceRup certDb 49061 [(5618,191), (43539,157), (47502,245), (49041,175), (40725,207), (1249,204), (44738,173), (1243,46), (34845,39), (46618,231), (822,151), (818,223), (37795,111), (42170,87), (39498,94), (44605,119), (32550,63), (28972,71), (36480,221), (33823,512)] (by decide +kernel)
private theorem r49062 : OptReplay.Span certDb 49062 49063 :=
  OptReplay.advanceRup certDb 49062 [(40725,207), (42017,54), (33823,70), (45621,512)] (by decide +kernel)
private theorem r49063 : OptReplay.Span certDb 49063 49064 :=
  OptReplay.advanceRup certDb 49063 [(40725,207), (46618,231), (1258,102), (47012,213), (5618,191), (44934,238), (822,151), (818,223), (49062,62), (45666,71), (1200,55), (37222,197), (32968,512)] (by decide +kernel)
private theorem r49064 : OptReplay.Span certDb 49064 49065 :=
  OptReplay.advanceRup certDb 49064 [(44587,55), (44270,63), (42017,512)] (by decide +kernel)
private theorem r49065 : OptReplay.Span certDb 49065 49066 :=
  OptReplay.advanceRup certDb 49065 [(40725,207), (44934,238), (46618,231), (1258,102), (49041,175), (1249,204), (44738,173), (1243,46), (49061,31), (49064,111), (5618,191), (43539,157), (47502,245), (818,223), (1255,94), (49063,236), (48310,22), (48392,512)] (by decide +kernel)
private theorem r49066 : OptReplay.Span certDb 49066 49067 :=
  OptReplay.advanceRup certDb 49066 [(5618,191), (43539,157), (47502,245), (40725,207), (46618,231), (1258,102), (1249,204), (49061,31), (49065,220), (6062,189), (36480,118), (48543,87), (1246,62), (37031,512)] (by decide +kernel)
private theorem r49067 : OptReplay.Span certDb 49067 49068 :=
  OptReplay.advanceRup certDb 49067 [(34845,39), (1051,111), (1052,31), (1046,119), (33558,94), (1056,87), (48146,15), (42663,71), (47092,55), (1057,63), (34830,512)] (by decide +kernel)
private theorem r49068 : OptReplay.Span certDb 49068 49069 :=
  OptReplay.advanceRup certDb 49068 [(40725,207), (44934,238), (46618,231), (1258,102), (49041,175), (1249,204), (44738,173), (1243,46), (49064,111), (49067,127), (43539,157), (5618,191), (818,223), (47502,245), (49066,140), (876,237), (930,221), (8527,197), (1255,94), (49062,62), (8901,70), (26696,512)] (by decide +kernel)
private theorem r49069 : OptReplay.Span certDb 49069 49070 :=
  OptReplay.advanceRup certDb 49069 [(44738,173), (7353,140), (840,245), (930,221), (34388,189), (7386,180), (33736,512)] (by decide +kernel)
private theorem r49070 : OptReplay.Span certDb 49070 49071 :=
  OptReplay.advanceRup certDb 49070 [(43539,157), (40725,207), (1249,204), (46618,231), (49041,175), (1258,102), (7355,252), (44738,173), (1243,46), (49067,127), (49069,164), (49061,31), (49068,512)] (by decide +kernel)
private theorem r49071 : OptReplay.Span certDb 49071 49072 :=
  OptReplay.advanceRup certDb 49071 [(2458,441), (33529,449), (14039,512)] (by decide +kernel)
private theorem r49072 : OptReplay.Span certDb 49072 49073 :=
  OptReplay.advanceRup certDb 49072 [(48827,497), (2457,393), (14022,512)] (by decide +kernel)
private theorem r49073 : OptReplay.Span certDb 49073 49074 :=
  OptReplay.advanceRup certDb 49073 [(45711,421), (7376,412), (367,405), (40406,493), (49031,485), (49003,460), (35907,477), (7434,488), (49071,385), (49072,441), (14039,448), (32710,465), (31773,512)] (by decide +kernel)
private theorem r49074 : OptReplay.Span certDb 49074 49075 :=
  OptReplay.advanceRup certDb 49074 [(45711,421), (7380,416), (44143,429), (367,405), (40406,493), (368,397), (49031,485), (49003,460), (35907,477), (7434,488), (49071,385), (49072,441), (14039,448), (2450,425), (2452,393), (16633,512)] (by decide +kernel)
private theorem r49075 : OptReplay.Span certDb 49075 49076 :=
  OptReplay.advanceRup certDb 49075 [(35186,441), (3150,401), (3151,393), (1736,505), (7404,444), (32056,433), (14006,484), (2573,437), (2578,405), (16682,512)] (by decide +kernel)
private theorem r49076 : OptReplay.Span certDb 49076 49077 :=
  OptReplay.advanceRup certDb 49076 [(45711,421), (7380,416), (14039,476), (7404,444), (46217,397), (25292,429), (46219,485), (14006,504), (1753,393), (1749,425), (16633,512)] (by decide +kernel)
private theorem r49077 : OptReplay.Span certDb 49077 49078 :=
  OptReplay.advanceRup certDb 49077 [(45711,421), (7380,416), (49075,449), (49076,440), (68,505), (41934,401), (48827,497), (3181,393), (14006,484), (7438,500), (7538,488), (1911,405), (85,493), (49072,512)] (by decide +kernel)
private theorem r49078 : OptReplay.Span certDb 49078 49079 :=
  OptReplay.advanceRup certDb 49078 [(45711,421), (7380,416), (49073,408), (49074,413), (49077,384), (33986,393), (357,425), (32157,473), (24397,505), (46680,433), (48781,464), (39032,488), (31832,497), (49071,476), (2458,441), (7438,500), (7404,444), (1927,405), (23644,460), (14022,492), (23834,512)] (by decide +kernel)
private theorem r49079 : OptReplay.Span certDb 49079 49080 :=
  OptReplay.advanceRup certDb 49079 [(7438,500), (41935,493), (46127,461), (14022,404), (31282,512)] (by decide +kernel)
private theorem r49080 : OptReplay.Span certDb 49080 49081 :=
  OptReplay.advanceRup certDb 49080 [(204,481), (371,393), (7404,444), (25260,457), (49079,496), (31827,489), (7434,492), (7566,448), (25396,429), (33529,417), (13993,512)] (by decide +kernel)
private theorem r49081 : OptReplay.Span certDb 49081 49082 :=
  OptReplay.advanceRup certDb 49081 [(7376,408), (371,393), (49080,440), (42328,456), (3084,417), (2440,489), (7380,420), (13993,428), (7434,492), (35382,397), (36913,460), (31435,512)] (by decide +kernel)
private theorem r49082 : OptReplay.Span certDb 49082 49083 :=
  OptReplay.advanceRup certDb 49082 [(24397,505), (42328,456), (32043,496), (3084,417), (2123,465), (2440,489), (7380,420), (13993,428), (7434,492), (40787,477), (1885,501), (14079,512)] (by decide +kernel)
private theorem r49083 : OptReplay.Span certDb 49083 49084 :=
  OptReplay.advanceRup certDb 49083 [(7380,420), (13993,428), (1885,501), (33874,485), (31435,461), (325,445), (7438,496), (14071,448), (14030,432), (38704,512)] (by decide +kernel)
private theorem r49084 : OptReplay.Span certDb 49084 49085 :=
  OptReplay.advanceRup certDb 49084 [(27448,465), (48452,405), (23744,505), (3088,433), (14030,444), (224,477), (1882,501), (14079,512)] (by decide +kernel)
private theorem r49085 : OptReplay.Span certDb 49085 49086 :=
  OptReplay.advanceRup certDb 49085 [(49082,409), (7434,492), (48452,405), (49083,416), (48799,481), (33529,449), (49084,457), (7566,512)] (by decide +kernel)
private theorem r49086 : OptReplay.Span certDb 49086 49087 :=
  OptReplay.advanceRup certDb 49086 [(49082,409), (49085,488), (2458,417), (2434,465), (58,505), (7380,420), (13993,428), (46489,405), (40787,477), (33874,485), (31435,461), (325,445), (14079,500), (14030,432), (23694,493), (36415,497), (14022,512)] (by decide +kernel)
private theorem r49087 : OptReplay.Span certDb 49087 49088 :=
  OptReplay.advanceRup certDb 49087 [(49086,392), (362,417), (3142,449), (34930,433), (371,409), (7380,420), (28493,505), (46489,405), (14030,444), (224,477), (45496,501), (7438,496), (14079,464), (34670,456), (2124,512)] (by decide +kernel)
private theorem r49088 : OptReplay.Span certDb 49088 49089 :=
  OptReplay.advanceRup certDb 49088 [(362,417), (41718,457), (7380,420), (34670,497), (45496,501), (7438,512)] (by decide +kernel)
private theorem r49089 : OptReplay.Span certDb 49089 49090 :=
  OptReplay.advanceRup certDb 49089 [(7380,420), (13993,428), (325,512)] (by decide +kernel)
private theorem r49090 : OptReplay.Span certDb 49090 49091 :=
  OptReplay.advanceRup certDb 49090 [(42167,165), (981,141), (44738,253), (49078,389), (7346,384), (49081,412), (49087,441), (7404,444), (224,477), (33,509), (49088,393), (49089,416), (33529,449), (357,425), (14039,420), (22497,492), (45496,501), (2262,485), (48525,461), (7438,496), (14071,488), (36645,505), (118,473), (34657,464), (34461,512)] (by decide +kernel)
private theorem r49091 : OptReplay.Span certDb 49091 49092 :=
  OptReplay.advanceRup certDb 49091 [(357,425), (36645,505), (118,473), (19137,432), (7559,488), (18291,512)] (by decide +kernel)
private theorem r49092 : OptReplay.Span certDb 49092 49093 :=
  OptReplay.advanceRup certDb 49092 [(22749,395), (18482,491), (7460,266), (7520,362), (27313,512)] (by decide +kernel)
private theorem r49093 : OptReplay.Span certDb 49093 49094 :=
  OptReplay.advanceRup certDb 49093 [(68,409), (39227,433), (14030,512)] (by decide +kernel)
private theorem r49094 : OptReplay.Span certDb 49094 49095 :=
  OptReplay.advanceRup certDb 49094 [(3181,441), (3151,449), (14039,512)] (by decide +kernel)
private theorem r49095 : OptReplay.Span certDb 49095 49096 :=
  OptReplay.advanceRup certDb 49095 [(614,347), (25125,259), (43272,283), (3582,339), (7291,26), (7328,82), (38656,355), (34780,99), (7336,512)] (by decide +kernel)
private theorem r49096 : OptReplay.Span certDb 49096 49097 :=
  OptReplay.advanceRup certDb 49096 [(44870,71), (1109,111), (1185,55), (23558,31), (33221,512)] (by decide +kernel)
private theorem r49097 : OptReplay.Span certDb 49097 49098 :=
  OptReplay.advanceRup certDb 49097 [(42993,51), (41887,19), (7312,306), (7286,274), (651,512)] (by decide +kernel)
private theorem r49098 : OptReplay.Span certDb 49098 49099 :=
  OptReplay.advanceRup certDb 49098 [(44219,98), (41855,512)] (by decide +kernel)
private theorem r49099 : OptReplay.Span certDb 49099 49100 :=
  OptReplay.advanceRup certDb 49099 [(49098,11), (7278,266), (3582,291), (3515,363), (43324,275), (43089,512)] (by decide +kernel)
private theorem r49100 : OptReplay.Span certDb 49100 49101 :=
  OptReplay.advanceRup certDb 49100 [(41887,123), (48755,106), (42190,512)] (by decide +kernel)
private theorem r49101 : OptReplay.Span certDb 49101 49102 :=
  OptReplay.advanceRup certDb 49101 [(48709,3), (7268,10), (46099,512)] (by decide +kernel)
private theorem r49102 : OptReplay.Span certDb 49102 49103 :=
  OptReplay.advanceRup certDb 49102 [(28713,307), (29138,512)] (by decide +kernel)
private theorem r49103 : OptReplay.Span certDb 49103 49104 :=
  OptReplay.advanceRup certDb 49103 [(24540,259), (25076,283), (733,291), (45399,323), (5038,339), (45694,346), (27308,307), (40696,379), (7312,50), (7345,122), (21828,512)] (by decide +kernel)
private theorem r49104 : OptReplay.Span certDb 49104 49105 :=
  OptReplay.advanceRup certDb 49104 [(44219,98), (44209,67), (1126,107), (48719,19), (44533,363), (7339,512)] (by decide +kernel)
private theorem r49105 : OptReplay.Span certDb 49105 49106 :=
  OptReplay.advanceRup certDb 49105 [(46260,35), (7296,290), (3582,339), (43272,283), (7328,82), (7291,26), (34780,512)] (by decide +kernel)
private theorem r49106 : OptReplay.Span certDb 49106 49107 :=
  OptReplay.advanceRup certDb 49106 [(43080,107), (35792,3), (40858,512)] (by decide +kernel)
private theorem r49107 : OptReplay.Span certDb 49107 49108 :=
  OptReplay.advanceRup certDb 49107 [(6385,19), (35862,99), (44591,512)] (by decide +kernel)
private theorem r49108 : OptReplay.Span certDb 49108 49109 :=
  OptReplay.advanceRup certDb 49108 [(43201,19), (38357,67), (38415,51), (7319,322), (7312,306), (48603,512)] (by decide +kernel)
private theorem r49109 : OptReplay.Span certDb 49109 49110 :=
  OptReplay.advanceRup certDb 49109 [(41377,31), (48778,512)] (by decide +kernel)
private theorem r49110 : OptReplay.Span certDb 49110 49111 :=
  OptReplay.advanceRup certDb 49110 [(40725,207), (46618,231), (1258,228), (49041,175), (822,151), (1234,22), (39442,87), (40106,119), (44934,238), (818,223), (1255,220), (42552,7), (7330,126), (32408,38), (49109,47), (1243,172), (48291,62), (33704,213), (39588,31), (24962,55), (33221,236), (5832,157), (47090,512)] (by decide +kernel)
private theorem r49111 : OptReplay.Span certDb 49111 49112 :=
  OptReplay.advanceRup certDb 49111 [(42189,39), (1128,103), (24102,55), (7299,512)] (by decide +kernel)
private theorem r49112 : OptReplay.Span certDb 49112 49113 :=
  OptReplay.advanceRup certDb 49112 [(1258,228), (24876,47), (5978,173), (1243,512)] (by decide +kernel)
private theorem r49113 : OptReplay.Span certDb 49113 49114 :=
  OptReplay.advanceRup certDb 49113 [(1234,22), (35810,39), (1249,204), (19271,197), (898,181), (866,237), (899,157), (48537,512)] (by decide +kernel)
private theorem r49114 : OptReplay.Span certDb 49114 49115 :=
  OptReplay.advanceRup certDb 49114 [(7328,82), (13944,66), (28439,512)] (by decide +kernel)
private theorem r49115 : OptReplay.Span certDb 49115 49116 :=
  OptReplay.advanceRup certDb 49115 [(7307,58), (32733,74), (7182,512)] (by decide +kernel)
private theorem r49116 : OptReplay.Span certDb 49116 49117 :=
  OptReplay.advanceRup certDb 49116 [(1157,91), (45032,59), (41898,19), (7268,34), (1245,444), (45559,410), (38491,477), (41822,506), (1254,474), (22399,402), (32760,512)] (by decide +kernel)
private theorem r49117 : OptReplay.Span certDb 49117 49118 :=
  OptReplay.advanceRup certDb 49117 [(34084,499), (1263,500), (1157,91), (45032,59), (41898,19), (7268,34), (1248,460), (45560,410), (34132,477), (34370,444), (34672,483), (46127,388), (38493,468), (45729,512)] (by decide +kernel)
private theorem r49118 : OptReplay.Span certDb 49118 49119 :=
  OptReplay.advanceRup certDb 49118 [(7268,34), (19885,107), (43591,91), (26565,19), (47679,512)] (by decide +kernel)
private theorem r49119 : OptReplay.Span certDb 49119 49120 :=
  OptReplay.advanceRup certDb 49119 [(246,441), (241,457), (7500,442), (7508,458), (26809,512)] (by decide +kernel)
private theorem r49120 : OptReplay.Span certDb 49120 49121 :=
  OptReplay.advanceRup certDb 49120 [(49118,99), (7270,26), (7268,34), (49115,106), (44369,19), (46599,82), (49116,442), (26809,512)] (by decide +kernel)
private theorem r49121 : OptReplay.Span certDb 49121 49122 :=
  OptReplay.advanceRup certDb 49121 [(792,157), (5468,181), (8886,512)] (by decide +kernel)
private theorem r49122 : OptReplay.Span certDb 49122 49123 :=
  OptReplay.advanceRup certDb 49122 [(49118,99), (7270,26), (7268,34), (49115,106), (44369,19), (46599,82), (1157,91), (45032,59), (6648,115), (6828,51), (38491,477), (38493,512)] (by decide +kernel)
private theorem r49123 : OptReplay.Span certDb 49123 49124 :=
  OptReplay.advanceRup certDb 49123 [(49118,99), (7270,26), (7268,34), (49115,106), (44369,19), (46599,82), (1157,91), (45032,59), (6648,115), (6828,51), (49122,445), (1245,442), (49117,458), (31654,500), (26809,475), (34369,477), (1254,512)] (by decide +kernel)
private theorem r49124 : OptReplay.Span certDb 49124 49125 :=
  OptReplay.advanceRup certDb 49124 [(49118,99), (7270,26), (7268,34), (49115,106), (44369,19), (46599,82), (1157,91), (45032,59), (6648,115), (6828,51), (49123,468), (41778,405), (44827,509), (260,429), (1233,402), (1242,426), (18155,411), (27415,467), (45559,442), (45560,458), (43509,512)] (by decide +kernel)
private theorem r49125 : OptReplay.Span certDb 49125 49126 :=
  OptReplay.advanceRup certDb 49125 [(37808,67), (48709,19), (39263,107), (44533,363), (7339,512)] (by decide +kernel)
private theorem r49126 : OptReplay.Span certDb 49126 49127 :=
  OptReplay.advanceRup certDb 49126 [(49100,83), (49101,34), (41463,512)] (by decide +kernel)
private theorem r49127 : OptReplay.Span certDb 49127 49128 :=
  OptReplay.advanceRup certDb 49127 [(7354,196), (7355,156), (6165,512)] (by decide +kernel)
private theorem r49128 : OptReplay.Span certDb 49128 49129 :=
  OptReplay.advanceRup certDb 49128 [(7339,362), (535,275), (44594,322), (3515,339), (3530,259), (38290,291), (45009,67), (7328,82), (7296,34), (44533,18), (43126,512)] (by decide +kernel)
private theorem r49129 : OptReplay.Span certDb 49129 49130 :=
  OptReplay.advanceRup certDb 49129 [(44856,213), (47589,133), (7354,512)] (by decide +kernel)
private theorem r49130 : OptReplay.Span certDb 49130 49131 :=
  OptReplay.advanceRup certDb 49130 [(24,509), (39024,461), (46743,389), (27629,397), (40787,421), (46616,469), (24503,501), (40256,453), (25138,404), (36014,114), (38609,74), (26022,512)] (by decide +kernel)
private theorem r49131 : OptReplay.Span certDb 49131 49132 :=
  OptReplay.advanceRup certDb 49131 [(43640,432), (123,512)] (by decide +kernel)
private theorem r49132 : OptReplay.Span certDb 49132 49133 :=
  OptReplay.advanceRup certDb 49132 [(34717,481), (49131,512)] (by decide +kernel)
private theorem r49133 : OptReplay.Span certDb 49133 49134 :=
  OptReplay.advanceRup certDb 49133 [(49104,43), (49108,107), (49125,3), (49126,19), (7307,58), (7339,362), (40774,27), (44533,66), (7270,98), (48710,512)] (by decide +kernel)
private theorem r49134 : OptReplay.Span certDb 49134 49135 :=
  OptReplay.advanceRup certDb 49134 [(20412,90), (45011,512)] (by decide +kernel)
private theorem r49135 : OptReplay.Span certDb 49135 49136 :=
  OptReplay.advanceRup certDb 49135 [(7339,362), (19551,323), (7319,66), (37808,3), (43463,19), (43423,91), (47679,42), (44644,512)] (by decide +kernel)
private theorem r49136 : OptReplay.Span certDb 49136 49137 :=
  OptReplay.advanceRup certDb 49136 [(49126,19), (7319,322), (48603,307), (28708,512)] (by decide +kernel)
private theorem r49137 : OptReplay.Span certDb 49137 49138 :=
  OptReplay.advanceRup certDb 49137 [(1124,59), (37808,3), (6830,35), (7270,26), (7296,290), (44496,91), (32685,114), (3582,339), (37899,83), (7328,512)] (by decide +kernel)
private theorem r49138 : OptReplay.Span certDb 49138 49139 :=
  OptReplay.advanceRup certDb 49138 [(35353,427), (40608,512)] (by decide +kernel)
private theorem r49139 : OptReplay.Span certDb 49139 49140 :=
  OptReplay.advanceRup certDb 49139 [(1052,31), (47092,55), (47681,71), (42693,512)] (by decide +kernel)
private theorem r49140 : OptReplay.Span certDb 49140 49141 :=
  OptReplay.advanceRup certDb 49140 [(41887,19), (31433,67), (43080,107), (44533,363), (7339,512)] (by decide +kernel)
private theorem r49141 : OptReplay.Span certDb 49141 49142 :=
  OptReplay.advanceRup certDb 49141 [(37808,3), (40774,27), (45104,58), (7270,98), (25150,19), (48710,512)] (by decide +kernel)
private theorem r49142 : OptReplay.Span certDb 49142 49143 :=
  OptReplay.advanceRup certDb 49142 [(35071,123), (39263,3), (38415,51), (26203,91), (35067,115), (7267,258), (7312,306), (7342,370), (38774,512)] (by decide +kernel)
private theorem r49143 : OptReplay.Span certDb 49143 49144 :=
  OptReplay.advanceRup certDb 49143 [(26757,63), (49112,189), (1246,512)] (by decide +kernel)
private theorem r49144 : OptReplay.Span certDb 49144 49145 :=
  OptReplay.advanceRup certDb 49144 [(486,275), (42645,347), (32094,512)] (by decide +kernel)
private theorem r49145 : OptReplay.Span certDb 49145 49146 :=
  OptReplay.advanceRup certDb 49145 [(1245,442), (22665,501), (39800,427), (19932,403), (31299,411), (23491,499), (1242,428), (19933,419), (46292,512)] (by decide +kernel)
private theorem r49146 : OptReplay.Span certDb 49146 49147 :=
  OptReplay.advanceRup certDb 49146 [(21384,482), (7478,416), (20086,411), (2144,409), (7476,512)] (by decide +kernel)
private theorem r49147 : OptReplay.Span certDb 49147 49148 :=
  OptReplay.advanceRup certDb 49147 [(37861,477), (39810,389), (39811,429), (1242,426), (24112,413), (42488,474), (42183,411), (1236,512)] (by decide +kernel)
private theorem r49148 : OptReplay.Span certDb 49148 49149 :=
  OptReplay.advanceRup certDb 49148 [(38302,99), (46598,512)] (by decide +kernel)
private theorem r49149 : OptReplay.Span certDb 49149 49150 :=
  OptReplay.advanceRup certDb 49149 [(37735,323), (7312,50), (7319,66), (43515,512)] (by decide +kernel)
private theorem r49150 : OptReplay.Span certDb 49150 49151 :=
  OptReplay.advanceRup certDb 49150 [(42337,10), (49114,512)] (by decide +kernel)
private theorem r49151 : OptReplay.Span certDb 49151 49152 :=
  OptReplay.advanceRup certDb 49151 [(28552,490), (45776,403), (32671,512)] (by decide +kernel)
private theorem r49152 : OptReplay.Span certDb 49152 49153 :=
  OptReplay.advanceRup certDb 49152 [(1234,22), (1114,63), (1246,188), (6060,181), (929,157), (35101,512)] (by decide +kernel)
private theorem r49153 : OptReplay.Span certDb 49153 49154 :=
  OptReplay.advanceRup certDb 49153 [(37808,3), (31686,59), (1157,91), (7270,98), (48711,18), (42777,512)] (by decide +kernel)
private theorem r49154 : OptReplay.Span certDb 49154 49155 :=
  OptReplay.advanceRup certDb 49154 [(1234,22), (1114,63), (1246,188), (979,181), (6172,157), (35101,512)] (by decide +kernel)
private theorem r49155 : OptReplay.Span certDb 49155 49156 :=
  OptReplay.advanceRup certDb 49155 [(46540,466), (2930,512)] (by decide +kernel)
private theorem r49156 : OptReplay.Span certDb 49156 49157 :=
  OptReplay.advanceRup certDb 49156 [(1181,43), (1177,75), (43107,91), (1208,59), (37271,106), (45703,67), (38415,11), (7319,322), (13952,330), (645,512)] (by decide +kernel)
private theorem r49157 : OptReplay.Span certDb 49157 49158 :=
  OptReplay.advanceRup certDb 49157 [(1138,75), (38657,512)] (by decide +kernel)
private theorem r49158 : OptReplay.Span certDb 49158 49159 :=
  OptReplay.advanceRup certDb 49158 [(41445,444), (41450,512)] (by decide +kernel)
private theorem r49159 : OptReplay.Span certDb 49159 49160 :=
  OptReplay.advanceRup certDb 49159 [(41855,11), (38061,512)] (by decide +kernel)
private theorem r49160 : OptReplay.Span certDb 49160 49161 :=
  OptReplay.advanceRup certDb 49160 [(25619,378), (23812,347), (38774,371), (13990,512)] (by decide +kernel)
private theorem r49161 : OptReplay.Span certDb 49161 49162 :=
  OptReplay.advanceRup certDb 49161 [(25311,419), (23491,459), (34006,468), (1239,420), (1248,460), (37049,512)] (by decide +kernel)
private theorem r49162 : OptReplay.Span certDb 49162 49163 :=
  OptReplay.advanceRup certDb 49162 [(7160,23), (23484,118), (13961,62), (23810,7), (20453,512)] (by decide +kernel)
private theorem r49163 : OptReplay.Span certDb 49163 49164 :=
  OptReplay.advanceRup certDb 49163 [(1135,7), (37792,512)] (by decide +kernel)
private theorem r49164 : OptReplay.Span certDb 49164 49165 :=
  OptReplay.advanceRup certDb 49164 [(822,151), (818,223), (40725,207), (48800,127), (1145,95), (1169,47), (7309,62), (1255,220), (44621,512)] (by decide +kernel)
private theorem r49165 : OptReplay.Span certDb 49165 49166 :=
  OptReplay.advanceRup certDb 49165 [(4039,371), (23106,512)] (by decide +kernel)
private theorem r49166 : OptReplay.Span certDb 49166 49167 :=
  OptReplay.advanceRup certDb 49166 [(36317,62), (31853,512)] (by decide +kernel)
private theorem r49167 : OptReplay.Span certDb 49167 49168 :=
  OptReplay.advanceRup certDb 49167 [(7486,294), (7336,102), (4212,351), (48310,95), (7333,512)] (by decide +kernel)
private theorem r49168 : OptReplay.Span certDb 49168 49169 :=
  OptReplay.advanceRup certDb 49168 [(49098,43), (1099,91), (35067,107), (1105,19), (37706,27), (27857,59), (23545,67), (23235,75), (40695,512)] (by decide +kernel)
private theorem r49169 : OptReplay.Span certDb 49169 49170 :=
  OptReplay.advanceRup certDb 49169 [(1151,71), (38304,7), (7272,512)] (by decide +kernel)
private theorem r49170 : OptReplay.Span certDb 49170 49171 :=
  OptReplay.advanceRup certDb 49170 [(476,371), (43109,338), (4350,512)] (by decide +kernel)
private theorem r49171 : OptReplay.Span certDb 49171 49172 :=
  OptReplay.advanceRup certDb 49171 [(22272,375), (593,271), (4177,367), (7468,512)] (by decide +kernel)
private theorem r49172 : OptReplay.Span certDb 49172 49173 :=
  OptReplay.advanceRup certDb 49172 [(886,169), (800,249), (881,201), (882,193), (5923,129), (887,145), (41702,512)] (by decide +kernel)
private theorem r49173 : OptReplay.Span certDb 49173 49174 :=
  OptReplay.advanceRup certDb 49173 [(21598,193), (1044,145), (7408,448), (7369,400), (26481,512)] (by decide +kernel)
private theorem r49174 : OptReplay.Span certDb 49174 49175 :=
  OptReplay.advanceRup certDb 49174 [(277,465), (26481,385), (7510,336), (21378,256), (38043,280), (5285,512)] (by decide +kernel)
private theorem r49175 : OptReplay.Span certDb 49175 49176 :=
  OptReplay.advanceRup certDb 49175 [(997,129), (6202,161), (852,241), (41299,256), (41268,352), (35212,512)] (by decide +kernel)
private theorem r49176 : OptReplay.Span certDb 49176 49177 :=
  OptReplay.advanceRup certDb 49176 [(1033,137), (44021,233), (7360,264), (7435,360), (38966,512)] (by decide +kernel)
private theorem r49177 : OptReplay.Span certDb 49177 49178 :=
  OptReplay.advanceRup certDb 49177 [(48291,230), (48791,175), (38780,223), (34017,247), (1243,172), (1255,220), (1264,244), (22855,237), (5674,205), (33673,229), (7413,512)] (by decide +kernel)
private theorem r49178 : OptReplay.Span certDb 49178 49179 :=
  OptReplay.advanceRup certDb 49178 [(1255,222), (39020,191), (38780,239), (1246,188), (1261,236), (871,512)] (by decide +kernel)
private theorem r49179 : OptReplay.Span certDb 49179 49180 :=
  OptReplay.advanceRup certDb 49179 [(994,185), (996,129), (7404,440), (41299,256), (7346,384), (35985,377), (25752,265), (7524,504), (7460,392), (1632,497), (24071,512)] (by decide +kernel)
private theorem r49180 : OptReplay.Span certDb 49180 49181 :=
  OptReplay.advanceRup certDb 49180 [(47012,213), (42017,239), (1252,214), (44934,512)] (by decide +kernel)
private theorem r49181 : OptReplay.Span certDb 49181 49182 :=
  OptReplay.advanceRup certDb 49181 [(36069,329), (7416,200), (46831,129), (6184,161), (41299,256), (7381,288), (5063,512)] (by decide +kernel)
private theorem r49182 : OptReplay.Span certDb 49182 49183 :=
  OptReplay.advanceRup certDb 49182 [(996,129), (5919,233), (41299,256), (7435,360), (41653,512)] (by decide +kernel)
private theorem r49183 : OptReplay.Span certDb 49183 49184 :=
  OptReplay.advanceRup certDb 49183 [(1020,169), (1011,185), (39801,233), (7393,248), (39808,512)] (by decide +kernel)
private theorem r49184 : OptReplay.Span certDb 49184 49185 :=
  OptReplay.advanceRup certDb 49184 [(742,289), (24790,345), (14050,512)] (by decide +kernel)
private theorem r49185 : OptReplay.Span certDb 49185 49186 :=
  OptReplay.advanceRup certDb 49185 [(49183,137), (7360,264), (25752,257), (39847,329), (41299,128), (7416,200), (48787,512)] (by decide +kernel)
private theorem r49186 : OptReplay.Span certDb 49186 49187 :=
  OptReplay.advanceRup certDb 49186 [(41299,128), (21378,384), (49173,512)] (by decide +kernel)
private theorem r49187 : OptReplay.Span certDb 49187 49188 :=
  OptReplay.advanceRup certDb 49187 [(1264,246), (33310,191), (1246,188), (36328,239), (48591,255), (7399,174), (819,167), (46618,159), (5581,199), (1237,156), (934,221), (22842,140), (46227,512)] (by decide +kernel)
private theorem r49188 : OptReplay.Span certDb 49188 49189 :=
  OptReplay.advanceRup certDb 49188 [(853,241), (1033,129), (946,217), (7438,496), (7346,384), (7426,472), (2112,512)] (by decide +kernel)
private theorem r49189 : OptReplay.Span certDb 49189 49190 :=
  OptReplay.advanceRup certDb 49189 [(25752,305), (38966,361), (24653,273), (41271,176), (14015,240), (851,512)] (by decide +kernel)
private theorem r49190 : OptReplay.Span certDb 49190 49191 :=
  OptReplay.advanceRup certDb 49190 [(934,157), (5967,181), (8886,512)] (by decide +kernel)
private theorem r49191 : OptReplay.Span certDb 49191 49192 :=
  OptReplay.advanceRup certDb 49191 [(49169,95), (37054,103), (38635,78), (39655,62), (37437,238), (42189,71), (35856,118), (48540,47), (21520,15), (1201,55), (5807,151), (47633,111), (36984,127), (33648,512)] (by decide +kernel)
private theorem r49192 : OptReplay.Span certDb 49192 49193 :=
  OptReplay.advanceRup certDb 49192 [(4387,363), (650,307), (7339,110), (7312,54), (23555,512)] (by decide +kernel)
private theorem r49193 : OptReplay.Span certDb 49193 49194 :=
  OptReplay.advanceRup certDb 49193 [(49169,95), (7330,126), (35856,79), (46259,512)] (by decide +kernel)
private theorem r49194 : OptReplay.Span certDb 49194 49195 :=
  OptReplay.advanceRup certDb 49194 [(742,257), (41299,128), (21378,384), (970,209), (997,145), (7420,336), (7369,400), (5062,305), (5054,321), (21379,432), (44223,377), (1748,505), (7524,512)] (by decide +kernel)
private theorem r49195 : OptReplay.Span certDb 49195 49196 :=
  OptReplay.advanceRup certDb 49195 [(48823,143), (970,209), (21598,185), (34420,201), (1042,153), (7420,336), (7405,312), (14028,344), (40826,512)] (by decide +kernel)
private theorem r49196 : OptReplay.Span certDb 49196 49197 :=
  OptReplay.advanceRup certDb 49196 [(49176,249), (48788,377), (7443,512)] (by decide +kernel)
private theorem r49197 : OptReplay.Span certDb 49197 49198 :=
  OptReplay.advanceRup certDb 49197 [(742,289), (49196,161), (7381,512)] (by decide +kernel)
private theorem r49198 : OptReplay.Span certDb 49198 49199 :=
  OptReplay.advanceRup certDb 49198 [(42093,55), (40357,111), (7312,306), (7339,362), (25618,378), (41781,512)] (by decide +kernel)
private theorem r49199 : OptReplay.Span certDb 49199 49200 :=
  OptReplay.advanceRup certDb 49199 [(43516,238), (38780,223), (49177,196), (48291,230), (1255,220), (34017,247), (5677,245), (1264,512)] (by decide +kernel)
private theorem r49200 : OptReplay.Span certDb 49200 49201 :=
  OptReplay.advanceRup certDb 49200 [(46502,255), (1261,236), (22855,173), (41847,221), (22851,245), (1243,174), (1255,222), (1264,246), (49187,231), (48822,143), (819,167), (41279,158), (7360,264), (5610,151), (49189,161), (742,289), (7381,512)] (by decide +kernel)
private theorem r49201 : OptReplay.Span certDb 49201 49202 :=
  OptReplay.advanceRup certDb 49201 [(997,193), (28524,329), (31210,345), (5052,337), (7416,200), (31225,289), (48511,217), (41523,233), (7381,160), (14050,184), (43934,248), (41914,512)] (by decide +kernel)
private theorem r49202 : OptReplay.Span certDb 49202 49203 :=
  OptReplay.advanceRup certDb 49202 [(26481,401), (38704,497), (33524,457), (47486,409), (7369,144), (7438,240), (21796,512)] (by decide +kernel)
private theorem r49203 : OptReplay.Span certDb 49203 49204 :=
  OptReplay.advanceRup certDb 49203 [(49194,289), (996,161), (7381,512)] (by decide +kernel)
private theorem r49204 : OptReplay.Span certDb 49204 49205 :=
  OptReplay.advanceRup certDb 49204 [(1039,141), (47593,221), (8882,512)] (by decide +kernel)
private theorem r49205 : OptReplay.Span certDb 49205 49206 :=
  OptReplay.advanceRup certDb 49205 [(38780,223), (48291,230), (5785,191), (1255,220), (1246,188), (38990,512)] (by decide +kernel)
private theorem r49206 : OptReplay.Span certDb 49206 49207 :=
  OptReplay.advanceRup certDb 49206 [(7305,298), (13979,362), (4387,512)] (by decide +kernel)
private theorem r49207 : OptReplay.Span certDb 49207 49208 :=
  OptReplay.advanceRup certDb 49207 [(819,223), (817,231), (42331,191), (1255,220), (1258,228), (41279,158), (1246,188), (49190,150), (5634,512)] (by decide +kernel)
private theorem r49208 : OptReplay.Span certDb 49208 49209 :=
  OptReplay.advanceRup certDb 49208 [(7416,328), (7415,456), (39847,305), (2446,489), (21379,432), (23194,512)] (by decide +kernel)
private theorem r49209 : OptReplay.Span certDb 49209 49210 :=
  OptReplay.advanceRup certDb 49209 [(997,129), (7381,288), (7348,168), (5054,321), (5553,249), (44223,377), (7443,512)] (by decide +kernel)
private theorem r49210 : OptReplay.Span certDb 49210 49211 :=
  OptReplay.advanceRup certDb 49210 [(7460,392), (7360,136), (27380,401), (34316,145), (7369,512)] (by decide +kernel)
private theorem r49211 : OptReplay.Span certDb 49211 49212 :=
  OptReplay.advanceRup certDb 49211 [(49210,264), (48788,377), (754,281), (25752,305), (7524,504), (23325,512)] (by decide +kernel)
private theorem r49212 : OptReplay.Span certDb 49212 49213 :=
  OptReplay.advanceRup certDb 49212 [(200,481), (38852,497), (2842,473), (26698,457), (7438,240), (7426,216), (7415,200), (5743,512)] (by decide +kernel)
private theorem r49213 : OptReplay.Span certDb 49213 49214 :=
  OptReplay.advanceRup certDb 49213 [(819,167), (41269,174), (49019,255), (1252,212), (1258,228), (41279,158), (5829,221), (5610,151), (47476,512)] (by decide +kernel)
private theorem r49214 : OptReplay.Span certDb 49214 49215 :=
  OptReplay.advanceRup certDb 49214 [(7368,158), (35424,230), (46618,512)] (by decide +kernel)
private theorem r49215 : OptReplay.Span certDb 49215 49216 :=
  OptReplay.advanceRup certDb 49215 [(5639,221), (827,229), (829,141), (5655,165), (40610,181), (5644,213), (1255,222), (1258,230), (35939,151), (36357,166), (45681,512)] (by decide +kernel)
private theorem r49216 : OptReplay.Span certDb 49216 49217 :=
  OptReplay.advanceRup certDb 49216 [(27380,393), (26481,449), (7524,504), (45601,416), (1748,433), (35702,473), (37474,489), (21379,304), (39847,329), (25755,336), (43962,361), (40616,281), (7520,490), (32595,458), (32679,512)] (by decide +kernel)
private theorem r49217 : OptReplay.Span certDb 49217 49218 :=
  OptReplay.advanceRup certDb 49217 [(860,191), (35735,166), (42309,512)] (by decide +kernel)
private theorem r49218 : OptReplay.Span certDb 49218 49219 :=
  OptReplay.advanceRup certDb 49218 [(48540,47), (48939,175), (1243,172), (44934,238), (6878,103), (1027,141), (5671,229), (1258,230), (36936,220), (5930,223), (34884,143), (5674,205), (47593,157), (36459,512)] (by decide +kernel)
private theorem r49219 : OptReplay.Span certDb 49219 49220 :=
  OptReplay.advanceRup certDb 49219 [(37408,223), (34884,231), (1255,220), (1258,228), (33109,512)] (by decide +kernel)
private theorem r49220 : OptReplay.Span certDb 49220 49221 :=
  OptReplay.advanceRup certDb 49220 [(441,337), (3725,273), (443,313), (41303,208), (7405,184), (6134,512)] (by decide +kernel)
private theorem r49221 : OptReplay.Span certDb 49221 49222 :=
  OptReplay.advanceRup certDb 49221 [(362,417), (7404,440), (14047,472), (36696,512)] (by decide +kernel)
private theorem r49222 : OptReplay.Span certDb 49222 49223 :=
  OptReplay.advanceRup certDb 49222 [(887,233), (7416,328), (7410,224), (29419,257), (574,353), (28524,305), (36561,296), (41673,249), (34714,273), (40665,377), (7443,512)] (by decide +kernel)
private theorem r49223 : OptReplay.Span certDb 49223 49224 :=
  OptReplay.advanceRup certDb 49223 [(33575,313), (29419,257), (32084,337), (34719,273), (7405,190), (45830,512)] (by decide +kernel)
private theorem r49224 : OptReplay.Span certDb 49224 49225 :=
  OptReplay.advanceRup certDb 49224 [(48823,143), (41269,174), (7368,222), (38785,512)] (by decide +kernel)
private theorem r49225 : OptReplay.Span certDb 49225 49226 :=
  OptReplay.advanceRup certDb 49225 [(1237,156), (8882,220), (49035,512)] (by decide +kernel)
private theorem r49226 : OptReplay.Span certDb 49226 49227 :=
  OptReplay.advanceRup certDb 49226 [(840,141), (49225,158), (828,237), (1261,238), (5677,197), (49035,157), (8901,230), (29578,223), (16465,142), (34884,512)] (by decide +kernel)
private theorem r49227 : OptReplay.Span certDb 49227 49228 :=
  OptReplay.advanceRup certDb 49227 [(39588,31), (1114,111), (40102,119), (828,237), (1261,238), (47522,175), (1243,172), (5696,205), (49226,221), (32948,229), (36936,512)] (by decide +kernel)
private theorem r49228 : OptReplay.Span certDb 49228 49229 :=
  OptReplay.advanceRup certDb 49228 [(1201,63), (1212,47), (1088,119), (33549,31), (33552,95), (1132,103), (33286,111), (34122,15), (40846,71), (32481,512)] (by decide +kernel)
private theorem r49229 : OptReplay.Span certDb 49229 49230 :=
  OptReplay.advanceRup certDb 49229 [(47012,213), (828,237), (838,181), (1252,214), (1261,238), (43545,157), (45814,151), (43571,191), (8886,512)] (by decide +kernel)
private theorem r49230 : OptReplay.Span certDb 49230 49231 :=
  OptReplay.advanceRup certDb 49230 [(45814,151), (915,223), (43571,191), (47181,238), (1255,220), (33742,231), (33109,229), (1258,512)] (by decide +kernel)
private theorem r49231 : OptReplay.Span certDb 49231 49232 :=
  OptReplay.advanceRup certDb 49231 [(36328,223), (42333,191), (42318,196), (1255,220), (1246,188), (931,512)] (by decide +kernel)
private theorem r49232 : OptReplay.Span certDb 49232 49233 :=
  OptReplay.advanceRup certDb 49232 [(46595,395), (31983,491), (23706,459), (7520,488), (7508,456), (163,512)] (by decide +kernel)
private theorem r49233 : OptReplay.Span certDb 49233 49234 :=
  OptReplay.advanceRup certDb 49233 [(7360,264), (7359,392), (24653,257), (27380,385), (21378,512)] (by decide +kernel)
private theorem r49234 : OptReplay.Span certDb 49234 49235 :=
  OptReplay.advanceRup certDb 49234 [(29417,329), (4156,313), (7416,200), (7405,184), (21778,512)] (by decide +kernel)
private theorem r49235 : OptReplay.Span certDb 49235 49236 :=
  OptReplay.advanceRup certDb 49235 [(7369,400), (7370,272), (49233,512)] (by decide +kernel)
private theorem r49236 : OptReplay.Span certDb 49236 49237 :=
  OptReplay.advanceRup certDb 49236 [(7409,192), (45235,305), (5762,201), (21379,432), (7415,456), (32260,512)] (by decide +kernel)
private theorem r49237 : OptReplay.Span certDb 49237 49238 :=
  OptReplay.advanceRup certDb 49237 [(24653,257), (502,369), (21378,384), (7439,240), (49236,320), (29417,329), (44112,376), (692,313), (7416,200), (44623,185), (7405,512)] (by decide +kernel)
private theorem r49238 : OptReplay.Span certDb 49238 49239 :=
  OptReplay.advanceRup certDb 49238 [(7416,328), (7415,456), (39847,305), (32260,433), (21379,512)] (by decide +kernel)
private theorem r49239 : OptReplay.Span certDb 49239 49240 :=
  OptReplay.advanceRup certDb 49239 [(7360,264), (7409,192), (997,129), (995,185), (883,233), (7346,384), (49211,257), (7448,336), (49238,200), (5762,241), (6182,169), (41864,305), (7439,368), (7348,160), (7393,248), (31115,377), (41360,512)] (by decide +kernel)
private theorem r49240 : OptReplay.Span certDb 49240 49241 :=
  OptReplay.advanceRup certDb 49240 [(41269,214), (45001,255), (32168,507), (46595,395), (7360,264), (7359,392), (49235,144), (49237,273), (49239,320), (29417,329), (28492,257), (36684,361), (49232,419), (21378,384), (362,417), (7478,288), (26790,369), (736,297), (40822,313), (7439,240), (41297,160), (7405,184), (5773,512)] (by decide +kernel)
private theorem r49241 : OptReplay.Span certDb 49241 49242 :=
  OptReplay.advanceRup certDb 49241 [(21378,256), (7346,128), (24653,273), (1044,145), (7370,512)] (by decide +kernel)
private theorem r49242 : OptReplay.Span certDb 49242 49243 :=
  OptReplay.advanceRup certDb 49242 [(483,307), (414,379), (7369,400), (7370,272), (49216,376), (49208,200), (502,369), (3684,353), (3730,313), (7439,240), (7431,224), (7405,184), (40700,512)] (by decide +kernel)
private theorem r49243 : OptReplay.Span certDb 49243 49244 :=
  OptReplay.advanceRup certDb 49243 [(4039,267), (483,307), (414,379), (46595,395), (49241,384), (49242,144), (854,241), (7439,368), (49234,321), (7409,192), (21601,201), (49211,257), (7416,328), (24065,512)] (by decide +kernel)
private theorem r49244 : OptReplay.Span certDb 49244 49245 :=
  OptReplay.advanceRup certDb 49244 [(7460,392), (49210,193), (27380,401), (7409,320), (7369,144), (854,241), (1040,153), (887,233), (7439,368), (49222,200), (46985,169), (21778,185), (7393,248), (7405,312), (41673,225), (34562,257), (45761,377), (41282,512)] (by decide +kernel)
private theorem r49245 : OptReplay.Span certDb 49245 49246 :=
  OptReplay.advanceRup certDb 49245 [(48329,331), (4039,267), (483,307), (414,379), (41269,214), (45001,255), (37351,451), (37733,467), (32168,507), (37976,426), (46595,395), (1246,188), (5679,221), (1255,222), (7366,156), (5776,231), (5796,151), (37408,143), (35014,133), (49240,136), (49243,265), (7460,392), (34312,409), (49244,385), (21378,256), (7346,128), (1044,145), (7369,400), (7370,272), (26546,481), (26490,321), (7528,504), (7409,192), (1707,473), (970,209), (21689,241), (23900,176), (7426,216), (23759,512)] (by decide +kernel)
private theorem r49246 : OptReplay.Span certDb 49246 49247 :=
  OptReplay.advanceRup certDb 49246 [(754,281), (48788,377), (25752,305), (23325,505), (7524,512)] (by decide +kernel)
private theorem r49247 : OptReplay.Span certDb 49247 49248 :=
  OptReplay.advanceRup certDb 49247 [(5762,193), (5767,153), (5734,225), (7409,320), (7431,352), (41282,376), (29417,329), (36684,361), (3683,289), (49232,419), (7478,512)] (by decide +kernel)
private theorem r49248 : OptReplay.Span certDb 49248 49249 :=
  OptReplay.advanceRup certDb 49248 [(21378,384), (362,417), (49238,200), (49247,241), (7439,368), (26790,289), (491,361), (24065,329), (7478,418), (49232,512)] (by decide +kernel)
private theorem r49249 : OptReplay.Span certDb 49249 49250 :=
  OptReplay.advanceRup certDb 49249 [(24629,275), (526,363), (38693,267), (44237,371), (7463,512)] (by decide +kernel)
private theorem r49250 : OptReplay.Span certDb 49250 49251 :=
  OptReplay.advanceRup certDb 49250 [(34831,7), (24309,63), (38595,512)] (by decide +kernel)
private theorem r49251 : OptReplay.Span certDb 49251 49252 :=
  OptReplay.advanceRup certDb 49251 [(25949,319), (48400,279), (48210,310), (592,295), (587,335), (17543,366), (40809,512)] (by decide +kernel)
private theorem r49252 : OptReplay.Span certDb 49252 49253 :=
  OptReplay.advanceRup certDb 49252 [(651,307), (4642,331), (13977,512)] (by decide +kernel)
private theorem r49253 : OptReplay.Span certDb 49253 49254 :=
  OptReplay.advanceRup certDb 49253 [(754,281), (48788,377), (38966,361), (25752,305), (7476,408), (7524,504), (7520,488), (21379,432), (1662,512)] (by decide +kernel)
private theorem r49254 : OptReplay.Span certDb 49254 49255 :=
  OptReplay.advanceRup certDb 49254 [(35131,377), (491,369), (43962,305), (7524,504), (7522,496), (21379,432), (1635,512)] (by decide +kernel)
private theorem r49255 : OptReplay.Span certDb 49255 49256 :=
  OptReplay.advanceRup certDb 49255 [(1217,7), (48540,63), (22804,111), (41368,95), (34845,103), (1212,55), (1216,15), (7272,22), (7321,78), (40102,119), (41377,31), (49109,215), (48775,223), (1252,212), (1255,220), (832,245), (927,197), (1264,246), (44692,188), (42318,236), (38989,512)] (by decide +kernel)
private theorem r49256 : OptReplay.Span certDb 49256 49257 :=
  OptReplay.advanceRup certDb 49256 [(27489,321), (35985,305), (41653,361), (7502,448), (21379,432), (41389,512)] (by decide +kernel)
private theorem r49257 : OptReplay.Span certDb 49257 49258 :=
  OptReplay.advanceRup certDb 49257 [(21564,3), (7270,98), (41855,82), (28439,67), (48746,58), (16942,509), (22389,458), (28597,418), (46094,491), (40638,483), (46566,51), (24602,428), (26328,114), (49138,499), (40637,512)] (by decide +kernel)
private theorem r49258 : OptReplay.Span certDb 49258 49259 :=
  OptReplay.advanceRup certDb 49258 [(1255,220), (828,237), (49227,63), (5680,189), (5677,197), (22860,512)] (by decide +kernel)
private theorem r49259 : OptReplay.Span certDb 49259 49260 :=
  OptReplay.advanceRup certDb 49259 [(49126,19), (37808,3), (28439,11), (49124,461), (42337,99), (7268,34), (47679,106), (1248,458), (43515,51), (23545,115), (49116,442), (19932,512)] (by decide +kernel)
private theorem r49260 : OptReplay.Span certDb 49260 49261 :=
  OptReplay.advanceRup certDb 49260 [(26203,91), (7270,26), (41936,59), (17174,428), (39006,512)] (by decide +kernel)
private theorem r49261 : OptReplay.Span certDb 49261 49262 :=
  OptReplay.advanceRup certDb 49261 [(511,279), (48340,327), (13944,512)] (by decide +kernel)
private theorem r49262 : OptReplay.Span certDb 49262 49263 :=
  OptReplay.advanceRup certDb 49262 [(7553,474), (34512,467), (46542,482), (28597,507), (7561,426), (40288,461), (42183,74), (40575,501), (26022,115), (1263,512)] (by decide +kernel)
private theorem r49263 : OptReplay.Span certDb 49263 49264 :=
  OptReplay.advanceRup certDb 49263 [(573,283), (24480,379), (33358,371), (29171,267), (7463,512)] (by decide +kernel)
private theorem r49264 : OptReplay.Span certDb 49264 49265 :=
  OptReplay.advanceRup certDb 49264 [(33942,327), (3227,383), (7319,66), (7345,122), (43463,512)] (by decide +kernel)
private theorem r49265 : OptReplay.Span certDb 49265 49266 :=
  OptReplay.advanceRup certDb 49265 [(673,299), (38391,307), (525,363), (48715,259), (13950,274), (31010,338), (4642,512)] (by decide +kernel)
private theorem r49266 : OptReplay.Span certDb 49266 49267 :=
  OptReplay.advanceRup certDb 49266 [(48431,347), (32608,259), (25218,322), (36525,512)] (by decide +kernel)
private theorem r49267 : OptReplay.Span certDb 49267 49268 :=
  OptReplay.advanceRup certDb 49267 [(371,393), (370,401), (24397,505), (7359,136), (7369,144), (7442,248), (41673,512)] (by decide +kernel)
private theorem r49268 : OptReplay.Span certDb 49268 49269 :=
  OptReplay.advanceRup certDb 49268 [(47164,74), (6938,59), (20086,411), (1141,51), (27224,469), (1868,493), (44119,437), (1251,466), (1260,490), (35063,499), (2340,403), (44179,27), (21392,512)] (by decide +kernel)
private theorem r49269 : OptReplay.Span certDb 49269 49270 :=
  OptReplay.advanceRup certDb 49269 [(43126,83), (41463,122), (47164,74), (6938,59), (49005,43), (23543,91), (44776,428), (23190,509), (46570,405), (43463,67), (45754,461), (1138,27), (1141,51), (41855,11), (28486,451), (31447,115), (36076,107), (1245,442), (20086,411), (49268,477), (41874,466), (18244,459), (45776,403), (8880,396), (30649,512)] (by decide +kernel)
private theorem r49270 : OptReplay.Span certDb 49270 49271 :=
  OptReplay.advanceRup certDb 49270 [(43126,83), (41855,11), (41463,122), (47164,74), (49005,43), (23543,91), (20412,107), (1138,27), (6938,59), (43463,67), (45754,461), (31447,115), (28486,451), (1141,51), (41874,466), (44776,428), (49269,444), (33948,493), (25091,474), (1260,490), (35166,403), (32629,394), (2358,512)] (by decide +kernel)
private theorem r49271 : OptReplay.Span certDb 49271 49272 :=
  OptReplay.advanceRup certDb 49271 [(35769,444), (42041,512)] (by decide +kernel)
private theorem r49272 : OptReplay.Span certDb 49272 49273 :=
  OptReplay.advanceRup certDb 49272 [(28486,451), (43126,83), (41463,122), (47164,74), (43463,67), (49005,43), (23190,509), (31447,115), (41855,11), (23543,91), (1141,51), (6938,59), (1138,27), (45754,461), (20412,107), (41874,466), (27415,427), (1242,428), (49271,500), (45724,389), (49270,413), (7534,512)] (by decide +kernel)
private theorem r49273 : OptReplay.Span certDb 49273 49274 :=
  OptReplay.advanceRup certDb 49273 [(3726,281), (3621,369), (7377,152), (7439,240), (5732,512)] (by decide +kernel)
private theorem r49274 : OptReplay.Span certDb 49274 49275 :=
  OptReplay.advanceRup certDb 49274 [(40833,288), (47454,512)] (by decide +kernel)
private theorem r49275 : OptReplay.Span certDb 49275 49276 :=
  OptReplay.advanceRup certDb 49275 [(45001,215), (40470,191), (41269,174), (49019,247), (765,239), (47181,150), (48956,198), (5390,512)] (by decide +kernel)
private theorem r49276 : OptReplay.Span certDb 49276 49277 :=
  OptReplay.advanceRup certDb 49276 [(877,233), (47055,512)] (by decide +kernel)
private theorem r49277 : OptReplay.Span certDb 49277 49278 :=
  OptReplay.advanceRup certDb 49277 [(539,297), (35172,353), (35222,281), (7449,512)] (by decide +kernel)
private theorem r49278 : OptReplay.Span certDb 49278 49279 :=
  OptReplay.advanceRup certDb 49278 [(40362,497), (35702,473), (14075,512)] (by decide +kernel)
private theorem r49279 : OptReplay.Span certDb 49279 49280 :=
  OptReplay.advanceRup certDb 49279 [(19060,392), (32254,497), (2842,473), (14075,512)] (by decide +kernel)
private theorem r49280 : OptReplay.Span certDb 49280 49281 :=
  OptReplay.advanceRup certDb 49280 [(41771,184), (39217,144), (21599,512)] (by decide +kernel)
private theorem r49281 : OptReplay.Span certDb 49281 49282 :=
  OptReplay.advanceRup certDb 49281 [(7374,156), (44689,512)] (by decide +kernel)
private theorem r49282 : OptReplay.Span certDb 49282 49283 :=
  OptReplay.advanceRup certDb 49282 [(791,173), (5466,205), (36353,512)] (by decide +kernel)
private theorem r49283 : OptReplay.Span certDb 49283 49284 :=
  OptReplay.advanceRup certDb 49283 [(43647,220), (5450,512)] (by decide +kernel)
private theorem r49284 : OptReplay.Span certDb 49284 49285 :=
  OptReplay.advanceRup certDb 49284 [(49282,189), (49281,148), (49283,512)] (by decide +kernel)
private theorem r49285 : OptReplay.Span certDb 49285 49286 :=
  OptReplay.advanceRup certDb 49285 [(49284,197), (43678,237), (7354,132), (49281,188), (785,229), (1032,165), (7413,204), (7386,244), (33749,512)] (by decide +kernel)
private theorem r49286 : OptReplay.Span certDb 49286 49287 :=
  OptReplay.advanceRup certDb 49286 [(204,481), (2972,433), (31832,497), (7550,512)] (by decide +kernel)
private theorem r49287 : OptReplay.Span certDb 49287 49288 :=
  OptReplay.advanceRup certDb 49287 [(43682,237), (39211,149), (5408,245), (7365,140), (44682,189), (44689,512)] (by decide +kernel)
private theorem r49288 : OptReplay.Span certDb 49288 49289 :=
  OptReplay.advanceRup certDb 49288 [(6007,161), (6008,153), (7380,416), (7376,408), (32157,512)] (by decide +kernel)
private theorem r49289 : OptReplay.Span certDb 49289 49290 :=
  OptReplay.advanceRup certDb 49289 [(23644,460), (39772,405), (37861,91), (23544,67), (221,453), (27224,469), (26505,388), (23834,493), (31258,437), (26533,429), (24534,59), (45754,19), (1233,402), (49010,75), (1891,485), (24634,34), (38690,3), (7269,82), (48711,99), (1257,482), (46584,411), (20,509), (224,413), (36387,115), (47021,26), (43056,106), (46595,395), (47164,123), (48881,51), (7541,458), (34535,42), (36723,512)] (by decide +kernel)
private theorem r49290 : OptReplay.Span certDb 49290 49291 :=
  OptReplay.advanceRup certDb 49290 [(36723,43), (17183,512)] (by decide +kernel)
private theorem r49291 : OptReplay.Span certDb 49291 49292 :=
  OptReplay.advanceRup certDb 49291 [(7443,382), (44661,305), (38541,295), (41271,310), (45591,279), (3227,375), (7370,272), (7439,368), (41725,512)] (by decide +kernel)
private theorem r49292 : OptReplay.Span certDb 49292 49293 :=
  OptReplay.advanceRup certDb 49292 [(39847,265), (36069,337), (676,281), (7460,266), (7510,338), (7476,282), (4039,512)] (by decide +kernel)
private theorem r49293 : OptReplay.Span certDb 49293 49294 :=
  OptReplay.advanceRup certDb 49293 [(7510,338), (22388,259), (645,323), (48329,314), (41980,355), (480,347), (4029,267), (40806,512)] (by decide +kernel)
private theorem r49294 : OptReplay.Span certDb 49294 49295 :=
  OptReplay.advanceRup certDb 49294 [(23662,337), (7510,338), (34639,313), (40488,315), (7500,512)] (by decide +kernel)
private theorem r49295 : OptReplay.Span certDb 49295 49296 :=
  OptReplay.advanceRup certDb 49295 [(31834,337), (7522,370), (23674,313), (47029,265), (7500,314), (7460,266), (4052,512)] (by decide +kernel)
private theorem r49296 : OptReplay.Span certDb 49296 49297 :=
  OptReplay.advanceRup certDb 49296 [(414,379), (23137,298), (7524,376), (23196,282), (49165,267), (48788,265), (7460,512)] (by decide +kernel)
private theorem r49297 : OptReplay.Span certDb 49297 49298 :=
  OptReplay.advanceRup certDb 49297 [(24629,275), (7524,378), (43317,266), (3574,315), (3582,291), (45388,289), (7478,512)] (by decide +kernel)
private theorem r49298 : OptReplay.Span certDb 49298 49299 :=
  OptReplay.advanceRup certDb 49298 [(7524,378), (46309,355), (3583,283), (21388,512)] (by decide +kernel)
private theorem r49299 : OptReplay.Span certDb 49299 49300 :=
  OptReplay.advanceRup certDb 49299 [(659,297), (26478,361), (26477,313), (7490,512)] (by decide +kernel)
private theorem r49300 : OptReplay.Span certDb 49300 49301 :=
  OptReplay.advanceRup certDb 49300 [(44868,291), (32758,283), (40488,339), (32311,347), (45694,512)] (by decide +kernel)
private theorem r49301 : OptReplay.Span certDb 49301 49302 :=
  OptReplay.advanceRup certDb 49301 [(43272,267), (43398,347), (14098,512)] (by decide +kernel)
private theorem r49302 : OptReplay.Span certDb 49302 49303 :=
  OptReplay.advanceRup certDb 49302 [(1264,118), (7439,374), (40770,23), (7286,278), (3235,383), (4539,359), (7345,126), (7336,102), (1046,512)] (by decide +kernel)
private theorem r49303 : OptReplay.Span certDb 49303 49304 :=
  OptReplay.advanceRup certDb 49303 [(45968,254), (47449,158), (5326,512)] (by decide +kernel)
private theorem r49304 : OptReplay.Span certDb 49304 49305 :=
  OptReplay.advanceRup certDb 49304 [(1264,118), (7439,374), (49302,335), (40770,23), (32340,343), (35378,319), (7286,278), (19512,512)] (by decide +kernel)
private theorem r49305 : OptReplay.Span certDb 49305 49306 :=
  OptReplay.advanceRup certDb 49305 [(49275,255), (7416,334), (7443,382), (3322,512)] (by decide +kernel)
private theorem r49306 : OptReplay.Span certDb 49306 49307 :=
  OptReplay.advanceRup certDb 49306 [(24629,339), (35802,363), (35825,355), (46518,299), (21391,512)] (by decide +kernel)
private theorem r49307 : OptReplay.Span certDb 49307 49308 :=
  OptReplay.advanceRup certDb 49307 [(36069,305), (37913,313), (21379,306), (31098,265), (25619,267), (7460,512)] (by decide +kernel)
private theorem r49308 : OptReplay.Span certDb 49308 49309 :=
  OptReplay.advanceRup certDb 49308 [(7390,424), (38704,433), (44134,457), (16700,512)] (by decide +kernel)
private theorem r49309 : OptReplay.Span certDb 49309 49310 :=
  OptReplay.advanceRup certDb 49309 [(28708,267), (29086,355), (7460,264), (31776,512)] (by decide +kernel)
private theorem r49310 : OptReplay.Span certDb 49310 49311 :=
  OptReplay.advanceRup certDb 49310 [(606,347), (38693,283), (38303,291), (7476,280), (7478,288), (3726,512)] (by decide +kernel)
private theorem r49311 : OptReplay.Span certDb 49311 49312 :=
  OptReplay.advanceRup certDb 49311 [(6005,193), (5888,233), (14067,512)] (by decide +kernel)
private theorem r49312 : OptReplay.Span certDb 49312 49313 :=
  OptReplay.advanceRup certDb 49312 [(569,355), (3629,369), (3726,289), (7522,370), (14107,306), (38774,512)] (by decide +kernel)
private theorem r49313 : OptReplay.Span certDb 49313 49314 :=
  OptReplay.advanceRup certDb 49313 [(31172,257), (21378,258), (424,339), (690,275), (34781,283), (3489,371), (427,299), (35807,331), (3561,347), (39182,315), (7522,368), (7500,312), (45761,512)] (by decide +kernel)
private theorem r49314 : OptReplay.Span certDb 49314 49315 :=
  OptReplay.advanceRup certDb 49314 [(3489,371), (3561,347), (45416,512)] (by decide +kernel)
private theorem r49315 : OptReplay.Span certDb 49315 49316 :=
  OptReplay.advanceRup certDb 49315 [(533,363), (37929,299), (42142,307), (32180,512)] (by decide +kernel)
private theorem r49316 : OptReplay.Span certDb 49316 49317 :=
  OptReplay.advanceRup certDb 49316 [(29419,257), (29417,265), (33575,313), (28524,305), (21378,258), (7460,266), (7500,314), (21379,306), (5271,512)] (by decide +kernel)
private theorem r49317 : OptReplay.Span certDb 49317 49318 :=
  OptReplay.advanceRup certDb 49317 [(43317,339), (45751,331), (43429,298), (30253,258), (427,512)] (by decide +kernel)
private theorem r49318 : OptReplay.Span certDb 49318 49319 :=
  OptReplay.advanceRup certDb 49318 [(649,339), (690,275), (40781,315), (49314,376), (35985,305), (446,281), (21389,512)] (by decide +kernel)
private theorem r49319 : OptReplay.Span certDb 49319 49320 :=
  OptReplay.advanceRup certDb 49319 [(3560,347), (486,371), (45416,512)] (by decide +kernel)
private theorem r49320 : OptReplay.Span certDb 49320 49321 :=
  OptReplay.advanceRup certDb 49320 [(3597,275), (707,315), (21389,512)] (by decide +kernel)
private theorem r49321 : OptReplay.Span certDb 49321 49322 :=
  OptReplay.advanceRup certDb 49321 [(21379,304), (497,369), (49299,376), (5052,281), (7522,370), (23739,313), (3708,289), (7500,314), (14107,354), (4637,347), (4011,267), (14098,512)] (by decide +kernel)
private theorem r49322 : OptReplay.Span certDb 49322 49323 :=
  OptReplay.advanceRup certDb 49322 [(5096,279), (40745,271), (3322,383), (7286,22), (29896,359), (7278,14), (27700,512)] (by decide +kernel)
private theorem r49323 : OptReplay.Span certDb 49323 49324 :=
  OptReplay.advanceRup certDb 49323 [(36947,87), (1252,214), (49050,158), (36435,512)] (by decide +kernel)
private theorem r49324 : OptReplay.Span certDb 49324 49325 :=
  OptReplay.advanceRup certDb 49324 [(6025,161), (44224,137), (14002,512)] (by decide +kernel)
private theorem r49325 : OptReplay.Span certDb 49325 49326 :=
  OptReplay.advanceRup certDb 49325 [(968,201), (6007,225), (6140,193), (7410,512)] (by decide +kernel)
private theorem r49326 : OptReplay.Span certDb 49326 49327 :=
  OptReplay.advanceRup certDb 49326 [(49017,241), (7382,512)] (by decide +kernel)
private theorem r49327 : OptReplay.Span certDb 49327 49328 :=
  OptReplay.advanceRup certDb 49327 [(21379,306), (27420,377), (25638,512)] (by decide +kernel)
private theorem r49328 : OptReplay.Span certDb 49328 49329 :=
  OptReplay.advanceRup certDb 49328 [(755,271), (4767,351), (7278,14), (7333,94), (46560,512)] (by decide +kernel)
private theorem r49329 : OptReplay.Span certDb 49329 49330 :=
  OptReplay.advanceRup certDb 49329 [(31172,377), (7508,330), (25638,307), (3594,267), (21379,304), (7460,264), (25752,512)] (by decide +kernel)
private theorem r49330 : OptReplay.Span certDb 49330 49331 :=
  OptReplay.advanceRup certDb 49330 [(742,289), (25347,353), (26339,512)] (by decide +kernel)
private theorem r49331 : OptReplay.Span certDb 49331 49332 :=
  OptReplay.advanceRup certDb 49331 [(46261,347), (4052,371), (14127,512)] (by decide +kernel)
private theorem r49332 : OptReplay.Span certDb 49332 49333 :=
  OptReplay.advanceRup certDb 49332 [(35699,339), (671,299), (44120,275), (37922,323), (21387,512)] (by decide +kernel)
private theorem r49333 : OptReplay.Span certDb 49333 49334 :=
  OptReplay.advanceRup certDb 49333 [(49041,175), (818,223), (1243,46), (1255,94), (23484,118), (41631,512)] (by decide +kernel)
private theorem r49334 : OptReplay.Span certDb 49334 49335 :=
  OptReplay.advanceRup certDb 49334 [(1252,86), (7420,342), (45662,127), (36020,383), (7345,512)] (by decide +kernel)
private theorem r49335 : OptReplay.Span certDb 49335 49336 :=
  OptReplay.advanceRup certDb 49335 [(7508,330), (31172,377), (49330,265), (49329,259), (7460,266), (32584,371), (674,283), (14127,346), (32252,512)] (by decide +kernel)
private theorem r49336 : OptReplay.Span certDb 49336 49337 :=
  OptReplay.advanceRup certDb 49336 [(607,323), (4866,275), (21387,512)] (by decide +kernel)
private theorem r49337 : OptReplay.Span certDb 49337 49338 :=
  OptReplay.advanceRup certDb 49337 [(488,275), (29148,323), (21387,512)] (by decide +kernel)
private theorem r49338 : OptReplay.Span certDb 49338 49339 :=
  OptReplay.advanceRup certDb 49338 [(43641,185), (7383,192), (48895,176), (6200,512)] (by decide +kernel)
private theorem r49339 : OptReplay.Span certDb 49339 49340 :=
  OptReplay.advanceRup certDb 49339 [(1264,118), (1252,86), (43668,159), (37002,79), (34619,95), (43580,63), (35984,150), (1249,206), (1246,190), (36835,512)] (by decide +kernel)
private theorem r49340 : OptReplay.Span certDb 49340 49341 :=
  OptReplay.advanceRup certDb 49340 [(1255,222), (7333,350), (37191,191), (915,207), (454,271), (377,383), (1246,62), (1249,78), (7278,14), (7345,126), (6316,512)] (by decide +kernel)
private theorem r49341 : OptReplay.Span certDb 49341 49342 :=
  OptReplay.advanceRup certDb 49341 [(125,393), (2143,457), (7539,512)] (by decide +kernel)
private theorem r49342 : OptReplay.Span certDb 49342 49343 :=
  OptReplay.advanceRup certDb 49342 [(67,441), (1691,417), (7551,512)] (by decide +kernel)
private theorem r49343 : OptReplay.Span certDb 49343 49344 :=
  OptReplay.advanceRup certDb 49343 [(47012,213), (21801,512)] (by decide +kernel)
private theorem r49344 : OptReplay.Span certDb 49344 49345 :=
  OptReplay.advanceRup certDb 49344 [(49343,149), (48907,133), (45689,220), (7354,196), (5856,512)] (by decide +kernel)
private theorem r49345 : OptReplay.Span certDb 49345 49346 :=
  OptReplay.advanceRup certDb 49345 [(25292,445), (46743,512)] (by decide +kernel)
private theorem r49346 : OptReplay.Span certDb 49346 49347 :=
  OptReplay.advanceRup certDb 49346 [(1014,161), (43641,216), (14002,136), (21786,512)] (by decide +kernel)
private theorem r49347 : OptReplay.Span certDb 49347 49348 :=
  OptReplay.advanceRup certDb 49347 [(27380,385), (42620,425), (369,409), (19326,512)] (by decide +kernel)
private theorem r49348 : OptReplay.Span certDb 49348 49349 :=
  OptReplay.advanceRup certDb 49348 [(41673,225), (5556,185), (7430,484), (7404,444), (37493,500), (1891,512)] (by decide +kernel)
private theorem r49349 : OptReplay.Span certDb 49349 49350 :=
  OptReplay.advanceRup certDb 49349 [(5489,177), (21818,512)] (by decide +kernel)
private theorem r49350 : OptReplay.Span certDb 49350 49351 :=
  OptReplay.advanceRup certDb 49350 [(569,355), (649,339), (38774,371), (37926,299), (7518,352), (7510,336), (7522,368), (7488,296), (31122,377), (32183,264), (42882,312), (39917,512)] (by decide +kernel)
private theorem r49351 : OptReplay.Span certDb 49351 49352 :=
  OptReplay.advanceRup certDb 49351 [(658,257), (7488,298), (24842,369), (4062,371), (7522,512)] (by decide +kernel)
private theorem r49352 : OptReplay.Span certDb 49352 49353 :=
  OptReplay.advanceRup certDb 49352 [(28574,345), (7516,346), (49351,296), (40635,353), (43454,265), (7518,354), (7460,266), (23813,512)] (by decide +kernel)
private theorem r49353 : OptReplay.Span certDb 49353 49354 :=
  OptReplay.advanceRup certDb 49353 [(49350,323), (7502,320), (49352,337), (7510,338), (40517,264), (26803,346), (48557,267), (483,371), (26905,362), (7522,368), (48258,355), (25357,353), (7518,512)] (by decide +kernel)
private theorem r49354 : OptReplay.Span certDb 49354 49355 :=
  OptReplay.advanceRup certDb 49354 [(21379,304), (7502,320), (31210,345), (7516,346), (23636,267), (23637,291), (7460,264), (48246,339), (47088,361), (7510,336), (7520,362), (659,297), (29403,355), (28546,299), (7488,512)] (by decide +kernel)
private theorem r49355 : OptReplay.Span certDb 49355 49356 :=
  OptReplay.advanceRup certDb 49355 [(49353,307), (21379,304), (49354,322), (569,355), (649,339), (44596,363), (7518,352), (7510,336), (7520,360), (48257,257), (19541,512)] (by decide +kernel)
private theorem r49356 : OptReplay.Span certDb 49356 49357 :=
  OptReplay.advanceRup certDb 49356 [(497,369), (659,297), (48257,353), (7522,370), (7488,298), (7518,354), (37809,512)] (by decide +kernel)
private theorem r49357 : OptReplay.Span certDb 49357 49358 :=
  OptReplay.advanceRup certDb 49357 [(483,371), (650,299), (7522,368), (7488,296), (738,265), (39996,345), (7460,266), (7516,346), (48557,512)] (by decide +kernel)
private theorem r49358 : OptReplay.Span certDb 49358 49359 :=
  OptReplay.advanceRup certDb 49358 [(661,297), (7488,298), (49356,305), (45392,347), (31121,345), (7516,512)] (by decide +kernel)
private theorem r49359 : OptReplay.Span certDb 49359 49360 :=
  OptReplay.advanceRup certDb 49359 [(224,413), (22438,500), (26809,475), (49289,512)] (by decide +kernel)
private theorem r49360 : OptReplay.Span certDb 49360 49361 :=
  OptReplay.advanceRup certDb 49360 [(40604,466), (19984,512)] (by decide +kernel)
private theorem r49361 : OptReplay.Span certDb 49361 49362 :=
  OptReplay.advanceRup certDb 49361 [(224,413), (2593,483), (34747,467), (37179,402), (32760,411), (18475,506), (48284,98), (1251,82), (1236,26), (34780,512)] (by decide +kernel)
private theorem r49362 : OptReplay.Span certDb 49362 49363 :=
  OptReplay.advanceRup certDb 49362 [(7502,320), (29419,329), (42072,305), (578,353), (28492,265), (34562,313), (21379,306), (14124,362), (7460,266), (7500,314), (4412,512)] (by decide +kernel)
private theorem r49363 : OptReplay.Span certDb 49363 49364 :=
  OptReplay.advanceRup certDb 49363 [(27415,467), (38362,507), (23233,491), (45711,421), (45723,451), (48761,411), (25963,419), (1239,34), (48809,3), (39800,443), (40318,474), (2015,499), (49345,429), (38361,509), (224,413), (2735,469), (1236,26), (1251,82), (18087,75), (44179,123), (19603,59), (43126,19), (49290,107), (43056,512)] (by decide +kernel)
private theorem r49364 : OptReplay.Span certDb 49364 49365 :=
  OptReplay.advanceRup certDb 49364 [(20104,461), (7438,240), (7415,200), (5479,512)] (by decide +kernel)
private theorem r49365 : OptReplay.Span certDb 49365 49366 :=
  OptReplay.advanceRup certDb 49365 [(799,225), (5505,153), (14006,512)] (by decide +kernel)
private theorem r49366 : OptReplay.Span certDb 49366 49367 :=
  OptReplay.advanceRup certDb 49366 [(6203,161), (6200,177), (14002,136), (48895,512)] (by decide +kernel)
private theorem r49367 : OptReplay.Span certDb 49367 49368 :=
  OptReplay.advanceRup certDb 49367 [(38501,453), (7415,460), (14067,492), (23834,512)] (by decide +kernel)
private theorem r49368 : OptReplay.Span certDb 49368 49369 :=
  OptReplay.advanceRup certDb 49368 [(46219,485), (7430,224), (2735,469), (45711,421), (49345,429), (48897,405), (38361,509), (7442,248), (799,233), (41673,145), (7369,400), (44159,473), (7539,408), (346,433), (14052,208), (5517,161), (5515,193), (47295,201), (49367,512)] (by decide +kernel)
private theorem r49369 : OptReplay.Span certDb 49369 49370 :=
  OptReplay.advanceRup certDb 49369 [(46219,485), (7430,224), (2735,469), (45711,421), (49345,429), (48897,405), (49368,504), (67,441), (37966,401), (24310,433), (7369,144), (14052,208), (887,233), (6003,201), (969,193), (49367,512)] (by decide +kernel)
private theorem r49370 : OptReplay.Span certDb 49370 49371 :=
  OptReplay.advanceRup certDb 49370 [(45711,421), (49345,429), (48897,405), (49369,392), (168,489), (7566,448), (3138,441), (3149,401), (7369,144), (49348,249), (887,233), (7393,184), (995,193), (21778,201), (49367,512)] (by decide +kernel)
private theorem r49371 : OptReplay.Span certDb 49371 49372 :=
  OptReplay.advanceRup certDb 49371 [(754,281), (38966,361), (24790,345), (7476,282), (7520,362), (7516,346), (43485,512)] (by decide +kernel)
private theorem r49372 : OptReplay.Span certDb 49372 49373 :=
  OptReplay.advanceRup certDb 49372 [(7522,370), (475,363), (22544,275), (14095,512)] (by decide +kernel)
private theorem r49373 : OptReplay.Span certDb 49373 49374 :=
  OptReplay.advanceRup certDb 49373 [(475,363), (44237,266), (4039,512)] (by decide +kernel)
private theorem r49374 : OptReplay.Span certDb 49374 49375 :=
  OptReplay.advanceRup certDb 49374 [(7520,360), (14095,264), (37700,512)] (by decide +kernel)
private theorem r49375 : OptReplay.Span certDb 49375 49376 :=
  OptReplay.advanceRup certDb 49375 [(7476,282), (613,315), (47018,275), (21389,512)] (by decide +kernel)
private theorem r49376 : OptReplay.Span certDb 49376 49377 :=
  OptReplay.advanceRup certDb 49376 [(48278,312), (4163,512)] (by decide +kernel)
private theorem r49377 : OptReplay.Span certDb 49377 49378 :=
  OptReplay.advanceRup certDb 49377 [(243,473), (34856,409), (7539,392), (32444,512)] (by decide +kernel)
private theorem r49378 : OptReplay.Span certDb 49378 49379 :=
  OptReplay.advanceRup certDb 49378 [(7390,168), (49346,512)] (by decide +kernel)
private theorem r49379 : OptReplay.Span certDb 49379 49380 :=
  OptReplay.advanceRup certDb 49379 [(2648,465), (34100,512)] (by decide +kernel)
private theorem r49380 : OptReplay.Span certDb 49380 49381 :=
  OptReplay.advanceRup certDb 49380 [(995,145), (882,233), (5483,241), (7361,512)] (by decide +kernel)
private theorem r49381 : OptReplay.Span certDb 49381 49382 :=
  OptReplay.advanceRup certDb 49381 [(38407,306), (24265,512)] (by decide +kernel)
private theorem r49382 : OptReplay.Span certDb 49382 49383 :=
  OptReplay.advanceRup certDb 49382 [(41724,337), (429,377), (49277,512)] (by decide +kernel)
private theorem r49383 : OptReplay.Span certDb 49383 49384 :=
  OptReplay.advanceRup certDb 49383 [(27623,471), (170,487), (20261,511), (27362,390), (27728,512)] (by decide +kernel)
private theorem r49384 : OptReplay.Span certDb 49384 49385 :=
  OptReplay.advanceRup certDb 49384 [(211,423), (210,447), (2,503), (25651,487), (7556,512)] (by decide +kernel)
private theorem r49385 : OptReplay.Span certDb 49385 49386 :=
  OptReplay.advanceRup certDb 49385 [(48401,318), (3279,512)] (by decide +kernel)
private theorem r49386 : OptReplay.Span certDb 49386 49387 :=
  OptReplay.advanceRup certDb 49386 [(38376,511), (7565,512)] (by decide +kernel)
private theorem r49387 : OptReplay.Span certDb 49387 49388 :=
  OptReplay.advanceRup certDb 49387 [(211,423), (27623,471), (132,407), (2201,399), (18943,486), (7535,430), (32002,414), (38159,512)] (by decide +kernel)
private theorem r49388 : OptReplay.Span certDb 49388 49389 :=
  OptReplay.advanceRup certDb 49388 [(41778,405), (41591,508), (20273,444), (23601,512)] (by decide +kernel)
private theorem r49389 : OptReplay.Span certDb 49389 49390 :=
  OptReplay.advanceRup certDb 49389 [(32306,381), (24961,365), (4613,317), (4621,301), (7495,512)] (by decide +kernel)
private theorem r49390 : OptReplay.Span certDb 49390 49391 :=
  OptReplay.advanceRup certDb 49390 [(748,269), (28634,300), (747,277), (3960,373), (4340,365), (7466,512)] (by decide +kernel)
private theorem r49391 : OptReplay.Span certDb 49391 49392 :=
  OptReplay.advanceRup certDb 49391 [(1254,474), (1138,99), (1190,51), (1257,482), (27822,499), (32629,402), (8893,418), (17742,512)] (by decide +kernel)
private theorem r49392 : OptReplay.Span certDb 49392 49393 :=
  OptReplay.advanceRup certDb 49392 [(35165,483), (24496,419), (34958,499), (21384,512)] (by decide +kernel)
private theorem r49393 : OptReplay.Span certDb 49393 49394 :=
  OptReplay.advanceRup certDb 49393 [(31634,443), (1254,474), (41942,395), (49392,411), (1236,26), (1192,11), (49391,512)] (by decide +kernel)
private theorem r49394 : OptReplay.Span certDb 49394 49395 :=
  OptReplay.advanceRup certDb 49394 [(41778,405), (46235,397), (7542,500), (93,437), (41729,444), (26100,509), (31978,460), (2735,477), (262,453), (37457,429), (45723,451), (49388,421), (40493,83), (49393,90), (47582,27), (1158,67), (45403,59), (1236,410), (27222,115), (49392,475), (37210,11), (29184,107), (48762,42), (1260,490), (7279,18), (38428,35), (1189,51), (7039,3), (41423,418), (23069,483), (47149,123), (26063,499), (45744,512)] (by decide +kernel)
private theorem r49395 : OptReplay.Span certDb 49395 49396 :=
  OptReplay.advanceRup certDb 49395 [(201,417), (34935,393), (34717,385), (7526,512)] (by decide +kernel)
private theorem r49396 : OptReplay.Span certDb 49396 49397 :=
  OptReplay.advanceRup certDb 49396 [(28486,451), (46595,395), (32628,512)] (by decide +kernel)
private theorem r49397 : OptReplay.Span certDb 49397 49398 :=
  OptReplay.advanceRup certDb 49397 [(27415,467), (28426,419), (7510,336), (7478,288), (3708,512)] (by decide +kernel)
private theorem r49398 : OptReplay.Span certDb 49398 49399 :=
  OptReplay.advanceRup certDb 49398 [(19106,384), (47514,512)] (by decide +kernel)
private theorem r49399 : OptReplay.Span certDb 49399 49400 :=
  OptReplay.advanceRup certDb 49399 [(48709,19), (42111,83), (45584,98), (1138,75), (38655,512)] (by decide +kernel)
private theorem r49400 : OptReplay.Span certDb 49400 49401 :=
  OptReplay.advanceRup certDb 49400 [(45746,71), (48763,94), (32167,87), (7321,102), (48310,22), (47663,512)] (by decide +kernel)
private theorem r49401 : OptReplay.Span certDb 49401 49402 :=
  OptReplay.advanceRup certDb 49401 [(37959,95), (42552,512)] (by decide +kernel)
private theorem r49402 : OptReplay.Span certDb 49402 49403 :=
  OptReplay.advanceRup certDb 49402 [(755,263), (48442,295), (28244,512)] (by decide +kernel)
private theorem r49403 : OptReplay.Span certDb 49403 49404 :=
  OptReplay.advanceRup certDb 49403 [(31912,470), (18201,512)] (by decide +kernel)
private theorem r49404 : OptReplay.Span certDb 49404 49405 :=
  OptReplay.advanceRup certDb 49404 [(683,293), (706,285), (37912,381), (639,341), (686,261), (23586,269), (7456,356), (7454,300), (4602,512)] (by decide +kernel)
private theorem r49405 : OptReplay.Span certDb 49405 49406 :=
  OptReplay.advanceRup certDb 49405 [(363,399), (7,487), (31880,495), (23908,455), (7569,512)] (by decide +kernel)
private theorem r49406 : OptReplay.Span certDb 49406 49407 :=
  OptReplay.advanceRup certDb 49406 [(663,311), (25654,512)] (by decide +kernel)
private theorem r49407 : OptReplay.Span certDb 49407 49408 :=
  OptReplay.advanceRup certDb 49407 [(31310,276), (7484,356), (3411,512)] (by decide +kernel)
private theorem r49408 : OptReplay.Span certDb 49408 49409 :=
  OptReplay.advanceRup certDb 49408 [(3463,285), (37830,277), (7474,512)] (by decide +kernel)
private theorem r49409 : OptReplay.Span certDb 49409 49410 :=
  OptReplay.advanceRup certDb 49409 [(31310,276), (49407,372), (3353,512)] (by decide +kernel)
private theorem r49410 : OptReplay.Span certDb 49410 49411 :=
  OptReplay.advanceRup certDb 49410 [(49408,293), (49409,512)] (by decide +kernel)
private theorem r49411 : OptReplay.Span certDb 49411 49412 :=
  OptReplay.advanceRup certDb 49411 [(38363,411), (33475,491), (46596,74), (17780,115), (45653,512)] (by decide +kernel)
private theorem r49412 : OptReplay.Span certDb 49412 49413 :=
  OptReplay.advanceRup certDb 49412 [(42072,257), (49299,512)] (by decide +kernel)
private theorem r49413 : OptReplay.Span certDb 49413 49414 :=
  OptReplay.advanceRup certDb 49413 [(312,441), (40561,489), (14116,512)] (by decide +kernel)
private theorem r49414 : OptReplay.Span certDb 49414 49415 :=
  OptReplay.advanceRup certDb 49414 [(34058,440), (36508,512)] (by decide +kernel)
private theorem r49415 : OptReplay.Span certDb 49415 49416 :=
  OptReplay.advanceRup certDb 49415 [(24540,259), (3573,339), (14087,512)] (by decide +kernel)
private theorem r49416 : OptReplay.Span certDb 49416 49417 :=
  OptReplay.advanceRup certDb 49416 [(3555,355), (24540,259), (49415,331), (14087,338), (7504,322), (24629,512)] (by decide +kernel)
private theorem r49417 : OptReplay.Span certDb 49417 49418 :=
  OptReplay.advanceRup certDb 49417 [(45765,257), (19541,512)] (by decide +kernel)
private theorem r49418 : OptReplay.Span certDb 49418 49419 :=
  OptReplay.advanceRup certDb 49418 [(477,371), (4363,291), (44233,259), (44405,338), (41973,512)] (by decide +kernel)
private theorem r49419 : OptReplay.Span certDb 49419 49420 :=
  OptReplay.advanceRup certDb 49419 [(44830,389), (41935,493), (22136,397), (35993,509), (7543,476), (38332,444), (43680,437), (7534,484), (38473,512)] (by decide +kernel)
private theorem r49420 : OptReplay.Span certDb 49420 49421 :=
  OptReplay.advanceRup certDb 49420 [(28720,325), (561,357), (641,341), (28721,381), (20247,349), (7514,512)] (by decide +kernel)
private theorem r49421 : OptReplay.Span certDb 49421 49422 :=
  OptReplay.advanceRup certDb 49421 [(4593,357), (683,325), (670,285), (25115,512)] (by decide +kernel)
private theorem r49422 : OptReplay.Span certDb 49422 49423 :=
  OptReplay.advanceRup certDb 49422 [(471,373), (34771,512)] (by decide +kernel)
private theorem r49423 : OptReplay.Span certDb 49423 49424 :=
  OptReplay.advanceRup certDb 49423 [(32613,443), (37976,426), (32645,459), (1245,58), (1248,74), (27558,512)] (by decide +kernel)
private theorem r49424 : OptReplay.Span certDb 49424 49425 :=
  OptReplay.advanceRup certDb 49424 [(42029,19), (31814,3), (38730,10), (47943,51), (46569,512)] (by decide +kernel)
private theorem r49425 : OptReplay.Span certDb 49425 49426 :=
  OptReplay.advanceRup certDb 49425 [(34957,451), (27224,469), (7562,428), (34473,413), (23644,445), (20,509), (24221,421), (46595,395), (48912,467), (31974,82), (49423,506), (22389,458), (38362,427), (45588,443), (49138,499), (1245,58), (18236,27), (1236,410), (2622,483), (41424,491), (45024,106), (49424,114), (44190,512)] (by decide +kernel)
private theorem r49426 : OptReplay.Span certDb 49426 49427 :=
  OptReplay.advanceRup certDb 49426 [(25250,370), (476,512)] (by decide +kernel)
private theorem r49427 : OptReplay.Span certDb 49427 49428 :=
  OptReplay.advanceRup certDb 49427 [(123,497), (44829,457), (280,465), (22865,384), (7570,472), (14123,480), (23747,512)] (by decide +kernel)
private theorem r49428 : OptReplay.Span certDb 49428 49429 :=
  OptReplay.advanceRup certDb 49428 [(201,481), (33563,457), (14123,512)] (by decide +kernel)
private theorem r49429 : OptReplay.Span certDb 49429 49430 :=
  OptReplay.advanceRup certDb 49429 [(7450,258), (42030,512)] (by decide +kernel)
private theorem r49430 : OptReplay.Span certDb 49430 49431 :=
  OptReplay.advanceRup certDb 49430 [(47322,497), (280,401), (66,505), (44184,512)] (by decide +kernel)
private theorem r49431 : OptReplay.Span certDb 49431 49432 :=
  OptReplay.advanceRup certDb 49431 [(7524,504), (27452,417), (22418,449), (7478,418), (7502,450), (34957,512)] (by decide +kernel)
private theorem r49432 : OptReplay.Span certDb 49432 49433 :=
  OptReplay.advanceRup certDb 49432 [(23485,451), (38362,427), (7502,448), (14115,456), (24984,512)] (by decide +kernel)
private theorem r49433 : OptReplay.Span certDb 49433 49434 :=
  OptReplay.advanceRup certDb 49433 [(46540,395), (21379,304), (35985,377), (42072,321), (25752,265), (499,289), (4167,281), (34854,353), (18545,297), (49432,507), (7524,504), (37976,426), (49431,345), (1724,401), (40698,457), (1723,409), (38552,474), (31367,418), (7476,410), (2808,512)] (by decide +kernel)
private theorem r49434 : OptReplay.Span certDb 49434 49435 :=
  OptReplay.advanceRup certDb 49434 [(21379,304), (35985,377), (42072,321), (7524,504), (37976,426), (22418,449), (1724,401), (40698,457), (1723,409), (1721,417), (7502,450), (34957,419), (7478,288), (40834,273), (5063,337), (33969,281), (714,313), (47285,329), (7508,458), (39800,443), (23492,403), (14103,512)] (by decide +kernel)
private theorem r49435 : OptReplay.Span certDb 49435 49436 :=
  OptReplay.advanceRup certDb 49435 [(28597,418), (22399,402), (21379,304), (42072,321), (7522,498), (2057,411), (7476,280), (5065,337), (21893,297), (49432,512)] (by decide +kernel)
private theorem r49436 : OptReplay.Span certDb 49436 49437 :=
  OptReplay.advanceRup certDb 49436 [(21379,304), (42072,321), (49434,506), (23485,451), (31775,409), (7502,448), (2127,497), (49435,368), (497,337), (49433,512)] (by decide +kernel)
private theorem r49437 : OptReplay.Span certDb 49437 49438 :=
  OptReplay.advanceRup certDb 49437 [(44269,379), (535,267), (526,323), (476,371), (49170,346), (4350,339), (525,331), (44456,291), (4382,283), (49429,298), (4419,307), (42036,259), (21379,304), (42072,321), (35985,377), (49436,466), (21868,507), (27415,427), (7524,504), (27317,451), (22418,449), (7502,512)] (by decide +kernel)
private theorem r49438 : OptReplay.Span certDb 49438 49439 :=
  OptReplay.advanceRup certDb 49438 [(24629,339), (24878,266), (35825,379), (42186,512)] (by decide +kernel)
private theorem r49439 : OptReplay.Span certDb 49439 49440 :=
  OptReplay.advanceRup certDb 49439 [(676,329), (4167,369), (7508,458), (7522,498), (19984,512)] (by decide +kernel)
private theorem r49440 : OptReplay.Span certDb 49440 49441 :=
  OptReplay.advanceRup certDb 49440 [(11386,33), (32303,57), (24470,512)] (by decide +kernel)
private theorem r49441 : OptReplay.Span certDb 49441 49442 :=
  OptReplay.advanceRup certDb 49441 [(13048,65), (12812,89), (13066,57), (13086,33), (7295,512)] (by decide +kernel)
private theorem r49442 : OptReplay.Span certDb 49442 49443 :=
  OptReplay.advanceRup certDb 49442 [(38184,301), (23523,512)] (by decide +kernel)
private theorem r49443 : OptReplay.Span certDb 49443 49444 :=
  OptReplay.advanceRup certDb 49443 [(278,449), (34670,393), (34461,489), (42467,512)] (by decide +kernel)
private theorem r49444 : OptReplay.Span certDb 49444 49445 :=
  OptReplay.advanceRup certDb 49444 [(7500,314), (20183,512)] (by decide +kernel)
private theorem r49445 : OptReplay.Span certDb 49445 49446 :=
  OptReplay.advanceRup certDb 49445 [(418,283), (44269,363), (7476,408), (7520,488), (31827,512)] (by decide +kernel)
private theorem r49446 : OptReplay.Span certDb 49446 49447 :=
  OptReplay.advanceRup certDb 49446 [(31200,473), (32254,449), (31049,512)] (by decide +kernel)
private theorem r49447 : OptReplay.Span certDb 49447 49448 :=
  OptReplay.advanceRup certDb 49447 [(41928,267), (34781,283), (413,347), (7464,512)] (by decide +kernel)
private theorem r49448 : OptReplay.Span certDb 49448 49449 :=
  OptReplay.advanceRup certDb 49448 [(4025,347), (573,355), (47018,275), (31838,307), (48847,323), (22782,298), (28546,512)] (by decide +kernel)
private theorem r49449 : OptReplay.Span certDb 49449 49450 :=
  OptReplay.advanceRup certDb 49449 [(412,355), (43511,363), (3502,275), (14123,480), (7520,488), (33363,298), (34600,393), (2417,401), (3613,267), (16766,512)] (by decide +kernel)
private theorem r49450 : OptReplay.Span certDb 49450 49451 :=
  OptReplay.advanceRup certDb 49450 [(1712,465), (40738,409), (1682,481), (45486,512)] (by decide +kernel)
private theorem r49451 : OptReplay.Span certDb 49451 49452 :=
  OptReplay.advanceRup certDb 49451 [(23592,473), (7570,496), (23591,489), (48827,441), (2142,425), (7559,512)] (by decide +kernel)
private theorem r49452 : OptReplay.Span certDb 49452 49453 :=
  OptReplay.advanceRup certDb 49452 [(27415,427), (27317,451), (21868,507), (14110,442), (45704,499), (26607,475), (16833,512)] (by decide +kernel)
private theorem r49453 : OptReplay.Span certDb 49453 49454 :=
  OptReplay.advanceRup certDb 49453 [(21379,432), (7460,394), (38363,411), (23325,385), (19138,512)] (by decide +kernel)
private theorem r49454 : OptReplay.Span certDb 49454 49455 :=
  OptReplay.advanceRup certDb 49454 [(7320,66), (37808,3), (43463,123), (33436,42), (7270,26), (34865,512)] (by decide +kernel)
private theorem r49455 : OptReplay.Span certDb 49455 49456 :=
  OptReplay.advanceRup certDb 49455 [(27415,427), (1233,404), (45574,420), (46326,429), (46489,413), (1242,42), (1236,26), (1191,11), (1189,51), (47582,91), (46432,477), (20264,512)] (by decide +kernel)
private theorem r49456 : OptReplay.Span certDb 49456 49457 :=
  OptReplay.advanceRup certDb 49456 [(325,445), (23694,493), (24901,58), (31663,512)] (by decide +kernel)
private theorem r49457 : OptReplay.Span certDb 49457 49458 :=
  OptReplay.advanceRup certDb 49457 [(1263,500), (45517,444), (34533,512)] (by decide +kernel)
private theorem r49458 : OptReplay.Span certDb 49458 49459 :=
  OptReplay.advanceRup certDb 49458 [(1145,95), (46591,31), (46436,62), (38550,512)] (by decide +kernel)
private theorem r49459 : OptReplay.Span certDb 49459 49460 :=
  OptReplay.advanceRup certDb 49459 [(48709,19), (38655,74), (49455,512)] (by decide +kernel)
private theorem r49460 : OptReplay.Span certDb 49460 49461 :=
  OptReplay.advanceRup certDb 49460 [(48877,15), (34982,63), (44598,87), (7315,318), (7328,342), (4221,512)] (by decide +kernel)
private theorem r49461 : OptReplay.Span certDb 49461 49462 :=
  OptReplay.advanceRup certDb 49461 [(1263,500), (27415,427), (21868,507), (43591,91), (49272,484), (45510,428), (1254,476), (41878,492), (23993,512)] (by decide +kernel)
private theorem r49462 : OptReplay.Span certDb 49462 49463 :=
  OptReplay.advanceRup certDb 49462 [(46548,51), (27415,427), (48804,107), (1138,27), (49455,18), (41803,83), (6939,59), (38776,115), (1263,500), (49461,35), (1239,420), (41450,445), (24894,512)] (by decide +kernel)
private theorem r49463 : OptReplay.Span certDb 49463 49464 :=
  OptReplay.advanceRup certDb 49463 [(46548,51), (38686,35), (33436,42), (24608,90), (46365,26), (46481,512)] (by decide +kernel)
private theorem r49464 : OptReplay.Span certDb 49464 49465 :=
  OptReplay.advanceRup certDb 49464 [(42189,71), (1169,87), (49255,512)] (by decide +kernel)
private theorem r49465 : OptReplay.Span certDb 49465 49466 :=
  OptReplay.advanceRup certDb 49465 [(2641,481), (31832,409), (21388,512)] (by decide +kernel)
private theorem r49466 : OptReplay.Span certDb 49466 49467 :=
  OptReplay.advanceRup certDb 49466 [(27415,427), (21868,507), (26607,475), (45704,499), (16833,512)] (by decide +kernel)
private theorem r49467 : OptReplay.Span certDb 49467 49468 :=
  OptReplay.advanceRup certDb 49467 [(27415,427), (27317,451), (28552,394), (7520,488), (38363,411), (36637,409), (7476,512)] (by decide +kernel)
private theorem r49468 : OptReplay.Span certDb 49468 49469 :=
  OptReplay.advanceRup certDb 49468 [(37270,418), (2927,512)] (by decide +kernel)
private theorem r49469 : OptReplay.Span certDb 49469 49470 :=
  OptReplay.advanceRup certDb 49469 [(41896,2), (48709,512)] (by decide +kernel)
private theorem r49470 : OptReplay.Span certDb 49470 49471 :=
  OptReplay.advanceRup certDb 49470 [(48864,18), (40685,75), (49454,512)] (by decide +kernel)
private theorem r49471 : OptReplay.Span certDb 49471 49472 :=
  OptReplay.advanceRup certDb 49471 [(1248,460), (49454,19), (40120,405), (1233,512)] (by decide +kernel)
private theorem r49472 : OptReplay.Span certDb 49472 49473 :=
  OptReplay.advanceRup certDb 49472 [(1051,47), (44438,7), (34743,15), (7271,512)] (by decide +kernel)
private theorem r49473 : OptReplay.Span certDb 49473 49474 :=
  OptReplay.advanceRup certDb 49473 [(49468,459), (156,403), (27415,427), (45704,499), (37808,67), (48709,19), (7320,74), (49455,512)] (by decide +kernel)
private theorem r49474 : OptReplay.Span certDb 49474 49475 :=
  OptReplay.advanceRup certDb 49474 [(139,493), (218,477), (36567,485), (3122,437), (39848,512)] (by decide +kernel)
private theorem r49475 : OptReplay.Span certDb 49475 49476 :=
  OptReplay.advanceRup certDb 49475 [(49468,459), (156,403), (27415,427), (45704,499), (49455,18), (40685,27), (49469,122), (1236,412), (41885,43), (1242,428), (32779,115), (49456,501), (1263,512)] (by decide +kernel)
private theorem r49476 : OptReplay.Span certDb 49476 49477 :=
  OptReplay.advanceRup certDb 49476 [(37699,111), (37967,15), (49250,512)] (by decide +kernel)
private theorem r49477 : OptReplay.Span certDb 49477 49478 :=
  OptReplay.advanceRup certDb 49477 [(296,409), (32260,393), (7476,410), (7460,394), (38363,512)] (by decide +kernel)
private theorem r49478 : OptReplay.Span certDb 49478 49479 :=
  OptReplay.advanceRup certDb 49478 [(22356,38), (635,279), (34843,23), (7286,512)] (by decide +kernel)
private theorem r49479 : OptReplay.Span certDb 49479 49480 :=
  OptReplay.advanceRup certDb 49479 [(6510,71), (1079,111), (13987,512)] (by decide +kernel)
private theorem r49480 : OptReplay.Span certDb 49480 49481 :=
  OptReplay.advanceRup certDb 49480 [(49401,79), (1175,87), (47663,512)] (by decide +kernel)
private theorem r49481 : OptReplay.Span certDb 49481 49482 :=
  OptReplay.advanceRup certDb 49481 [(34118,150), (5783,512)] (by decide +kernel)
private theorem r49482 : OptReplay.Span certDb 49482 49483 :=
  OptReplay.advanceRup certDb 49482 [(27624,311), (41271,304), (35985,257), (27347,328), (41299,262), (28524,321), (682,327), (7409,512)] (by decide +kernel)
private theorem r49483 : OptReplay.Span certDb 49483 49484 :=
  OptReplay.advanceRup certDb 49483 [(35985,257), (49042,297), (41299,262), (7391,302), (3764,512)] (by decide +kernel)
private theorem r49484 : OptReplay.Span certDb 49484 49485 :=
  OptReplay.advanceRup certDb 49484 [(42725,297), (3622,321), (3638,257), (7391,302), (7409,326), (41299,262), (44131,512)] (by decide +kernel)
private theorem r49485 : OptReplay.Span certDb 49485 49486 :=
  OptReplay.advanceRup certDb 49485 [(36555,305), (41653,512)] (by decide +kernel)
private theorem r49486 : OptReplay.Span certDb 49486 49487 :=
  OptReplay.advanceRup certDb 49486 [(34772,287), (7377,158), (890,231), (7431,358), (3279,383), (4555,263), (41304,512)] (by decide +kernel)
private theorem r49487 : OptReplay.Span certDb 49487 49488 :=
  OptReplay.advanceRup certDb 49487 [(47108,225), (853,241), (946,217), (7421,248), (1028,169), (5559,177), (45827,201), (48784,233), (48614,512)] (by decide +kernel)
private theorem r49488 : OptReplay.Span certDb 49488 49489 :=
  OptReplay.advanceRup certDb 49488 [(890,207), (46618,247), (40029,214), (5786,239), (44934,512)] (by decide +kernel)
private theorem r49489 : OptReplay.Span certDb 49489 49490 :=
  OptReplay.advanceRup certDb 49489 [(48939,175), (5946,151), (5942,199), (7391,302), (13996,342), (4180,367), (4525,327), (14065,232), (7409,192), (5504,512)] (by decide +kernel)
private theorem r49490 : OptReplay.Span certDb 49490 49491 :=
  OptReplay.advanceRup certDb 49490 [(1033,129), (44131,327), (34755,279), (7409,192), (7370,144), (36416,512)] (by decide +kernel)
private theorem r49491 : OptReplay.Span certDb 49491 49492 :=
  OptReplay.advanceRup certDb 49491 [(7391,302), (41363,329), (4536,335), (7416,512)] (by decide +kernel)
private theorem r49492 : OptReplay.Span certDb 49492 49493 :=
  OptReplay.advanceRup certDb 49492 [(738,265), (5283,273), (4925,345), (7370,278), (14028,334), (4539,512)] (by decide +kernel)
private theorem r49493 : OptReplay.Span certDb 49493 49494 :=
  OptReplay.advanceRup certDb 49493 [(1033,129), (1028,169), (24431,327), (7409,192), (6184,201), (36416,145), (994,185), (36417,153), (7371,176), (47529,209), (38555,233), (49491,296), (445,377), (661,337), (49492,313), (24052,329), (46816,361), (7405,318), (7416,334), (7503,352), (4552,303), (4523,343), (41336,512)] (by decide +kernel)
private theorem r49494 : OptReplay.Span certDb 49494 49495 :=
  OptReplay.advanceRup certDb 49494 [(738,265), (46848,367), (28561,375), (7439,368), (39996,345), (7427,350), (587,271), (4510,319), (16676,272), (7405,312), (5283,512)] (by decide +kernel)
private theorem r49495 : OptReplay.Span certDb 49495 49496 :=
  OptReplay.advanceRup certDb 49495 [(49487,153), (1028,169), (44852,185), (853,241), (946,217), (7421,248), (1033,129), (41299,256), (445,377), (661,337), (46816,361), (738,265), (6184,201), (36416,145), (5504,233), (49494,335), (7416,328), (20215,368), (32516,345), (34719,273), (29419,321), (7427,350), (14028,286), (7370,278), (13996,342), (4755,512)] (by decide +kernel)
private theorem r49496 : OptReplay.Span certDb 49496 49497 :=
  OptReplay.advanceRup certDb 49496 [(1033,129), (41299,256), (445,377), (946,217), (853,241), (1028,169), (7421,248), (44852,185), (49495,193), (47468,233), (49183,177), (41271,310), (450,375), (553,287), (7439,368), (39996,345), (7427,350), (39422,271), (4506,343), (4516,319), (17728,327), (47534,321), (7409,512)] (by decide +kernel)
private theorem r49497 : OptReplay.Span certDb 49497 49498 :=
  OptReplay.advanceRup certDb 49497 [(1033,129), (41299,256), (946,217), (853,241), (445,377), (49496,208), (47422,249), (47529,177), (7443,382), (41271,310), (45006,375), (3264,351), (7439,368), (7427,344), (39996,512)] (by decide +kernel)
private theorem r49498 : OptReplay.Span certDb 49498 49499 :=
  OptReplay.advanceRup certDb 49498 [(1033,129), (41299,256), (47422,249), (47529,177), (41271,310), (21481,367), (553,287), (663,335), (3280,383), (32535,327), (7443,376), (7409,192), (48788,265), (32449,345), (6184,201), (36417,153), (14028,512)] (by decide +kernel)
private theorem r49499 : OptReplay.Span certDb 49499 49500 :=
  OptReplay.advanceRup certDb 49499 [(946,217), (853,241), (1028,169), (23900,193), (41338,512)] (by decide +kernel)
private theorem r49500 : OptReplay.Span certDb 49500 49501 :=
  OptReplay.advanceRup certDb 49500 [(21481,367), (450,375), (553,287), (663,335), (4556,271), (16676,272), (36491,512)] (by decide +kernel)
private theorem r49501 : OptReplay.Span certDb 49501 49502 :=
  OptReplay.advanceRup certDb 49501 [(41299,256), (28561,375), (36494,272), (7439,368), (3638,512)] (by decide +kernel)
private theorem r49502 : OptReplay.Span certDb 49502 49503 :=
  OptReplay.advanceRup certDb 49502 [(49487,153), (1028,169), (7391,302), (1033,129), (41299,256), (34915,321), (946,217), (853,241), (48788,265), (32449,345), (31172,328), (26552,337), (41653,361), (7427,350), (49499,176), (49183,192), (38555,233), (6184,201), (36416,145), (49500,311), (49501,335), (38543,342), (14028,286), (26605,278), (4531,512)] (by decide +kernel)
private theorem r49503 : OptReplay.Span certDb 49503 49504 :=
  OptReplay.advanceRup certDb 49503 [(4191,367), (4551,319), (14065,512)] (by decide +kernel)
private theorem r49504 : OptReplay.Span certDb 49504 49505 :=
  OptReplay.advanceRup certDb 49504 [(41299,256), (4532,335), (34972,383), (7416,328), (36491,273), (7370,278), (13996,342), (23909,350), (4745,512)] (by decide +kernel)
private theorem r49505 : OptReplay.Span certDb 49505 49506 :=
  OptReplay.advanceRup certDb 49505 [(49487,153), (1028,169), (44852,185), (853,241), (946,217), (7421,248), (48939,175), (7391,302), (1033,129), (41299,256), (34915,321), (44934,238), (34884,143), (5942,199), (5930,223), (5946,151), (49488,191), (890,207), (46618,247), (766,255), (6184,201), (36416,145), (5504,233), (45004,375), (7439,368), (49503,287), (49504,319), (7405,312), (49489,272), (14065,366), (4124,345), (24653,265), (46848,335), (14028,512)] (by decide +kernel)
private theorem r49506 : OptReplay.Span certDb 49506 49507 :=
  OptReplay.advanceRup certDb 49506 [(946,217), (1033,129), (853,241), (1028,169), (44934,238), (34884,143), (5942,199), (5930,223), (5946,151), (48939,175), (49488,191), (890,207), (46618,247), (766,255), (41299,256), (49497,297), (34915,321), (7391,302), (49498,209), (7421,248), (44852,185), (49502,377), (49505,193), (47468,233), (49183,177), (7409,326), (49503,287), (41271,310), (17728,270), (48031,512)] (by decide +kernel)
private theorem r49507 : OptReplay.Span certDb 49507 49508 :=
  OptReplay.advanceRup certDb 49507 [(1028,169), (44852,185), (853,241), (946,217), (7421,248), (24431,327), (1033,129), (47468,233), (49183,177), (7409,320), (41271,310), (4550,319), (4527,343), (450,375), (47534,369), (7439,512)] (by decide +kernel)
private theorem r49508 : OptReplay.Span certDb 49508 49509 :=
  OptReplay.advanceRup certDb 49508 [(4550,319), (4559,279), (450,375), (47109,328), (7370,272), (34028,257), (7439,368), (41725,512)] (by decide +kernel)
private theorem r49509 : OptReplay.Span certDb 49509 49510 :=
  OptReplay.advanceRup certDb 49509 [(7405,312), (7487,350), (7475,278), (34474,265), (621,345), (4767,335), (14028,512)] (by decide +kernel)
private theorem r49510 : OptReplay.Span certDb 49510 49511 :=
  OptReplay.advanceRup certDb 49510 [(554,295), (24431,327), (555,287), (49508,311), (49509,318), (4186,367), (4555,279), (4517,351), (7370,272), (7427,344), (44112,265), (4121,369), (14026,512)] (by decide +kernel)
private theorem r49511 : OptReplay.Span certDb 49511 49512 :=
  OptReplay.advanceRup certDb 49511 [(4186,367), (4555,279), (4552,303), (4517,351), (7370,272), (7427,344), (48544,334), (4523,343), (41270,328), (41725,369), (677,265), (14026,512)] (by decide +kernel)
private theorem r49512 : OptReplay.Span certDb 49512 49513 :=
  OptReplay.advanceRup certDb 49512 [(7421,248), (5504,233), (554,295), (24431,327), (555,287), (49511,319), (7487,350), (7475,278), (3771,375), (45048,271), (4767,335), (43837,367), (7439,368), (45620,280), (23610,512)] (by decide +kernel)
private theorem r49513 : OptReplay.Span certDb 49513 49514 :=
  OptReplay.advanceRup certDb 49513 [(49512,310), (4559,279), (450,375), (47109,328), (7370,272), (7439,368), (41725,512)] (by decide +kernel)
private theorem r49514 : OptReplay.Span certDb 49514 49515 :=
  OptReplay.advanceRup certDb 49514 [(49487,153), (1028,169), (44852,185), (853,241), (946,217), (7421,248), (555,287), (1033,129), (49507,192), (6184,201), (36416,145), (23900,176), (5504,233), (49491,296), (49510,321), (49493,257), (49513,512)] (by decide +kernel)
private theorem r49515 : OptReplay.Span certDb 49515 49516 :=
  OptReplay.advanceRup certDb 49515 [(49487,153), (1028,169), (44852,185), (853,241), (946,217), (7421,248), (555,287), (6184,201), (5504,233), (49491,296), (46959,334), (4536,303), (4523,343), (4512,351), (41337,353), (41270,328), (7427,344), (29814,512)] (by decide +kernel)
private theorem r49516 : OptReplay.Span certDb 49516 49517 :=
  OptReplay.advanceRup certDb 49516 [(24431,327), (946,217), (1033,129), (853,241), (1028,169), (7421,248), (47108,225), (44852,185), (49514,376), (49515,193), (7349,144), (47468,233), (49183,177), (7409,320), (7410,200), (41271,310), (41338,257), (4550,319), (4559,279), (4527,343), (450,375), (47109,328), (7405,312), (49220,297), (7439,368), (41418,512)] (by decide +kernel)
private theorem r49517 : OptReplay.Span certDb 49517 49518 :=
  OptReplay.advanceRup certDb 49517 [(853,241), (1028,169), (44934,238), (34884,143), (5942,199), (5930,223), (5946,151), (48939,175), (49488,191), (890,207), (46618,247), (766,255), (49506,262), (383,383), (49516,208), (47422,249), (47529,177), (7443,376), (41271,310), (4550,319), (4559,279), (450,375), (4557,303), (7439,368), (7391,296), (42725,273), (443,313), (7370,144), (7405,184), (6145,512)] (by decide +kernel)
private theorem r49518 : OptReplay.Span certDb 49518 49519 :=
  OptReplay.advanceRup certDb 49518 [(3725,321), (42725,369), (7409,326), (7439,374), (33942,512)] (by decide +kernel)
private theorem r49519 : OptReplay.Span certDb 49519 49520 :=
  OptReplay.advanceRup certDb 49519 [(445,257), (994,193), (6145,145), (6132,201), (49518,273), (7370,278), (26532,329), (5096,335), (7416,512)] (by decide +kernel)
private theorem r49520 : OptReplay.Span certDb 49520 49521 :=
  OptReplay.advanceRup certDb 49520 [(47529,177), (41271,310), (47422,249), (853,241), (1028,169), (443,313), (49519,185), (7393,232), (7405,318), (887,145), (698,279), (7371,152), (7370,272), (36417,193), (49518,512)] (by decide +kernel)
private theorem r49521 : OptReplay.Span certDb 49521 49522 :=
  OptReplay.advanceRup certDb 49521 [(47529,177), (41271,310), (853,241), (1028,169), (49520,297), (7391,302), (3843,375), (40673,287), (663,335), (49015,327), (7439,368), (429,361), (430,353), (31115,265), (431,345), (34669,328), (36561,321), (7409,192), (6184,201), (36417,153), (14028,512)] (by decide +kernel)
private theorem r49522 : OptReplay.Span certDb 49522 49523 :=
  OptReplay.advanceRup certDb 49522 [(1033,129), (36416,145), (994,185), (36417,153), (7371,512)] (by decide +kernel)
private theorem r49523 : OptReplay.Span certDb 49523 49524 :=
  OptReplay.advanceRup certDb 49523 [(6009,145), (47107,328), (7370,272), (34719,512)] (by decide +kernel)
private theorem r49524 : OptReplay.Span certDb 49524 49525 :=
  OptReplay.advanceRup certDb 49524 [(1033,129), (853,241), (1028,169), (47422,249), (47529,177), (41271,310), (49521,377), (7443,382), (391,303), (3340,279), (3227,375), (7391,296), (7439,368), (49523,225), (7350,152), (1040,145), (45827,201), (7370,272), (49305,328), (34719,512)] (by decide +kernel)
private theorem r49525 : OptReplay.Span certDb 49525 49526 :=
  OptReplay.advanceRup certDb 49525 [(698,319), (720,287), (5096,335), (7405,312), (41282,256), (14028,344), (4925,512)] (by decide +kernel)
private theorem r49526 : OptReplay.Span certDb 49526 49527 :=
  OptReplay.advanceRup certDb 49526 [(677,265), (49525,279), (7370,272), (34719,369), (20215,257), (7439,374), (41282,286), (3845,512)] (by decide +kernel)
private theorem r49527 : OptReplay.Span certDb 49527 49528 :=
  OptReplay.advanceRup certDb 49527 [(49526,329), (7416,334), (628,343), (663,303), (41270,512)] (by decide +kernel)
private theorem r49528 : OptReplay.Span certDb 49528 49529 :=
  OptReplay.advanceRup certDb 49528 [(635,279), (4944,287), (32314,295), (42171,367), (34919,351), (41282,256), (7427,344), (738,265), (39996,369), (14026,512)] (by decide +kernel)
private theorem r49529 : OptReplay.Span certDb 49529 49530 :=
  OptReplay.advanceRup certDb 49529 [(7416,334), (49528,343), (41270,302), (31047,367), (34755,279), (5100,287), (4765,351), (41282,256), (7427,344), (738,265), (39996,369), (14026,512)] (by decide +kernel)
private theorem r49530 : OptReplay.Span certDb 49530 49531 :=
  OptReplay.advanceRup certDb 49530 [(677,265), (31047,367), (34755,279), (14026,368), (7370,272), (34719,512)] (by decide +kernel)
private theorem r49531 : OptReplay.Span certDb 49531 49532 :=
  OptReplay.advanceRup certDb 49531 [(677,265), (7370,272), (34719,369), (20215,257), (14026,366), (41282,286), (4231,512)] (by decide +kernel)
private theorem r49532 : OptReplay.Span certDb 49532 49533 :=
  OptReplay.advanceRup certDb 49532 [(49531,278), (25388,287), (4767,351), (41282,256), (7427,344), (32516,512)] (by decide +kernel)
private theorem r49533 : OptReplay.Span certDb 49533 49534 :=
  OptReplay.advanceRup certDb 49533 [(49527,311), (49529,328), (677,265), (49530,303), (49532,335), (48544,345), (7496,342), (7427,350), (14028,286), (4756,512)] (by decide +kernel)
private theorem r49534 : OptReplay.Span certDb 49534 49535 :=
  OptReplay.advanceRup certDb 49534 [(32175,295), (24342,343), (31047,367), (7486,374), (14065,318), (32320,334), (3799,351), (5088,287), (7427,344), (41282,256), (31121,337), (4915,329), (7489,512)] (by decide +kernel)
private theorem r49535 : OptReplay.Span certDb 49535 49536 :=
  OptReplay.advanceRup certDb 49535 [(49533,297), (7391,302), (34755,279), (7370,272), (49534,310), (3843,375), (40673,287), (663,335), (41282,256), (7416,328), (36491,512)] (by decide +kernel)
private theorem r49536 : OptReplay.Span certDb 49536 49537 :=
  OptReplay.advanceRup certDb 49536 [(3843,375), (695,319), (7439,368), (7405,312), (3626,512)] (by decide +kernel)
private theorem r49537 : OptReplay.Span certDb 49537 49538 :=
  OptReplay.advanceRup certDb 49537 [(34755,279), (32175,295), (7370,272), (49536,311), (31047,367), (7486,374), (3803,351), (7427,344), (431,369), (41975,265), (14026,512)] (by decide +kernel)
private theorem r49538 : OptReplay.Span certDb 49538 49539 :=
  OptReplay.advanceRup certDb 49538 [(7391,296), (4221,343), (43837,351), (41337,353), (41270,328), (7427,344), (29814,512)] (by decide +kernel)
private theorem r49539 : OptReplay.Span certDb 49539 49540 :=
  OptReplay.advanceRup certDb 49539 [(7370,272), (42725,369), (40115,265), (14026,512)] (by decide +kernel)
private theorem r49540 : OptReplay.Span certDb 49540 49541 :=
  OptReplay.advanceRup certDb 49540 [(7391,296), (49538,367), (49539,278), (635,343), (34793,351), (41337,353), (41270,328), (7427,344), (29814,512)] (by decide +kernel)
private theorem r49541 : OptReplay.Span certDb 49541 49542 :=
  OptReplay.advanceRup certDb 49541 [(49535,376), (49537,303), (7391,296), (443,313), (7405,318), (49540,310), (38458,287), (698,279), (46959,334), (49539,366), (4225,512)] (by decide +kernel)
private theorem r49542 : OptReplay.Span certDb 49542 49543 :=
  OptReplay.advanceRup certDb 49542 [(49487,153), (1028,169), (44852,185), (47108,225), (853,241), (946,217), (7421,248), (1033,129), (7349,192), (6184,201), (5504,233), (49541,512)] (by decide +kernel)
private theorem r49543 : OptReplay.Span certDb 49543 49544 :=
  OptReplay.advanceRup certDb 49543 [(41271,310), (853,241), (443,313), (49518,273), (7405,318), (26532,329), (695,303), (4956,343), (46767,512)] (by decide +kernel)
private theorem r49544 : OptReplay.Span certDb 49544 49545 :=
  OptReplay.advanceRup certDb 49544 [(41271,310), (49487,153), (1028,169), (44852,185), (853,241), (946,217), (7421,248), (1033,129), (41338,257), (49543,297), (7391,302), (24342,343), (34755,279), (3843,375), (40673,287), (49015,327), (49536,273), (49490,320), (41303,336), (27420,512)] (by decide +kernel)
private theorem r49545 : OptReplay.Span certDb 49545 49546 :=
  OptReplay.advanceRup certDb 49545 [(7391,302), (729,271), (34755,279), (49015,327), (48825,256), (7409,320), (34915,512)] (by decide +kernel)
private theorem r49546 : OptReplay.Span certDb 49546 49547 :=
  OptReplay.advanceRup certDb 49546 [(729,271), (34755,279), (695,319), (49015,327), (48825,256), (7405,312), (7409,320), (34562,512)] (by decide +kernel)
private theorem r49547 : OptReplay.Span certDb 49547 49548 :=
  OptReplay.advanceRup certDb 49547 [(41271,310), (29419,329), (34562,313), (46767,342), (7405,318), (4956,512)] (by decide +kernel)
private theorem r49548 : OptReplay.Span certDb 49548 49549 :=
  OptReplay.advanceRup certDb 49548 [(47012,149), (832,245), (6056,165), (5850,237), (6057,157), (6052,189), (962,181), (7386,228), (36976,512)] (by decide +kernel)
private theorem r49549 : OptReplay.Span certDb 49549 49550 :=
  OptReplay.advanceRup certDb 49549 [(1234,22), (33109,245), (41797,119), (1264,512)] (by decide +kernel)
private theorem r49550 : OptReplay.Span certDb 49550 49551 :=
  OptReplay.advanceRup certDb 49550 [(36060,453), (86,493), (7408,448), (7434,488), (35117,441), (2432,393), (7404,444), (43646,433), (324,437), (7400,512)] (by decide +kernel)
private theorem r49551 : OptReplay.Span certDb 49551 49552 :=
  OptReplay.advanceRup certDb 49551 [(41778,469), (7419,464), (49550,501), (47352,389), (7438,496), (7346,384), (49443,456), (47322,433), (2124,393), (2122,417), (278,449), (7400,436), (13993,428), (7408,452), (27574,413), (36865,476), (47487,512)] (by decide +kernel)
private theorem r49552 : OptReplay.Span certDb 49552 49553 :=
  OptReplay.advanceRup certDb 49552 [(31448,509), (40256,477), (47445,469), (7572,512)] (by decide +kernel)
private theorem r49553 : OptReplay.Span certDb 49553 49554 :=
  OptReplay.advanceRup certDb 49553 [(56,505), (47322,433), (24984,457), (278,385), (2125,441), (7400,436), (48350,412), (7404,444), (323,512)] (by decide +kernel)
private theorem r49554 : OptReplay.Span certDb 49554 49555 :=
  OptReplay.advanceRup certDb 49554 [(38704,385), (115,481), (7346,388), (37376,473), (1873,493), (18291,489), (7434,512)] (by decide +kernel)
private theorem r49555 : OptReplay.Span certDb 49555 49556 :=
  OptReplay.advanceRup certDb 49555 [(93,437), (45717,485), (1873,493), (14045,416), (7434,488), (31773,512)] (by decide +kernel)
private theorem r49556 : OptReplay.Span certDb 49556 49557 :=
  OptReplay.advanceRup certDb 49556 [(7419,468), (21,509), (27224,477), (93,437), (7400,432), (49554,497), (49555,389), (7346,384), (24169,461), (33529,417), (7543,412), (14045,484), (43652,512)] (by decide +kernel)
private theorem r49557 : OptReplay.Span certDb 49557 49558 :=
  OptReplay.advanceRup certDb 49557 [(43646,392), (25783,504), (1721,417), (2432,489), (23869,441), (7434,492), (7404,444), (85,485), (1880,437), (14045,512)] (by decide +kernel)
private theorem r49558 : OptReplay.Span certDb 49558 49559 :=
  OptReplay.advanceRup certDb 49558 [(1033,129), (36416,193), (853,241), (946,217), (7421,248), (887,233), (39808,177), (49487,153), (1028,169), (44852,185), (47108,225), (7408,448), (49556,464), (24984,457), (278,385), (49553,497), (7346,388), (49557,433), (7400,436), (93,469), (37476,429), (14052,512)] (by decide +kernel)
private theorem r49559 : OptReplay.Span certDb 49559 49560 :=
  OptReplay.advanceRup certDb 49559 [(887,233), (278,385), (49553,497), (7346,388), (49557,433), (18977,437), (7400,512)] (by decide +kernel)
private theorem r49560 : OptReplay.Span certDb 49560 49561 :=
  OptReplay.advanceRup certDb 49560 [(887,233), (49559,465), (7419,468), (93,437), (36692,445), (262,389), (7400,432), (7404,440), (7346,384), (49554,497), (19059,392), (31707,512)] (by decide +kernel)
private theorem r49561 : OptReplay.Span certDb 49561 49562 :=
  OptReplay.advanceRup certDb 49561 [(36330,477), (258,461), (93,437), (36692,445), (47445,493), (262,389), (7543,412), (7400,432), (7404,440), (25094,485), (7434,488), (7346,384), (2458,417), (23727,497), (14045,512)] (by decide +kernel)
private theorem r49562 : OptReplay.Span certDb 49562 49563 :=
  OptReplay.advanceRup certDb 49562 [(47322,497), (2963,441), (31809,417), (7404,444), (14045,484), (1902,512)] (by decide +kernel)
private theorem r49563 : OptReplay.Span certDb 49563 49564 :=
  OptReplay.advanceRup certDb 49563 [(7346,388), (40786,429), (183,485), (41716,509), (1879,493), (7563,444), (47040,413), (14006,512)] (by decide +kernel)
private theorem r49564 : OptReplay.Span certDb 49564 49565 :=
  OptReplay.advanceRup certDb 49564 [(24844,505), (49563,384), (2963,441), (49562,436), (7404,444), (1952,512)] (by decide +kernel)
private theorem r49565 : OptReplay.Span certDb 49565 49566 :=
  OptReplay.advanceRup certDb 49565 [(1956,389), (1953,445), (7346,384), (7404,440), (2434,465), (7419,468), (47528,509), (2910,413), (36866,512)] (by decide +kernel)
private theorem r49566 : OptReplay.Span certDb 49566 49567 :=
  OptReplay.advanceRup certDb 49566 [(1033,129), (36416,193), (887,233), (39808,177), (946,217), (853,241), (49552,493), (7542,396), (7434,488), (35376,429), (39768,477), (25749,505), (35991,413), (14079,464), (48349,384), (49553,449), (34461,512)] (by decide +kernel)
private theorem r49567 : OptReplay.Span certDb 49567 49568 :=
  OptReplay.advanceRup certDb 49567 [(46235,389), (7346,384), (33529,417), (38704,433), (38852,393), (7400,436), (13993,428), (37763,512)] (by decide +kernel)
private theorem r49568 : OptReplay.Span certDb 49568 49569 :=
  OptReplay.advanceRup certDb 49568 [(1033,129), (36416,193), (853,241), (946,217), (7421,248), (887,233), (39808,177), (1028,169), (44852,185), (47108,225), (7408,448), (49558,396), (39207,437), (87,493), (7400,432), (7434,488), (40164,417), (35117,441), (7404,444), (1959,429), (46717,425), (23590,497), (49557,465), (14045,484), (1901,461), (38374,389), (16707,456), (7346,384), (34995,505), (24291,512)] (by decide +kernel)
private theorem r49569 : OptReplay.Span certDb 49569 49570 :=
  OptReplay.advanceRup certDb 49569 [(31450,493), (49565,489), (7434,512)] (by decide +kernel)
private theorem r49570 : OptReplay.Span certDb 49570 49571 :=
  OptReplay.advanceRup certDb 49570 [(1033,129), (36416,193), (853,241), (946,217), (7421,248), (887,233), (39808,177), (49487,153), (1028,169), (44852,185), (47108,225), (49568,452), (49560,449), (49569,397), (49561,469), (7419,464), (49564,433), (7400,436), (1952,445), (47535,493), (47491,389), (7404,440), (7434,488), (7346,384), (2434,512)] (by decide +kernel)
private theorem r49571 : OptReplay.Span certDb 49571 49572 :=
  OptReplay.advanceRup certDb 49571 [(23575,461), (31269,484), (2261,512)] (by decide +kernel)
private theorem r49572 : OptReplay.Span certDb 49572 49573 :=
  OptReplay.advanceRup certDb 49572 [(7438,496), (35385,429), (49571,445), (7404,440), (1625,505), (35186,417), (2095,481), (2147,393), (14079,476), (19457,433), (13993,388), (28557,485), (45711,421), (16696,512)] (by decide +kernel)
private theorem r49573 : OptReplay.Span certDb 49573 49574 :=
  OptReplay.advanceRup certDb 49573 [(49549,148), (47058,133), (43694,141), (1057,47), (35024,95), (1033,129), (36416,193), (853,241), (946,217), (7421,248), (887,233), (39808,177), (49487,153), (1028,169), (44852,185), (47108,225), (1264,118), (41797,23), (41471,71), (7272,6), (23622,55), (1059,31), (39491,156), (49190,189), (34211,197), (784,253), (899,205), (903,181), (43535,165), (49551,405), (49570,501), (7438,496), (49566,453), (7408,448), (49553,465), (7419,468), (49567,397), (7542,492), (49572,437), (7400,432), (38704,385), (7346,388), (45711,421), (39030,512)] (by decide +kernel)
private theorem r49574 : OptReplay.Span certDb 49574 49575 :=
  OptReplay.advanceRup certDb 49574 [(49548,213), (1050,111), (1057,47), (35024,95), (49549,148), (43694,141), (49573,244), (5672,157), (5664,205), (779,253), (5677,197), (1249,78), (36459,39), (44870,71), (33605,31), (6316,15), (49258,23), (7272,6), (23622,55), (43583,512)] (by decide +kernel)
private theorem r49575 : OptReplay.Span certDb 49575 49576 :=
  OptReplay.advanceRup certDb 49575 [(930,141), (5674,245), (7365,148), (45994,512)] (by decide +kernel)
private theorem r49576 : OptReplay.Span certDb 49576 49577 :=
  OptReplay.advanceRup certDb 49576 [(38704,385), (115,481), (7346,388), (7430,484), (45717,512)] (by decide +kernel)
private theorem r49577 : OptReplay.Span certDb 49577 49578 :=
  OptReplay.advanceRup certDb 49577 [(45711,421), (39030,512)] (by decide +kernel)
private theorem r49578 : OptReplay.Span certDb 49578 49579 :=
  OptReplay.advanceRup certDb 49578 [(49576,497), (200,481), (33507,409), (33524,457), (7430,484), (36565,441), (20414,445), (7404,512)] (by decide +kernel)
private theorem r49579 : OptReplay.Span certDb 49579 49580 :=
  OptReplay.advanceRup certDb 49579 [(20414,445), (2255,477), (7404,440), (14079,504), (24071,512)] (by decide +kernel)
private theorem r49580 : OptReplay.Span certDb 49580 49581 :=
  OptReplay.advanceRup certDb 49580 [(61,505), (48799,417), (19407,393), (14079,476), (13993,428), (44686,512)] (by decide +kernel)
private theorem r49581 : OptReplay.Span certDb 49581 49582 :=
  OptReplay.advanceRup certDb 49581 [(7419,468), (49552,453), (7400,432), (49577,389), (7346,384), (24325,420), (34571,412), (49578,449), (49580,481), (7430,484), (2255,477), (49579,496), (14079,504), (1635,512)] (by decide +kernel)
private theorem r49582 : OptReplay.Span certDb 49582 49583 :=
  OptReplay.advanceRup certDb 49582 [(7346,384), (24325,420), (184,485), (24320,477), (7430,480), (14079,504), (61,512)] (by decide +kernel)
private theorem r49583 : OptReplay.Span certDb 49583 49584 :=
  OptReplay.advanceRup certDb 49583 [(7419,468), (45717,485), (7430,480), (45723,451), (46226,449), (48799,417), (45013,496), (34703,401), (48338,489), (7502,322), (115,433), (21379,306), (44046,98), (25619,378), (1096,35), (42121,83), (28713,371), (47116,347), (13990,512)] (by decide +kernel)
private theorem r49584 : OptReplay.Span certDb 49584 49585 :=
  OptReplay.advanceRup certDb 49584 [(7419,468), (49581,436), (46690,509), (35385,429), (49571,445), (7404,440), (49582,388), (45711,421), (23507,461), (41698,476), (45717,485), (40406,413), (7430,480), (40594,427), (1242,42), (22347,11), (7278,266), (43700,123), (43701,114), (49583,385), (46700,504), (1683,449), (1688,401), (7527,512)] (by decide +kernel)
private theorem r49585 : OptReplay.Span certDb 49585 49586 :=
  OptReplay.advanceRup certDb 49585 [(56,497), (34723,425), (1713,449), (24844,433), (23726,392), (7502,322), (38940,379), (21379,306), (25619,512)] (by decide +kernel)
private theorem r49586 : OptReplay.Span certDb 49586 49587 :=
  OptReplay.advanceRup certDb 49586 [(45711,421), (45723,451), (23507,461), (37934,509), (41698,476), (45717,485), (44719,429), (40406,413), (49577,436), (34786,445), (7430,480), (40594,427), (7404,440), (1242,42), (22347,11), (7278,266), (43700,123), (43701,114), (49585,505), (46700,384), (278,449), (27696,401), (47514,489), (48799,417), (2963,433), (7502,322), (21379,306), (44046,98), (25619,378), (1096,35), (42121,83), (28713,371), (47116,347), (13990,512)] (by decide +kernel)
private theorem r49587 : OptReplay.Span certDb 49587 49588 :=
  OptReplay.advanceRup certDb 49587 [(24325,420), (34571,412), (27696,401), (66,505), (278,449), (49552,453), (7430,480), (48509,497), (47514,489), (48799,417), (36524,433), (21379,306), (7400,436), (44046,98), (46690,509), (35385,429), (49571,445), (24320,477), (288,461), (36845,114), (44045,75), (44116,507), (1248,458), (7524,378), (27578,419), (44049,512)] (by decide +kernel)
private theorem r49588 : OptReplay.Span certDb 49588 49589 :=
  OptReplay.advanceRup certDb 49588 [(49586,389), (7346,384), (24325,420), (34571,412), (49587,484), (184,437), (20414,445), (7400,432), (7404,440), (2963,512)] (by decide +kernel)
private theorem r49589 : OptReplay.Span certDb 49589 49590 :=
  OptReplay.advanceRup certDb 49589 [(44719,429), (46698,444), (24593,436), (2261,512)] (by decide +kernel)
private theorem r49590 : OptReplay.Span certDb 49590 49591 :=
  OptReplay.advanceRup certDb 49590 [(278,449), (66,505), (48509,497), (47514,489), (2641,457), (36524,433), (14052,512)] (by decide +kernel)
private theorem r49591 : OptReplay.Span certDb 49591 49592 :=
  OptReplay.advanceRup certDb 49591 [(7421,248), (49584,464), (49588,469), (26549,388), (41698,476), (44719,429), (40406,413), (49589,485), (7430,480), (49590,385), (14006,504), (34987,449), (24844,433), (1675,457), (14052,512)] (by decide +kernel)
private theorem r49592 : OptReplay.Span certDb 49592 49593 :=
  OptReplay.advanceRup certDb 49592 [(7430,480), (7534,508), (49590,428), (24,512)] (by decide +kernel)
private theorem r49593 : OptReplay.Span certDb 49593 49594 :=
  OptReplay.advanceRup certDb 49593 [(7421,248), (49552,453), (49591,404), (41778,469), (47352,389), (48452,413), (7419,464), (7346,384), (278,449), (27696,401), (49592,484), (2271,421), (2266,437), (40785,428), (48943,476), (7400,432), (14034,440), (44686,392), (34930,512)] (by decide +kernel)
private theorem r49594 : OptReplay.Span certDb 49594 49595 :=
  OptReplay.advanceRup certDb 49594 [(49593,493), (7542,404), (7434,488), (41778,469), (47352,389), (7419,464), (7346,384), (278,449), (34461,497), (2434,441), (47514,481), (24286,457), (7404,444), (14067,452), (36061,512)] (by decide +kernel)
private theorem r49595 : OptReplay.Span certDb 49595 49596 :=
  OptReplay.advanceRup certDb 49595 [(41778,469), (35665,445), (7419,464), (7404,440), (2434,512)] (by decide +kernel)
private theorem r49596 : OptReplay.Span certDb 49596 49597 :=
  OptReplay.advanceRup certDb 49596 [(7419,464), (7533,452), (47514,481), (35376,429), (7430,484), (43612,512)] (by decide +kernel)
private theorem r49597 : OptReplay.Span certDb 49597 49598 :=
  OptReplay.advanceRup certDb 49597 [(278,449), (27696,401), (34461,497), (2434,441), (47514,481), (24286,457), (7404,444), (7430,484), (14067,452), (1462,509), (3116,413), (43680,437), (14034,512)] (by decide +kernel)
private theorem r49598 : OptReplay.Span certDb 49598 49599 :=
  OptReplay.advanceRup certDb 49598 [(35376,429), (39768,477), (258,461), (47524,437), (14079,504), (7400,432), (35701,425), (39227,457), (16707,512)] (by decide +kernel)
private theorem r49599 : OptReplay.Span certDb 49599 49600 :=
  OptReplay.advanceRup certDb 49599 [(204,409), (48799,417), (48338,441), (34600,393), (2417,401), (27843,505), (7546,432), (7404,444), (13993,428), (14079,476), (44684,512)] (by decide +kernel)
private theorem r49600 : OptReplay.Span certDb 49600 49601 :=
  OptReplay.advanceRup certDb 49600 [(7346,384), (7434,488), (49595,405), (49596,468), (49597,465), (49598,453), (49599,481), (7430,484), (14067,456), (34995,505), (36637,409), (14079,476), (27,509), (22433,413), (16636,512)] (by decide +kernel)
private theorem r49601 : OptReplay.Span certDb 49601 49602 :=
  OptReplay.advanceRup certDb 49601 [(7400,432), (14079,504), (35701,425), (39227,457), (16707,512)] (by decide +kernel)
private theorem r49602 : OptReplay.Span certDb 49602 49603 :=
  OptReplay.advanceRup certDb 49602 [(7346,384), (49600,492), (43562,461), (49552,453), (45804,437), (27629,477), (26043,468), (7400,432), (40183,429), (49601,464), (278,449), (49430,488), (31809,417), (33988,393), (13993,512)] (by decide +kernel)
private theorem r49603 : OptReplay.Span certDb 49603 49604 :=
  OptReplay.advanceRup certDb 49603 [(49602,388), (46235,469), (37934,509), (46217,477), (7572,512)] (by decide +kernel)
private theorem r49604 : OptReplay.Span certDb 49604 49605 :=
  OptReplay.advanceRup certDb 49604 [(49594,396), (49603,512)] (by decide +kernel)
private theorem r49605 : OptReplay.Span certDb 49605 49606 :=
  OptReplay.advanceRup certDb 49605 [(46235,469), (38374,485), (7419,464), (7430,480), (49398,512)] (by decide +kernel)
private theorem r49606 : OptReplay.Span certDb 49606 49607 :=
  OptReplay.advanceRup certDb 49606 [(48799,417), (34600,393), (13993,512)] (by decide +kernel)
private theorem r49607 : OptReplay.Span certDb 49607 49608 :=
  OptReplay.advanceRup certDb 49607 [(98,405), (87,493), (49569,453), (7434,488), (39207,437), (7400,432), (49605,389), (7346,384), (7533,468), (21,509), (27224,477), (46725,484), (1910,413), (1907,429), (49606,481), (14067,456), (34995,505), (36637,409), (16636,512)] (by decide +kernel)
private theorem r49608 : OptReplay.Span certDb 49608 49609 :=
  OptReplay.advanceRup certDb 49608 [(7346,384), (7430,484), (89,421), (19,509), (7532,428), (1904,445), (7404,440), (23589,465), (58,505), (23727,497), (32043,409), (7419,468), (16636,412), (43652,512)] (by decide +kernel)
private theorem r49609 : OptReplay.Span certDb 49609 49610 :=
  OptReplay.advanceRup certDb 49609 [(47514,465), (48338,441), (2417,401), (7419,468), (7404,444), (40483,512)] (by decide +kernel)
private theorem r49610 : OptReplay.Span certDb 49610 49611 :=
  OptReplay.advanceRup certDb 49610 [(7346,384), (7434,488), (49609,481), (7430,484), (49608,433), (89,421), (7400,436), (7532,428), (23576,477), (23572,512)] (by decide +kernel)
private theorem r49611 : OptReplay.Span certDb 49611 49612 :=
  OptReplay.advanceRup certDb 49611 [(7346,384), (49610,492), (85,485), (48327,461), (41935,412), (7430,480), (23650,445), (1884,437), (200,449), (49609,489), (7404,440), (7400,432), (49430,465), (23194,401), (25784,393), (36503,512)] (by decide +kernel)
private theorem r49612 : OptReplay.Span certDb 49612 49613 :=
  OptReplay.advanceRup certDb 49612 [(85,485), (1873,469), (44719,429), (40406,413), (7430,480), (7419,464), (49590,385), (14006,504), (62,473), (27843,489), (23415,409), (1675,457), (34987,449), (7539,392), (14052,432), (38893,512)] (by decide +kernel)
private theorem r49613 : OptReplay.Span certDb 49613 49614 :=
  OptReplay.advanceRup certDb 49613 [(49609,385), (19106,512)] (by decide +kernel)
private theorem r49614 : OptReplay.Span certDb 49614 49615 :=
  OptReplay.advanceRup certDb 49614 [(49613,481), (7430,484), (183,453), (45717,469), (14067,456), (7419,464), (275,512)] (by decide +kernel)
private theorem r49615 : OptReplay.Span certDb 49615 49616 :=
  OptReplay.advanceRup certDb 49615 [(49548,213), (1057,47), (35024,95), (1028,169), (44852,185), (7405,312), (1033,129), (36416,193), (853,241), (946,217), (7421,248), (887,233), (39808,177), (49487,153), (47108,225), (49574,229), (17266,165), (36563,189), (49575,205), (7413,196), (40354,156), (1249,78), (32833,149), (5449,253), (6067,181), (47593,133), (936,141), (6316,15), (1234,22), (41797,119), (44231,103), (40003,7), (49604,500), (49607,397), (49611,388), (49612,493), (7434,488), (41729,444), (31284,460), (49614,433), (7400,436), (93,469), (321,429), (180,485), (7419,464), (14052,456), (7430,480), (163,393), (2641,385), (25345,512)] (by decide +kernel)
private theorem r49616 : OptReplay.Span certDb 49616 49617 :=
  OptReplay.advanceRup certDb 49616 [(35024,95), (1057,47), (1243,172), (49615,236), (875,141), (5858,157), (869,205), (5639,245), (40610,181), (1249,78), (36459,39), (1264,118), (44870,71), (33605,31), (32408,6), (47531,512)] (by decide +kernel)
private theorem r49617 : OptReplay.Span certDb 49617 49618 :=
  OptReplay.advanceRup certDb 49617 [(47012,149), (832,245), (1234,22), (1264,118), (41797,512)] (by decide +kernel)
private theorem r49618 : OptReplay.Span certDb 49618 49619 :=
  OptReplay.advanceRup certDb 49618 [(2401,425), (47514,385), (7390,428), (7346,388), (37476,512)] (by decide +kernel)
private theorem r49619 : OptReplay.Span certDb 49619 49620 :=
  OptReplay.advanceRup certDb 49619 [(49618,465), (7419,468), (47513,449), (47524,453), (7408,512)] (by decide +kernel)
private theorem r49620 : OptReplay.Span certDb 49620 49621 :=
  OptReplay.advanceRup certDb 49620 [(41778,405), (93,501), (47524,453), (45717,389), (7542,396), (7408,448), (46237,385), (7346,512)] (by decide +kernel)
private theorem r49621 : OptReplay.Span certDb 49621 49622 :=
  OptReplay.advanceRup certDb 49621 [(7434,488), (49619,481), (7430,484), (180,461), (31181,413), (49620,469), (7419,464), (40378,397), (7543,476), (23576,501), (47487,453), (7438,496), (7408,448), (2063,512)] (by decide +kernel)
private theorem r49622 : OptReplay.Span certDb 49622 49623 :=
  OptReplay.advanceRup certDb 49622 [(23589,441), (47322,497), (279,425), (7404,444), (7438,500), (7390,428), (1904,512)] (by decide +kernel)
private theorem r49623 : OptReplay.Span certDb 49623 49624 :=
  OptReplay.advanceRup certDb 49623 [(7430,484), (49622,465), (7419,468), (47512,444), (45717,389), (7346,384), (46199,453), (7408,448), (47486,409), (47484,512)] (by decide +kernel)
private theorem r49624 : OptReplay.Span certDb 49624 49625 :=
  OptReplay.advanceRup certDb 49624 [(49623,480), (27843,505), (115,497), (19106,384), (49398,465), (34794,472), (7438,500), (45013,441), (7419,468), (47510,445), (7404,512)] (by decide +kernel)
private theorem r49625 : OptReplay.Span certDb 49625 49626 :=
  OptReplay.advanceRup certDb 49625 [(7434,488), (49621,437), (7400,432), (49624,512)] (by decide +kernel)
private theorem r49626 : OptReplay.Span certDb 49626 49627 :=
  OptReplay.advanceRup certDb 49626 [(279,425), (49430,385), (7390,428), (7346,388), (44719,512)] (by decide +kernel)
private theorem r49627 : OptReplay.Span certDb 49627 49628 :=
  OptReplay.advanceRup certDb 49627 [(49624,489), (49626,465), (7419,468), (47445,453), (7408,448), (49576,497), (7438,500), (1873,389), (87,397), (41935,412), (7346,384), (49578,512)] (by decide +kernel)
private theorem r49628 : OptReplay.Span certDb 49628 49629 :=
  OptReplay.advanceRup certDb 49628 [(48832,133), (93,501), (49571,445), (7438,496), (7404,440), (35117,489), (47509,477), (36508,385), (41698,389), (7346,512)] (by decide +kernel)
private theorem r49629 : OptReplay.Span certDb 49629 49630 :=
  OptReplay.advanceRup certDb 49629 [(5450,197), (5453,181), (787,189), (48832,133), (779,245), (788,157), (36449,237), (1033,129), (36416,193), (853,241), (946,217), (7421,248), (887,233), (39808,177), (49487,153), (1028,169), (44852,185), (47108,225), (7353,164), (7396,204), (5432,229), (49625,492), (49627,433), (7400,436), (47535,453), (46690,509), (35385,429), (7408,448), (7390,424), (36408,405), (49628,469), (7419,464), (7533,388), (47692,441), (2643,481), (49348,477), (40406,413), (39861,512)] (by decide +kernel)
private theorem r49630 : OptReplay.Span certDb 49630 49631 :=
  OptReplay.advanceRup certDb 49630 [(35385,429), (24984,457), (14052,468), (93,501), (49571,445), (7438,496), (7404,440), (2125,512)] (by decide +kernel)
private theorem r49631 : OptReplay.Span certDb 49631 49632 :=
  OptReplay.advanceRup certDb 49631 [(7400,436), (45804,397), (47535,453), (35385,429), (7408,448), (49630,465), (7419,468), (49556,501), (49571,445), (7438,496), (7404,440), (2147,393), (2095,481), (35186,417), (13993,388), (45711,421), (45717,485), (16696,512)] (by decide +kernel)
private theorem r49632 : OptReplay.Span certDb 49632 49633 :=
  OptReplay.advanceRup certDb 49632 [(47524,453), (49620,485), (93,501), (44109,444), (7568,460), (40733,509), (23455,388), (39810,512)] (by decide +kernel)
private theorem r49633 : OptReplay.Span certDb 49633 49634 :=
  OptReplay.advanceRup certDb 49633 [(7408,448), (7533,388), (24984,457), (37476,429), (14052,512)] (by decide +kernel)
private theorem r49634 : OptReplay.Span certDb 49634 49635 :=
  OptReplay.advanceRup certDb 49634 [(49551,405), (7400,436), (49631,493), (7434,488), (49632,469), (7419,464), (49633,452), (18977,389), (7346,384), (47499,449), (2434,441), (34461,497), (7404,444), (7438,500), (1952,512)] (by decide +kernel)
private theorem r49635 : OptReplay.Span certDb 49635 49636 :=
  OptReplay.advanceRup certDb 49635 [(47322,497), (49398,481), (35658,393), (7438,500), (23589,441), (43646,449), (7404,444), (7408,452), (1953,397), (1405,509), (34708,469), (221,477), (1902,485), (1952,437), (49562,385), (7346,388), (45723,451), (31284,460), (40786,429), (7502,322), (48577,42), (47644,483), (7518,354), (1257,98), (568,291), (46260,35), (7296,512)] (by decide +kernel)
private theorem r49636 : OptReplay.Span certDb 49636 49637 :=
  OptReplay.advanceRup certDb 49636 [(262,389), (7346,384), (46236,397), (49561,501), (7542,512)] (by decide +kernel)
private theorem r49637 : OptReplay.Span certDb 49637 49638 :=
  OptReplay.advanceRup certDb 49637 [(7434,488), (49635,465), (7419,468), (49632,437), (49636,453), (7408,448), (35117,441), (32086,409), (7404,444), (7376,412), (46717,425), (33,509), (23590,497), (25337,501), (7438,512)] (by decide +kernel)
private theorem r49638 : OptReplay.Span certDb 49638 49639 :=
  OptReplay.advanceRup certDb 49638 [(47445,453), (7408,448), (7438,496), (38704,385), (7346,388), (23507,461), (26100,509), (49577,436), (34786,445), (44090,505), (7404,440), (19457,512)] (by decide +kernel)
private theorem r49639 : OptReplay.Span certDb 49639 49640 :=
  OptReplay.advanceRup certDb 49639 [(7419,468), (47445,453), (7408,448), (49638,500), (87,397), (49556,512)] (by decide +kernel)
private theorem r49640 : OptReplay.Span certDb 49640 49641 :=
  OptReplay.advanceRup certDb 49640 [(49639,464), (47322,497), (7438,500), (49557,449), (7408,452), (1879,389), (47535,437), (49562,385), (7346,512)] (by decide +kernel)
private theorem r49641 : OptReplay.Span certDb 49641 49642 :=
  OptReplay.advanceRup certDb 49641 [(890,207), (46618,247), (5946,151), (49617,213), (5942,199), (1033,129), (766,255), (49488,191), (48939,175), (5930,223), (44934,238), (34884,143), (49517,359), (49524,209), (49542,144), (36416,193), (853,241), (946,217), (7421,248), (1028,169), (44852,185), (49487,153), (887,233), (39808,177), (47108,225), (7410,200), (41271,310), (49544,377), (49546,303), (49547,321), (7409,326), (49545,296), (33942,375), (7439,368), (39996,345), (7427,350), (32420,271), (38708,383), (38692,335), (631,343), (41270,328), (34719,273), (41336,353), (44966,319), (681,295), (34707,287), (661,337), (46816,361), (737,289), (44242,166), (49616,127), (34156,252), (36449,237), (788,157), (36480,118), (779,245), (787,189), (41797,23), (1234,148), (43694,141), (48832,133), (5453,181), (5450,197), (49629,172), (44738,205), (5454,165), (36459,39), (49551,405), (49634,432), (49637,492), (49640,512)] (by decide +kernel)
private theorem r49642 : OptReplay.Span certDb 49642 49643 :=
  OptReplay.advanceRup certDb 49642 [(1264,118), (43580,156), (37002,79), (43539,512)] (by decide +kernel)
private theorem r49643 : OptReplay.Span certDb 49643 49644 :=
  OptReplay.advanceRup certDb 49643 [(5946,151), (48939,175), (49488,191), (890,207), (46618,247), (766,255), (49641,86), (37117,95), (47477,23), (1234,148), (48940,189), (49642,244), (779,253), (828,237), (5675,205), (1249,78), (44485,111), (47713,512)] (by decide +kernel)
private theorem r49644 : OptReplay.Span certDb 49644 49645 :=
  OptReplay.advanceRup certDb 49644 [(5930,223), (1255,94), (32550,31), (37117,87), (35024,127), (5946,151), (48939,175), (49488,191), (47012,213), (43544,157), (48351,204), (34156,252), (44244,512)] (by decide +kernel)
private theorem r49645 : OptReplay.Span certDb 49645 49646 :=
  OptReplay.advanceRup certDb 49645 [(32550,31), (41797,119), (39519,79), (1249,204), (44246,512)] (by decide +kernel)
private theorem r49646 : OptReplay.Span certDb 49646 49647 :=
  OptReplay.advanceRup certDb 49646 [(5930,223), (5946,151), (48939,175), (49488,191), (890,207), (46618,247), (49643,221), (1255,94), (26696,71), (37117,87), (49645,23), (1234,148), (7272,6), (47012,213), (49644,245), (1264,118), (23559,78), (6531,47), (39489,229), (1243,172), (45994,512)] (by decide +kernel)
private theorem r49647 : OptReplay.Span certDb 49647 49648 :=
  OptReplay.advanceRup certDb 49647 [(41631,119), (23484,512)] (by decide +kernel)
private theorem r49648 : OptReplay.Span certDb 49648 49649 :=
  OptReplay.advanceRup certDb 49648 [(49647,79), (48310,103), (991,197), (874,237), (47012,213), (46560,15), (7281,110), (1264,244), (49048,31), (38291,39), (42023,87), (30712,54), (5406,253), (48363,512)] (by decide +kernel)
private theorem r49649 : OptReplay.Span certDb 49649 49650 :=
  OptReplay.advanceRup certDb 49649 [(47322,497), (49626,488), (7438,500), (47515,481), (85,485), (7430,512)] (by decide +kernel)
private theorem r49650 : OptReplay.Span certDb 49650 49651 :=
  OptReplay.advanceRup certDb 49650 [(49649,465), (7419,468), (47445,453), (7408,448), (49576,497), (7438,500), (85,485), (1873,389), (7430,480), (7346,384), (200,512)] (by decide +kernel)
private theorem r49651 : OptReplay.Span certDb 49651 49652 :=
  OptReplay.advanceRup certDb 49651 [(93,501), (49571,445), (47535,453), (7408,448), (35385,429), (46690,509), (45804,397), (7430,480), (49619,489), (200,385), (2083,473), (2096,401), (44742,417), (7346,388), (7426,476), (45711,421), (23507,461), (40406,413), (40594,427), (1242,42), (22347,11), (7278,266), (43700,123), (43701,114), (7345,378), (27312,322), (44044,98), (42121,83), (7328,338), (49099,512)] (by decide +kernel)
private theorem r49652 : OptReplay.Span certDb 49652 49653 :=
  OptReplay.advanceRup certDb 49652 [(49651,484), (28557,477), (31181,413), (39861,512)] (by decide +kernel)
private theorem r49653 : OptReplay.Span certDb 49653 49654 :=
  OptReplay.advanceRup certDb 49653 [(93,501), (7438,496), (49652,512)] (by decide +kernel)
private theorem r49654 : OptReplay.Span certDb 49654 49655 :=
  OptReplay.advanceRup certDb 49654 [(35385,429), (7390,424), (47535,453), (7408,448), (49653,469), (7419,464), (7533,388), (2643,481), (40406,413), (7430,484), (39861,476), (49589,512)] (by decide +kernel)
private theorem r49655 : OptReplay.Span certDb 49655 49656 :=
  OptReplay.advanceRup certDb 49655 [(49650,433), (21379,306), (7400,436), (46690,509), (35385,429), (49654,404), (36408,512)] (by decide +kernel)
private theorem r49656 : OptReplay.Span certDb 49656 49657 :=
  OptReplay.advanceRup certDb 49656 [(41778,469), (7419,464), (47322,497), (35658,393), (7438,500), (43646,449), (36060,453), (7408,512)] (by decide +kernel)
private theorem r49657 : OptReplay.Span certDb 49657 49658 :=
  OptReplay.advanceRup certDb 49657 [(46260,35), (1239,418), (7296,290), (29321,355), (5237,283), (5238,275), (45763,507), (7476,410), (7470,402), (27837,466), (2605,512)] (by decide +kernel)
private theorem r49658 : OptReplay.Span certDb 49658 49659 :=
  OptReplay.advanceRup certDb 49658 [(7296,290), (49101,19), (5238,275), (7286,512)] (by decide +kernel)
private theorem r49659 : OptReplay.Span certDb 49659 49660 :=
  OptReplay.advanceRup certDb 49659 [(28486,451), (7502,322), (21890,281), (737,289), (49657,43), (49658,34), (19885,107), (43591,91), (1260,490), (1254,474), (32168,507), (25190,426), (2336,419), (7524,378), (19392,291), (7478,512)] (by decide +kernel)
private theorem r49660 : OptReplay.Span certDb 49660 49661 :=
  OptReplay.advanceRup certDb 49660 [(39996,345), (21890,281), (738,265), (34936,482), (28486,451), (7502,322), (49659,99), (7336,354), (565,331), (571,283), (38552,474), (7476,410), (47037,512)] (by decide +kernel)
private theorem r49661 : OptReplay.Span certDb 49661 49662 :=
  OptReplay.advanceRup certDb 49661 [(565,331), (569,259), (29086,379), (7324,74), (7524,506), (7345,122), (13946,26), (21868,467), (6430,83), (1251,512)] (by decide +kernel)
private theorem r49662 : OptReplay.Span certDb 49662 49663 :=
  OptReplay.advanceRup certDb 49662 [(35658,393), (43646,449), (31369,505), (7336,354), (49661,323), (7502,450), (46310,266), (23485,507), (34957,419), (7524,378), (7478,290), (25707,283), (29138,371), (31815,274), (3555,512)] (by decide +kernel)
private theorem r49663 : OptReplay.Span certDb 49663 49664 :=
  OptReplay.advanceRup certDb 49663 [(35658,393), (43646,449), (31369,505), (7502,450), (46310,266), (23485,507), (28486,483), (34957,419), (7524,378), (7518,354), (7478,290), (25707,283), (29138,371), (31815,274), (3555,512)] (by decide +kernel)
private theorem r49664 : OptReplay.Span certDb 49664 49665 :=
  OptReplay.advanceRup certDb 49664 [(565,331), (568,291), (29086,379), (7324,74), (7296,34), (7524,506), (34682,83), (21868,467), (1251,512)] (by decide +kernel)
private theorem r49665 : OptReplay.Span certDb 49665 49666 :=
  OptReplay.advanceRup certDb 49665 [(19,509), (1908,389), (43655,461), (21868,467), (38362,427), (18490,411), (1251,82), (17079,27), (46571,512)] (by decide +kernel)
private theorem r49666 : OptReplay.Span certDb 49666 49667 :=
  OptReplay.advanceRup certDb 49666 [(49656,405), (738,265), (737,289), (7419,464), (47322,497), (275,457), (279,425), (280,401), (47515,481), (35658,393), (7438,500), (7390,428), (7430,484), (31369,505), (43646,449), (1908,389), (33874,421), (19,509), (1904,445), (7408,452), (7346,384), (36866,412), (2540,477), (2972,409), (31809,417), (49660,307), (49662,98), (49663,322), (49664,355), (7518,482), (49665,507), (7524,378), (28708,267), (7278,10), (7460,394), (48719,19), (46595,403), (1233,512)] (by decide +kernel)
private theorem r49667 : OptReplay.Span certDb 49667 49668 :=
  OptReplay.advanceRup certDb 49667 [(27224,477), (43652,413), (7426,472), (7548,444), (47510,512)] (by decide +kernel)
private theorem r49668 : OptReplay.Span certDb 49668 49669 :=
  OptReplay.advanceRup certDb 49668 [(7434,488), (45717,389), (7346,384), (49667,501), (7438,496), (7542,396), (38704,449), (46236,453), (7408,512)] (by decide +kernel)
private theorem r49669 : OptReplay.Span certDb 49669 49670 :=
  OptReplay.advanceRup certDb 49669 [(21,509), (7336,98), (43591,35), (1239,418), (13967,114), (28426,427), (22634,474), (22672,42), (24895,443), (27373,459), (27668,507), (31575,402), (37976,466), (2357,512)] (by decide +kernel)
private theorem r49670 : OptReplay.Span certDb 49670 49671 :=
  OptReplay.advanceRup certDb 49670 [(21,509), (26175,421), (49669,354), (565,331), (568,291), (29086,379), (7324,74), (7296,34), (7524,506), (7345,122), (45403,59), (47582,27), (45500,51), (22389,458), (28116,512)] (by decide +kernel)
private theorem r49671 : OptReplay.Span certDb 49671 49672 :=
  OptReplay.advanceRup certDb 49671 [(34719,273), (571,283), (478,371), (29321,291), (49438,275), (7476,410), (39863,482), (7478,418), (7470,402), (2622,512)] (by decide +kernel)
private theorem r49672 : OptReplay.Span certDb 49672 49673 :=
  OptReplay.advanceRup certDb 49672 [(48939,175), (49488,191), (1246,188), (5930,223), (1255,94), (43544,157), (47012,213), (1007,181), (43644,204), (6173,173), (1243,46), (5980,229), (991,197), (874,237), (46560,15), (5942,199), (7409,326), (41271,310), (38708,383), (890,207), (46618,247), (7439,368), (39996,345), (7427,350), (38692,335), (41270,328), (34719,273), (41336,353), (21890,281), (661,337), (46816,361), (737,289), (5946,151), (44934,238), (40008,127), (48310,103), (49647,79), (49648,118), (34619,87), (47637,39), (6531,7), (38055,55), (34156,252), (5406,245), (7386,164), (8529,133), (49655,493), (7434,488), (49621,437), (7400,432), (49656,405), (49666,468), (49668,485), (7430,480), (115,497), (201,417), (49398,465), (47513,449), (27843,505), (19106,384), (7438,500), (7408,452), (33520,425), (204,409), (2417,401), (21,509), (27224,477), (262,389), (258,461), (36692,445), (46236,397), (7390,428), (26175,421), (28644,107), (1260,490), (18482,451), (28636,90), (7502,322), (49670,306), (49671,355), (7336,98), (43591,35), (1239,418), (7296,290), (5237,283), (5238,275), (7476,410), (7470,402), (25203,331), (41424,466), (48923,75), (7324,512)] (by decide +kernel)
private theorem r49673 : OptReplay.Span certDb 49673 49674 :=
  OptReplay.advanceRup certDb 49673 [(1007,181), (43544,157), (36033,79), (37878,39), (24876,118), (23654,55), (1079,111), (33431,30), (7321,70), (6998,512)] (by decide +kernel)
private theorem r49674 : OptReplay.Span certDb 49674 49675 :=
  OptReplay.advanceRup certDb 49674 [(5930,223), (1255,94), (49488,191), (1246,188), (5946,151), (44934,238), (48939,175), (890,207), (46618,247), (47012,213), (43544,157), (1007,181), (43644,204), (6173,173), (1243,46), (49672,22), (37320,87), (49673,102), (40326,119), (1264,244), (5406,253), (48364,512)] (by decide +kernel)
private theorem r49675 : OptReplay.Span certDb 49675 49676 :=
  OptReplay.advanceRup certDb 49675 [(33493,31), (42005,55), (8886,512)] (by decide +kernel)
private theorem r49676 : OptReplay.Span certDb 49676 49677 :=
  OptReplay.advanceRup certDb 49676 [(5237,283), (5238,275), (7476,410), (7470,402), (25203,331), (41423,418), (41424,466), (48923,75), (7324,512)] (by decide +kernel)
private theorem r49677 : OptReplay.Span certDb 49677 49678 :=
  OptReplay.advanceRup certDb 49677 [(43591,99), (1165,11), (35316,43), (1163,59), (41832,3), (47679,18), (37702,512)] (by decide +kernel)
private theorem r49678 : OptReplay.Span certDb 49678 49679 :=
  OptReplay.advanceRup certDb 49678 [(1239,418), (1257,482), (20403,83), (44255,11), (17741,475), (2351,395), (7328,338), (7278,266), (34798,512)] (by decide +kernel)
private theorem r49679 : OptReplay.Span certDb 49679 49680 :=
  OptReplay.advanceRup certDb 49679 [(28708,379), (23548,275), (733,299), (38303,339), (40832,512)] (by decide +kernel)
private theorem r49680 : OptReplay.Span certDb 49680 49681 :=
  OptReplay.advanceRup certDb 49680 [(41778,405), (21,509), (27224,477), (49667,485), (7426,472), (7430,480), (47510,445), (40732,393), (2398,409), (49398,465), (47513,449), (19106,384), (41729,389), (7563,428), (26175,421), (46861,452), (2417,401), (26531,461), (2908,397), (28644,107), (1260,490), (18482,451), (28636,90), (7502,322), (49677,35), (1239,418), (7296,290), (49676,307), (49679,267), (7460,394), (46540,466), (33475,512)] (by decide +kernel)
private theorem r49681 : OptReplay.Span certDb 49681 49682 :=
  OptReplay.advanceRup certDb 49681 [(7408,452), (36330,477), (42901,429), (2910,413), (7390,424), (7376,408), (21860,512)] (by decide +kernel)
private theorem r49682 : OptReplay.Span certDb 49682 49683 :=
  OptReplay.advanceRup certDb 49682 [(41778,405), (7542,396), (49681,448), (32086,409), (19346,425), (7376,412), (7390,428), (40348,421), (33912,484), (2585,512)] (by decide +kernel)
private theorem r49683 : OptReplay.Span certDb 49683 49684 :=
  OptReplay.advanceRup certDb 49683 [(93,437), (49680,512)] (by decide +kernel)
private theorem r49684 : OptReplay.Span certDb 49684 49685 :=
  OptReplay.advanceRup certDb 49684 [(41778,405), (49683,501), (7542,396), (49682,496), (49681,448), (23590,424), (36794,512)] (by decide +kernel)
private theorem r49685 : OptReplay.Span certDb 49685 49686 :=
  OptReplay.advanceRup certDb 49685 [(41778,405), (49684,433), (7400,436), (43724,477), (47524,453), (7426,472), (7408,448), (25636,384), (44744,512)] (by decide +kernel)
private theorem r49686 : OptReplay.Span certDb 49686 49687 :=
  OptReplay.advanceRup certDb 49686 [(40561,401), (35117,441), (47499,385), (2432,393), (2063,497), (28581,481), (25636,473), (19378,425), (7430,484), (7426,476), (7390,428), (180,461), (184,421), (31181,413), (40378,397), (2569,453), (23576,501), (43724,404), (1482,509), (321,445), (47016,83), (1251,466), (7328,338), (48913,403), (651,275), (7470,512)] (by decide +kernel)
private theorem r49687 : OptReplay.Span certDb 49687 49688 :=
  OptReplay.advanceRup certDb 49687 [(21379,306), (7400,436), (49686,449), (7408,452), (47495,389), (47487,477), (13995,400), (7426,472), (2420,512)] (by decide +kernel)
private theorem r49688 : OptReplay.Span certDb 49688 49689 :=
  OptReplay.advanceRup certDb 49688 [(49687,432), (279,425), (280,401), (35658,393), (7390,428), (43646,449), (7408,452), (13995,388), (40786,512)] (by decide +kernel)
private theorem r49689 : OptReplay.Span certDb 49689 49690 :=
  OptReplay.advanceRup certDb 49689 [(7434,488), (49685,469), (7419,464), (49688,512)] (by decide +kernel)
private theorem r49690 : OptReplay.Span certDb 49690 49691 :=
  OptReplay.advanceRup certDb 49690 [(279,425), (280,401), (35658,393), (7390,428), (43646,449), (44719,389), (13995,512)] (by decide +kernel)
private theorem r49691 : OptReplay.Span certDb 49691 49692 :=
  OptReplay.advanceRup certDb 49691 [(49690,433), (7400,436), (47535,453), (35385,429), (7408,448), (7390,424), (2063,497), (19346,512)] (by decide +kernel)
private theorem r49692 : OptReplay.Span certDb 49692 49693 :=
  OptReplay.advanceRup certDb 49692 [(7400,436), (45804,397), (47535,453), (46690,509), (35385,429), (7408,448), (7390,424), (36408,405), (277,401), (278,385), (18582,496), (47692,441), (40172,421), (7533,388), (31483,408), (48373,512)] (by decide +kernel)
private theorem r49693 : OptReplay.Span certDb 49693 49694 :=
  OptReplay.advanceRup certDb 49693 [(7419,464), (49691,489), (49692,432), (47322,497), (279,425), (280,401), (49430,385), (38517,473), (7538,392), (7390,428), (7426,476), (42766,417), (25396,445), (40256,453), (14047,512)] (by decide +kernel)
private theorem r49694 : OptReplay.Span certDb 49694 49695 :=
  OptReplay.advanceRup certDb 49694 [(47322,497), (279,425), (38517,473), (26789,417), (7390,428), (14047,444), (25396,512)] (by decide +kernel)
private theorem r49695 : OptReplay.Span certDb 49695 49696 :=
  OptReplay.advanceRup certDb 49695 [(47445,453), (49694,433), (7400,436), (35385,429), (93,501), (49571,445), (7390,424), (18582,496), (2959,417), (117,473), (14047,512)] (by decide +kernel)
private theorem r49696 : OptReplay.Span certDb 49696 49697 :=
  OptReplay.advanceRup certDb 49696 [(47445,453), (41778,405), (7426,476), (14047,416), (28557,485), (116,481), (7430,512)] (by decide +kernel)
private theorem r49697 : OptReplay.Span certDb 49697 49698 :=
  OptReplay.advanceRup certDb 49697 [(93,501), (49571,445), (35385,429), (49696,472), (2083,481), (119,393), (118,417), (7430,484), (13993,388), (45717,512)] (by decide +kernel)
private theorem r49698 : OptReplay.Span certDb 49698 49699 :=
  OptReplay.advanceRup certDb 49698 [(244,417), (2837,393), (7550,480), (13993,388), (2632,409), (40406,413), (7376,512)] (by decide +kernel)
private theorem r49699 : OptReplay.Span certDb 49699 49700 :=
  OptReplay.advanceRup certDb 49699 [(47445,453), (7400,436), (35385,429), (93,501), (49571,445), (7390,424), (49697,497), (49698,473), (7570,504), (14047,416), (1734,512)] (by decide +kernel)
private theorem r49700 : OptReplay.Span certDb 49700 49701 :=
  OptReplay.advanceRup certDb 49700 [(41778,405), (19930,429), (28557,485), (7390,424), (7430,480), (38689,512)] (by decide +kernel)
private theorem r49701 : OptReplay.Span certDb 49701 49702 :=
  OptReplay.advanceRup certDb 49701 [(41778,405), (49695,465), (49699,432), (49700,477), (7426,472), (22557,441), (41431,425), (2836,401), (7390,428), (40587,481), (36796,485), (7430,512)] (by decide +kernel)
private theorem r49702 : OptReplay.Span certDb 49702 49703 :=
  OptReplay.advanceRup certDb 49702 [(25636,384), (2424,425), (200,481), (7390,428), (7430,484), (36796,512)] (by decide +kernel)
private theorem r49703 : OptReplay.Span certDb 49703 49704 :=
  OptReplay.advanceRup certDb 49703 [(5930,223), (1255,94), (46560,15), (41374,39), (5946,151), (1234,22), (49480,7), (7271,46), (890,207), (46618,247), (49488,191), (40326,119), (1264,244), (1246,188), (36033,79), (7396,204), (37320,87), (49675,127), (39520,197), (34156,252), (42694,237), (33850,165), (778,229), (49285,141), (49689,492), (49693,468), (41778,405), (47445,453), (7408,448), (49701,488), (49702,473), (7426,476), (19930,429), (27,509), (24597,445), (7390,424), (49696,497), (19346,512)] (by decide +kernel)
private theorem r49704 : OptReplay.Span certDb 49704 49705 :=
  OptReplay.advanceRup certDb 49704 [(47445,453), (41778,405), (7426,476), (27,509), (24597,445), (28557,485), (14047,416), (7430,480), (44742,512)] (by decide +kernel)
private theorem r49705 : OptReplay.Span certDb 49705 49706 :=
  OptReplay.advanceRup certDb 49705 [(243,441), (41778,405), (19930,429), (27,509), (24597,445), (7390,424), (16702,504), (1698,512)] (by decide +kernel)
private theorem r49706 : OptReplay.Span certDb 49706 49707 :=
  OptReplay.advanceRup certDb 49706 [(243,441), (36796,485), (1885,501), (7430,480), (28581,465), (1671,505), (14079,512)] (by decide +kernel)
private theorem r49707 : OptReplay.Span certDb 49707 49708 :=
  OptReplay.advanceRup certDb 49707 [(244,417), (45711,389), (49706,429), (7390,424), (13993,392), (2837,512)] (by decide +kernel)
private theorem r49708 : OptReplay.Span certDb 49708 49709 :=
  OptReplay.advanceRup certDb 49708 [(41778,405), (47445,453), (7408,448), (49704,472), (49702,489), (49705,477), (49707,421), (40349,413), (7555,444), (7376,408), (32761,389), (46230,512)] (by decide +kernel)
private theorem r49709 : OptReplay.Span certDb 49709 49710 :=
  OptReplay.advanceRup certDb 49709 [(25636,384), (2425,393), (2424,425), (47499,432), (7390,428), (260,461), (44679,512)] (by decide +kernel)
private theorem r49710 : OptReplay.Span certDb 49710 49711 :=
  OptReplay.advanceRup certDb 49710 [(41778,405), (49709,473), (7426,476), (27224,501), (19930,429), (27,509), (17098,437), (34323,421), (40345,461), (7390,424), (7554,484), (37494,389), (19346,496), (168,393), (2078,417), (13993,512)] (by decide +kernel)
private theorem r49711 : OptReplay.Span certDb 49711 49712 :=
  OptReplay.advanceRup certDb 49711 [(7390,424), (7563,444), (47040,413), (2427,409), (7376,512)] (by decide +kernel)
private theorem r49712 : OptReplay.Span certDb 49712 49713 :=
  OptReplay.advanceRup certDb 49712 [(41778,405), (49708,493), (7434,488), (49710,449), (7408,452), (47528,509), (36330,477), (258,461), (47524,437), (7426,472), (49711,428), (17124,421), (42901,500), (2908,397), (49667,485), (36692,445), (28644,107), (7430,480), (1260,490), (2399,393), (28636,90), (44679,433), (49677,35), (21379,306), (7296,290), (1239,418), (31812,371), (708,315), (7342,114), (7315,58), (22672,42), (32485,75), (23437,512)] (by decide +kernel)
private theorem r49713 : OptReplay.Span certDb 49713 49714 :=
  OptReplay.advanceRup certDb 49713 [(2419,425), (2395,481), (62,505), (7390,428), (7430,484), (14062,444), (2568,512)] (by decide +kernel)
private theorem r49714 : OptReplay.Span certDb 49714 49715 :=
  OptReplay.advanceRup certDb 49714 [(218,461), (39768,397), (38608,509), (222,421), (38503,428), (221,445), (47487,437), (2540,413), (31037,501), (36013,411), (45649,451), (1236,26), (36014,114), (36015,442), (37706,11), (36016,59), (7278,266), (7315,314), (24864,75), (35204,482), (1248,458), (148,491), (2607,419), (26809,475), (7516,346), (613,283), (4876,307), (614,291), (610,323), (23636,259), (38489,379), (7502,448), (23039,363), (41420,497), (41414,512)] (by decide +kernel)
private theorem r49715 : OptReplay.Span certDb 49715 49716 :=
  OptReplay.advanceRup certDb 49715 [(887,233), (7434,488), (946,217), (1028,169), (49713,473), (7426,476), (221,445), (49714,485), (7430,480), (48372,425), (27843,505), (14062,512)] (by decide +kernel)
private theorem r49716 : OptReplay.Span certDb 49716 49717 :=
  OptReplay.advanceRup certDb 49716 [(46317,275), (707,299), (40781,259), (7470,402), (47657,394), (46595,512)] (by decide +kernel)
private theorem r49717 : OptReplay.Span certDb 49717 49718 :=
  OptReplay.advanceRup certDb 49717 [(39267,3), (19885,99), (48708,91), (26675,19), (1065,123), (37898,512)] (by decide +kernel)
private theorem r49718 : OptReplay.Span certDb 49718 49719 :=
  OptReplay.advanceRup certDb 49718 [(28597,507), (49716,379), (7524,512)] (by decide +kernel)
private theorem r49719 : OptReplay.Span certDb 49719 49720 :=
  OptReplay.advanceRup certDb 49719 [(21868,467), (22389,458), (38362,427), (44190,115), (1251,82), (1263,498), (40608,512)] (by decide +kernel)
private theorem r49720 : OptReplay.Span certDb 49720 49721 :=
  OptReplay.advanceRup certDb 49720 [(707,299), (46317,275), (416,363), (40781,259), (7470,402), (32578,266), (31790,322), (49331,466), (46308,512)] (by decide +kernel)
private theorem r49721 : OptReplay.Span certDb 49721 49722 :=
  OptReplay.advanceRup certDb 49721 [(1260,106), (49719,507), (7524,378), (49720,315), (7315,58), (35196,115), (49717,35), (7342,370), (7296,290), (31812,512)] (by decide +kernel)
private theorem r49722 : OptReplay.Span certDb 49722 49723 :=
  OptReplay.advanceRup certDb 49722 [(7524,378), (49718,418), (46317,275), (23230,466), (7470,402), (48913,512)] (by decide +kernel)
private theorem r49723 : OptReplay.Span certDb 49723 49724 :=
  OptReplay.advanceRup certDb 49723 [(27415,427), (48913,403), (7470,274), (31791,259), (35825,355), (47609,474), (7518,482), (25190,512)] (by decide +kernel)
private theorem r49724 : OptReplay.Span certDb 49724 49725 :=
  OptReplay.advanceRup certDb 49724 [(34719,273), (39996,345), (661,337), (738,265), (1033,129), (36416,193), (887,233), (946,217), (1028,169), (7434,488), (49715,453), (7408,448), (47537,385), (40561,401), (35117,441), (28581,481), (2432,393), (2063,497), (1651,505), (43646,433), (25636,473), (7430,484), (18582,425), (21379,306), (7426,476), (19786,428), (33874,421), (14062,444), (49345,389), (321,437), (32,509), (1904,501), (2574,413), (7533,404), (25282,461), (49721,490), (46094,507), (7524,378), (49722,315), (7315,58), (49723,467), (23230,419), (1251,82), (23233,459), (1239,34), (42026,75), (1248,512)] (by decide +kernel)
private theorem r49725 : OptReplay.Span certDb 49725 49726 :=
  OptReplay.advanceRup certDb 49725 [(278,385), (277,401), (49552,453), (7562,428), (44719,389), (24,509), (25396,445), (7533,404), (7572,476), (31661,421), (38048,459), (48452,413), (27652,397), (38609,74), (38049,58), (22389,507), (7376,408), (36403,490), (38050,114), (7524,378), (2956,441), (2962,393), (2644,481), (26022,83), (43646,433), (1251,466), (21379,306), (49723,472), (25636,489), (21711,512)] (by decide +kernel)
private theorem r49726 : OptReplay.Span certDb 49726 49727 :=
  OptReplay.advanceRup certDb 49726 [(49552,453), (7408,448), (49725,436), (46690,509), (35385,429), (7572,476), (31661,421), (7390,424), (36408,405), (25672,388), (2643,481), (49589,485), (7430,512)] (by decide +kernel)
private theorem r49727 : OptReplay.Span certDb 49727 49728 :=
  OptReplay.advanceRup certDb 49727 [(47535,453), (35385,429), (7408,448), (7390,424), (2643,512)] (by decide +kernel)
private theorem r49728 : OptReplay.Span certDb 49728 49729 :=
  OptReplay.advanceRup certDb 49728 [(27415,427), (20274,421), (40361,509), (86,405), (36512,91), (1254,474), (16962,443), (25190,483), (2357,403), (41998,43), (45777,35), (1233,18), (49101,512)] (by decide +kernel)
private theorem r49729 : OptReplay.Span certDb 49729 49730 :=
  OptReplay.advanceRup certDb 49729 [(7315,314), (31304,115), (3490,371), (7342,512)] (by decide +kernel)
private theorem r49730 : OptReplay.Span certDb 49730 49731 :=
  OptReplay.advanceRup certDb 49730 [(86,405), (20274,421), (40361,509), (36512,91), (1254,474), (16962,443), (23650,445), (85,485), (18482,451), (27828,499), (31772,459), (1248,74), (49728,467), (23230,419), (1251,82), (32572,411), (18092,512)] (by decide +kernel)
private theorem r49731 : OptReplay.Span certDb 49731 49732 :=
  OptReplay.advanceRup certDb 49731 [(23650,445), (20274,421), (40361,509), (86,405), (34512,467), (7520,362), (1251,82), (477,371), (44113,3), (47943,51), (7342,114), (47446,512)] (by decide +kernel)
private theorem r49732 : OptReplay.Span certDb 49732 49733 :=
  OptReplay.advanceRup certDb 49732 [(23650,445), (20274,421), (40361,509), (86,405), (49729,58), (36512,91), (1254,474), (16962,443), (41942,395), (7460,266), (49731,490), (31772,459), (49730,506), (22389,512)] (by decide +kernel)
private theorem r49733 : OptReplay.Span certDb 49733 49734 :=
  OptReplay.advanceRup certDb 49733 [(21890,281), (661,337), (46816,361), (738,265), (737,289), (49726,500), (85,485), (86,405), (23650,445), (7430,480), (49727,437), (7562,428), (22329,477), (7548,412), (44719,389), (7426,472), (2395,489), (2627,409), (2626,417), (38517,433), (47427,449), (21379,306), (13995,400), (2823,393), (49732,379), (7524,506), (23485,451), (31446,395), (7502,322), (7460,266), (25619,512)] (by decide +kernel)
private theorem r49734 : OptReplay.Span certDb 49734 49735 :=
  OptReplay.advanceRup certDb 49734 [(85,485), (26194,429), (7430,480), (7390,424), (2643,512)] (by decide +kernel)
private theorem r49735 : OptReplay.Span certDb 49735 49736 :=
  OptReplay.advanceRup certDb 49735 [(139,453), (43562,397), (7408,448), (49734,501), (23575,445), (27861,413), (7376,408), (2644,481), (7430,484), (26412,404), (37495,389), (27298,477), (2271,421), (48943,512)] (by decide +kernel)
private theorem r49736 : OptReplay.Span certDb 49736 49737 :=
  OptReplay.advanceRup certDb 49736 [(49733,504), (62,473), (34723,425), (7426,476), (7390,428), (40256,453), (46999,413), (7408,448), (7376,408), (1715,512)] (by decide +kernel)
private theorem r49737 : OptReplay.Span certDb 49737 49738 :=
  OptReplay.advanceRup certDb 49737 [(890,207), (46618,247), (5946,151), (1028,169), (853,241), (1033,129), (946,217), (49517,359), (766,255), (49488,191), (48939,175), (5930,223), (5942,199), (44934,238), (34884,143), (49524,209), (47108,225), (49487,153), (49542,144), (887,233), (36416,193), (7421,248), (39808,177), (7410,200), (49544,377), (41271,310), (49545,296), (44852,185), (49546,303), (49547,321), (7409,326), (33942,375), (34707,287), (631,343), (681,295), (44966,319), (7405,312), (7439,368), (39996,345), (7427,350), (32420,271), (49646,63), (49674,149), (1234,22), (40326,119), (1264,244), (1255,94), (41374,39), (46560,15), (1246,188), (38692,335), (41270,328), (34719,273), (41336,353), (21890,281), (738,265), (49703,180), (830,229), (5404,253), (837,165), (5650,237), (5699,197), (48965,141), (49712,469), (7419,464), (49724,492), (49735,461), (49736,512)] (by decide +kernel)
private theorem r49738 : OptReplay.Span certDb 49738 49739 :=
  OptReplay.advanceRup certDb 49738 [(1033,129), (36416,193), (853,241), (946,217), (7421,248), (887,233), (39808,177), (1028,169), (44852,185), (47108,225), (7419,464), (49693,493), (7434,488), (49715,453), (7408,448), (1651,505), (2432,393), (2063,497), (43646,433), (19346,425), (7400,436), (7390,428), (14062,444), (321,512)] (by decide +kernel)
private theorem r49739 : OptReplay.Span certDb 49739 49740 :=
  OptReplay.advanceRup certDb 49739 [(41778,405), (278,385), (2063,497), (25636,473), (19346,425), (7426,476), (7390,428), (19930,512)] (by decide +kernel)
private theorem r49740 : OptReplay.Span certDb 49740 49741 :=
  OptReplay.advanceRup certDb 49740 [(49739,449), (7408,452), (36330,477), (49713,473), (7426,512)] (by decide +kernel)
private theorem r49741 : OptReplay.Span certDb 49741 49742 :=
  OptReplay.advanceRup certDb 49741 [(36330,477), (262,389), (17124,421), (2908,397), (48943,412), (34708,445), (2552,485), (7430,480), (27843,505), (33520,425), (14062,512)] (by decide +kernel)
private theorem r49742 : OptReplay.Span certDb 49742 49743 :=
  OptReplay.advanceRup certDb 49742 [(47528,509), (36330,477), (47524,437), (7426,472), (7400,432), (45741,384), (49741,429), (7390,424), (7563,444), (59,505), (36692,501), (14079,512)] (by decide +kernel)
private theorem r49743 : OptReplay.Span certDb 49743 49744 :=
  OptReplay.advanceRup certDb 49743 [(7426,472), (2424,425), (1646,505), (7390,428), (14079,500), (14062,444), (260,461), (1907,397), (27833,512)] (by decide +kernel)
private theorem r49744 : OptReplay.Span certDb 49744 49745 :=
  OptReplay.advanceRup certDb 49744 [(41778,405), (7434,488), (49740,465), (49742,453), (7408,448), (47513,481), (31773,417), (7430,484), (45717,389), (49743,476), (19930,429), (7390,424), (13993,392), (168,512)] (by decide +kernel)
private theorem r49745 : OptReplay.Span certDb 49745 49746 :=
  OptReplay.advanceRup certDb 49745 [(890,207), (46618,247), (5946,151), (1028,169), (853,241), (1033,129), (946,217), (49517,359), (766,255), (49488,191), (48939,175), (5930,223), (5942,199), (44934,238), (34884,143), (49524,209), (47108,225), (49487,153), (49542,144), (887,233), (36416,193), (7421,248), (39808,177), (7410,200), (49544,377), (41271,310), (49545,296), (44852,185), (49546,303), (49547,321), (7409,326), (33942,375), (34707,287), (631,343), (681,295), (44966,319), (7405,312), (7439,368), (39996,345), (7427,350), (32420,271), (49646,63), (49674,149), (1234,22), (40326,119), (1264,244), (1255,94), (46560,15), (1246,188), (41270,328), (49737,156), (792,253), (5669,229), (5652,237), (1006,181), (5701,165), (39208,197), (7413,204), (982,141), (49738,468), (41778,405), (49744,492), (47445,453), (7408,448), (49704,472), (49702,489), (49705,477), (49707,421), (40349,413), (23508,429), (39861,437), (41739,433), (7400,512)] (by decide +kernel)
private theorem r49746 : OptReplay.Span certDb 49746 49747 :=
  OptReplay.advanceRup certDb 49746 [(41778,405), (47445,453), (7408,448), (49701,488), (49704,472), (49702,512)] (by decide +kernel)
private theorem r49747 : OptReplay.Span certDb 49747 49748 :=
  OptReplay.advanceRup certDb 49747 [(49746,493), (7434,488), (49685,512)] (by decide +kernel)
private theorem r49748 : OptReplay.Span certDb 49748 49749 :=
  OptReplay.advanceRup certDb 49748 [(7434,488), (47537,385), (25636,473), (7426,476), (14047,444), (19786,428), (321,437), (2574,413), (7400,432), (7376,408), (32086,512)] (by decide +kernel)
private theorem r49749 : OptReplay.Span certDb 49749 49750 :=
  OptReplay.advanceRup certDb 49749 [(7434,488), (47513,481), (31773,417), (7430,484), (49748,452), (36567,461), (49051,509), (18944,437), (7400,432), (7562,428), (32086,409), (2568,445), (7376,412), (2540,477), (7426,472), (1646,505), (2424,425), (14062,512)] (by decide +kernel)
private theorem r49750 : OptReplay.Span certDb 49750 49751 :=
  OptReplay.advanceRup certDb 49750 [(1648,505), (22865,384), (23749,425), (2417,481), (14062,444), (7430,484), (1902,512)] (by decide +kernel)
private theorem r49751 : OptReplay.Span certDb 49751 49752 :=
  OptReplay.advanceRup certDb 49751 [(40786,389), (42901,500), (13995,400), (36060,405), (1648,505), (22898,409), (7376,412), (49750,433), (21379,306), (7400,436), (341,421), (1413,509), (37763,397), (321,445), (2569,485), (288,461), (45499,459), (22389,507), (1248,74), (7524,378), (27951,442), (49729,58), (28080,512)] (by decide +kernel)
private theorem r49752 : OptReplay.Span certDb 49752 49753 :=
  OptReplay.advanceRup certDb 49752 [(7434,488), (49711,508), (39859,412), (46979,512)] (by decide +kernel)
private theorem r49753 : OptReplay.Span certDb 49753 49754 :=
  OptReplay.advanceRup certDb 49753 [(7434,488), (835,181), (780,253), (49752,428), (40786,389), (49751,476), (13995,400), (221,445), (47487,437), (1648,505), (14062,424), (7400,432), (23749,512)] (by decide +kernel)
private theorem r49754 : OptReplay.Span certDb 49754 49755 :=
  OptReplay.advanceRup certDb 49754 [(835,181), (780,253), (39996,345), (1033,129), (36416,193), (853,241), (946,217), (7421,248), (887,233), (39808,177), (49487,153), (1028,169), (44852,185), (47108,225), (7434,488), (49724,465), (49749,449), (7408,452), (49753,473), (7426,476), (38501,389), (221,445), (49714,485), (13995,400), (46702,441), (7430,480), (2413,417), (7551,512)] (by decide +kernel)
private theorem r49755 : OptReplay.Span certDb 49755 49756 :=
  OptReplay.advanceRup certDb 49755 [(7408,452), (49552,500), (1879,389), (47535,437), (85,485), (13995,400), (7400,432), (7430,480), (22865,384), (2417,512)] (by decide +kernel)
private theorem r49756 : OptReplay.Span certDb 49756 49757 :=
  OptReplay.advanceRup certDb 49756 [(48452,413), (2266,437), (7376,408), (7400,432), (32086,512)] (by decide +kernel)
private theorem r49757 : OptReplay.Span certDb 49757 49758 :=
  OptReplay.advanceRup certDb 49757 [(49691,465), (49755,448), (47513,481), (7430,484), (85,501), (49552,453), (49756,405), (49702,473), (7533,388), (7426,476), (49589,512)] (by decide +kernel)
private theorem r49758 : OptReplay.Span certDb 49758 49759 :=
  OptReplay.advanceRup certDb 49758 [(44719,429), (85,501), (46698,444), (37493,512)] (by decide +kernel)
private theorem r49759 : OptReplay.Span certDb 49759 49760 :=
  OptReplay.advanceRup certDb 49759 [(7342,370), (1263,498), (48870,512)] (by decide +kernel)
private theorem r49760 : OptReplay.Span certDb 49760 49761 :=
  OptReplay.advanceRup certDb 49760 [(20104,461), (45711,421), (49759,114), (44096,75), (1248,458), (37701,123), (7324,330), (41782,315), (49363,427), (21322,82), (7315,58), (1242,42), (23629,512)] (by decide +kernel)
private theorem r49761 : OptReplay.Span certDb 49761 49762 :=
  OptReplay.advanceRup certDb 49761 [(42776,405), (44719,429), (40406,413), (35093,509), (7390,424), (7376,408), (49758,485), (7430,480), (60,505), (22420,433), (2632,473), (2660,441), (16702,444), (21379,306), (7400,436), (7426,476), (38521,11), (1880,501), (7278,266), (49760,379), (7524,506), (7345,122), (25619,323), (49144,371), (21868,467), (46094,491), (31660,59), (22751,331), (7342,114), (28614,75), (7324,512)] (by decide +kernel)
private theorem r49762 : OptReplay.Span certDb 49762 49763 :=
  OptReplay.advanceRup certDb 49762 [(36406,428), (25396,512)] (by decide +kernel)
private theorem r49763 : OptReplay.Span certDb 49763 49764 :=
  OptReplay.advanceRup certDb 49763 [(86,501), (49762,445), (48452,413), (7376,408), (35385,437), (41948,476), (27286,461), (7400,432), (49736,465), (45706,473), (45566,417), (14047,512)] (by decide +kernel)
private theorem r49764 : OptReplay.Span certDb 49764 49765 :=
  OptReplay.advanceRup certDb 49764 [(49763,429), (36408,508), (46690,437), (7400,432), (41739,512)] (by decide +kernel)
private theorem r49765 : OptReplay.Span certDb 49765 49766 :=
  OptReplay.advanceRup certDb 49765 [(7533,404), (49764,512)] (by decide +kernel)
private theorem r49766 : OptReplay.Span certDb 49766 49767 :=
  OptReplay.advanceRup certDb 49766 [(49765,452), (49552,500), (40256,477), (47535,437), (85,485), (7426,472), (7400,432), (7430,480), (1671,505), (22420,512)] (by decide +kernel)
private theorem r49767 : OptReplay.Span certDb 49767 49768 :=
  OptReplay.advanceRup certDb 49767 [(49757,489), (661,337), (46816,361), (49761,389), (49766,512)] (by decide +kernel)
private theorem r49768 : OptReplay.Span certDb 49768 49769 :=
  OptReplay.advanceRup certDb 49768 [(85,485), (49732,307), (49092,451), (7502,322), (37735,259), (28708,267), (7460,394), (43317,339), (46595,403), (14087,512)] (by decide +kernel)
private theorem r49769 : OptReplay.Span certDb 49769 49770 :=
  OptReplay.advanceRup certDb 49769 [(890,207), (46618,247), (5946,151), (1028,169), (853,241), (1033,129), (946,217), (49517,359), (766,255), (49488,191), (48939,175), (5930,223), (5942,199), (44934,238), (34884,143), (49524,209), (47108,225), (49487,153), (49542,144), (887,233), (36416,193), (7421,248), (39808,177), (7410,200), (49544,377), (41271,310), (49545,296), (44852,185), (49546,303), (49547,321), (7409,326), (33942,375), (34707,287), (631,343), (681,295), (44966,319), (7405,312), (7439,368), (39996,345), (7427,350), (32420,271), (49646,63), (49674,149), (1234,22), (40326,119), (1264,244), (1255,94), (41374,39), (46560,15), (1246,188), (38708,383), (38692,335), (41270,328), (34719,273), (41336,353), (21890,281), (661,337), (46816,361), (738,265), (737,289), (49745,212), (780,253), (835,181), (47538,197), (5643,237), (5690,157), (5689,165), (36033,79), (1249,204), (49675,127), (5660,229), (39860,141), (49747,469), (49754,492), (49757,489), (49767,449), (7408,452), (143,405), (49552,500), (1879,389), (139,461), (40256,477), (47535,437), (142,445), (85,485), (41935,412), (13995,400), (49736,465), (7426,472), (7400,432), (7430,480), (23194,385), (34935,393), (47444,457), (40719,505), (23350,417), (346,409), (49768,379), (7524,506), (25213,266), (7345,122), (21868,467), (22389,458), (22399,402), (38362,427), (45587,443), (40604,499), (32580,491), (1245,58), (49731,512)] (by decide +kernel)
private theorem r49770 : OptReplay.Span certDb 49770 49771 :=
  OptReplay.advanceRup certDb 49770 [(36033,79), (37320,87), (49675,127), (33967,512)] (by decide +kernel)
private theorem r49771 : OptReplay.Span certDb 49771 49772 :=
  OptReplay.advanceRup certDb 49771 [(5946,151), (1028,169), (853,241), (1033,129), (946,217), (49517,359), (890,207), (766,255), (46618,247), (49488,191), (48939,175), (5930,223), (5942,199), (44934,238), (34884,143), (49524,209), (47108,225), (49487,153), (49542,144), (887,233), (36416,193), (7421,248), (39808,177), (7410,200), (49544,377), (41271,310), (49545,296), (44852,185), (49546,303), (49547,321), (7409,326), (33942,375), (34707,287), (631,343), (681,295), (44966,319), (7405,312), (7439,368), (39996,345), (7427,350), (32420,271), (49646,63), (49674,149), (1234,22), (1255,94), (46560,15), (1246,188), (40326,119), (49480,7), (41374,39), (1264,244), (7271,46), (49769,172), (791,253), (1004,181), (5688,213), (49770,156), (6172,205), (1249,78), (35813,87), (24024,127), (33782,512)] (by decide +kernel)
private theorem r49772 : OptReplay.Span certDb 49772 49773 :=
  OptReplay.advanceRup certDb 49772 [(47535,453), (46690,509), (35385,429), (7533,404), (36408,512)] (by decide +kernel)
private theorem r49773 : OptReplay.Span certDb 49773 49774 :=
  OptReplay.advanceRup certDb 49773 [(7346,384), (66,505), (49772,437), (7400,432), (49430,488), (2972,409), (31809,417), (33988,393), (47514,481), (13993,428), (7430,484), (24,509), (2269,413), (16636,512)] (by decide +kernel)
private theorem r49774 : OptReplay.Span certDb 49774 49775 :=
  OptReplay.advanceRup certDb 49774 [(49773,388), (42776,405), (44719,429), (40406,413), (49758,485), (7430,480), (49590,385), (14006,504), (24844,433), (1675,457), (14052,512)] (by decide +kernel)
private theorem r49775 : OptReplay.Span certDb 49775 49776 :=
  OptReplay.advanceRup certDb 49775 [(49774,448), (278,385), (7346,388), (42776,405), (40406,413), (49758,485), (14006,504), (7430,480), (34987,512)] (by decide +kernel)
private theorem r49776 : OptReplay.Span certDb 49776 49777 :=
  OptReplay.advanceRup certDb 49776 [(41729,444), (7430,484), (46219,477), (183,453), (7426,472), (14067,456), (31148,512)] (by decide +kernel)
private theorem r49777 : OptReplay.Span certDb 49777 49778 :=
  OptReplay.advanceRup certDb 49777 [(887,233), (7434,488), (7419,464), (1033,129), (36416,193), (49487,153), (47108,225), (946,217), (41729,444), (46228,413), (49776,480), (47514,385), (49398,433), (27843,505), (27885,457), (48349,397), (14006,484), (48346,508), (43613,512)] (by decide +kernel)
private theorem r49778 : OptReplay.Span certDb 49778 49779 :=
  OptReplay.advanceRup certDb 49778 [(7524,506), (23485,451), (22389,458), (31446,395), (18490,411), (7502,322), (27373,115), (7460,266), (7476,282), (25619,307), (7342,370), (25076,275), (31718,314), (4052,512)] (by decide +kernel)
private theorem r49779 : OptReplay.Span certDb 49779 49780 :=
  OptReplay.advanceRup certDb 49779 [(35766,322), (3481,331), (412,355), (29138,306), (23703,283), (38552,474), (7336,98), (7291,26), (26564,512)] (by decide +kernel)
private theorem r49780 : OptReplay.Span certDb 49780 49781 :=
  OptReplay.advanceRup certDb 49780 [(24895,443), (27373,459), (31304,58), (38611,83), (1248,74), (1251,466), (38504,419), (45655,410), (27421,512)] (by decide +kernel)
private theorem r49781 : OptReplay.Span certDb 49781 49782 :=
  OptReplay.advanceRup certDb 49781 [(1033,129), (36416,193), (853,241), (946,217), (7421,248), (887,233), (39808,177), (49487,153), (47108,225), (1028,169), (7419,464), (49775,493), (7434,488), (49777,389), (7346,384), (278,449), (66,505), (47514,481), (2434,441), (34461,497), (33988,393), (7430,484), (24286,457), (14067,452), (36567,461), (49051,509), (18944,437), (7400,432), (7562,428), (2972,409), (2568,445), (16636,412), (2571,405), (34779,500), (49778,378), (49780,115), (7342,370), (412,355), (49779,267), (7336,98), (7278,10), (7460,394), (48719,19), (46595,403), (1233,512)] (by decide +kernel)
private theorem r49782 : OptReplay.Span certDb 49782 49783 :=
  OptReplay.advanceRup certDb 49782 [(45717,389), (7346,384), (278,449), (66,505), (47514,481), (34461,497), (24286,457), (14067,452), (47528,509), (36330,477), (47524,437), (2552,413), (7426,472), (7400,432), (16636,408), (2814,512)] (by decide +kernel)
private theorem r49783 : OptReplay.Span certDb 49783 49784 :=
  OptReplay.advanceRup certDb 49783 [(49782,485), (7430,480), (47514,385), (2395,473), (7346,388), (7426,476), (41729,444), (2735,512)] (by decide +kernel)
private theorem r49784 : OptReplay.Span certDb 49784 49785 :=
  OptReplay.advanceRup certDb 49784 [(7434,488), (7430,480), (27843,505), (7346,388), (14006,412), (41729,444), (46228,512)] (by decide +kernel)
private theorem r49785 : OptReplay.Span certDb 49785 49786 :=
  OptReplay.advanceRup certDb 49785 [(412,355), (414,339), (7336,98), (7328,82), (45725,35), (45727,18), (13967,306), (28713,10), (44216,512)] (by decide +kernel)
private theorem r49786 : OptReplay.Span certDb 49786 49787 :=
  OptReplay.advanceRup certDb 49786 [(7342,370), (49785,379), (7524,506), (25213,266), (25619,307), (23566,347), (21868,467), (488,275), (4052,315), (49679,291), (7510,338), (32068,512)] (by decide +kernel)
private theorem r49787 : OptReplay.Span certDb 49787 49788 :=
  OptReplay.advanceRup certDb 49787 [(41778,405), (661,337), (738,265), (45723,451), (46235,397), (41729,444), (26100,509), (7502,322), (7542,500), (2735,477), (31978,460), (49786,114), (22634,474), (24895,443), (22665,107), (27373,459), (21311,83), (41942,395), (48758,427), (1260,490), (22389,507), (7328,338), (7460,266), (25190,483), (49296,371), (38303,291), (39863,512)] (by decide +kernel)
private theorem r49788 : OptReplay.Span certDb 49788 49789 :=
  OptReplay.advanceRup certDb 49788 [(1260,490), (22634,474), (24895,443), (27373,459), (38485,83), (37249,499), (21708,403), (2336,483), (1245,58), (41994,75), (1248,512)] (by decide +kernel)
private theorem r49789 : OptReplay.Span certDb 49789 49790 :=
  OptReplay.advanceRup certDb 49789 [(7328,338), (23137,298), (44207,512)] (by decide +kernel)
private theorem r49790 : OptReplay.Span certDb 49790 49791 :=
  OptReplay.advanceRup certDb 49790 [(7434,488), (41778,405), (39996,345), (738,265), (7430,480), (47513,449), (27843,505), (27885,457), (49784,384), (33520,425), (204,409), (48338,441), (34600,393), (48799,417), (24151,497), (7558,432), (34657,472), (49787,389), (49606,428), (260,461), (46616,477), (17124,421), (7568,452), (14079,500), (47528,509), (47524,437), (24642,445), (2908,397), (28644,107), (1260,490), (28636,90), (18482,451), (49677,35), (7502,322), (1239,418), (49678,98), (28426,427), (48414,3), (49788,115), (7342,370), (49789,82), (37905,75), (35791,123), (43107,51), (1248,458), (28727,443), (8892,466), (19967,403), (1245,58), (1233,18), (42029,512)] (by decide +kernel)
private theorem r49791 : OptReplay.Span certDb 49791 49792 :=
  OptReplay.advanceRup certDb 49791 [(45717,389), (41778,405), (21,509), (43652,413), (36866,512)] (by decide +kernel)
private theorem r49792 : OptReplay.Span certDb 49792 49793 :=
  OptReplay.advanceRup certDb 49792 [(41778,405), (26412,461), (49791,501), (7542,396), (14079,476), (49598,453), (40152,512)] (by decide +kernel)
private theorem r49793 : OptReplay.Span certDb 49793 49794 :=
  OptReplay.advanceRup certDb 49793 [(45717,389), (7346,384), (41778,405), (19930,429), (27,509), (36330,453), (17098,437), (22433,413), (49606,481), (14067,456), (7400,432), (16636,408), (296,512)] (by decide +kernel)
private theorem r49794 : OptReplay.Span certDb 49794 49795 :=
  OptReplay.advanceRup certDb 49794 [(45717,389), (7346,384), (49792,444), (49793,477), (14079,500), (21,509), (36692,453), (47492,429), (43652,413), (49606,481), (16636,408), (14067,456), (36637,512)] (by decide +kernel)
private theorem r49795 : OptReplay.Span certDb 49795 49796 :=
  OptReplay.advanceRup certDb 49795 [(41778,405), (7434,488), (49783,465), (49790,484), (45717,389), (7346,384), (49794,504), (41573,472), (1647,417), (27843,481), (34995,457), (39214,428), (14067,452), (46616,477), (23510,509), (2552,413), (2568,445), (36866,512)] (by decide +kernel)
private theorem r49796 : OptReplay.Span certDb 49796 49797 :=
  OptReplay.advanceRup certDb 49796 [(7346,384), (35702,401), (23596,417), (39214,512)] (by decide +kernel)
private theorem r49797 : OptReplay.Span certDb 49797 49798 :=
  OptReplay.advanceRup certDb 49797 [(41778,405), (85,501), (28557,477), (45717,389), (36796,429), (7426,472), (7346,384), (49796,505), (14079,464), (31148,457), (2628,481), (2820,417), (278,449), (7566,488), (13993,392), (2421,512)] (by decide +kernel)
private theorem r49798 : OptReplay.Span certDb 49798 49799 :=
  OptReplay.advanceRup certDb 49798 [(7346,384), (200,449), (2628,465), (46222,441), (14079,500), (19056,497), (87,397), (93,437), (24325,420), (7400,432), (1885,429), (36524,488), (49606,512)] (by decide +kernel)
private theorem r49799 : OptReplay.Span certDb 49799 49800 :=
  OptReplay.advanceRup certDb 49799 [(49797,485), (7430,480), (7421,248), (7426,472), (49798,388), (49612,501), (41698,512)] (by decide +kernel)
private theorem r49800 : OptReplay.Span certDb 49800 49801 :=
  OptReplay.advanceRup certDb 49800 [(40406,413), (26022,75), (42121,99), (1101,19), (23629,59), (42666,66), (1248,458), (42518,34), (42335,512)] (by decide +kernel)
private theorem r49801 : OptReplay.Span certDb 49801 49802 :=
  OptReplay.advanceRup certDb 49801 [(27224,501), (26429,461), (27,509), (24597,445), (40189,397), (41778,405), (19930,429), (46560,15), (45711,421), (45723,451), (49577,436), (40406,413), (7502,322), (40594,427), (1242,42), (22347,11), (7278,266), (43701,114), (43700,123), (49800,83), (7328,338), (49789,371), (645,331), (38303,291), (24630,283), (7478,418), (39863,482), (7476,410), (38552,474), (2598,512)] (by decide +kernel)
private theorem r49802 : OptReplay.Span certDb 49802 49803 :=
  OptReplay.advanceRup certDb 49802 [(49797,485), (7430,480), (47445,453), (41778,405), (49799,476), (19930,429), (27,509), (24597,445), (46700,384), (204,409), (48799,417), (200,449), (14047,472), (46222,441), (19090,457), (19056,497), (49801,389), (49606,489), (13993,392), (7559,424), (358,512)] (by decide +kernel)
private theorem r49803 : OptReplay.Span certDb 49803 49804 :=
  OptReplay.advanceRup certDb 49803 [(46560,15), (649,259), (44207,299), (24630,283), (13942,34), (45725,99), (31447,19), (1220,3), (16545,378), (41373,512)] (by decide +kernel)
private theorem r49804 : OptReplay.Span certDb 49804 49805 :=
  OptReplay.advanceRup certDb 49804 [(1008,165), (1004,181), (873,237), (791,253), (1255,94), (46560,15), (853,241), (7439,368), (39996,345), (1028,169), (41270,328), (21890,281), (738,265), (737,289), (1033,129), (36416,193), (946,217), (7421,248), (887,233), (39808,177), (49487,153), (44852,185), (47108,225), (5988,229), (6127,213), (35014,133), (6172,205), (36355,111), (1249,78), (42107,141), (35813,87), (1148,31), (6988,55), (1147,71), (40102,119), (49401,7), (38662,38), (41368,47), (49781,468), (41778,405), (49795,492), (49797,485), (7430,480), (49802,504), (61,385), (7346,388), (45711,421), (45723,451), (46235,397), (49612,501), (26100,509), (49577,436), (44719,429), (40406,413), (41698,476), (23507,461), (49571,445), (40594,427), (1242,42), (22347,11), (43701,114), (43700,123), (49800,83), (7328,338), (49803,323), (7502,448), (49704,472), (23599,392), (2633,512)] (by decide +kernel)
private theorem r49805 : OptReplay.Span certDb 49805 49806 :=
  OptReplay.advanceRup certDb 49805 [(49771,103), (5946,151), (1028,169), (853,241), (1033,129), (946,217), (49517,359), (890,207), (766,255), (46618,247), (49488,191), (48939,175), (5930,223), (5942,199), (44934,238), (34884,143), (49524,209), (47108,225), (49487,153), (49542,144), (887,233), (36416,193), (7421,248), (39808,177), (7410,200), (49544,377), (41271,310), (49545,296), (44852,185), (49546,303), (49547,321), (7409,326), (33942,375), (34707,287), (631,343), (681,295), (44966,319), (7405,312), (7439,368), (39996,345), (7427,350), (32420,271), (49646,63), (49674,149), (1234,22), (1255,94), (1246,188), (38708,383), (38692,335), (791,253), (1004,181), (49804,157), (36033,79), (35810,39), (1249,204), (19061,127), (959,213), (34156,86), (20164,31), (25385,46), (40777,512)] (by decide +kernel)
private theorem r49806 : OptReplay.Span certDb 49806 49807 :=
  OptReplay.advanceRup certDb 49806 [(49646,63), (5942,199), (1033,129), (890,207), (766,255), (46618,247), (49488,191), (48939,175), (5946,151), (5930,223), (44934,238), (34884,143), (49517,359), (49524,209), (49542,144), (36416,193), (853,241), (946,217), (7421,248), (1028,169), (44852,185), (49487,153), (887,233), (39808,177), (47108,225), (7410,200), (41271,310), (49544,377), (49546,303), (49547,321), (7409,326), (49545,296), (33942,375), (7439,368), (39996,345), (7427,350), (32420,271), (44966,319), (7405,312), (681,295), (631,343), (34707,287), (1255,94), (49674,149), (1234,22), (49771,103), (49805,173), (1243,46), (37878,39), (24876,118), (22088,7), (19061,127), (1079,111), (40102,79), (7273,30), (7321,70), (6998,512)] (by decide +kernel)
private theorem r49807 : OptReplay.Span certDb 49807 49808 :=
  OptReplay.advanceRup certDb 49807 [(1249,204), (6062,149), (1234,22), (41485,119), (35810,39), (24876,512)] (by decide +kernel)
private theorem r49808 : OptReplay.Span certDb 49808 49809 :=
  OptReplay.advanceRup certDb 49808 [(1246,188), (49807,78), (1169,87), (1148,95), (1109,111), (7160,23), (20454,7), (37968,118), (1234,148), (7272,70), (44615,512)] (by decide +kernel)
private theorem r49809 : OptReplay.Span certDb 49809 49810 :=
  OptReplay.advanceRup certDb 49809 [(49488,191), (1246,188), (931,197), (933,165), (787,253), (5930,223), (5946,151), (44934,238), (48939,175), (890,207), (46618,247), (49808,47), (1243,172), (33228,245), (49548,213), (873,237), (1004,181), (6061,205), (36563,228), (1264,118), (1249,78), (39812,148), (41485,23), (37002,87), (36983,39), (33494,70), (44615,512)] (by decide +kernel)
private theorem r49810 : OptReplay.Span certDb 49810 49811 :=
  OptReplay.advanceRup certDb 49810 [(49488,191), (1246,188), (44934,238), (48939,175), (890,207), (46618,247), (1243,172), (33228,245), (6061,205), (1264,118), (1249,78), (44883,512)] (by decide +kernel)
private theorem r49811 : OptReplay.Span certDb 49811 49812 :=
  OptReplay.advanceRup certDb 49811 [(49488,191), (1246,188), (5946,151), (890,207), (49809,31), (49810,46), (49807,78), (1185,55), (49464,39), (44883,119), (7299,512)] (by decide +kernel)
private theorem r49812 : OptReplay.Span certDb 49812 49813 :=
  OptReplay.advanceRup certDb 49812 [(49811,102), (34845,39), (49488,191), (1246,188), (787,253), (5930,223), (5946,151), (890,207), (46618,247), (1169,87), (35879,31), (1185,55), (44883,119), (20166,127), (49190,229), (1264,244), (33281,205), (34156,212), (47550,512)] (by decide +kernel)
private theorem r49813 : OptReplay.Span certDb 49813 49814 :=
  OptReplay.advanceRup certDb 49813 [(49811,102), (49488,191), (1246,188), (934,157), (787,253), (5946,151), (44934,238), (890,207), (46618,247), (34845,39), (49812,79), (1249,204), (926,213), (6062,149), (6060,181), (1234,22), (41485,119), (47548,15), (38292,94), (49770,512)] (by decide +kernel)
private theorem r49814 : OptReplay.Span certDb 49814 49815 :=
  OptReplay.advanceRup certDb 49814 [(48939,175), (49488,191), (890,207), (49646,63), (1246,188), (49806,220), (49811,102), (49813,47), (1243,172), (49810,30), (6061,205), (49163,79), (1249,512)] (by decide +kernel)
private theorem r49815 : OptReplay.Span certDb 49815 49816 :=
  OptReplay.advanceRup certDb 49815 [(766,255), (49488,191), (5942,199), (49517,359), (853,241), (946,217), (890,207), (46618,247), (48939,175), (5946,151), (5930,223), (44934,238), (34884,143), (49524,209), (7421,248), (1028,169), (44852,185), (49542,144), (1033,129), (36416,193), (887,233), (39808,177), (41271,310), (47108,225), (7410,200), (49544,377), (49546,303), (49487,153), (49547,321), (7409,326), (49814,278), (682,512)] (by decide +kernel)
private theorem r49816 : OptReplay.Span certDb 49816 49817 :=
  OptReplay.advanceRup certDb 49816 [(49517,359), (946,217), (1033,129), (853,241), (1028,169), (44934,238), (34884,143), (5942,199), (5930,223), (5946,151), (48939,175), (49488,191), (890,207), (46618,247), (766,255), (49524,209), (7421,248), (47108,225), (44852,185), (49487,153), (49542,144), (887,233), (36416,193), (39808,177), (7410,200), (41271,310), (49544,377), (49545,296), (49546,303), (49815,257), (41282,286), (47497,343), (44947,327), (25388,279), (3845,375), (38458,319), (41270,328), (7409,320), (7439,368), (49223,512)] (by decide +kernel)
private theorem r49817 : OptReplay.Span certDb 49817 49818 :=
  OptReplay.advanceRup certDb 49817 [(1033,129), (41299,256), (946,217), (26490,273), (34562,313), (28468,345), (7370,144), (7427,350), (887,233), (36416,193), (43934,248), (49183,177), (5556,185), (41271,310), (7405,318), (21315,366), (45731,512)] (by decide +kernel)
private theorem r49818 : OptReplay.Span certDb 49818 49819 :=
  OptReplay.advanceRup certDb 49818 [(41299,256), (695,303), (42665,382), (42712,342), (20124,512)] (by decide +kernel)
private theorem r49819 : OptReplay.Span certDb 49819 49820 :=
  OptReplay.advanceRup certDb 49819 [(41299,256), (42712,342), (7391,296), (584,351), (4925,345), (7427,512)] (by decide +kernel)
private theorem r49820 : OptReplay.Span certDb 49820 49821 :=
  OptReplay.advanceRup certDb 49820 [(7409,326), (1033,129), (41299,256), (946,217), (1028,169), (47422,209), (47468,233), (44852,185), (49818,319), (7405,312), (49819,302), (632,343), (13996,272), (5283,297), (14065,366), (512,271), (41727,512)] (by decide +kernel)
private theorem r49821 : OptReplay.Span certDb 49821 49822 :=
  OptReplay.advanceRup certDb 49821 [(946,217), (887,233), (43934,512)] (by decide +kernel)
private theorem r49822 : OptReplay.Span certDb 49822 49823 :=
  OptReplay.advanceRup certDb 49822 [(753,281), (49821,145), (946,217), (853,241), (45692,201), (41598,368), (7410,224), (4130,345), (48941,153), (7427,350), (7462,328), (38692,335), (33723,287), (36491,512)] (by decide +kernel)
private theorem r49823 : OptReplay.Span certDb 49823 49824 :=
  OptReplay.advanceRup certDb 49823 [(4927,345), (5283,297), (7427,350), (7391,302), (25941,512)] (by decide +kernel)
private theorem r49824 : OptReplay.Span certDb 49824 49825 :=
  OptReplay.advanceRup certDb 49824 [(49817,321), (1033,129), (41299,256), (946,217), (853,241), (1028,169), (41271,310), (49522,193), (41338,377), (7409,326), (49820,249), (7421,208), (7443,382), (49821,145), (43813,265), (7370,272), (40834,289), (41919,361), (49822,232), (881,201), (47525,225), (7350,152), (45928,185), (48951,353), (49823,313), (7503,328), (7479,368), (34714,297), (7490,512)] (by decide +kernel)
private theorem r49825 : OptReplay.Span certDb 49825 49826 :=
  OptReplay.advanceRup certDb 49825 [(24653,265), (49823,313), (34306,369), (7405,318), (7439,374), (45007,512)] (by decide +kernel)
private theorem r49826 : OptReplay.Span certDb 49826 49827 :=
  OptReplay.advanceRup certDb 49826 [(662,337), (4927,345), (5283,297), (7427,350), (7391,302), (4751,343), (586,335), (4783,311), (41277,512)] (by decide +kernel)
private theorem r49827 : OptReplay.Span certDb 49827 49828 :=
  OptReplay.advanceRup certDb 49827 [(1033,129), (41299,256), (946,217), (853,241), (1028,169), (49824,176), (47529,209), (49183,192), (1011,185), (38555,233), (6184,201), (36416,145), (7370,272), (24653,265), (49825,383), (7459,286), (49826,313), (34306,369), (7405,318), (7439,374), (14026,366), (3760,512)] (by decide +kernel)
private theorem r49828 : OptReplay.Span certDb 49828 49829 :=
  OptReplay.advanceRup certDb 49828 [(7459,286), (44128,351), (720,311), (34772,319), (7427,344), (41271,176), (4927,313), (1011,185), (7405,512)] (by decide +kernel)
private theorem r49829 : OptReplay.Span certDb 49829 49830 :=
  OptReplay.advanceRup certDb 49829 [(1033,129), (41299,256), (946,217), (853,241), (1028,169), (26490,321), (49828,382), (49823,313), (34306,369), (7439,374), (27624,311), (24881,343), (3229,303), (41271,176), (42712,208), (47529,512)] (by decide +kernel)
private theorem r49830 : OptReplay.Span certDb 49830 49831 :=
  OptReplay.advanceRup certDb 49830 [(1033,129), (41299,256), (853,241), (1028,169), (47529,209), (1011,185), (7405,318), (43478,375), (34972,303), (20124,343), (7439,368), (41270,328), (36496,512)] (by decide +kernel)
private theorem r49831 : OptReplay.Span certDb 49831 49832 :=
  OptReplay.advanceRup certDb 49831 [(1033,129), (41299,256), (946,217), (853,241), (1028,169), (7471,280), (49830,177), (41271,310), (27624,375), (3294,351), (3337,303), (7439,368), (7427,344), (7391,296), (4091,361), (45740,512)] (by decide +kernel)
private theorem r49832 : OptReplay.Span certDb 49832 49833 :=
  OptReplay.advanceRup certDb 49832 [(27624,375), (3294,351), (3337,303), (7439,368), (7427,344), (7391,296), (39996,512)] (by decide +kernel)
private theorem r49833 : OptReplay.Span certDb 49833 49834 :=
  OptReplay.advanceRup certDb 49833 [(49829,273), (1033,129), (41299,256), (946,217), (853,241), (1028,169), (49831,312), (34562,321), (49832,311), (41271,176), (47529,209), (49183,192), (911,225), (6201,153), (13996,342), (6184,201), (36416,145), (47604,327), (37787,334), (384,351), (20124,319), (7487,294), (7427,344), (48547,512)] (by decide +kernel)
private theorem r49834 : OptReplay.Span certDb 49834 49835 :=
  OptReplay.advanceRup certDb 49834 [(946,217), (1033,129), (1028,169), (44934,238), (34884,143), (5942,199), (5930,223), (5946,151), (48939,175), (49488,191), (890,207), (46618,247), (766,255), (49517,359), (49816,263), (41299,256), (49827,278), (49829,273), (49833,383), (7459,286), (44128,351), (720,311), (34772,319), (7427,344), (41271,176), (32449,377), (28468,321), (30931,297), (47529,209), (1011,185), (38555,233), (7391,302), (14065,366), (4254,512)] (by decide +kernel)
private theorem r49835 : OptReplay.Span certDb 49835 49836 :=
  OptReplay.advanceRup certDb 49835 [(1249,204), (930,141), (869,237), (6061,189), (5674,245), (7365,148), (1246,62), (1264,118), (49642,87), (31853,15), (48276,22), (41797,512)] (by decide +kernel)
private theorem r49836 : OptReplay.Span certDb 49836 49837 :=
  OptReplay.advanceRup certDb 49836 [(49488,191), (5942,199), (48939,175), (44242,166), (5946,151), (890,207), (46618,247), (1243,172), (49835,78), (1129,55), (49163,31), (1106,111), (1128,71), (49810,62), (6856,95), (48886,39), (42059,23), (1234,148), (44232,245), (1264,118), (49642,87), (1046,127), (29161,15), (34118,512)] (by decide +kernel)
private theorem r49837 : OptReplay.Span certDb 49837 49838 :=
  OptReplay.advanceRup certDb 49837 [(44270,111), (1057,127), (44795,23), (23484,118), (48742,512)] (by decide +kernel)
private theorem r49838 : OptReplay.Span certDb 49838 49839 :=
  OptReplay.advanceRup certDb 49838 [(48939,175), (49488,191), (890,207), (46618,247), (49836,46), (34845,39), (49813,62), (34982,71), (44270,111), (6897,7), (23558,31), (49837,79), (1249,204), (44246,118), (48549,237), (37031,86), (36757,512)] (by decide +kernel)
private theorem r49839 : OptReplay.Span certDb 49839 49840 :=
  OptReplay.advanceRup certDb 49839 [(788,157), (44743,181), (47531,512)] (by decide +kernel)
private theorem r49840 : OptReplay.Span certDb 49840 49841 :=
  OptReplay.advanceRup certDb 49840 [(7562,460), (17093,512)] (by decide +kernel)
private theorem r49841 : OptReplay.Span certDb 49841 49842 :=
  OptReplay.advanceRup certDb 49841 [(5930,223), (1255,94), (5946,151), (48939,175), (49488,191), (890,207), (46618,247), (26696,71), (37117,87), (49645,23), (1234,148), (7272,6), (49644,245), (1264,118), (45994,173), (6531,47), (1243,512)] (by decide +kernel)
private theorem r49842 : OptReplay.Span certDb 49842 49843 :=
  OptReplay.advanceRup certDb 49842 [(46690,509), (35385,429), (36408,405), (45804,397), (28557,477), (45717,389), (184,421), (31181,413), (48943,512)] (by decide +kernel)
private theorem r49843 : OptReplay.Span certDb 49843 49844 :=
  OptReplay.advanceRup certDb 49843 [(40102,79), (40326,103), (37872,7), (1047,127), (1079,111), (7273,30), (7321,70), (6998,512)] (by decide +kernel)
private theorem r49844 : OptReplay.Span certDb 49844 49845 :=
  OptReplay.advanceRup certDb 49844 [(24611,87), (6998,31), (46555,55), (33282,181), (35264,157), (8886,512)] (by decide +kernel)
private theorem r49845 : OptReplay.Span certDb 49845 49846 :=
  OptReplay.advanceRup certDb 49845 [(45614,241), (49522,161), (7382,512)] (by decide +kernel)
private theorem r49846 : OptReplay.Span certDb 49846 49847 :=
  OptReplay.advanceRup certDb 49846 [(497,369), (49417,353), (7522,498), (7518,482), (102,512)] (by decide +kernel)
private theorem r49847 : OptReplay.Span certDb 49847 49848 :=
  OptReplay.advanceRup certDb 49847 [(715,281), (39202,369), (4696,345), (39862,512)] (by decide +kernel)
private theorem r49848 : OptReplay.Span certDb 49848 49849 :=
  OptReplay.advanceRup certDb 49848 [(41778,469), (143,453), (48452,413), (42776,389), (86,501), (36550,476), (36408,428), (27298,461), (49772,437), (38047,512)] (by decide +kernel)
private theorem r49849 : OptReplay.Span certDb 49849 49850 :=
  OptReplay.advanceRup certDb 49849 [(7339,110), (37699,103), (44452,7), (7336,358), (7267,262), (23553,311), (383,383), (7312,54), (7345,126), (34330,30), (37698,512)] (by decide +kernel)
private theorem r49850 : OptReplay.Span certDb 49850 49851 :=
  OptReplay.advanceRup certDb 49850 [(37699,103), (44452,7), (7336,358), (7267,262), (383,383), (4186,319), (7345,126), (7315,62), (1050,512)] (by decide +kernel)
private theorem r49851 : OptReplay.Span certDb 49851 49852 :=
  OptReplay.advanceRup certDb 49851 [(45373,361), (40822,321), (17288,256), (35212,353), (7503,512)] (by decide +kernel)
private theorem r49852 : OptReplay.Span certDb 49852 49853 :=
  OptReplay.advanceRup certDb 49852 [(857,239), (888,231), (1261,236), (1258,228), (19053,512)] (by decide +kernel)
private theorem r49853 : OptReplay.Span certDb 49853 49854 :=
  OptReplay.advanceRup certDb 49853 [(42900,63), (42978,512)] (by decide +kernel)
private theorem r49854 : OptReplay.Span certDb 49854 49855 :=
  OptReplay.advanceRup certDb 49854 [(918,159), (5932,231), (41279,254), (49853,512)] (by decide +kernel)
private theorem r49855 : OptReplay.Span certDb 49855 49856 :=
  OptReplay.advanceRup certDb 49855 [(40510,255), (6101,215), (40422,512)] (by decide +kernel)
private theorem r49856 : OptReplay.Span certDb 49856 49857 :=
  OptReplay.advanceRup certDb 49856 [(46171,22), (46159,512)] (by decide +kernel)
private theorem r49857 : OptReplay.Span certDb 49857 49858 :=
  OptReplay.advanceRup certDb 49857 [(45001,255), (950,175), (7399,238), (40725,247), (915,223), (49400,7), (48484,512)] (by decide +kernel)
private theorem r49858 : OptReplay.Span certDb 49858 49859 :=
  OptReplay.advanceRup certDb 49858 [(5939,231), (1258,228), (830,181), (778,253), (6101,191), (45814,151), (49857,78), (36033,156), (5669,189), (5663,213), (45677,512)] (by decide +kernel)
private theorem r49859 : OptReplay.Span certDb 49859 49860 :=
  OptReplay.advanceRup certDb 49859 [(5939,231), (1258,228), (6101,191), (40725,247), (915,223), (778,253), (49858,95), (1255,220), (49230,148), (832,213), (5658,189), (43689,126), (1246,62), (19062,38), (1201,55), (39588,31), (49229,512)] (by decide +kernel)
private theorem r49860 : OptReplay.Span certDb 49860 49861 :=
  OptReplay.advanceRup certDb 49860 [(6101,191), (40725,247), (49859,245), (1264,118), (40102,79), (35810,39), (49857,95), (42064,512)] (by decide +kernel)
private theorem r49861 : OptReplay.Span certDb 49861 49862 :=
  OptReplay.advanceRup certDb 49861 [(1264,118), (1258,228), (787,189), (5453,181), (5432,165), (5429,205), (1246,62), (41272,54), (40351,30), (34111,512)] (by decide +kernel)
private theorem r49862 : OptReplay.Span certDb 49862 49863 :=
  OptReplay.advanceRup certDb 49862 [(43126,19), (47164,74), (35860,99), (35840,11), (49106,512)] (by decide +kernel)
private theorem r49863 : OptReplay.Span certDb 49863 49864 :=
  OptReplay.advanceRup certDb 49863 [(5659,229), (5682,181), (14037,512)] (by decide +kernel)
private theorem r49864 : OptReplay.Span certDb 49864 49865 :=
  OptReplay.advanceRup certDb 49864 [(751,267), (34781,379), (47018,275), (7278,270), (7345,382), (7286,278), (49385,512)] (by decide +kernel)
private theorem r49865 : OptReplay.Span certDb 49865 49866 :=
  OptReplay.advanceRup certDb 49865 [(44485,87), (47530,512)] (by decide +kernel)
private theorem r49866 : OptReplay.Span certDb 49866 49867 :=
  OptReplay.advanceRup certDb 49866 [(1027,141), (47770,237), (7365,512)] (by decide +kernel)
private theorem r49867 : OptReplay.Span certDb 49867 49868 :=
  OptReplay.advanceRup certDb 49867 [(47058,149), (49866,173), (785,253), (866,237), (33956,221), (7397,188), (7365,140), (7424,212), (8645,512)] (by decide +kernel)
private theorem r49868 : OptReplay.Span certDb 49868 49869 :=
  OptReplay.advanceRup certDb 49868 [(47012,213), (45963,237), (45962,512)] (by decide +kernel)
private theorem r49869 : OptReplay.Span certDb 49869 49870 :=
  OptReplay.advanceRup certDb 49869 [(897,205), (5438,253), (45660,181), (36353,512)] (by decide +kernel)
private theorem r49870 : OptReplay.Span certDb 49870 49871 :=
  OptReplay.advanceRup certDb 49870 [(808,249), (24358,509), (142,453), (42706,512)] (by decide +kernel)
private theorem r49871 : OptReplay.Span certDb 49871 49872 :=
  OptReplay.advanceRup certDb 49871 [(44839,150), (44847,512)] (by decide +kernel)
private theorem r49872 : OptReplay.Span certDb 49872 49873 :=
  OptReplay.advanceRup certDb 49872 [(40509,255), (45965,247), (40418,175), (45690,223), (36486,239), (33090,159), (36809,512)] (by decide +kernel)
private theorem r49873 : OptReplay.Span certDb 49873 49874 :=
  OptReplay.advanceRup certDb 49873 [(1264,118), (41280,150), (1237,30), (45814,215), (40422,254), (47450,95), (1255,222), (42061,239), (21617,110), (42978,62), (47013,512)] (by decide +kernel)
private theorem r49874 : OptReplay.Span certDb 49874 49875 :=
  OptReplay.advanceRup certDb 49874 [(1243,46), (44229,143), (41292,166), (37053,247), (1264,118), (47595,87), (49873,158), (918,223), (890,231), (1255,94), (47637,39), (38055,55), (41631,79), (41272,102), (8894,214), (48310,22), (6500,31), (45814,151), (44934,238), (44836,512)] (by decide +kernel)
private theorem r49875 : OptReplay.Span certDb 49875 49876 :=
  OptReplay.advanceRup certDb 49875 [(858,239), (1264,118), (36048,150), (47013,63), (6162,159), (6153,199), (1237,30), (6477,95), (1255,222), (6041,167), (16480,70), (1240,38), (20440,86), (6539,512)] (by decide +kernel)
private theorem r49876 : OptReplay.Span certDb 49876 49877 :=
  OptReplay.advanceRup certDb 49876 [(784,157), (778,245), (781,237), (785,133), (7365,140), (7354,212), (43645,205), (789,173), (5434,165), (786,221), (47567,181), (49871,206), (49872,191), (49874,174), (858,239), (1261,110), (49875,246), (49019,255), (45965,512)] (by decide +kernel)
private theorem r49877 : OptReplay.Span certDb 49877 49878 :=
  OptReplay.advanceRup certDb 49877 [(49851,289), (4163,265), (39917,297), (7447,512)] (by decide +kernel)
private theorem r49878 : OptReplay.Span certDb 49878 49879 :=
  OptReplay.advanceRup certDb 49878 [(36025,335), (45006,359), (27882,351), (34628,343), (34977,270), (7496,310), (41282,286), (36608,512)] (by decide +kernel)
private theorem r49879 : OptReplay.Span certDb 49879 49880 :=
  OptReplay.advanceRup certDb 49879 [(20197,310), (3307,343), (34955,375), (7420,336), (7439,368), (31122,512)] (by decide +kernel)
private theorem r49880 : OptReplay.Span certDb 49880 49881 :=
  OptReplay.advanceRup certDb 49880 [(26552,337), (48788,265), (446,281), (7420,342), (7360,270), (7377,286), (40454,512)] (by decide +kernel)
private theorem r49881 : OptReplay.Span certDb 49881 49882 :=
  OptReplay.advanceRup certDb 49881 [(19967,467), (32645,512)] (by decide +kernel)
private theorem r49882 : OptReplay.Span certDb 49882 49883 :=
  OptReplay.advanceRup certDb 49882 [(350,429), (1472,485), (33885,469), (48371,512)] (by decide +kernel)
private theorem r49883 : OptReplay.Span certDb 49883 49884 :=
  OptReplay.advanceRup certDb 49883 [(839,245), (40583,213), (7424,252), (45504,189), (870,237), (33736,149), (6166,197), (35184,512)] (by decide +kernel)
private theorem r49884 : OptReplay.Span certDb 49884 49885 :=
  OptReplay.advanceRup certDb 49884 [(981,173), (870,237), (7397,252), (43645,229), (1261,110), (982,157), (1237,30), (37795,103), (1258,230), (930,221), (49883,181), (49284,197), (839,245), (46221,213), (1246,62), (41280,150), (47013,119), (46223,247), (1264,512)] (by decide +kernel)
private theorem r49885 : OptReplay.Span certDb 49885 49886 :=
  OptReplay.advanceRup certDb 49885 [(870,237), (1261,110), (982,157), (930,221), (49883,181), (7374,148), (46221,213), (981,173), (7397,252), (43645,229), (49284,197), (43551,79), (839,245), (1237,30), (37795,103), (40357,23), (47757,127), (1258,230), (49884,190), (49025,95), (1255,222), (37191,215), (922,167), (5931,207), (33310,247), (1252,86), (1264,118), (8895,54), (1086,512)] (by decide +kernel)
private theorem r49886 : OptReplay.Span certDb 49886 49887 :=
  OptReplay.advanceRup certDb 49886 [(982,157), (930,221), (49883,181), (7374,148), (46221,213), (981,173), (870,237), (7397,252), (43645,229), (49284,197), (43551,79), (839,245), (1261,110), (49885,158), (44934,215), (43668,246), (1252,86), (43664,231), (49303,207), (35467,23), (1258,102), (48310,95), (17733,47), (44587,55), (1255,222), (32894,512)] (by decide +kernel)
private theorem r49887 : OptReplay.Span certDb 49887 49888 :=
  OptReplay.advanceRup certDb 49887 [(759,255), (43664,231), (42333,191), (36328,223), (49070,215), (1258,102), (46155,23), (1255,94), (48310,512)] (by decide +kernel)
private theorem r49888 : OptReplay.Span certDb 49888 49889 :=
  OptReplay.advanceRup certDb 49888 [(49887,247), (1264,118), (43668,214), (44557,103), (1258,230), (49488,191), (49841,63), (1246,512)] (by decide +kernel)
private theorem r49889 : OptReplay.Span certDb 49889 49890 :=
  OptReplay.advanceRup certDb 49889 [(49888,159), (1237,30), (37795,103), (1258,230), (34017,247), (1264,118), (37260,223), (6477,95), (1255,512)] (by decide +kernel)
private theorem r49890 : OptReplay.Span certDb 49890 49891 :=
  OptReplay.advanceRup certDb 49890 [(33742,207), (763,255), (37260,223), (7425,214), (1255,94), (37106,62), (37109,512)] (by decide +kernel)
private theorem r49891 : OptReplay.Span certDb 49891 49892 :=
  OptReplay.advanceRup certDb 49891 [(1237,30), (7374,148), (43551,79), (1264,118), (49890,231), (41279,254), (1258,102), (40509,191), (49275,206), (35742,150), (5341,223), (49476,39), (37197,87), (1046,127), (6500,95), (39498,512)] (by decide +kernel)
private theorem r49892 : OptReplay.Span certDb 49892 49893 :=
  OptReplay.advanceRup certDb 49892 [(49891,246), (815,143), (45880,207), (36328,223), (7368,512)] (by decide +kernel)
private theorem r49893 : OptReplay.Span certDb 49893 49894 :=
  OptReplay.advanceRup certDb 49893 [(48310,103), (24854,30), (1258,230), (49890,512)] (by decide +kernel)
private theorem r49894 : OptReplay.Span certDb 49894 49895 :=
  OptReplay.advanceRup certDb 49894 [(982,157), (870,237), (981,173), (7397,252), (48918,133), (43645,229), (930,221), (46221,213), (839,245), (49883,181), (49886,238), (7374,148), (49284,197), (43551,79), (49889,111), (49400,7), (49892,158), (49887,247), (1264,118), (43668,214), (48939,175), (37104,23), (1243,46), (47595,87), (49893,95), (1255,222), (37191,191), (5779,231), (1246,62), (1258,102), (37031,30), (45066,15), (48276,512)] (by decide +kernel)
private theorem r49895 : OptReplay.Span certDb 49895 49896 :=
  OptReplay.advanceRup certDb 49895 [(923,191), (5807,151), (1246,62), (1234,22), (41797,512)] (by decide +kernel)
private theorem r49896 : OptReplay.Span certDb 49896 49897 :=
  OptReplay.advanceRup certDb 49896 [(7443,376), (443,297), (7391,302), (41341,263), (25226,345), (48555,295), (547,359), (44865,343), (23667,319), (38947,271), (7431,352), (14076,368), (41297,256), (26474,329), (36493,512)] (by decide +kernel)
private theorem r49897 : OptReplay.Span certDb 49897 49898 :=
  OptReplay.advanceRup certDb 49897 [(7443,376), (443,297), (7391,302), (49896,335), (7416,328), (46188,256), (33560,353), (48788,265), (7431,358), (7360,270), (48031,512)] (by decide +kernel)
private theorem r49898 : OptReplay.Span certDb 49898 49899 :=
  OptReplay.advanceRup certDb 49898 [(26474,353), (7431,358), (24430,295), (48031,271), (7360,264), (48788,257), (677,297), (41297,512)] (by decide +kernel)
private theorem r49899 : OptReplay.Span certDb 49899 49900 :=
  OptReplay.advanceRup certDb 49899 [(49898,329), (31172,257), (7416,334), (48555,295), (547,359), (5072,319), (38947,271), (7431,352), (7360,264), (41297,296), (430,369), (3684,273), (35411,337), (41975,345), (33562,304), (24301,512)] (by decide +kernel)
private theorem r49900 : OptReplay.Span certDb 49900 49901 :=
  OptReplay.advanceRup certDb 49900 [(547,359), (46590,343), (7431,352), (41337,512)] (by decide +kernel)
private theorem r49901 : OptReplay.Span certDb 49901 49902 :=
  OptReplay.advanceRup certDb 49901 [(49899,303), (7391,296), (445,257), (49900,335), (7416,328), (26474,353), (24055,305), (40665,272), (26343,512)] (by decide +kernel)
private theorem r49902 : OptReplay.Span certDb 49902 49903 :=
  OptReplay.advanceRup certDb 49902 [(7443,376), (49897,313), (49901,512)] (by decide +kernel)
private theorem r49903 : OptReplay.Span certDb 49903 49904 :=
  OptReplay.advanceRup certDb 49903 [(41268,374), (41270,342), (3772,512)] (by decide +kernel)
private theorem r49904 : OptReplay.Span certDb 49904 49905 :=
  OptReplay.advanceRup certDb 49904 [(7443,376), (34481,361), (32268,345), (7391,296), (3725,273), (22758,353), (26473,329), (7431,358), (7416,334), (48555,295), (49903,304), (27347,264), (4164,369), (7439,374), (14076,342), (3772,512)] (by decide +kernel)
private theorem r49905 : OptReplay.Span certDb 49905 49906 :=
  OptReplay.advanceRup certDb 49905 [(7443,376), (27489,257), (32268,345), (48555,295), (44865,343), (665,271), (14076,368), (7360,264), (41297,296), (31115,304), (4164,512)] (by decide +kernel)
private theorem r49906 : OptReplay.Span certDb 49906 49907 :=
  OptReplay.advanceRup certDb 49906 [(860,199), (7409,320), (36486,207), (48323,265), (7416,328), (45825,368), (3716,281), (38553,512)] (by decide +kernel)
private theorem r49907 : OptReplay.Span certDb 49907 49908 :=
  OptReplay.advanceRup certDb 49907 [(7443,376), (42333,247), (7425,214), (41267,166), (38836,143), (36486,207), (860,199), (862,175), (49902,327), (7409,320), (49906,334), (49905,303), (7391,296), (49904,312), (443,512)] (by decide +kernel)
private theorem r49908 : OptReplay.Span certDb 49908 49909 :=
  OptReplay.advanceRup certDb 49908 [(7391,296), (725,305), (441,337), (3681,353), (736,265), (7431,358), (7360,270), (31397,328), (36740,318), (40665,272), (46635,327), (3725,321), (7409,512)] (by decide +kernel)
private theorem r49909 : OptReplay.Span certDb 49909 49910 :=
  OptReplay.advanceRup certDb 49909 [(3681,353), (736,265), (7431,358), (7360,270), (48031,512)] (by decide +kernel)
private theorem r49910 : OptReplay.Span certDb 49910 49911 :=
  OptReplay.advanceRup certDb 49910 [(48031,359), (45557,311), (7431,352), (7459,286), (33501,343), (3663,345), (430,369), (14076,512)] (by decide +kernel)
private theorem r49911 : OptReplay.Span certDb 49911 49912 :=
  OptReplay.advanceRup certDb 49911 [(49909,297), (41341,263), (49910,271), (7360,264), (48788,257), (625,345), (26790,369), (41297,294), (7439,374), (14076,342), (3816,512)] (by decide +kernel)
private theorem r49912 : OptReplay.Span certDb 49912 49913 :=
  OptReplay.advanceRup certDb 49912 [(42333,247), (7425,214), (41267,166), (38836,143), (860,199), (862,175), (7443,376), (49907,288), (49908,302), (49911,327), (7409,320), (32268,345), (3621,369), (7439,374), (14076,342), (18446,512)] (by decide +kernel)
private theorem r49913 : OptReplay.Span certDb 49913 49914 :=
  OptReplay.advanceRup certDb 49913 [(32268,345), (27489,257), (3621,369), (3726,281), (7439,374), (45006,359), (3215,335), (24855,279), (47438,311), (3228,295), (48210,271), (7416,328), (45611,512)] (by decide +kernel)
private theorem r49914 : OptReplay.Span certDb 49914 49915 :=
  OptReplay.advanceRup certDb 49914 [(41331,263), (49040,319), (49913,321), (7409,326), (49909,297), (36668,359), (40051,279), (25941,351), (7431,352), (36576,335), (38480,343), (48256,305), (3663,345), (47319,328), (4701,337), (3683,265), (14028,286), (41277,310), (7360,270), (5288,512)] (by decide +kernel)
private theorem r49915 : OptReplay.Span certDb 49915 49916 :=
  OptReplay.advanceRup certDb 49915 [(49914,303), (7391,296), (725,305), (441,337), (3681,353), (736,265), (31397,328), (7431,358), (40665,272), (45006,375), (4169,369), (7439,512)] (by decide +kernel)
private theorem r49916 : OptReplay.Span certDb 49916 49917 :=
  OptReplay.advanceRup certDb 49916 [(382,287), (46959,334), (48555,295), (28685,512)] (by decide +kernel)
private theorem r49917 : OptReplay.Span certDb 49917 49918 :=
  OptReplay.advanceRup certDb 49917 [(7391,296), (49916,359), (7431,352), (430,369), (41337,342), (7439,374), (34628,512)] (by decide +kernel)
private theorem r49918 : OptReplay.Span certDb 49918 49919 :=
  OptReplay.advanceRup certDb 49918 [(26474,329), (430,369), (7416,334), (7439,374), (3215,512)] (by decide +kernel)
private theorem r49919 : OptReplay.Span certDb 49919 49920 :=
  OptReplay.advanceRup certDb 49919 [(42333,247), (7425,214), (41267,166), (38836,143), (36486,207), (860,199), (863,151), (862,175), (49915,289), (49917,302), (49918,353), (7431,358), (36668,327), (3273,335), (49906,512)] (by decide +kernel)
private theorem r49920 : OptReplay.Span certDb 49920 49921 :=
  OptReplay.advanceRup certDb 49920 [(36668,327), (3273,335), (3283,271), (48323,265), (7360,512)] (by decide +kernel)
private theorem r49921 : OptReplay.Span certDb 49921 49922 :=
  OptReplay.advanceRup certDb 49921 [(7360,270), (34663,375), (3343,287), (7439,368), (41282,256), (14028,344), (4098,512)] (by decide +kernel)
private theorem r49922 : OptReplay.Span certDb 49922 49923 :=
  OptReplay.advanceRup certDb 49922 [(7416,328), (38539,295), (35172,361), (49921,264), (677,297), (7490,312), (23734,257), (41282,286), (41297,270), (40808,310), (5288,512)] (by decide +kernel)
private theorem r49923 : OptReplay.Span certDb 49923 49924 :=
  OptReplay.advanceRup certDb 49923 [(49919,377), (42333,247), (7425,214), (41267,166), (38836,143), (36486,207), (862,175), (49920,359), (7431,352), (49922,334), (48555,295), (49406,512)] (by decide +kernel)
private theorem r49924 : OptReplay.Span certDb 49924 49925 :=
  OptReplay.advanceRup certDb 49924 [(7431,352), (48555,295), (48552,271), (7457,512)] (by decide +kernel)
private theorem r49925 : OptReplay.Span certDb 49925 49926 :=
  OptReplay.advanceRup certDb 49925 [(7391,296), (41331,263), (7431,352), (49924,335), (7416,328), (574,321), (656,337), (29729,344), (677,265), (7409,326), (46789,289), (32516,257), (7360,270), (41298,294), (40112,512)] (by decide +kernel)
private theorem r49926 : OptReplay.Span certDb 49926 49927 :=
  OptReplay.advanceRup certDb 49926 [(382,287), (45006,375), (35380,169), (7391,296), (1013,185), (5536,249), (41771,232), (6098,161), (35116,137), (1021,153), (7416,328), (21497,295), (656,337), (24055,305), (677,265), (46789,289), (43381,352), (14028,344), (41298,256), (4098,512)] (by decide +kernel)
private theorem r49927 : OptReplay.Span certDb 49927 49928 :=
  OptReplay.advanceRup certDb 49927 [(35380,169), (35371,225), (6098,161), (5536,249), (35116,137), (6093,193), (852,241), (972,209), (1021,153), (862,175), (774,255), (49488,231), (923,223), (42333,247), (860,199), (41267,166), (7425,214), (36486,207), (38836,143), (49912,382), (41331,263), (49919,377), (49923,303), (49925,358), (45006,375), (7439,368), (49926,334), (48555,295), (28685,512)] (by decide +kernel)
private theorem r49928 : OptReplay.Span certDb 49928 49929 :=
  OptReplay.advanceRup certDb 49928 [(48822,143), (47522,239), (49041,247), (48998,151), (7367,512)] (by decide +kernel)
private theorem r49929 : OptReplay.Span certDb 49929 49930 :=
  OptReplay.advanceRup certDb 49929 [(35116,137), (6089,201), (7360,270), (7416,334), (3224,319), (460,279), (19516,512)] (by decide +kernel)
private theorem r49930 : OptReplay.Span certDb 49930 49931 :=
  OptReplay.advanceRup certDb 49930 [(38466,319), (3231,295), (3226,311), (40455,326), (18939,512)] (by decide +kernel)
private theorem r49931 : OptReplay.Span certDb 49931 49932 :=
  OptReplay.advanceRup certDb 49931 [(36496,369), (20215,512)] (by decide +kernel)
private theorem r49932 : OptReplay.Span certDb 49932 49933 :=
  OptReplay.advanceRup certDb 49932 [(48832,133), (828,237), (840,141), (7353,172), (5696,205), (48351,220), (32833,512)] (by decide +kernel)
private theorem r49933 : OptReplay.Span certDb 49933 49934 :=
  OptReplay.advanceRup certDb 49933 [(37002,87), (40102,23), (44883,30), (38578,111), (37437,39), (1234,148), (1148,95), (33605,127), (1261,236), (1255,220), (34359,512)] (by decide +kernel)
private theorem r49934 : OptReplay.Span certDb 49934 49935 :=
  OptReplay.advanceRup certDb 49934 [(42057,245), (868,197), (7386,180), (7387,220), (35152,39), (48549,512)] (by decide +kernel)
private theorem r49935 : OptReplay.Span certDb 49935 49936 :=
  OptReplay.advanceRup certDb 49935 [(295,425), (36558,512)] (by decide +kernel)
private theorem r49936 : OptReplay.Span certDb 49936 49937 :=
  OptReplay.advanceRup certDb 49936 [(887,137), (842,241), (7362,216), (7382,160), (5905,512)] (by decide +kernel)
private theorem r49937 : OptReplay.Span certDb 49937 49938 :=
  OptReplay.advanceRup certDb 49937 [(7369,148), (47012,213), (1043,133), (14004,512)] (by decide +kernel)
private theorem r49938 : OptReplay.Span certDb 49938 49939 :=
  OptReplay.advanceRup certDb 49938 [(930,221), (958,181), (40583,165), (46221,188), (7386,244), (39860,512)] (by decide +kernel)
private theorem r49939 : OptReplay.Span certDb 49939 49940 :=
  OptReplay.advanceRup certDb 49939 [(49938,205), (7413,196), (47538,189), (44828,156), (5459,253), (36928,173), (7397,512)] (by decide +kernel)
private theorem r49940 : OptReplay.Span certDb 49940 49941 :=
  OptReplay.advanceRup certDb 49940 [(34114,253), (47012,149), (871,189), (5864,181), (44683,157), (7374,512)] (by decide +kernel)
private theorem r49941 : OptReplay.Span certDb 49941 49942 :=
  OptReplay.advanceRup certDb 49941 [(49939,236), (34114,253), (829,245), (47012,149), (7374,180), (7355,132), (37048,220), (8606,512)] (by decide +kernel)
private theorem r49942 : OptReplay.Span certDb 49942 49943 :=
  OptReplay.advanceRup certDb 49942 [(7381,288), (7457,270), (7487,326), (45520,281), (40454,287), (7377,512)] (by decide +kernel)
private theorem r49943 : OptReplay.Span certDb 49943 49944 :=
  OptReplay.advanceRup certDb 49943 [(884,233), (6095,217), (7435,238), (7427,222), (42061,512)] (by decide +kernel)
private theorem r49944 : OptReplay.Span certDb 49944 49945 :=
  OptReplay.advanceRup certDb 49944 [(7377,158), (923,223), (49488,231), (14028,142), (48823,214), (5618,247), (44934,238), (41267,166), (38836,512)] (by decide +kernel)
private theorem r49945 : OptReplay.Span certDb 49945 49946 :=
  OptReplay.advanceRup certDb 49945 [(930,205), (834,245), (1249,78), (1264,118), (49933,512)] (by decide +kernel)
private theorem r49946 : OptReplay.Span certDb 49946 49947 :=
  OptReplay.advanceRup certDb 49946 [(278,465), (33529,417), (19275,457), (7419,468), (7380,420), (7415,460), (37049,512)] (by decide +kernel)
private theorem r49947 : OptReplay.Span certDb 49947 49948 :=
  OptReplay.advanceRup certDb 49947 [(45711,421), (262,469), (47491,437), (41716,509), (7380,416), (7419,464), (7400,432), (7442,504), (31369,392), (46537,512)] (by decide +kernel)
private theorem r49948 : OptReplay.Span certDb 49948 49949 :=
  OptReplay.advanceRup certDb 49948 [(7442,504), (18947,437), (27460,400), (37474,489), (7400,432), (23194,512)] (by decide +kernel)
private theorem r49949 : OptReplay.Span certDb 49949 49950 :=
  OptReplay.advanceRup certDb 49949 [(48310,22), (49480,512)] (by decide +kernel)
private theorem r49950 : OptReplay.Span certDb 49950 49951 :=
  OptReplay.advanceRup certDb 49950 [(49472,38), (46259,512)] (by decide +kernel)
private theorem r49951 : OptReplay.Span certDb 49951 49952 :=
  OptReplay.advanceRup certDb 49951 [(35810,78), (40102,512)] (by decide +kernel)
private theorem r49952 : OptReplay.Span certDb 49952 49953 :=
  OptReplay.advanceRup certDb 49952 [(35810,78), (49464,512)] (by decide +kernel)
private theorem r49953 : OptReplay.Span certDb 49953 49954 :=
  OptReplay.advanceRup certDb 49953 [(49400,78), (49401,512)] (by decide +kernel)
private theorem r49954 : OptReplay.Span certDb 49954 49955 :=
  OptReplay.advanceRup certDb 49954 [(36206,94), (40848,512)] (by decide +kernel)
private theorem r49955 : OptReplay.Span certDb 49955 49956 :=
  OptReplay.advanceRup certDb 49955 [(36206,94), (49949,512)] (by decide +kernel)
private theorem r49956 : OptReplay.Span certDb 49956 49957 :=
  OptReplay.advanceRup certDb 49956 [(49953,110), (1114,512)] (by decide +kernel)
private theorem r49957 : OptReplay.Span certDb 49957 49958 :=
  OptReplay.advanceRup certDb 49957 [(49953,110), (1079,512)] (by decide +kernel)
private theorem r49958 : OptReplay.Span certDb 49958 49959 :=
  OptReplay.advanceRup certDb 49958 [(47104,214), (48998,512)] (by decide +kernel)
private theorem r49959 : OptReplay.Span certDb 49959 49960 :=
  OptReplay.advanceRup certDb 49959 [(49958,238), (865,512)] (by decide +kernel)
private theorem r49960 : OptReplay.Span certDb 49960 49961 :=
  OptReplay.advanceRup certDb 49960 [(18481,436), (2312,493), (18947,508), (49882,512)] (by decide +kernel)
private theorem r49961 : OptReplay.Span certDb 49961 49962 :=
  OptReplay.advanceRup certDb 49961 [(3142,441), (7404,444), (49946,512)] (by decide +kernel)
private theorem r49962 : OptReplay.Span certDb 49962 49963 :=
  OptReplay.advanceRup certDb 49962 [(1692,481), (1751,409), (13997,512)] (by decide +kernel)
private theorem r49963 : OptReplay.Span certDb 49963 49964 :=
  OptReplay.advanceRup certDb 49963 [(7419,468), (14060,436), (93,512)] (by decide +kernel)
private theorem r49964 : OptReplay.Span certDb 49964 49965 :=
  OptReplay.advanceRup certDb 49964 [(41299,256), (34562,321), (5283,273), (13996,512)] (by decide +kernel)
private theorem r49965 : OptReplay.Span certDb 49965 49966 :=
  OptReplay.advanceRup certDb 49965 [(73,495), (1270,455), (1375,463), (1,487), (7569,512)] (by decide +kernel)
private theorem r49966 : OptReplay.Span certDb 49966 49967 :=
  OptReplay.advanceRup certDb 49966 [(4270,357), (4331,285), (38505,269), (38510,333), (4796,349), (7467,512)] (by decide +kernel)
private theorem r49967 : OptReplay.Span certDb 49967 49968 :=
  OptReplay.advanceRup certDb 49967 [(12334,1), (12325,41), (12330,33), (12333,9), (7264,512)] (by decide +kernel)
private theorem r49968 : OptReplay.Span certDb 49968 49969 :=
  OptReplay.advanceRup certDb 49968 [(34775,348), (18308,512)] (by decide +kernel)
private theorem r49969 : OptReplay.Span certDb 49969 49970 :=
  OptReplay.advanceRup certDb 49969 [(584,327), (17626,512)] (by decide +kernel)
private theorem r49970 : OptReplay.Span certDb 49970 49971 :=
  OptReplay.advanceRup certDb 49970 [(365,399), (364,407), (37744,495), (7544,512)] (by decide +kernel)
private theorem r49971 : OptReplay.Span certDb 49971 49972 :=
  OptReplay.advanceRup certDb 49971 [(7,487), (49403,406), (7556,438), (340,512)] (by decide +kernel)
private theorem r49972 : OptReplay.Span certDb 49972 49973 :=
  OptReplay.advanceRup certDb 49972 [(208,479), (49971,511), (7573,470), (37471,407), (2860,447), (22559,399), (20204,495), (7544,512)] (by decide +kernel)
private theorem r49973 : OptReplay.Span certDb 49973 49974 :=
  OptReplay.advanceRup certDb 49973 [(1820,471), (20317,495), (1284,511), (3006,431), (28716,447), (7565,512)] (by decide +kernel)
private theorem r49974 : OptReplay.Span certDb 49974 49975 :=
  OptReplay.advanceRup certDb 49974 [(7453,260), (3426,325), (3432,293), (23633,269), (14092,512)] (by decide +kernel)
private theorem r49975 : OptReplay.Span certDb 49975 49976 :=
  OptReplay.advanceRup certDb 49975 [(49882,492), (1444,512)] (by decide +kernel)
private theorem r49976 : OptReplay.Span certDb 49976 49977 :=
  OptReplay.advanceRup certDb 49976 [(35439,278), (4197,512)] (by decide +kernel)
private theorem r49977 : OptReplay.Span certDb 49977 49978 :=
  OptReplay.advanceRup certDb 49977 [(3433,349), (4625,293), (22501,512)] (by decide +kernel)
private theorem r49978 : OptReplay.Span certDb 49978 49979 :=
  OptReplay.advanceRup certDb 49978 [(18403,375), (35080,287), (39037,335), (7469,512)] (by decide +kernel)
private theorem r49979 : OptReplay.Span certDb 49979 49980 :=
  OptReplay.advanceRup certDb 49979 [(402,349), (639,325), (31188,512)] (by decide +kernel)
private theorem r49980 : OptReplay.Span certDb 49980 49981 :=
  OptReplay.advanceRup certDb 49980 [(32087,373), (401,357), (3475,309), (7484,512)] (by decide +kernel)
private theorem r49981 : OptReplay.Span certDb 49981 49982 :=
  OptReplay.advanceRup certDb 49981 [(398,365), (3413,357), (3439,325), (4972,333), (7506,512)] (by decide +kernel)
private theorem r49982 : OptReplay.Span certDb 49982 49983 :=
  OptReplay.advanceRup certDb 49982 [(49981,317), (25169,357), (3390,365), (18830,512)] (by decide +kernel)
private theorem r49983 : OptReplay.Span certDb 49983 49984 :=
  OptReplay.advanceRup certDb 49983 [(49982,269), (396,373), (3387,365), (642,277), (7466,512)] (by decide +kernel)
private theorem r49984 : OptReplay.Span certDb 49984 49985 :=
  OptReplay.advanceRup certDb 49984 [(26915,57), (27438,89), (1244,312), (1253,344), (20216,512)] (by decide +kernel)
private theorem r49985 : OptReplay.Span certDb 49985 49986 :=
  OptReplay.advanceRup certDb 49985 [(11427,33), (11429,9), (7264,512)] (by decide +kernel)
private theorem r49986 : OptReplay.Span certDb 49986 49987 :=
  OptReplay.advanceRup certDb 49986 [(49954,127), (49955,103), (17282,15), (25993,512)] (by decide +kernel)
private theorem r49987 : OptReplay.Span certDb 49987 49988 :=
  OptReplay.advanceRup certDb 49987 [(26925,65), (49984,512)] (by decide +kernel)
private theorem r49988 : OptReplay.Span certDb 49988 49989 :=
  OptReplay.advanceRup certDb 49988 [(42078,504), (27843,512)] (by decide +kernel)
private theorem r49989 : OptReplay.Span certDb 49989 49990 :=
  OptReplay.advanceRup certDb 49989 [(47562,118), (36984,39), (1046,103), (1048,87), (33538,31), (25398,71), (38387,7), (38662,512)] (by decide +kernel)
private theorem r49990 : OptReplay.Span certDb 49990 49991 :=
  OptReplay.advanceRup certDb 49990 [(71,503), (38434,463), (4,511), (7545,414), (7573,470), (20204,512)] (by decide +kernel)
private theorem r49991 : OptReplay.Span certDb 49991 49992 :=
  OptReplay.advanceRup certDb 49991 [(0,511), (20204,415), (26769,391), (7537,512)] (by decide +kernel)
private theorem r49992 : OptReplay.Span certDb 49992 49993 :=
  OptReplay.advanceRup certDb 49992 [(31780,447), (1313,407), (7549,512)] (by decide +kernel)
private theorem r49993 : OptReplay.Span certDb 49993 49994 :=
  OptReplay.advanceRup certDb 49993 [(48389,412), (31434,512)] (by decide +kernel)
private theorem r49994 : OptReplay.Span certDb 49994 49995 :=
  OptReplay.advanceRup certDb 49994 [(45711,389), (31451,397), (24164,501), (7542,512)] (by decide +kernel)
private theorem r49995 : OptReplay.Span certDb 49995 49996 :=
  OptReplay.advanceRup certDb 49995 [(49975,397), (23601,445), (7542,500), (36916,461), (20273,469), (89,485), (37304,512)] (by decide +kernel)
private theorem r49996 : OptReplay.Span certDb 49996 49997 :=
  OptReplay.advanceRup certDb 49996 [(24320,421), (43724,404), (48897,512)] (by decide +kernel)
private theorem r49997 : OptReplay.Span certDb 49997 49998 :=
  OptReplay.advanceRup certDb 49997 [(6755,63), (45000,189), (1246,512)] (by decide +kernel)
private theorem r49998 : OptReplay.Span certDb 49998 49999 :=
  OptReplay.advanceRup certDb 49998 [(46690,493), (27583,413), (41592,429), (41593,485), (68,505), (44745,384), (32043,496), (42328,456), (31832,465), (36907,460), (7419,468), (44827,512)] (by decide +kernel)
private theorem r49999 : OptReplay.Span certDb 49999 50000 :=
  OptReplay.advanceRup certDb 49999 [(6,511), (283,439), (28323,423), (25635,391), (31961,407), (20203,471), (23904,414), (20317,512)] (by decide +kernel)
private theorem r50000 : OptReplay.Span certDb 50000 50001 :=
  OptReplay.advanceRup certDb 50000 [(6480,111), (6538,71), (46591,512)] (by decide +kernel)
private theorem r50001 : OptReplay.Span certDb 50001 50002 :=
  OptReplay.advanceRup certDb 50001 [(7355,228), (7354,196), (867,512)] (by decide +kernel)
private theorem r50002 : OptReplay.Span certDb 50002 50003 :=
  OptReplay.advanceRup certDb 50002 [(23628,399), (49990,422), (25655,512)] (by decide +kernel)
private theorem r50003 : OptReplay.Span certDb 50003 50004 :=
  OptReplay.advanceRup certDb 50003 [(3193,437), (1907,485), (14045,512)] (by decide +kernel)
private theorem r50004 : OptReplay.Span certDb 50004 50005 :=
  OptReplay.advanceRup certDb 50004 [(870,205), (47770,173), (48894,181), (7396,512)] (by decide +kernel)
private theorem r50005 : OptReplay.Span certDb 50005 50006 :=
  OptReplay.advanceRup certDb 50005 [(36449,253), (5833,229), (50004,133), (7355,512)] (by decide +kernel)
private theorem r50006 : OptReplay.Span certDb 50006 50007 :=
  OptReplay.advanceRup certDb 50006 [(5783,239), (48998,512)] (by decide +kernel)
private theorem r50007 : OptReplay.Span certDb 50007 50008 :=
  OptReplay.advanceRup certDb 50007 [(45814,207), (49959,143), (48998,238), (5796,223), (7368,158), (49928,175), (930,205), (936,157), (1249,78), (50005,237), (40102,23), (37002,87), (48744,126), (43694,149), (36944,228), (38977,47), (41791,189), (36976,173), (1243,512)] (by decide +kernel)
private theorem r50008 : OptReplay.Span certDb 50008 50009 :=
  OptReplay.advanceRup certDb 50008 [(45814,207), (49959,143), (48998,238), (5796,223), (7368,158), (50006,231), (822,247), (49928,175), (41797,23), (48744,126), (1046,103), (36984,39), (41949,111), (1057,47), (1243,172), (41471,71), (23622,55), (8901,196), (41093,512)] (by decide +kernel)
private theorem r50009 : OptReplay.Span certDb 50009 50010 :=
  OptReplay.advanceRup certDb 50009 [(822,247), (1264,118), (50006,231), (45814,207), (35704,191), (48998,238), (5796,223), (7365,148), (50008,63), (1246,188), (34390,205), (931,197), (1249,78), (37002,87), (44845,111), (44615,71), (8901,512)] (by decide +kernel)
private theorem r50010 : OptReplay.Span certDb 50010 50011 :=
  OptReplay.advanceRup certDb 50010 [(36449,253), (49344,157), (5852,205), (5830,229), (933,165), (1249,78), (41784,86), (37002,512)] (by decide +kernel)
private theorem r50011 : OptReplay.Span certDb 50011 50012 :=
  OptReplay.advanceRup certDb 50011 [(822,247), (1264,118), (45814,207), (49959,143), (48998,238), (5796,223), (7368,158), (50006,231), (35704,191), (50007,141), (50009,236), (49344,157), (50010,189), (1246,62), (41797,23), (43580,87), (48744,126), (1046,103), (36984,39), (1057,47), (1258,228), (41471,71), (5831,165), (47090,148), (23622,55), (41100,512)] (by decide +kernel)
private theorem r50012 : OptReplay.Span certDb 50012 50013 :=
  OptReplay.advanceRup certDb 50012 [(45814,207), (49959,143), (48998,238), (5796,223), (7368,158), (50006,231), (35704,191), (822,247), (1264,118), (50011,221), (1255,94), (1047,127), (48744,22), (40102,79), (26753,46), (49843,512)] (by decide +kernel)
private theorem r50013 : OptReplay.Span certDb 50013 50014 :=
  OptReplay.advanceRup certDb 50013 [(45814,207), (49959,143), (48998,238), (5796,223), (7368,158), (50006,231), (35704,191), (1047,127), (48744,22), (40102,79), (26753,46), (49843,512)] (by decide +kernel)
private theorem r50014 : OptReplay.Span certDb 50014 50015 :=
  OptReplay.advanceRup certDb 50014 [(1249,204), (46560,15), (44240,31), (41802,87), (26696,71), (1114,111), (33822,197), (8901,512)] (by decide +kernel)
private theorem r50015 : OptReplay.Span certDb 50015 50016 :=
  OptReplay.advanceRup certDb 50015 [(5539,201), (802,225), (5541,193), (7410,512)] (by decide +kernel)
private theorem r50016 : OptReplay.Span certDb 50016 50017 :=
  OptReplay.advanceRup certDb 50016 [(41778,405), (35060,477), (262,389), (808,129), (807,169), (13993,428), (42901,500), (2908,397), (28635,421), (7359,136), (7380,160), (47422,512)] (by decide +kernel)
private theorem r50017 : OptReplay.Span certDb 50017 50018 :=
  OptReplay.advanceRup certDb 50017 [(995,185), (5553,169), (5523,225), (5555,153), (7404,444), (7390,428), (7430,484), (7376,412), (2574,512)] (by decide +kernel)
private theorem r50018 : OptReplay.Span certDb 50018 50019 :=
  OptReplay.advanceRup certDb 50018 [(30697,417), (1707,393), (37966,512)] (by decide +kernel)
private theorem r50019 : OptReplay.Span certDb 50019 50020 :=
  OptReplay.advanceRup certDb 50019 [(800,185), (7404,444), (25282,461), (7415,200), (5502,177), (5498,209), (5503,153), (7419,212), (14034,148), (47012,512)] (by decide +kernel)
private theorem r50020 : OptReplay.Span certDb 50020 50021 :=
  OptReplay.advanceRup certDb 50020 [(325,421), (25396,493), (25436,405), (36430,468), (39811,476), (40345,512)] (by decide +kernel)
private theorem r50021 : OptReplay.Span certDb 50021 50022 :=
  OptReplay.advanceRup certDb 50021 [(277,465), (1685,505), (2096,497), (7570,512)] (by decide +kernel)
private theorem r50022 : OptReplay.Span certDb 50022 50023 :=
  OptReplay.advanceRup certDb 50022 [(47012,149), (5829,221), (34351,133), (7426,216), (7346,128), (47773,512)] (by decide +kernel)
private theorem r50023 : OptReplay.Span certDb 50023 50024 :=
  OptReplay.advanceRup certDb 50023 [(40561,489), (23350,433), (22543,409), (32644,512)] (by decide +kernel)
private theorem r50024 : OptReplay.Span certDb 50024 50025 :=
  OptReplay.advanceRup certDb 50024 [(870,205), (50005,221), (43666,512)] (by decide +kernel)
private theorem r50025 : OptReplay.Span certDb 50025 50026 :=
  OptReplay.advanceRup certDb 50025 [(41791,148), (43563,512)] (by decide +kernel)
private theorem r50026 : OptReplay.Span certDb 50026 50027 :=
  OptReplay.advanceRup certDb 50026 [(37099,247), (49339,214), (1264,118), (50012,151), (40770,23), (1234,512)] (by decide +kernel)
private theorem r50027 : OptReplay.Span certDb 50027 50028 :=
  OptReplay.advanceRup certDb 50027 [(40770,23), (1234,150), (50012,215), (1252,86), (47595,47), (37057,79), (34619,95), (43580,63), (1243,174), (1249,206), (1255,222), (1246,190), (6037,512)] (by decide +kernel)
private theorem r50028 : OptReplay.Span certDb 50028 50029 :=
  OptReplay.advanceRup certDb 50028 [(43662,159), (49047,512)] (by decide +kernel)
private theorem r50029 : OptReplay.Span certDb 50029 50030 :=
  OptReplay.advanceRup certDb 50029 [(50027,119), (1264,246), (49303,207), (1249,78), (37057,87), (1252,214), (50028,512)] (by decide +kernel)
private theorem r50030 : OptReplay.Span certDb 50030 50031 :=
  OptReplay.advanceRup certDb 50030 [(24,509), (21712,453), (27629,477), (40183,469), (26043,512)] (by decide +kernel)
private theorem r50031 : OptReplay.Span certDb 50031 50032 :=
  OptReplay.advanceRup certDb 50031 [(779,221), (5408,157), (5398,205), (7366,512)] (by decide +kernel)
private theorem r50032 : OptReplay.Span certDb 50032 50033 :=
  OptReplay.advanceRup certDb 50032 [(50031,253), (837,165), (7387,196), (5648,237), (5692,205), (45660,172), (7366,156), (8576,512)] (by decide +kernel)
private theorem r50033 : OptReplay.Span certDb 50033 50034 :=
  OptReplay.advanceRup certDb 50033 [(1145,95), (1169,47), (44793,110), (39826,14), (43588,512)] (by decide +kernel)
private theorem r50034 : OptReplay.Span certDb 50034 50035 :=
  OptReplay.advanceRup certDb 50034 [(1248,458), (23289,115), (22526,512)] (by decide +kernel)
private theorem r50035 : OptReplay.Span certDb 50035 50036 :=
  OptReplay.advanceRup certDb 50035 [(40157,405), (40787,477), (2314,453), (1885,501), (24,509), (39024,461), (35385,437), (25396,445), (27811,91), (1254,474), (27816,123), (43439,19), (1233,402), (45022,482), (38002,58), (50034,74), (23652,51), (7183,11), (6938,99), (33883,418), (17742,512)] (by decide +kernel)
private theorem r50036 : OptReplay.Span certDb 50036 50037 :=
  OptReplay.advanceRup certDb 50036 [(36792,35), (7164,51), (36793,43), (45596,512)] (by decide +kernel)
private theorem r50037 : OptReplay.Span certDb 50037 50038 :=
  OptReplay.advanceRup certDb 50037 [(1158,91), (1061,123), (6617,59), (23222,18), (26565,512)] (by decide +kernel)
private theorem r50038 : OptReplay.Span certDb 50038 50039 :=
  OptReplay.advanceRup certDb 50038 [(958,213), (49303,207), (814,239), (33360,191), (41269,174), (7435,360), (1246,62), (5633,167), (41666,281), (37117,95), (37417,222), (7377,158), (5610,512)] (by decide +kernel)
private theorem r50039 : OptReplay.Span certDb 50039 50040 :=
  OptReplay.advanceRup certDb 50039 [(49485,377), (36309,305), (41919,512)] (by decide +kernel)
private theorem r50040 : OptReplay.Span certDb 50040 50041 :=
  OptReplay.advanceRup certDb 50040 [(38542,217), (6201,161), (7427,222), (7381,166), (922,512)] (by decide +kernel)
private theorem r50041 : OptReplay.Span certDb 50041 50042 :=
  OptReplay.advanceRup certDb 50041 [(26022,83), (32744,43), (32779,123), (41463,35), (49101,512)] (by decide +kernel)
private theorem r50042 : OptReplay.Span certDb 50042 50043 :=
  OptReplay.advanceRup certDb 50042 [(23492,451), (23222,99), (23602,491), (1242,426), (38362,507), (42488,474), (2045,499), (32598,443), (25713,482), (1263,500), (1245,444), (27853,107), (32731,27), (32696,493), (1260,512)] (by decide +kernel)
private theorem r50043 : OptReplay.Span certDb 50043 50044 :=
  OptReplay.advanceRup certDb 50043 [(1191,11), (1120,107), (7279,512)] (by decide +kernel)
private theorem r50044 : OptReplay.Span certDb 50044 50045 :=
  OptReplay.advanceRup certDb 50044 [(50043,43), (1242,426), (38362,507), (27415,467), (23233,491), (39800,443), (50042,403), (27853,107), (1233,404), (1260,492), (36408,512)] (by decide +kernel)
private theorem r50045 : OptReplay.Span certDb 50045 50046 :=
  OptReplay.advanceRup certDb 50045 [(23222,99), (50043,43), (1242,426), (27415,467), (38362,507), (39800,443), (23233,491), (1245,444), (50044,508), (24358,493), (41578,477), (1260,106), (1121,11), (45049,67), (44591,123), (37573,475), (1254,90), (29184,501), (37905,83), (28974,35), (45505,512)] (by decide +kernel)
private theorem r50046 : OptReplay.Span certDb 50046 50047 :=
  OptReplay.advanceRup certDb 50046 [(39800,427), (23491,499), (40686,483), (1263,500), (1257,484), (21384,418), (1904,445), (19933,402), (2927,467), (49791,469), (49881,506), (1251,82), (45588,512)] (by decide +kernel)
private theorem r50047 : OptReplay.Span certDb 50047 50048 :=
  OptReplay.advanceRup certDb 50047 [(25396,493), (1260,106), (44591,123), (32026,395), (34131,499), (1959,397), (1958,405), (16462,512)] (by decide +kernel)
private theorem r50048 : OptReplay.Span certDb 50048 50049 :=
  OptReplay.advanceRup certDb 50048 [(50045,428), (23222,99), (50046,443), (1245,444), (25396,493), (50043,43), (21868,467), (23485,451), (28597,418), (38362,427), (34475,491), (1260,106), (1121,11), (44591,123), (50047,501), (50020,461), (1263,498), (25834,484), (40608,83), (18259,26), (7329,90), (25623,512)] (by decide +kernel)
private theorem r50049 : OptReplay.Span certDb 50049 50050 :=
  OptReplay.advanceRup certDb 50049 [(50043,43), (23222,99), (50045,428), (50046,443), (32026,395), (1245,444), (25396,493), (325,421), (50048,507), (41814,419), (37270,491), (21380,426), (1239,34), (1260,106), (6823,3), (6797,91), (1121,11), (45049,67), (7269,82), (50047,501), (45753,461), (48066,498), (17168,396), (36507,389), (25628,483), (2045,403), (2015,475), (25291,468), (17910,512)] (by decide +kernel)
private theorem r50050 : OptReplay.Span certDb 50050 50051 :=
  OptReplay.advanceRup certDb 50050 [(48467,298), (48466,512)] (by decide +kernel)
private theorem r50051 : OptReplay.Span certDb 50051 50052 :=
  OptReplay.advanceRup certDb 50051 [(29321,355), (4420,363), (5238,323), (7504,512)] (by decide +kernel)
private theorem r50052 : OptReplay.Span certDb 50052 50053 :=
  OptReplay.advanceRup certDb 50052 [(35788,362), (723,299), (4399,259), (37924,512)] (by decide +kernel)
private theorem r50053 : OptReplay.Span certDb 50053 50054 :=
  OptReplay.advanceRup certDb 50053 [(44356,359), (24855,334), (37465,327), (460,271), (7336,102), (7319,70), (7278,14), (48877,512)] (by decide +kernel)
private theorem r50054 : OptReplay.Span certDb 50054 50055 :=
  OptReplay.advanceRup certDb 50054 [(1178,43), (1242,426), (27415,467), (46540,395), (26022,115), (50049,459), (22389,507), (47089,34), (49862,123), (1177,51), (34681,11), (48885,67), (37905,91), (23222,99), (27344,498), (45649,410), (34084,443), (31259,444), (37870,501), (34368,461), (33983,493), (40140,405), (49011,477), (1233,402), (1254,474), (2017,512)] (by decide +kernel)
private theorem r50055 : OptReplay.Span certDb 50055 50056 :=
  OptReplay.advanceRup certDb 50055 [(27415,467), (21381,402), (26022,115), (50049,459), (47089,34), (49862,123), (23235,106), (1177,51), (34681,11), (1178,43), (37905,91), (23222,99), (1245,444), (37870,501), (48066,498), (33983,493), (2055,419), (36654,411), (100,491), (45552,512)] (by decide +kernel)
private theorem r50056 : OptReplay.Span certDb 50056 50057 :=
  OptReplay.advanceRup certDb 50056 [(26552,377), (4473,313), (7524,504), (39962,369), (1627,497), (7522,512)] (by decide +kernel)
private theorem r50057 : OptReplay.Span certDb 50057 50058 :=
  OptReplay.advanceRup certDb 50057 [(7524,504), (19874,512)] (by decide +kernel)
private theorem r50058 : OptReplay.Span certDb 50058 50059 :=
  OptReplay.advanceRup certDb 50058 [(438,345), (441,297), (44222,305), (7427,216), (7391,168), (41271,176), (6091,512)] (by decide +kernel)
private theorem r50059 : OptReplay.Span certDb 50059 50060 :=
  OptReplay.advanceRup certDb 50059 [(26022,115), (50049,459), (1177,51), (47089,34), (34681,11), (37905,91), (23222,99), (41778,405), (46616,477), (1233,402), (1254,474), (37351,451), (37733,467), (21385,426), (50055,442), (48865,500), (34031,512)] (by decide +kernel)
private theorem r50060 : OptReplay.Span certDb 50060 50061 :=
  OptReplay.advanceRup certDb 50060 [(32449,345), (35985,305), (445,297), (7427,216), (41271,176), (7391,168), (6091,512)] (by decide +kernel)
private theorem r50061 : OptReplay.Span certDb 50061 50062 :=
  OptReplay.advanceRup certDb 50061 [(49928,175), (1048,87), (1047,95), (40402,143), (43571,191), (40725,247), (41292,166), (48038,230), (5939,512)] (by decide +kernel)
private theorem r50062 : OptReplay.Span certDb 50062 50063 :=
  OptReplay.advanceRup certDb 50062 [(45746,7), (7271,46), (20166,79), (1057,63), (19068,23), (49989,55), (1048,87), (1047,95), (1046,103), (49472,111), (49928,175), (43596,223), (1255,220), (50061,207), (1249,204), (32970,247), (33482,245), (35127,181), (34390,189), (48548,238), (37404,166), (1246,190), (5785,231), (36488,253), (1258,228), (41272,164), (37368,512)] (by decide +kernel)
private theorem r50063 : OptReplay.Span certDb 50063 50064 :=
  OptReplay.advanceRup certDb 50063 [(1252,212), (48823,143), (41269,206), (41292,166), (40422,254), (49855,191), (42978,223), (1246,188), (1255,220), (933,165), (832,245), (6051,181), (33004,229), (7386,512)] (by decide +kernel)
private theorem r50064 : OptReplay.Span certDb 50064 50065 :=
  OptReplay.advanceRup certDb 50064 [(21804,239), (1255,220), (1261,236), (30860,512)] (by decide +kernel)
private theorem r50065 : OptReplay.Span certDb 50065 50066 :=
  OptReplay.advanceRup certDb 50065 [(926,205), (30860,237), (1249,206), (1261,238), (858,512)] (by decide +kernel)
private theorem r50066 : OptReplay.Span certDb 50066 50067 :=
  OptReplay.advanceRup certDb 50066 [(45746,7), (1048,87), (1047,95), (1046,103), (19068,23), (49472,111), (7271,46), (49989,55), (1057,63), (20166,79), (30874,199), (50062,215), (41285,150), (1252,212), (50063,174), (50064,222), (50065,221), (45502,191), (42178,166), (5826,239), (6041,207), (6207,159), (1261,236), (36743,512)] (by decide +kernel)
private theorem r50067 : OptReplay.Span certDb 50067 50068 :=
  OptReplay.advanceRup certDb 50067 [(37054,86), (34845,47), (38423,14), (7305,302), (1090,119), (3848,375), (7342,512)] (by decide +kernel)
private theorem r50068 : OptReplay.Span certDb 50068 50069 :=
  OptReplay.advanceRup certDb 50068 [(37475,87), (36984,119), (49193,512)] (by decide +kernel)
private theorem r50069 : OptReplay.Span certDb 50069 50070 :=
  OptReplay.advanceRup certDb 50069 [(699,295), (26604,351), (13969,512)] (by decide +kernel)
private theorem r50070 : OptReplay.Span certDb 50070 50071 :=
  OptReplay.advanceRup certDb 50070 [(7278,270), (13954,366), (42344,263), (38967,512)] (by decide +kernel)
private theorem r50071 : OptReplay.Span certDb 50071 50072 :=
  OptReplay.advanceRup certDb 50071 [(24109,79), (48139,119), (33493,31), (40003,7), (35793,87), (49472,111), (24876,47), (19061,95), (38662,70), (41830,207), (48439,223), (1249,204), (1255,220), (926,213), (929,157), (1252,214), (1237,158), (49928,175), (44934,238), (49811,231), (1243,172), (49143,190), (45637,247), (48550,512)] (by decide +kernel)
private theorem r50072 : OptReplay.Span certDb 50072 50073 :=
  OptReplay.advanceRup certDb 50072 [(698,311), (5092,335), (25252,342), (32351,295), (4745,351), (13969,512)] (by decide +kernel)
private theorem r50073 : OptReplay.Span certDb 50073 50074 :=
  OptReplay.advanceRup certDb 50073 [(31812,371), (26815,346), (4853,512)] (by decide +kernel)
private theorem r50074 : OptReplay.Span certDb 50074 50075 :=
  OptReplay.advanceRup certDb 50074 [(49472,111), (7272,86), (48800,79), (1048,119), (39539,31), (43695,236), (19043,229), (17273,173), (1243,174), (42040,149), (1234,150), (7271,14), (34433,205), (29591,245), (45792,189), (34434,222), (39832,512)] (by decide +kernel)
private theorem r50075 : OptReplay.Span certDb 50075 50076 :=
  OptReplay.advanceRup certDb 50075 [(38374,397), (183,453), (45717,469), (49031,413), (48390,509), (45711,421), (37493,445), (47352,405), (44110,512)] (by decide +kernel)
private theorem r50076 : OptReplay.Span certDb 50076 50077 :=
  OptReplay.advanceRup certDb 50076 [(45711,421), (48752,429), (45717,469), (50075,500), (1911,405), (31300,512)] (by decide +kernel)
private theorem r50077 : OptReplay.Span certDb 50077 50078 :=
  OptReplay.advanceRup certDb 50077 [(34957,451), (36567,461), (48478,493), (49051,509), (1260,490), (28426,427), (34475,466), (48480,403), (33475,395), (1233,404), (32671,410), (41778,469), (36060,501), (36061,445), (40140,428), (44768,512)] (by decide +kernel)
private theorem r50078 : OptReplay.Span certDb 50078 50079 :=
  OptReplay.advanceRup certDb 50078 [(182,421), (50077,419), (1239,512)] (by decide +kernel)
private theorem r50079 : OptReplay.Span certDb 50079 50080 :=
  OptReplay.advanceRup certDb 50079 [(715,305), (34474,297), (5050,337), (7489,512)] (by decide +kernel)
private theorem r50080 : OptReplay.Span certDb 50080 50081 :=
  OptReplay.advanceRup certDb 50080 [(994,161), (21747,137), (5548,249), (7381,288), (7360,264), (7443,376), (44223,512)] (by decide +kernel)
private theorem r50081 : OptReplay.Span certDb 50081 50082 :=
  OptReplay.advanceRup certDb 50081 [(5551,137), (5550,177), (7360,264), (41271,304), (40616,512)] (by decide +kernel)
private theorem r50082 : OptReplay.Span certDb 50082 50083 :=
  OptReplay.advanceRup certDb 50082 [(31172,257), (444,313), (37521,353), (26664,345), (41299,128), (7503,360), (39763,265), (36555,305), (7360,136), (41271,176), (38612,512)] (by decide +kernel)
private theorem r50083 : OptReplay.Span certDb 50083 50084 :=
  OptReplay.advanceRup certDb 50083 [(800,233), (994,193), (5525,225), (5543,209), (7410,200), (7420,336), (50081,512)] (by decide +kernel)
private theorem r50084 : OptReplay.Span certDb 50084 50085 :=
  OptReplay.advanceRup certDb 50084 [(22389,507), (7524,504), (45053,385), (45507,425), (31175,393), (7526,416), (21391,464), (45508,512)] (by decide +kernel)
private theorem r50085 : OptReplay.Span certDb 50085 50086 :=
  OptReplay.advanceRup certDb 50085 [(5633,247), (6041,207), (1264,244), (17281,512)] (by decide +kernel)
private theorem r50086 : OptReplay.Span certDb 50086 50087 :=
  OptReplay.advanceRup certDb 50086 [(967,201), (5887,225), (14073,512)] (by decide +kernel)
private theorem r50087 : OptReplay.Span certDb 50087 50088 :=
  OptReplay.advanceRup certDb 50087 [(22096,256), (35985,512)] (by decide +kernel)
private theorem r50088 : OptReplay.Span certDb 50088 50089 :=
  OptReplay.advanceRup certDb 50088 [(918,207), (47245,198), (6044,512)] (by decide +kernel)
private theorem r50089 : OptReplay.Span certDb 50089 50090 :=
  OptReplay.advanceRup certDb 50089 [(5581,247), (888,207), (38588,205), (1249,512)] (by decide +kernel)
private theorem r50090 : OptReplay.Span certDb 50090 50091 :=
  OptReplay.advanceRup certDb 50090 [(7409,192), (7377,152), (48594,337), (48587,257), (41299,128), (7448,272), (996,161), (38537,177), (39282,233), (7381,288), (41271,304), (7435,360), (49014,512)] (by decide +kernel)
private theorem r50091 : OptReplay.Span certDb 50091 50092 :=
  OptReplay.advanceRup certDb 50091 [(812,249), (6096,169), (14055,512)] (by decide +kernel)
private theorem r50092 : OptReplay.Span certDb 50092 50093 :=
  OptReplay.advanceRup certDb 50092 [(29419,257), (538,361), (28524,305), (32084,337), (33575,313), (41299,128), (7435,232), (41271,176), (36878,216), (50091,153), (7377,280), (3716,377), (47762,289), (7443,248), (46775,161), (7381,512)] (by decide +kernel)
private theorem r50093 : OptReplay.Span certDb 50093 50094 :=
  OptReplay.advanceRup certDb 50093 [(676,305), (446,377), (20215,368), (7443,248), (49274,337), (48597,512)] (by decide +kernel)
private theorem r50094 : OptReplay.Span certDb 50094 50095 :=
  OptReplay.advanceRup certDb 50094 [(41299,128), (38537,177), (39282,233), (41271,304), (7435,360), (46248,512)] (by decide +kernel)
private theorem r50095 : OptReplay.Span certDb 50095 50096 :=
  OptReplay.advanceRup certDb 50095 [(23222,99), (34948,451), (23658,107), (50076,389), (23550,51), (23235,35), (16942,509), (21868,467), (22399,402), (28597,418), (31446,395), (38362,427), (34245,491), (31974,468), (28727,443), (1260,492), (20281,461), (32772,475), (1245,444), (23826,413), (24597,477), (19798,512)] (by decide +kernel)
private theorem r50096 : OptReplay.Span certDb 50096 50097 :=
  OptReplay.advanceRup certDb 50096 [(48587,280), (50093,329), (446,377), (7416,200), (7443,248), (48597,336), (658,321), (5061,313), (5065,305), (7409,192), (41271,176), (939,217), (6180,161), (14040,512)] (by decide +kernel)
private theorem r50097 : OptReplay.Span certDb 50097 50098 :=
  OptReplay.advanceRup certDb 50097 [(23222,99), (41852,476), (49010,445), (25273,512)] (by decide +kernel)
private theorem r50098 : OptReplay.Span certDb 50098 50099 :=
  OptReplay.advanceRup certDb 50098 [(742,289), (38966,361), (7381,160), (7435,232), (5504,512)] (by decide +kernel)
private theorem r50099 : OptReplay.Span certDb 50099 50100 :=
  OptReplay.advanceRup certDb 50099 [(46831,193), (41895,233), (7409,320), (47470,137), (7435,360), (36684,265), (7360,512)] (by decide +kernel)
private theorem r50100 : OptReplay.Span certDb 50100 50101 :=
  OptReplay.advanceRup certDb 50100 [(4555,263), (47832,327), (13939,2), (7319,66), (37808,512)] (by decide +kernel)
private theorem r50101 : OptReplay.Span certDb 50101 50102 :=
  OptReplay.advanceRup certDb 50101 [(37808,67), (45097,11), (7319,326), (7278,270), (4549,512)] (by decide +kernel)
private theorem r50102 : OptReplay.Span certDb 50102 50103 :=
  OptReplay.advanceRup certDb 50102 [(5831,221), (5846,141), (46220,512)] (by decide +kernel)
private theorem r50103 : OptReplay.Span certDb 50103 50104 :=
  OptReplay.advanceRup certDb 50103 [(34536,445), (23170,491), (1245,442), (1260,492), (46690,437), (40567,512)] (by decide +kernel)
private theorem r50104 : OptReplay.Span certDb 50104 50105 :=
  OptReplay.advanceRup certDb 50104 [(786,221), (34114,141), (35935,512)] (by decide +kernel)
private theorem r50105 : OptReplay.Span certDb 50105 50106 :=
  OptReplay.advanceRup certDb 50105 [(800,233), (7435,360), (545,265), (539,329), (7360,136), (7416,200), (5551,512)] (by decide +kernel)
private theorem r50106 : OptReplay.Span certDb 50106 50107 :=
  OptReplay.advanceRup certDb 50106 [(809,249), (884,233), (1010,177), (7443,376), (7435,360), (41271,304), (36555,512)] (by decide +kernel)
private theorem r50107 : OptReplay.Span certDb 50107 50108 :=
  OptReplay.advanceRup certDb 50107 [(5835,229), (5850,221), (1025,141), (17521,246), (1258,230), (35935,512)] (by decide +kernel)
private theorem r50108 : OptReplay.Span certDb 50108 50109 :=
  OptReplay.advanceRup certDb 50108 [(1059,31), (34721,103), (26813,87), (1057,47), (35024,95), (49275,206), (17516,231), (47105,159), (1258,228), (1237,156), (19139,175), (43075,512)] (by decide +kernel)
private theorem r50109 : OptReplay.Span certDb 50109 50110 :=
  OptReplay.advanceRup certDb 50109 [(38363,411), (46540,466), (27415,427), (45653,512)] (by decide +kernel)
private theorem r50110 : OptReplay.Span certDb 50110 50111 :=
  OptReplay.advanceRup certDb 50110 [(786,221), (34114,141), (8882,512)] (by decide +kernel)
private theorem r50111 : OptReplay.Span certDb 50111 50112 :=
  OptReplay.advanceRup certDb 50111 [(7409,192), (50087,305), (5920,177), (41271,512)] (by decide +kernel)
private theorem r50112 : OptReplay.Span certDb 50112 50113 :=
  OptReplay.advanceRup certDb 50112 [(41326,321), (41666,329), (7409,192), (7416,200), (5548,512)] (by decide +kernel)
private theorem r50113 : OptReplay.Span certDb 50113 50114 :=
  OptReplay.advanceRup certDb 50113 [(810,153), (800,233), (805,217), (7377,280), (7435,360), (50112,257), (41299,128), (50099,201), (47469,137), (7362,512)] (by decide +kernel)
private theorem r50114 : OptReplay.Span certDb 50114 50115 :=
  OptReplay.advanceRup certDb 50114 [(1240,164), (37568,512)] (by decide +kernel)
private theorem r50115 : OptReplay.Span certDb 50115 50116 :=
  OptReplay.advanceRup certDb 50115 [(40510,255), (863,151), (862,175), (37182,223), (42333,247), (860,199), (41285,214), (1255,220), (36486,207), (50114,166), (38836,143), (5785,231), (1258,228), (44614,204), (35259,512)] (by decide +kernel)
private theorem r50116 : OptReplay.Span certDb 50116 50117 :=
  OptReplay.advanceRup certDb 50116 [(7409,192), (23607,241), (46831,201), (7439,368), (7416,328), (21885,297), (24840,272), (41725,512)] (by decide +kernel)
private theorem r50117 : OptReplay.Span certDb 50117 50118 :=
  OptReplay.advanceRup certDb 50117 [(41269,214), (40102,23), (50013,95), (48744,126), (1255,220), (50068,39), (20166,47), (50008,236), (1243,172), (5639,245), (5850,213), (50012,512)] (by decide +kernel)
private theorem r50118 : OptReplay.Span certDb 50118 50119 :=
  OptReplay.advanceRup certDb 50118 [(44870,71), (42059,23), (1255,220), (36206,7), (48744,126), (50074,54), (24962,512)] (by decide +kernel)
private theorem r50119 : OptReplay.Span certDb 50119 50120 :=
  OptReplay.advanceRup certDb 50119 [(39519,23), (6714,111), (24027,103), (25142,512)] (by decide +kernel)
private theorem r50120 : OptReplay.Span certDb 50120 50121 :=
  OptReplay.advanceRup certDb 50120 [(50119,95), (20165,47), (50118,512)] (by decide +kernel)
private theorem r50121 : OptReplay.Span certDb 50121 50122 :=
  OptReplay.advanceRup certDb 50121 [(7368,158), (45819,238), (41269,214), (41929,166), (1249,78), (5945,231), (50117,119), (1264,244), (50119,95), (1255,220), (50120,38), (834,141), (6878,103), (36459,156), (1258,228), (5659,512)] (by decide +kernel)
private theorem r50122 : OptReplay.Span certDb 50122 50123 :=
  OptReplay.advanceRup certDb 50122 [(48746,99), (44255,91), (44219,43), (37706,27), (35067,107), (36966,83), (34536,509), (49168,35), (48112,512)] (by decide +kernel)
private theorem r50123 : OptReplay.Span certDb 50123 50124 :=
  OptReplay.advanceRup certDb 50123 [(21564,3), (35847,107), (7306,50), (40774,27), (37569,34), (33436,19), (25395,512)] (by decide +kernel)
private theorem r50124 : OptReplay.Span certDb 50124 50125 :=
  OptReplay.advanceRup certDb 50124 [(4855,339), (4888,299), (47682,331), (7491,512)] (by decide +kernel)
private theorem r50125 : OptReplay.Span certDb 50125 50126 :=
  OptReplay.advanceRup certDb 50125 [(36555,361), (443,313), (4723,353), (3732,281), (36302,411), (21399,512)] (by decide +kernel)
private theorem r50126 : OptReplay.Span certDb 50126 50127 :=
  OptReplay.advanceRup certDb 50126 [(25258,443), (99,491), (14118,512)] (by decide +kernel)
private theorem r50127 : OptReplay.Span certDb 50127 50128 :=
  OptReplay.advanceRup certDb 50127 [(810,153), (44778,177), (14036,512)] (by decide +kernel)
private theorem r50128 : OptReplay.Span certDb 50128 50129 :=
  OptReplay.advanceRup certDb 50128 [(25714,461), (27328,445), (87,397), (1248,74), (1245,58), (47716,123), (27345,91), (7329,512)] (by decide +kernel)
private theorem r50129 : OptReplay.Span certDb 50129 50130 :=
  OptReplay.advanceRup certDb 50129 [(41778,405), (36692,445), (2910,413), (36866,512)] (by decide +kernel)
private theorem r50130 : OptReplay.Span certDb 50130 50131 :=
  OptReplay.advanceRup certDb 50130 [(23604,217), (35389,209), (40625,225), (39216,129), (7421,240), (7350,152), (40226,512)] (by decide +kernel)
private theorem r50131 : OptReplay.Span certDb 50131 50132 :=
  OptReplay.advanceRup certDb 50131 [(23604,217), (35389,209), (50130,232), (7421,240), (843,512)] (by decide +kernel)
private theorem r50132 : OptReplay.Span certDb 50132 50133 :=
  OptReplay.advanceRup certDb 50132 [(48895,145), (882,185), (5921,153), (7371,512)] (by decide +kernel)
private theorem r50133 : OptReplay.Span certDb 50133 50134 :=
  OptReplay.advanceRup certDb 50133 [(910,225), (1042,153), (49845,512)] (by decide +kernel)
private theorem r50134 : OptReplay.Span certDb 50134 50135 :=
  OptReplay.advanceRup certDb 50134 [(39211,149), (792,189), (44689,141), (7365,512)] (by decide +kernel)
private theorem r50135 : OptReplay.Span certDb 50135 50136 :=
  OptReplay.advanceRup certDb 50135 [(6915,99), (46583,512)] (by decide +kernel)
private theorem r50136 : OptReplay.Span certDb 50136 50137 :=
  OptReplay.advanceRup certDb 50136 [(37976,466), (38363,395), (21380,418), (48766,90), (48923,512)] (by decide +kernel)
private theorem r50137 : OptReplay.Span certDb 50137 50138 :=
  OptReplay.advanceRup certDb 50137 [(24629,275), (38303,267), (606,347), (649,259), (25684,282), (43317,379), (23801,371), (7524,504), (7463,362), (25250,299), (31144,512)] (by decide +kernel)
private theorem r50138 : OptReplay.Span certDb 50138 50139 :=
  OptReplay.advanceRup certDb 50138 [(2432,393), (1651,505), (35117,441), (7460,266), (7524,378), (28581,481), (3555,355), (7518,512)] (by decide +kernel)
private theorem r50139 : OptReplay.Span certDb 50139 50140 :=
  OptReplay.advanceRup certDb 50139 [(614,347), (25125,259), (733,299), (5039,339), (38656,355), (14086,424), (7518,480), (2401,512)] (by decide +kernel)
private theorem r50140 : OptReplay.Span certDb 50140 50141 :=
  OptReplay.advanceRup certDb 50140 [(28597,507), (14086,298), (48194,347), (44170,371), (14127,512)] (by decide +kernel)
private theorem r50141 : OptReplay.Span certDb 50141 50142 :=
  OptReplay.advanceRup certDb 50141 [(28597,507), (50138,449), (50139,267), (7460,392), (25231,505), (7524,378), (168,425), (2421,473), (7518,480), (7504,330), (2414,417), (25782,440), (2064,497), (50140,258), (3569,347), (23807,371), (14127,512)] (by decide +kernel)
private theorem r50142 : OptReplay.Span certDb 50142 50143 :=
  OptReplay.advanceRup certDb 50142 [(28597,507), (50138,449), (50139,267), (7460,392), (25231,505), (168,425), (7524,378), (50141,354), (572,259), (29321,307), (3534,347), (14086,298), (47659,330), (22545,512)] (by decide +kernel)
private theorem r50143 : OptReplay.Span certDb 50143 50144 :=
  OptReplay.advanceRup certDb 50143 [(28597,507), (50138,449), (50142,384), (33988,393), (66,505), (47514,481), (7460,266), (7524,378), (7518,354), (3555,512)] (by decide +kernel)
private theorem r50144 : OptReplay.Span certDb 50144 50145 :=
  OptReplay.advanceRup certDb 50144 [(28597,507), (614,347), (25125,259), (733,299), (38656,338), (19550,505), (3582,379), (7524,512)] (by decide +kernel)
private theorem r50145 : OptReplay.Span certDb 50145 50146 :=
  OptReplay.advanceRup certDb 50145 [(50144,291), (7478,416), (28597,507), (7524,504), (1678,481), (19550,298), (37809,371), (4682,283), (47456,346), (21405,482), (23566,323), (28486,451), (7502,512)] (by decide +kernel)
private theorem r50146 : OptReplay.Span certDb 50146 50147 :=
  OptReplay.advanceRup certDb 50146 [(7460,266), (50144,291), (7478,416), (39032,385), (28597,507), (7524,504), (23415,409), (23598,449), (50145,258), (38506,307), (23636,347), (4011,371), (47456,512)] (by decide +kernel)
private theorem r50147 : OptReplay.Span certDb 50147 50148 :=
  OptReplay.advanceRup certDb 50147 [(7460,266), (50144,291), (7478,416), (39032,385), (50146,378), (24480,259), (3553,299), (14086,424), (2646,481), (2959,449), (21861,409), (45764,512)] (by decide +kernel)
private theorem r50148 : OptReplay.Span certDb 50148 50149 :=
  OptReplay.advanceRup certDb 50148 [(19934,443), (37270,491), (23960,91), (1254,476), (34305,509), (24323,445), (1245,58), (37613,469), (40173,404), (1251,82), (18081,461), (40041,512)] (by decide +kernel)
private theorem r50149 : OptReplay.Span certDb 50149 50150 :=
  OptReplay.advanceRup certDb 50149 [(40041,460), (27298,512)] (by decide +kernel)
private theorem r50150 : OptReplay.Span certDb 50150 50151 :=
  OptReplay.advanceRup certDb 50150 [(45723,389), (27344,498), (34305,509), (27629,397), (40256,453), (24323,445), (1245,58), (50149,405), (7533,468), (1233,18), (27224,501), (34949,98), (36813,512)] (by decide +kernel)
private theorem r50151 : OptReplay.Span certDb 50151 50152 :=
  OptReplay.advanceRup certDb 50151 [(837,165), (779,221), (50031,140), (5404,189), (8515,197), (7387,512)] (by decide +kernel)
private theorem r50152 : OptReplay.Span certDb 50152 50153 :=
  OptReplay.advanceRup certDb 50152 [(27224,477), (45649,410), (27344,498), (41450,34), (27328,493), (36692,453), (31579,106), (26675,59), (6805,91), (44775,512)] (by decide +kernel)
private theorem r50153 : OptReplay.Span certDb 50153 50154 :=
  OptReplay.advanceRup certDb 50153 [(1006,157), (5650,245), (5866,213), (34610,205), (43666,512)] (by decide +kernel)
private theorem r50154 : OptReplay.Span certDb 50154 50155 :=
  OptReplay.advanceRup certDb 50154 [(7426,216), (5533,145), (806,153), (7369,400), (36879,512)] (by decide +kernel)
private theorem r50155 : OptReplay.Span certDb 50155 50156 :=
  OptReplay.advanceRup certDb 50155 [(45711,421), (1941,501), (2920,437), (7554,512)] (by decide +kernel)
private theorem r50156 : OptReplay.Span certDb 50156 50157 :=
  OptReplay.advanceRup certDb 50156 [(46743,444), (37457,512)] (by decide +kernel)
private theorem r50157 : OptReplay.Span certDb 50157 50158 :=
  OptReplay.advanceRup certDb 50157 [(5699,245), (46210,512)] (by decide +kernel)
private theorem r50158 : OptReplay.Span certDb 50158 50159 :=
  OptReplay.advanceRup certDb 50158 [(277,401), (33470,392), (7369,144), (2960,425), (6209,169), (7390,512)] (by decide +kernel)
private theorem r50159 : OptReplay.Span certDb 50159 50160 :=
  OptReplay.advanceRup certDb 50159 [(1007,149), (50031,245), (782,237), (7365,512)] (by decide +kernel)
private theorem r50160 : OptReplay.Span certDb 50160 50161 :=
  OptReplay.advanceRup certDb 50160 [(5554,161), (5555,145), (7380,416), (7369,400), (2648,512)] (by decide +kernel)
private theorem r50161 : OptReplay.Span certDb 50161 50162 :=
  OptReplay.advanceRup certDb 50161 [(32710,417), (50158,161), (7380,512)] (by decide +kernel)
private theorem r50162 : OptReplay.Span certDb 50162 50163 :=
  OptReplay.advanceRup certDb 50162 [(45764,425), (7430,224), (7390,168), (6025,512)] (by decide +kernel)
private theorem r50163 : OptReplay.Span certDb 50163 50164 :=
  OptReplay.advanceRup certDb 50163 [(2648,401), (2646,425), (7369,144), (7390,168), (6209,512)] (by decide +kernel)
private theorem r50164 : OptReplay.Span certDb 50164 50165 :=
  OptReplay.advanceRup certDb 50164 [(7376,152), (5560,249), (6209,145), (6025,225), (1029,129), (7369,400), (27696,385), (1679,505), (16637,512)] (by decide +kernel)
private theorem r50165 : OptReplay.Span certDb 50165 50166 :=
  OptReplay.advanceRup certDb 50165 [(47164,123), (38690,3), (7270,26), (6803,43), (27665,459), (7059,51), (41834,512)] (by decide +kernel)
private theorem r50166 : OptReplay.Span certDb 50166 50167 :=
  OptReplay.advanceRup certDb 50166 [(27224,477), (41778,405), (45717,485), (50155,413), (93,437), (7548,444), (1873,493), (46235,397), (7543,460), (41450,34), (24641,19), (1233,402), (46595,395), (21380,426), (48758,106), (22665,115), (49394,75), (47164,123), (26100,509), (50156,429), (45725,99), (50165,91), (7329,82), (1257,482), (46584,411), (45723,451), (32628,467), (38690,3), (7270,26), (17888,498), (47542,43), (26226,512)] (by decide +kernel)
private theorem r50167 : OptReplay.Span certDb 50167 50168 :=
  OptReplay.advanceRup certDb 50167 [(45717,485), (50155,413), (1873,493), (49394,75), (46235,397), (27224,477), (7543,460), (41778,405), (93,437), (7548,444), (50156,429), (26100,509), (41450,34), (24641,19), (45725,99), (1233,402), (46595,395), (21380,426), (48758,106), (50165,91), (1254,474), (50166,458), (37270,491), (23509,499), (31529,50), (31596,512)] (by decide +kernel)
private theorem r50168 : OptReplay.Span certDb 50168 50169 :=
  OptReplay.advanceRup certDb 50168 [(1233,402), (46595,395), (7548,444), (1254,474), (31634,443), (2809,411), (2366,491), (38358,499), (1236,26), (1260,106), (49107,123), (22665,115), (31996,42), (7329,82), (16462,10), (34942,512)] (by decide +kernel)
private theorem r50169 : OptReplay.Span certDb 50169 50170 :=
  OptReplay.advanceRup certDb 50169 [(44651,123), (1233,402), (46595,395), (22665,115), (26203,11), (38400,99), (1257,482), (2350,491), (102,499), (16462,512)] (by decide +kernel)
private theorem r50170 : OptReplay.Span certDb 50170 50171 :=
  OptReplay.advanceRup certDb 50170 [(1233,402), (50168,90), (50169,107), (1260,490), (48762,42), (2366,475), (2350,483), (22634,115), (1257,98), (32532,512)] (by decide +kernel)
private theorem r50171 : OptReplay.Span certDb 50171 50172 :=
  OptReplay.advanceRup certDb 50171 [(646,339), (32336,267), (41782,379), (7460,264), (45751,323), (7524,376), (7502,320), (28549,512)] (by decide +kernel)
private theorem r50172 : OptReplay.Span certDb 50172 50173 :=
  OptReplay.advanceRup certDb 50172 [(32469,257), (21378,512)] (by decide +kernel)
private theorem r50173 : OptReplay.Span certDb 50173 50174 :=
  OptReplay.advanceRup certDb 50173 [(44646,362), (3963,512)] (by decide +kernel)
private theorem r50174 : OptReplay.Span certDb 50174 50175 :=
  OptReplay.advanceRup certDb 50174 [(34639,336), (23662,512)] (by decide +kernel)
private theorem r50175 : OptReplay.Span certDb 50175 50176 :=
  OptReplay.advanceRup certDb 50175 [(48300,297), (4118,345), (25752,265), (7488,298), (7516,346), (7460,266), (45392,512)] (by decide +kernel)
private theorem r50176 : OptReplay.Span certDb 50176 50177 :=
  OptReplay.advanceRup certDb 50176 [(32268,377), (40796,265), (29511,305), (7524,378), (7460,266), (21379,306), (27312,512)] (by decide +kernel)
private theorem r50177 : OptReplay.Span certDb 50177 50178 :=
  OptReplay.advanceRup certDb 50177 [(27312,379), (4883,299), (4876,315), (7524,376), (7488,296), (7500,312), (443,512)] (by decide +kernel)
private theorem r50178 : OptReplay.Span certDb 50178 50179 :=
  OptReplay.advanceRup certDb 50178 [(4026,371), (49315,315), (7522,368), (7500,312), (4156,512)] (by decide +kernel)
private theorem r50179 : OptReplay.Span certDb 50179 50180 :=
  OptReplay.advanceRup certDb 50179 [(22399,507), (29417,329), (40796,345), (28492,257), (7508,330), (7516,346), (21378,258), (4866,275), (3558,379), (4864,299), (7470,272), (7524,376), (7488,296), (3725,512)] (by decide +kernel)
private theorem r50180 : OptReplay.Span certDb 50180 50181 :=
  OptReplay.advanceRup certDb 50180 [(22399,507), (47609,313), (24052,512)] (by decide +kernel)
private theorem r50181 : OptReplay.Span certDb 50181 50182 :=
  OptReplay.advanceRup certDb 50181 [(4925,313), (39996,369), (7500,314), (7522,370), (4052,512)] (by decide +kernel)
private theorem r50182 : OptReplay.Span certDb 50182 50183 :=
  OptReplay.advanceRup certDb 50182 [(5021,339), (32436,379), (4052,371), (7512,512)] (by decide +kernel)
private theorem r50183 : OptReplay.Span certDb 50183 50184 :=
  OptReplay.advanceRup certDb 50183 [(48709,3), (1105,11), (25649,35), (7268,42), (7280,26), (24608,99), (32756,107), (34876,466), (1257,482), (34750,512)] (by decide +kernel)
private theorem r50184 : OptReplay.Span certDb 50184 50185 :=
  OptReplay.advanceRup certDb 50184 [(42777,83), (50156,429), (45717,485), (50155,413), (45711,421), (50183,115), (25271,444), (7329,122), (2735,477), (24334,493), (31609,59), (47164,35), (43463,67), (7298,512)] (by decide +kernel)
private theorem r50185 : OptReplay.Span certDb 50185 50186 :=
  OptReplay.advanceRup certDb 50185 [(50156,429), (45717,485), (50155,413), (46235,397), (26100,509), (262,453), (41778,405), (7542,500), (7568,460), (40345,477), (93,437), (50167,418), (50168,512)] (by decide +kernel)
private theorem r50186 : OptReplay.Span certDb 50186 50187 :=
  OptReplay.advanceRup certDb 50186 [(45717,485), (50155,413), (49394,75), (50185,18), (50184,512)] (by decide +kernel)
private theorem r50187 : OptReplay.Span certDb 50187 50188 :=
  OptReplay.advanceRup certDb 50187 [(50186,492), (1873,501), (23507,461), (45711,421), (50156,429), (26100,509), (41698,476), (41778,405), (45717,485), (50155,413), (49577,436), (49571,445), (46235,397), (40594,427), (1242,42), (22347,11), (43700,123), (262,453), (50184,74), (31510,107), (32611,99), (49469,512)] (by decide +kernel)
private theorem r50188 : OptReplay.Span certDb 50188 50189 :=
  OptReplay.advanceRup certDb 50188 [(50156,429), (45717,485), (50155,413), (46235,397), (26100,509), (45723,451), (45711,421), (41778,405), (50186,492), (1873,501), (49577,436), (23507,461), (41698,476), (49571,445), (40594,427), (1242,42), (25186,499), (1263,114), (50187,19), (1233,402), (46595,395), (37733,467), (21380,418), (37976,506), (234,443), (1567,483), (17844,512)] (by decide +kernel)
private theorem r50189 : OptReplay.Span certDb 50189 50190 :=
  OptReplay.advanceRup certDb 50189 [(45723,451), (37733,467), (46595,395), (50188,90), (50156,429), (45717,485), (50155,413), (46235,397), (26100,509), (45711,421), (41778,405), (7554,436), (23507,461), (7542,492), (41698,476), (49571,445), (40594,427), (25186,499), (21380,418), (37976,506), (1263,114), (234,443), (2809,411), (2366,491), (1567,483), (36772,58), (31525,512)] (by decide +kernel)
private theorem r50190 : OptReplay.Span certDb 50190 50191 :=
  OptReplay.advanceRup certDb 50190 [(50156,429), (45717,485), (50155,413), (46235,397), (26100,509), (41778,405), (1233,402), (50189,500), (93,437), (27224,477), (1873,493), (50167,418), (50170,512)] (by decide +kernel)
private theorem r50191 : OptReplay.Span certDb 50191 50192 :=
  OptReplay.advanceRup certDb 50191 [(47039,411), (2366,491), (1236,26), (1260,106), (6806,512)] (by decide +kernel)
private theorem r50192 : OptReplay.Span certDb 50192 50193 :=
  OptReplay.advanceRup certDb 50192 [(50190,18), (50188,90), (45717,485), (50155,413), (46235,397), (41778,405), (93,437), (27224,477), (1873,493), (50167,418), (7548,444), (7543,460), (234,443), (38358,499), (24641,35), (49101,42), (50191,403), (22399,507), (38359,466), (31285,459), (2590,483), (17963,512)] (by decide +kernel)
private theorem r50193 : OptReplay.Span certDb 50193 50194 :=
  OptReplay.advanceRup certDb 50193 [(50156,429), (45717,485), (50155,413), (46235,397), (26100,509), (45723,451), (45711,421), (41778,405), (50188,90), (50190,18), (46480,11), (50192,501), (7554,436), (23507,461), (7542,492), (41698,476), (50189,403), (49571,445), (40594,427), (47035,59), (37179,459), (43701,114), (27222,75), (1248,512)] (by decide +kernel)
private theorem r50194 : OptReplay.Span certDb 50194 50195 :=
  OptReplay.advanceRup certDb 50194 [(50156,429), (45717,485), (50155,413), (46235,397), (26100,509), (45711,421), (41778,405), (7554,436), (23507,461), (7542,492), (41698,476), (49571,445), (40594,427), (1242,42), (22347,11), (49005,35), (43701,114), (1239,418), (50041,75), (1248,458), (23356,59), (40595,411), (44185,90), (1236,26), (23782,512)] (by decide +kernel)
private theorem r50195 : OptReplay.Span certDb 50195 50196 :=
  OptReplay.advanceRup certDb 50195 [(38844,344), (4696,353), (716,273), (44663,512)] (by decide +kernel)
private theorem r50196 : OptReplay.Span certDb 50196 50197 :=
  OptReplay.advanceRup certDb 50196 [(610,323), (37929,299), (4637,355), (7502,320), (7488,296), (7518,352), (40797,512)] (by decide +kernel)
private theorem r50197 : OptReplay.Span certDb 50197 50198 :=
  OptReplay.advanceRup certDb 50197 [(4876,315), (48557,339), (4883,299), (7500,312), (31147,378), (7488,296), (17732,355), (4109,353), (7518,512)] (by decide +kernel)
private theorem r50198 : OptReplay.Span certDb 50198 50199 :=
  OptReplay.advanceRup certDb 50198 [(50182,299), (4052,371), (7488,296), (7522,368), (50181,257), (38834,281), (18545,512)] (by decide +kernel)
private theorem r50199 : OptReplay.Span certDb 50199 50200 :=
  OptReplay.advanceRup certDb 50199 [(40625,193), (5924,233), (14067,512)] (by decide +kernel)
private theorem r50200 : OptReplay.Span certDb 50200 50201 :=
  OptReplay.advanceRup certDb 50200 [(5897,233), (6094,193), (14067,512)] (by decide +kernel)
private theorem r50201 : OptReplay.Span certDb 50201 50202 :=
  OptReplay.advanceRup certDb 50201 [(49303,247), (1264,118), (49339,214), (37108,63), (915,223), (1246,190), (1255,94), (37192,111), (5808,239), (1261,512)] (by decide +kernel)
private theorem r50202 : OptReplay.Span certDb 50202 50203 :=
  OptReplay.advanceRup certDb 50202 [(48154,267), (35372,379), (31812,291), (483,339), (7524,506), (21868,467), (38362,427), (7510,336), (21386,296), (656,512)] (by decide +kernel)
private theorem r50203 : OptReplay.Span certDb 50203 50204 :=
  OptReplay.advanceRup certDb 50203 [(43454,265), (5053,289), (31130,512)] (by decide +kernel)
private theorem r50204 : OptReplay.Span certDb 50204 50205 :=
  OptReplay.advanceRup certDb 50204 [(7476,282), (49375,347), (47018,275), (5164,331), (45742,370), (49448,363), (21389,314), (32799,512)] (by decide +kernel)
private theorem r50205 : OptReplay.Span certDb 50205 50206 :=
  OptReplay.advanceRup certDb 50205 [(26553,307), (38399,512)] (by decide +kernel)
private theorem r50206 : OptReplay.Span certDb 50206 50207 :=
  OptReplay.advanceRup certDb 50206 [(652,339), (50204,280), (7479,352), (19876,512)] (by decide +kernel)
private theorem r50207 : OptReplay.Span certDb 50207 50208 :=
  OptReplay.advanceRup certDb 50207 [(38359,402), (3211,512)] (by decide +kernel)
private theorem r50208 : OptReplay.Span certDb 50208 50209 :=
  OptReplay.advanceRup certDb 50208 [(26552,257), (441,297), (7460,392), (7447,288), (27887,353), (28467,449), (3708,305), (7518,480), (21379,432), (19407,512)] (by decide +kernel)
private theorem r50209 : OptReplay.Span certDb 50209 50210 :=
  OptReplay.advanceRup certDb 50209 [(40354,173), (47012,213), (7396,180), (838,245), (1007,189), (48832,133), (7355,252), (5427,237), (5453,221), (50201,512)] (by decide +kernel)
private theorem r50210 : OptReplay.Span certDb 50210 50211 :=
  OptReplay.advanceRup certDb 50210 [(49069,132), (48832,188), (1007,181), (5406,245), (7386,512)] (by decide +kernel)
private theorem r50211 : OptReplay.Span certDb 50211 50212 :=
  OptReplay.advanceRup certDb 50211 [(21382,482), (7476,282), (102,499), (45536,371), (7522,512)] (by decide +kernel)
private theorem r50212 : OptReplay.Span certDb 50212 50213 :=
  OptReplay.advanceRup certDb 50212 [(32613,443), (49881,459), (3211,427), (48766,90), (2809,475), (2622,483), (37976,466), (48924,26), (47581,512)] (by decide +kernel)
private theorem r50213 : OptReplay.Span certDb 50213 50214 :=
  OptReplay.advanceRup certDb 50213 [(786,213), (5452,181), (5454,173), (7396,512)] (by decide +kernel)
private theorem r50214 : OptReplay.Span certDb 50214 50215 :=
  OptReplay.advanceRup certDb 50214 [(43644,212), (47012,512)] (by decide +kernel)
private theorem r50215 : OptReplay.Span certDb 50215 50216 :=
  OptReplay.advanceRup certDb 50215 [(7374,148), (50214,512)] (by decide +kernel)
private theorem r50216 : OptReplay.Span certDb 50216 50217 :=
  OptReplay.advanceRup certDb 50216 [(50215,180), (902,229), (43653,173), (7366,140), (839,245), (50201,207), (1249,78), (7413,196), (6197,149), (1252,86), (49339,246), (41269,174), (35813,23), (1145,95), (1167,71), (17275,110), (1234,150), (44485,63), (33360,191), (1246,512)] (by decide +kernel)
private theorem r50217 : OptReplay.Span certDb 50217 50218 :=
  OptReplay.advanceRup certDb 50217 [(50213,221), (43653,173), (7366,140), (46669,189), (839,245), (50215,180), (902,229), (5425,237), (5463,213), (7413,196), (50201,207), (6197,149), (1249,78), (50216,214), (49928,175), (50012,151), (1243,46), (1234,22), (7160,31), (35963,246), (1237,158), (36435,512)] (by decide +kernel)
private theorem r50218 : OptReplay.Span certDb 50218 50219 :=
  OptReplay.advanceRup certDb 50218 [(40102,119), (7153,15), (50119,95), (22842,512)] (by decide +kernel)
private theorem r50219 : OptReplay.Span certDb 50219 50220 :=
  OptReplay.advanceRup certDb 50219 [(4960,295), (4221,367), (7381,166), (7435,238), (5806,512)] (by decide +kernel)
private theorem r50220 : OptReplay.Span certDb 50220 50221 :=
  OptReplay.advanceRup certDb 50220 [(42895,78), (44872,512)] (by decide +kernel)
private theorem r50221 : OptReplay.Span certDb 50221 50222 :=
  OptReplay.advanceRup certDb 50221 [(40784,509), (32654,501), (45804,397), (41698,389), (7572,468), (24325,512)] (by decide +kernel)
private theorem r50222 : OptReplay.Span certDb 50222 50223 :=
  OptReplay.advanceRup certDb 50222 [(42061,239), (917,199), (14073,512)] (by decide +kernel)
private theorem r50223 : OptReplay.Span certDb 50223 50224 :=
  OptReplay.advanceRup certDb 50223 [(7400,436), (43724,492), (37379,429), (31258,501), (46690,509), (25424,421), (14054,236), (14037,228), (33008,512)] (by decide +kernel)
private theorem r50224 : OptReplay.Span certDb 50224 50225 :=
  OptReplay.advanceRup certDb 50224 [(49275,206), (40393,143), (48938,167), (5384,175), (41292,512)] (by decide +kernel)
private theorem r50225 : OptReplay.Span certDb 50225 50226 :=
  OptReplay.advanceRup certDb 50225 [(49994,421), (7434,488), (7380,416), (25749,497), (1664,393), (14022,512)] (by decide +kernel)
private theorem r50226 : OptReplay.Span certDb 50226 50227 :=
  OptReplay.advanceRup certDb 50226 [(7434,488), (14022,496), (25749,512)] (by decide +kernel)
private theorem r50227 : OptReplay.Span certDb 50227 50228 :=
  OptReplay.advanceRup certDb 50227 [(7408,448), (19060,385), (23598,465), (14004,512)] (by decide +kernel)
private theorem r50228 : OptReplay.Span certDb 50228 50229 :=
  OptReplay.advanceRup certDb 50228 [(902,165), (49868,512)] (by decide +kernel)
private theorem r50229 : OptReplay.Span certDb 50229 50230 :=
  OptReplay.advanceRup certDb 50229 [(7408,448), (50227,392), (33529,417), (2842,473), (3142,441), (16688,512)] (by decide +kernel)
private theorem r50230 : OptReplay.Span certDb 50230 50231 :=
  OptReplay.advanceRup certDb 50230 [(25749,497), (7380,416), (1664,393), (1658,449), (14022,404), (7408,452), (40140,460), (26557,512)] (by decide +kernel)
private theorem r50231 : OptReplay.Span certDb 50231 50232 :=
  OptReplay.advanceRup certDb 50231 [(40406,389), (27529,397), (7532,512)] (by decide +kernel)
private theorem r50232 : OptReplay.Span certDb 50232 50233 :=
  OptReplay.advanceRup certDb 50232 [(48452,405), (50231,420), (40172,468), (47445,453), (7408,448), (50227,392), (43931,489), (33529,417), (2842,473), (3142,441), (14054,508), (24358,445), (29,477), (16688,512)] (by decide +kernel)
private theorem r50233 : OptReplay.Span certDb 50233 50234 :=
  OptReplay.advanceRup certDb 50233 [(46489,413), (7376,408), (1659,449), (1662,433), (7408,452), (7400,436), (3122,512)] (by decide +kernel)
private theorem r50234 : OptReplay.Span certDb 50234 50235 :=
  OptReplay.advanceRup certDb 50234 [(48908,205), (5672,229), (7413,512)] (by decide +kernel)
private theorem r50235 : OptReplay.Span certDb 50235 50236 :=
  OptReplay.advanceRup certDb 50235 [(34380,213), (35014,133), (7354,512)] (by decide +kernel)
private theorem r50236 : OptReplay.Span certDb 50236 50237 :=
  OptReplay.advanceRup certDb 50236 [(981,205), (936,221), (47566,181), (42107,252), (49281,188), (791,512)] (by decide +kernel)
private theorem r50237 : OptReplay.Span certDb 50237 50238 :=
  OptReplay.advanceRup certDb 50237 [(48832,188), (47058,229), (5700,245), (45994,512)] (by decide +kernel)
private theorem r50238 : OptReplay.Span certDb 50238 50239 :=
  OptReplay.advanceRup certDb 50238 [(44934,238), (5786,231), (5618,247), (8600,167), (41267,512)] (by decide +kernel)
private theorem r50239 : OptReplay.Span certDb 50239 50240 :=
  OptReplay.advanceRup certDb 50239 [(1252,214), (49050,247), (1237,30), (1264,118), (8904,126), (1059,7), (39869,39), (33605,512)] (by decide +kernel)
private theorem r50240 : OptReplay.Span certDb 50240 50241 :=
  OptReplay.advanceRup certDb 50240 [(1252,214), (50239,158), (44934,238), (41792,23), (5786,231), (5618,247), (34164,126), (1264,118), (50068,39), (1046,103), (23457,55), (41272,512)] (by decide +kernel)
private theorem r50241 : OptReplay.Span certDb 50241 50242 :=
  OptReplay.advanceRup certDb 50241 [(1252,214), (49928,175), (45001,255), (43521,247), (32964,126), (37092,118), (43571,94), (1047,512)] (by decide +kernel)
private theorem r50242 : OptReplay.Span certDb 50242 50243 :=
  OptReplay.advanceRup certDb 50242 [(1252,214), (50012,151), (7424,220), (50241,207), (1249,78), (50239,158), (50240,62), (44934,238), (41792,23), (5786,231), (5618,247), (34164,126), (50238,143), (44870,71), (47530,118), (1046,103), (44614,512)] (by decide +kernel)
private theorem r50243 : OptReplay.Span certDb 50243 50244 :=
  OptReplay.advanceRup certDb 50243 [(6173,205), (1249,78), (47012,213), (1252,214), (49928,175), (45001,255), (1007,181), (874,237), (1009,157), (50237,133), (791,253), (5700,245), (1008,165), (7424,220), (7355,228), (8641,141), (50242,191), (7399,238), (41929,166), (991,197), (1264,118), (8904,126), (44615,71), (40102,23), (36983,39), (1045,111), (7272,6), (33605,31), (48952,512)] (by decide +kernel)
private theorem r50244 : OptReplay.Span certDb 50244 50245 :=
  OptReplay.advanceRup certDb 50244 [(50012,244), (48998,238), (863,191), (50006,231), (45814,207), (822,247), (49959,143), (49928,175), (1249,78), (50121,63), (1246,188), (39517,221), (33812,237), (1255,94), (47568,181), (1145,87), (50013,119), (7396,172), (33782,126), (5668,229), (24024,38), (1258,102), (41374,512)] (by decide +kernel)
private theorem r50245 : OptReplay.Span certDb 50245 50246 :=
  OptReplay.advanceRup certDb 50245 [(791,253), (5668,229), (5674,221), (6164,197), (8904,126), (1258,102), (1255,94), (44532,111), (6259,71), (8901,512)] (by decide +kernel)
private theorem r50246 : OptReplay.Span certDb 50246 50247 :=
  OptReplay.advanceRup certDb 50246 [(66,465), (61,481), (7419,468), (7430,484), (41778,405), (45717,389), (7369,400), (40443,508), (35702,473), (27,477), (7426,512)] (by decide +kernel)
private theorem r50247 : OptReplay.Span certDb 50247 50248 :=
  OptReplay.advanceRup certDb 50247 [(31121,337), (7489,512)] (by decide +kernel)
private theorem r50248 : OptReplay.Span certDb 50248 50249 :=
  OptReplay.advanceRup certDb 50248 [(46540,395), (46542,482), (28547,512)] (by decide +kernel)
private theorem r50249 : OptReplay.Span certDb 50249 50250 :=
  OptReplay.advanceRup certDb 50249 [(37351,403), (232,443), (14103,512)] (by decide +kernel)
private theorem r50250 : OptReplay.Span certDb 50250 50251 :=
  OptReplay.advanceRup certDb 50250 [(28597,507), (21382,410), (27421,467), (1251,468), (41778,405), (1233,18), (49005,43), (31447,115), (48709,3), (45604,283), (28708,267), (48872,347), (7464,330), (43592,274), (24964,315), (43317,339), (31785,363), (37735,259), (3487,371), (44869,299), (568,355), (17914,59), (41455,51), (1165,11), (6916,99), (6805,107), (7064,27), (46473,7), (7267,262), (729,303), (46485,327), (7305,46), (1172,55), (7312,310), (44600,383), (38459,287), (44102,359), (29135,512)] (by decide +kernel)
private theorem r50251 : OptReplay.Span certDb 50251 50252 :=
  OptReplay.advanceRup certDb 50251 [(28597,507), (21382,410), (27421,467), (21384,498), (31550,83), (1251,468), (31588,442), (41460,395), (26432,444), (40812,34), (41778,405), (1233,18), (49005,43), (41463,122), (31447,115), (50248,450), (50152,501), (48709,3), (45723,389), (24824,509), (48114,461), (1248,74), (20087,453), (45604,283), (28708,267), (48872,347), (7464,330), (43592,274), (24964,315), (37735,259), (3487,371), (44869,299), (50250,91), (1254,476), (25132,421), (24323,493), (46616,429), (49996,437), (35202,59), (1260,106), (18534,99), (6821,51), (6824,27), (46473,7), (7267,262), (739,295), (729,303), (7305,46), (1172,55), (7312,310), (40762,343), (44102,359), (27365,287), (29135,512)] (by decide +kernel)
private theorem r50252 : OptReplay.Span certDb 50252 50253 :=
  OptReplay.advanceRup certDb 50252 [(25334,7), (23539,287), (7291,30), (37949,103), (33951,55), (7336,358), (7312,310), (4557,512)] (by decide +kernel)
private theorem r50253 : OptReplay.Span certDb 50253 50254 :=
  OptReplay.advanceRup certDb 50253 [(49005,43), (31447,115), (48709,3), (41455,51), (1165,11), (6916,99), (6805,107), (7064,27), (7278,14), (46560,95), (25334,7), (7267,262), (46485,327), (50252,303), (7305,46), (1172,55), (1056,127), (31019,102), (34739,111), (1216,39), (7312,310), (43600,119), (37949,31), (7339,366), (7342,374), (7291,286), (42173,350), (3746,512)] (by decide +kernel)
private theorem r50254 : OptReplay.Span certDb 50254 50255 :=
  OptReplay.advanceRup certDb 50254 [(28597,507), (21382,410), (27421,467), (21384,498), (31550,83), (1251,468), (31588,442), (41460,395), (26432,444), (40812,34), (41778,405), (1233,18), (49005,43), (41463,122), (31447,115), (50248,450), (50152,501), (48709,3), (45723,389), (24824,509), (48114,461), (1248,74), (20087,453), (45604,283), (28708,267), (48872,347), (43317,339), (43592,274), (31785,363), (37735,259), (3487,371), (44869,299), (568,355), (50251,271), (50253,91), (1254,476), (24323,493), (1260,106), (18534,99), (46238,11), (6821,51), (6824,27), (7278,14), (46560,95), (38791,71), (25334,7), (7333,350), (7267,262), (46330,375), (7342,118), (37002,79), (46329,39), (46391,102), (1086,55), (25151,31), (40667,47), (7312,310), (7291,286), (7305,302), (5289,512)] (by decide +kernel)
private theorem r50255 : OptReplay.Span certDb 50255 50256 :=
  OptReplay.advanceRup certDb 50255 [(46560,95), (37900,23), (48146,127), (7272,70), (46556,512)] (by decide +kernel)
private theorem r50256 : OptReplay.Span certDb 50256 50257 :=
  OptReplay.advanceRup certDb 50256 [(48425,335), (7333,350), (32340,375), (4746,319), (34618,310), (4506,359), (7342,118), (7315,62), (7336,102), (25084,512)] (by decide +kernel)
private theorem r50257 : OptReplay.Span certDb 50257 50258 :=
  OptReplay.advanceRup certDb 50257 [(41374,39), (48310,22), (45451,319), (34709,366), (7315,62), (3751,375), (41797,119), (7342,512)] (by decide +kernel)
private theorem r50258 : OptReplay.Span certDb 50258 50259 :=
  OptReplay.advanceRup certDb 50258 [(42777,83), (31447,115), (48709,3), (7267,262), (635,279), (24342,303), (7305,46), (50255,15), (7278,10), (25150,59), (35847,107), (7258,51), (50256,94), (50257,103), (7336,358), (37824,294), (554,512)] (by decide +kernel)
private theorem r50259 : OptReplay.Span certDb 50259 50260 :=
  OptReplay.advanceRup certDb 50259 [(555,287), (7291,30), (1148,79), (7014,47), (46341,119), (7305,302), (7342,374), (3787,512)] (by decide +kernel)
private theorem r50260 : OptReplay.Span certDb 50260 50261 :=
  OptReplay.advanceRup certDb 50260 [(49955,118), (38509,512)] (by decide +kernel)
private theorem r50261 : OptReplay.Span certDb 50261 50262 :=
  OptReplay.advanceRup certDb 50261 [(45604,283), (3582,267), (25684,512)] (by decide +kernel)
private theorem r50262 : OptReplay.Span certDb 50262 50263 :=
  OptReplay.advanceRup certDb 50262 [(47142,43), (43352,51), (7306,74), (7328,342), (1192,27), (4529,287), (7291,512)] (by decide +kernel)
private theorem r50263 : OptReplay.Span certDb 50263 50264 :=
  OptReplay.advanceRup certDb 50263 [(47142,43), (43352,51), (50260,103), (6531,47), (37284,31), (7305,302), (50262,82), (48808,3), (34681,75), (49862,123), (41833,383), (13940,262), (4557,311), (4536,335), (13981,512)] (by decide +kernel)
private theorem r50264 : OptReplay.Span certDb 50264 50265 :=
  OptReplay.advanceRup certDb 50264 [(450,311), (7305,302), (13981,334), (3777,512)] (by decide +kernel)
private theorem r50265 : OptReplay.Span certDb 50265 50266 :=
  OptReplay.advanceRup certDb 50265 [(1252,214), (40024,158), (43689,252), (40725,247), (890,231), (1264,244), (1258,228), (778,512)] (by decide +kernel)
private theorem r50266 : OptReplay.Span certDb 50266 50267 :=
  OptReplay.advanceRup certDb 50266 [(35769,444), (1263,498), (42340,477), (41823,512)] (by decide +kernel)
private theorem r50267 : OptReplay.Span certDb 50267 50268 :=
  OptReplay.advanceRup certDb 50267 [(43194,67), (34681,75), (7320,106), (6837,59), (42777,19), (49862,123), (48808,3), (27814,115), (47142,43), (43352,51), (35848,444), (35849,443), (34535,477), (34131,499), (1254,474), (49260,460), (22660,419), (37820,512)] (by decide +kernel)
private theorem r50268 : OptReplay.Span certDb 50268 50269 :=
  OptReplay.advanceRup certDb 50268 [(46540,395), (7391,296), (7390,424), (661,337), (738,265), (7510,464), (7460,392), (2976,512)] (by decide +kernel)
private theorem r50269 : OptReplay.Span certDb 50269 50270 :=
  OptReplay.advanceRup certDb 50269 [(35096,440), (2457,512)] (by decide +kernel)
private theorem r50270 : OptReplay.Span certDb 50270 50271 :=
  OptReplay.advanceRup certDb 50270 [(362,417), (358,425), (7380,160), (7390,168), (1028,512)] (by decide +kernel)
private theorem r50271 : OptReplay.Span certDb 50271 50272 :=
  OptReplay.advanceRup certDb 50271 [(35769,500), (35848,459), (34340,512)] (by decide +kernel)
private theorem r50272 : OptReplay.Span certDb 50272 50273 :=
  OptReplay.advanceRup certDb 50272 [(754,281), (24790,345), (25752,305), (738,297), (7377,152), (7427,216), (41271,176), (7391,168), (6096,512)] (by decide +kernel)
private theorem r50273 : OptReplay.Span certDb 50273 50274 :=
  OptReplay.advanceRup certDb 50273 [(947,217), (5921,233), (7427,344), (7435,360), (37700,512)] (by decide +kernel)
private theorem r50274 : OptReplay.Span certDb 50274 50275 :=
  OptReplay.advanceRup certDb 50274 [(36803,305), (37700,361), (41271,176), (7435,232), (5920,512)] (by decide +kernel)
private theorem r50275 : OptReplay.Span certDb 50275 50276 :=
  OptReplay.advanceRup certDb 50275 [(3487,371), (44869,299), (45604,283), (568,355), (50260,103), (7305,46), (7014,31), (22088,23), (6531,119), (7291,286), (7342,374), (49930,383), (13940,262), (3766,367), (25261,279), (13954,266), (7286,274), (23805,512)] (by decide +kernel)
private theorem r50276 : OptReplay.Span certDb 50276 50277 :=
  OptReplay.advanceRup certDb 50276 [(3764,263), (26669,383), (13940,512)] (by decide +kernel)
private theorem r50277 : OptReplay.Span certDb 50277 50278 :=
  OptReplay.advanceRup certDb 50277 [(50260,103), (45604,283), (568,355), (38084,279), (23805,275), (5146,331), (7286,22), (38305,295), (49401,79), (7324,334), (49406,383), (40814,263), (13940,512)] (by decide +kernel)
private theorem r50278 : OptReplay.Span certDb 50278 50279 :=
  OptReplay.advanceRup certDb 50278 [(3336,311), (3216,335), (13981,512)] (by decide +kernel)
private theorem r50279 : OptReplay.Span certDb 50279 50280 :=
  OptReplay.advanceRup certDb 50279 [(50261,339), (3487,371), (44869,299), (45604,283), (568,355), (50260,103), (38068,319), (38084,279), (50276,367), (50277,267), (13954,118), (6531,47), (50278,383), (13940,262), (3845,311), (5100,335), (13981,512)] (by decide +kernel)
private theorem r50280 : OptReplay.Span certDb 50280 50281 :=
  OptReplay.advanceRup certDb 50280 [(3845,311), (5100,335), (13981,512)] (by decide +kernel)
private theorem r50281 : OptReplay.Span certDb 50281 50282 :=
  OptReplay.advanceRup certDb 50281 [(44869,299), (13981,310), (7324,330), (4783,351), (32050,367), (44628,279), (5146,267), (13954,512)] (by decide +kernel)
private theorem r50282 : OptReplay.Span certDb 50282 50283 :=
  OptReplay.advanceRup certDb 50282 [(50261,339), (3487,371), (44869,299), (50279,30), (1225,23), (1148,79), (7014,47), (46341,119), (50278,383), (50280,263), (50281,334), (5099,279), (27535,367), (7286,274), (13954,266), (5238,307), (23548,512)] (by decide +kernel)
private theorem r50283 : OptReplay.Span certDb 50283 50284 :=
  OptReplay.advanceRup certDb 50283 [(47142,43), (50275,302), (43352,51), (50261,339), (3487,371), (44869,299), (45604,283), (568,355), (50282,375), (7342,118), (40672,383), (40673,311), (6531,47), (50263,359), (7486,294), (13981,334), (20443,512)] (by decide +kernel)
private theorem r50284 : OptReplay.Span certDb 50284 50285 :=
  OptReplay.advanceRup certDb 50284 [(41299,128), (1042,137), (38537,177), (39282,233), (996,161), (41271,304), (7435,360), (41297,296), (36555,377), (48301,512)] (by decide +kernel)
private theorem r50285 : OptReplay.Span certDb 50285 50286 :=
  OptReplay.advanceRup certDb 50285 [(50284,256), (25752,305), (38966,361), (41271,176), (7435,232), (5920,512)] (by decide +kernel)
private theorem r50286 : OptReplay.Span certDb 50286 50287 :=
  OptReplay.advanceRup certDb 50286 [(45604,283), (568,355), (21379,432), (27360,465), (27355,449), (18470,424), (48281,512)] (by decide +kernel)
private theorem r50287 : OptReplay.Span certDb 50287 50288 :=
  OptReplay.advanceRup certDb 50287 [(248,473), (40738,457), (371,385), (7426,216), (7346,128), (848,241), (21714,185), (1030,169), (7438,496), (41590,209), (14052,432), (2159,512)] (by decide +kernel)
private theorem r50288 : OptReplay.Span certDb 50288 50289 :=
  OptReplay.advanceRup certDb 50288 [(1042,129), (41299,256), (42491,321), (7409,192), (5921,233), (6141,209), (21745,185), (7435,360), (7420,336), (7405,312), (4473,512)] (by decide +kernel)
private theorem r50289 : OptReplay.Span certDb 50289 50290 :=
  OptReplay.advanceRup certDb 50289 [(753,273), (49274,369), (5061,313), (40833,288), (5065,305), (7461,360), (7405,184), (23888,345), (41271,176), (6177,201), (14028,512)] (by decide +kernel)
private theorem r50290 : OptReplay.Span certDb 50290 50291 :=
  OptReplay.advanceRup certDb 50290 [(42491,321), (7409,192), (50289,337), (7420,208), (47385,201), (14028,344), (45602,176), (624,313), (6136,185), (7405,512)] (by decide +kernel)
private theorem r50291 : OptReplay.Span certDb 50291 50292 :=
  OptReplay.advanceRup certDb 50291 [(970,193), (808,249), (49018,224), (21791,241), (7409,320), (35992,233), (49276,201), (7435,360), (14028,344), (36677,512)] (by decide +kernel)
private theorem r50292 : OptReplay.Span certDb 50292 50293 :=
  OptReplay.advanceRup certDb 50292 [(28574,345), (5052,305), (14028,200), (41271,176), (23959,512)] (by decide +kernel)
private theorem r50293 : OptReplay.Span certDb 50293 50294 :=
  OptReplay.advanceRup certDb 50293 [(7360,136), (50288,153), (7377,280), (50290,257), (41299,128), (50291,209), (7420,336), (50292,321), (7409,192), (49195,289), (34420,201), (7447,296), (35379,512)] (by decide +kernel)
private theorem r50294 : OptReplay.Span certDb 50294 50295 :=
  OptReplay.advanceRup certDb 50294 [(678,329), (38612,185), (7405,312), (4493,361), (50079,321), (7435,232), (7409,192), (48556,512)] (by decide +kernel)
private theorem r50295 : OptReplay.Span certDb 50295 50296 :=
  OptReplay.advanceRup certDb 50295 [(50294,177), (41271,304), (23537,233), (40616,337), (7435,360), (25627,377), (25755,512)] (by decide +kernel)
private theorem r50296 : OptReplay.Span certDb 50296 50297 :=
  OptReplay.advanceRup certDb 50296 [(40616,337), (715,313), (46580,320), (7420,208), (7405,184), (36684,361), (39271,233), (7435,512)] (by decide +kernel)
private theorem r50297 : OptReplay.Span certDb 50297 50298 :=
  OptReplay.advanceRup certDb 50297 [(678,329), (754,257), (46580,320), (7420,208), (50079,313), (973,169), (45875,512)] (by decide +kernel)
private theorem r50298 : OptReplay.Span certDb 50298 50299 :=
  OptReplay.advanceRup certDb 50298 [(50296,305), (626,345), (754,257), (36606,289), (7435,232), (36878,216), (50297,336), (49376,369), (7479,352), (19876,321), (7409,192), (7480,312), (996,161), (5281,297), (41297,512)] (by decide +kernel)
private theorem r50299 : OptReplay.Span certDb 50299 50300 :=
  OptReplay.advanceRup certDb 50299 [(32072,342), (18446,512)] (by decide +kernel)
private theorem r50300 : OptReplay.Span certDb 50300 50301 :=
  OptReplay.advanceRup certDb 50300 [(1249,204), (48998,215), (33815,167), (7414,230), (1252,212), (5599,247), (49488,191), (35811,512)] (by decide +kernel)
private theorem r50301 : OptReplay.Span certDb 50301 50302 :=
  OptReplay.advanceRup certDb 50301 [(7299,54), (23654,47), (32868,207), (1249,204), (863,191), (5827,175), (36093,231), (1246,188), (49112,512)] (by decide +kernel)
private theorem r50302 : OptReplay.Span certDb 50302 50303 :=
  OptReplay.advanceRup certDb 50302 [(50261,339), (20473,363), (7339,110), (3487,371), (50260,103), (40848,127), (38304,39), (45746,71), (7299,54), (13954,266), (23805,275), (7286,22), (49401,79), (49956,63), (23654,47), (39566,158), (32868,207), (1249,204), (50301,239), (48998,215), (33815,167), (50300,198), (1252,212), (988,191), (35811,246), (32999,512)] (by decide +kernel)
private theorem r50303 : OptReplay.Span certDb 50303 50304 :=
  OptReplay.advanceRup certDb 50303 [(50224,255), (6044,223), (7425,512)] (by decide +kernel)
private theorem r50304 : OptReplay.Span certDb 50304 50305 :=
  OptReplay.advanceRup certDb 50304 [(742,257), (736,297), (41297,512)] (by decide +kernel)
private theorem r50305 : OptReplay.Span certDb 50305 50306 :=
  OptReplay.advanceRup certDb 50305 [(754,281), (24790,345), (25752,305), (41314,217), (7427,512)] (by decide +kernel)
private theorem r50306 : OptReplay.Span certDb 50306 50307 :=
  OptReplay.advanceRup certDb 50306 [(3487,371), (13954,266), (50302,30), (23805,275), (1225,23), (7286,512)] (by decide +kernel)
private theorem r50307 : OptReplay.Span certDb 50307 50308 :=
  OptReplay.advanceRup certDb 50307 [(35876,239), (45814,215), (50260,103), (40848,127), (38304,39), (45746,71), (6531,47), (49957,23), (6477,31), (44845,79), (47013,63), (42140,221), (41497,190), (40509,255), (5949,231), (41279,512)] (by decide +kernel)
private theorem r50308 : OptReplay.Span certDb 50308 50309 :=
  OptReplay.advanceRup certDb 50308 [(720,311), (42027,295), (4547,359), (7486,512)] (by decide +kernel)
private theorem r50309 : OptReplay.Span certDb 50309 50310 :=
  OptReplay.advanceRup certDb 50309 [(50260,103), (38304,39), (45746,71), (46560,15), (1148,79), (32537,63), (33395,205), (1249,512)] (by decide +kernel)
private theorem r50310 : OptReplay.Span certDb 50310 50311 :=
  OptReplay.advanceRup certDb 50310 [(50309,31), (50260,103), (40848,127), (38304,39), (50119,79), (44270,47), (48608,512)] (by decide +kernel)
private theorem r50311 : OptReplay.Span certDb 50311 50312 :=
  OptReplay.advanceRup certDb 50311 [(49959,143), (7368,222), (49275,255), (41279,230), (50006,215), (988,191), (921,167), (5604,247), (47458,512)] (by decide +kernel)
private theorem r50312 : OptReplay.Span certDb 50312 50313 :=
  OptReplay.advanceRup certDb 50312 [(1246,188), (792,253), (6127,173), (8889,512)] (by decide +kernel)
private theorem r50313 : OptReplay.Span certDb 50313 50314 :=
  OptReplay.advanceRup certDb 50313 [(25752,305), (38966,361), (41271,176), (7435,232), (5920,512)] (by decide +kernel)
private theorem r50314 : OptReplay.Span certDb 50314 50315 :=
  OptReplay.advanceRup certDb 50314 [(50274,345), (50313,257), (41299,128), (38537,177), (39282,233), (970,209), (41271,304), (7435,360), (7420,336), (40616,281), (34693,512)] (by decide +kernel)
private theorem r50315 : OptReplay.Span certDb 50315 50316 :=
  OptReplay.advanceRup certDb 50315 [(50314,153), (7377,280), (754,257), (46580,336), (41299,128), (49376,369), (40616,305), (7439,240), (41271,176), (5769,512)] (by decide +kernel)
private theorem r50316 : OptReplay.Span certDb 50316 50317 :=
  OptReplay.advanceRup certDb 50316 [(41923,441), (1637,425), (7500,442), (7488,426), (38360,512)] (by decide +kernel)
private theorem r50317 : OptReplay.Span certDb 50317 50318 :=
  OptReplay.advanceRup certDb 50317 [(1211,19), (6621,115), (48864,512)] (by decide +kernel)
private theorem r50318 : OptReplay.Span certDb 50318 50319 :=
  OptReplay.advanceRup certDb 50318 [(19876,353), (5052,305), (41271,176), (7479,288), (39029,137), (5054,265), (7360,512)] (by decide +kernel)
private theorem r50319 : OptReplay.Span certDb 50319 50320 :=
  OptReplay.advanceRup certDb 50319 [(49163,103), (33606,55), (8895,512)] (by decide +kernel)
private theorem r50320 : OptReplay.Span certDb 50320 50321 :=
  OptReplay.advanceRup certDb 50320 [(1080,15), (44557,103), (7278,10), (7336,98), (41855,512)] (by decide +kernel)
private theorem r50321 : OptReplay.Span certDb 50321 50322 :=
  OptReplay.advanceRup certDb 50321 [(23485,507), (27317,426), (47480,469), (27415,467), (1251,512)] (by decide +kernel)
private theorem r50322 : OptReplay.Span certDb 50322 50323 :=
  OptReplay.advanceRup certDb 50322 [(44824,153), (877,225), (41282,512)] (by decide +kernel)
private theorem r50323 : OptReplay.Span certDb 50323 50324 :=
  OptReplay.advanceRup certDb 50323 [(1234,22), (49951,39), (40102,79), (1089,55), (1079,111), (41485,221), (1249,204), (1261,236), (49023,31), (33816,245), (34610,189), (45647,512)] (by decide +kernel)
private theorem r50324 : OptReplay.Span certDb 50324 50325 :=
  OptReplay.advanceRup certDb 50324 [(1264,244), (1249,204), (39311,157), (1237,30), (39735,94), (45493,512)] (by decide +kernel)
private theorem r50325 : OptReplay.Span certDb 50325 50326 :=
  OptReplay.advanceRup certDb 50325 [(33450,38), (39747,512)] (by decide +kernel)
private theorem r50326 : OptReplay.Span certDb 50326 50327 :=
  OptReplay.advanceRup certDb 50326 [(49275,255), (41269,214), (44934,159), (41279,230), (45819,190), (48998,151), (50323,119), (1234,22), (35813,87), (50325,31), (49111,71), (1264,244), (49464,47), (44894,126), (1243,172), (45665,111), (1261,236), (48796,15), (40086,94), (49038,54), (33552,512)] (by decide +kernel)
private theorem r50327 : OptReplay.Span certDb 50327 50328 :=
  OptReplay.advanceRup certDb 50327 [(41269,214), (44934,159), (48998,151), (44252,63), (49275,255), (41279,230), (45819,190), (1234,22), (50323,119), (1264,244), (50324,78), (49111,71), (49401,7), (35813,87), (50325,31), (50326,39), (24102,55), (32408,94), (49038,237), (6716,111), (1261,512)] (by decide +kernel)
private theorem r50328 : OptReplay.Span certDb 50328 50329 :=
  OptReplay.advanceRup certDb 50328 [(1264,244), (828,237), (1261,110), (840,141), (44934,159), (48998,151), (50324,78), (40357,31), (27738,15), (49225,94), (6716,512)] (by decide +kernel)
private theorem r50329 : OptReplay.Span certDb 50329 50330 :=
  OptReplay.advanceRup certDb 50329 [(1234,150), (49959,143), (33341,173), (8889,512)] (by decide +kernel)
private theorem r50330 : OptReplay.Span certDb 50330 50331 :=
  OptReplay.advanceRup certDb 50330 [(798,241), (804,217), (14081,512)] (by decide +kernel)
private theorem r50331 : OptReplay.Span certDb 50331 50332 :=
  OptReplay.advanceRup certDb 50331 [(49988,489), (7559,512)] (by decide +kernel)
private theorem r50332 : OptReplay.Span certDb 50332 50333 :=
  OptReplay.advanceRup certDb 50332 [(41729,389), (16942,509), (21868,467), (22389,458), (22399,402), (28597,418), (1251,82), (49138,499), (1157,67), (35791,123), (41819,107), (37905,75), (1260,490), (7320,98), (2382,411), (148,483), (46550,3), (8876,512)] (by decide +kernel)
private theorem r50333 : OptReplay.Span certDb 50333 50334 :=
  OptReplay.advanceRup certDb 50333 [(1243,174), (5805,239), (923,191), (8889,512)] (by decide +kernel)
private theorem r50334 : OptReplay.Span certDb 50334 50335 :=
  OptReplay.advanceRup certDb 50334 [(20463,7), (37949,31), (1237,158), (50333,223), (1255,94), (48310,22), (25385,512)] (by decide +kernel)
private theorem r50335 : OptReplay.Span certDb 50335 50336 :=
  OptReplay.advanceRup certDb 50335 [(19967,459), (2792,475), (49396,483), (156,443), (48926,512)] (by decide +kernel)
private theorem r50336 : OptReplay.Span certDb 50336 50337 :=
  OptReplay.advanceRup certDb 50336 [(41299,128), (47439,512)] (by decide +kernel)
private theorem r50337 : OptReplay.Span certDb 50337 50338 :=
  OptReplay.advanceRup certDb 50337 [(7420,208), (50330,512)] (by decide +kernel)
private theorem r50338 : OptReplay.Span certDb 50338 50339 :=
  OptReplay.advanceRup certDb 50338 [(34957,451), (41870,458), (32645,512)] (by decide +kernel)
private theorem r50339 : OptReplay.Span certDb 50339 50340 :=
  OptReplay.advanceRup certDb 50339 [(1239,420), (49158,501), (45711,389), (25301,477), (1263,498), (34084,443), (1245,444), (25255,395), (31587,461), (25305,492), (21380,426), (1248,458), (24339,412), (2322,397), (17168,512)] (by decide +kernel)
private theorem r50340 : OptReplay.Span certDb 50340 50341 :=
  OptReplay.advanceRup certDb 50340 [(7457,302), (38708,327), (23502,512)] (by decide +kernel)
private theorem r50341 : OptReplay.Span certDb 50341 50342 :=
  OptReplay.advanceRup certDb 50341 [(1157,83), (37129,115), (37952,512)] (by decide +kernel)
private theorem r50342 : OptReplay.Span certDb 50342 50343 :=
  OptReplay.advanceRup certDb 50342 [(21328,461), (32613,403), (1248,458), (19933,512)] (by decide +kernel)
private theorem r50343 : OptReplay.Span certDb 50343 50344 :=
  OptReplay.advanceRup certDb 50343 [(50342,443), (21322,468), (49881,403), (21521,512)] (by decide +kernel)
private theorem r50344 : OptReplay.Span certDb 50344 50345 :=
  OptReplay.advanceRup certDb 50344 [(36206,118), (38393,512)] (by decide +kernel)
private theorem r50345 : OptReplay.Span certDb 50345 50346 :=
  OptReplay.advanceRup certDb 50345 [(48864,114), (40774,11), (48480,403), (45600,512)] (by decide +kernel)
private theorem r50346 : OptReplay.Span certDb 50346 50347 :=
  OptReplay.advanceRup certDb 50346 [(47089,83), (23222,99), (23244,91), (7298,66), (37808,3), (40774,11), (47679,42), (50345,467), (1251,468), (41778,405), (1233,402), (1190,51), (47103,484), (6446,123), (48864,114), (50095,507), (47100,427), (37976,512)] (by decide +kernel)
private theorem r50347 : OptReplay.Span certDb 50347 50348 :=
  OptReplay.advanceRup certDb 50347 [(676,305), (678,265), (26424,256), (21379,432), (7460,392), (41666,361), (23435,489), (7520,512)] (by decide +kernel)
private theorem r50348 : OptReplay.Span certDb 50348 50349 :=
  OptReplay.advanceRup certDb 50348 [(45006,375), (38856,351), (14081,512)] (by decide +kernel)
private theorem r50349 : OptReplay.Span certDb 50349 50350 :=
  OptReplay.advanceRup certDb 50349 [(20463,7), (37949,31), (44557,119), (37699,39), (44587,55), (42023,47), (1106,79), (50088,512)] (by decide +kernel)
private theorem r50350 : OptReplay.Span certDb 50350 50351 :=
  OptReplay.advanceRup certDb 50350 [(47012,213), (1252,86), (49488,191), (5779,239), (46618,247), (45870,150), (50349,111), (1261,236), (49343,157), (828,245), (874,189), (43668,512)] (by decide +kernel)
private theorem r50351 : OptReplay.Span certDb 50351 50352 :=
  OptReplay.advanceRup certDb 50351 [(49344,157), (43668,512)] (by decide +kernel)
private theorem r50352 : OptReplay.Span certDb 50352 50353 :=
  OptReplay.advanceRup certDb 50352 [(890,207), (41269,174), (5958,167), (5790,239), (46618,247), (49488,191), (1246,62), (50351,244), (42057,205), (1249,78), (37002,119), (39760,512)] (by decide +kernel)
private theorem r50353 : OptReplay.Span certDb 50353 50354 :=
  OptReplay.advanceRup certDb 50353 [(871,197), (7354,132), (47592,157), (873,173), (5651,165), (5650,181), (1240,38), (44793,79), (1132,55), (34845,47), (41098,512)] (by decide +kernel)
private theorem r50354 : OptReplay.Span certDb 50354 50355 :=
  OptReplay.advanceRup certDb 50354 [(890,207), (41269,174), (5790,239), (1261,236), (766,255), (46618,247), (7425,222), (50350,149), (5958,167), (45870,150), (50352,188), (782,253), (50353,245), (1264,118), (50010,221), (7424,512)] (by decide +kernel)
private theorem r50355 : OptReplay.Span certDb 50355 50356 :=
  OptReplay.advanceRup certDb 50355 [(782,253), (5849,221), (873,173), (5866,181), (5643,245), (5861,205), (1264,118), (1249,78), (37002,87), (40102,23), (37437,39), (1240,164), (5838,229), (39628,156), (50319,31), (48793,141), (32668,62), (44809,103), (44870,71), (44752,15), (8895,54), (38662,6), (49989,127), (37852,47), (50333,512)] (by decide +kernel)
private theorem r50356 : OptReplay.Span certDb 50356 50357 :=
  OptReplay.advanceRup certDb 50356 [(47444,457), (37918,393), (7508,328), (7460,264), (40719,505), (31098,312), (48279,512)] (by decide +kernel)
private theorem r50357 : OptReplay.Span certDb 50357 50358 :=
  OptReplay.advanceRup certDb 50357 [(46540,395), (31086,465), (7510,336), (50356,433), (21379,304), (36069,329), (7508,456), (242,393), (39209,385), (7460,264), (21378,256), (25752,512)] (by decide +kernel)
private theorem r50358 : OptReplay.Span certDb 50358 50359 :=
  OptReplay.advanceRup certDb 50358 [(46308,490), (156,443), (2357,475), (47581,512)] (by decide +kernel)
private theorem r50359 : OptReplay.Span certDb 50359 50360 :=
  OptReplay.advanceRup certDb 50359 [(23297,496), (2144,512)] (by decide +kernel)
private theorem r50360 : OptReplay.Span certDb 50360 50361 :=
  OptReplay.advanceRup certDb 50360 [(45746,7), (1167,87), (42113,63), (7267,262), (7315,318), (24431,327), (4555,279), (13944,512)] (by decide +kernel)
private theorem r50361 : OptReplay.Span certDb 50361 50362 :=
  OptReplay.advanceRup certDb 50361 [(37514,87), (7315,318), (38985,127), (36310,375), (588,351), (13992,512)] (by decide +kernel)
private theorem r50362 : OptReplay.Span certDb 50362 50363 :=
  OptReplay.advanceRup certDb 50362 [(31849,15), (38981,39), (7278,270), (23143,512)] (by decide +kernel)
private theorem r50363 : OptReplay.Span certDb 50363 50364 :=
  OptReplay.advanceRup certDb 50363 [(37905,91), (1178,43), (1192,11), (40858,106), (48066,512)] (by decide +kernel)
private theorem r50364 : OptReplay.Span certDb 50364 50365 :=
  OptReplay.advanceRup certDb 50364 [(38856,383), (7345,126), (22897,271), (31849,15), (7278,512)] (by decide +kernel)
private theorem r50365 : OptReplay.Span certDb 50365 50366 :=
  OptReplay.advanceRup certDb 50365 [(974,209), (48520,169), (39210,177), (7419,212), (7390,172), (7400,180), (962,512)] (by decide +kernel)
private theorem r50366 : OptReplay.Span certDb 50366 50367 :=
  OptReplay.advanceRup certDb 50366 [(5692,245), (6166,165), (14045,512)] (by decide +kernel)
private theorem r50367 : OptReplay.Span certDb 50367 50368 :=
  OptReplay.advanceRup certDb 50367 [(48893,237), (45660,252), (49287,157), (44828,213), (16700,512)] (by decide +kernel)
private theorem r50368 : OptReplay.Span certDb 50368 50369 :=
  OptReplay.advanceRup certDb 50368 [(50366,205), (50367,512)] (by decide +kernel)
private theorem r50369 : OptReplay.Span certDb 50369 50370 :=
  OptReplay.advanceRup certDb 50369 [(44683,188), (44682,512)] (by decide +kernel)
private theorem r50370 : OptReplay.Span certDb 50370 50371 :=
  OptReplay.advanceRup certDb 50370 [(27380,393), (900,229), (6170,205), (36562,221), (7415,456), (14024,472), (39209,512)] (by decide +kernel)
private theorem r50371 : OptReplay.Span certDb 50371 50372 :=
  OptReplay.advanceRup certDb 50371 [(41908,249), (1029,169), (14054,512)] (by decide +kernel)
private theorem r50372 : OptReplay.Span certDb 50372 50373 :=
  OptReplay.advanceRup certDb 50372 [(26813,87), (49954,118), (48139,23), (1046,103), (1252,214), (1234,150), (1258,230), (50006,512)] (by decide +kernel)
private theorem r50373 : OptReplay.Span certDb 50373 50374 :=
  OptReplay.advanceRup certDb 50373 [(1252,214), (43689,207), (1249,78), (49401,23), (1234,150), (48998,238), (5796,512)] (by decide +kernel)
private theorem r50374 : OptReplay.Span certDb 50374 50375 :=
  OptReplay.advanceRup certDb 50374 [(872,149), (43682,253), (868,205), (867,229), (50372,127), (50373,86), (45678,95), (50344,512)] (by decide +kernel)
private theorem r50375 : OptReplay.Span certDb 50375 50376 :=
  OptReplay.advanceRup certDb 50375 [(48998,238), (5796,512)] (by decide +kernel)
private theorem r50376 : OptReplay.Span certDb 50376 50377 :=
  OptReplay.advanceRup certDb 50376 [(50375,215), (42061,207), (814,247), (5807,159), (41099,167), (1249,78), (8882,14), (1240,38), (7070,512)] (by decide +kernel)
private theorem r50377 : OptReplay.Span certDb 50377 50378 :=
  OptReplay.advanceRup certDb 50377 [(43561,461), (27415,427), (50358,403), (103,475), (19984,459), (1242,42), (1248,74), (22757,115), (28625,512)] (by decide +kernel)
private theorem r50378 : OptReplay.Span certDb 50378 50379 :=
  OptReplay.advanceRup certDb 50378 [(38359,419), (1233,18), (1239,34), (43126,83), (24556,106), (41463,122), (49107,512)] (by decide +kernel)
private theorem r50379 : OptReplay.Span certDb 50379 50380 :=
  OptReplay.advanceRup certDb 50379 [(27,509), (46616,429), (40189,493), (7563,444), (41778,405), (46235,389), (48357,437), (35060,453), (24534,59), (43561,461), (225,421), (50377,467), (50378,402), (22942,443), (100,491), (1260,106), (49107,123), (18505,99), (37857,19), (8888,42), (27853,75), (44219,11), (44449,91), (1248,458), (43514,51), (2016,475), (23509,418), (37771,512)] (by decide +kernel)
private theorem r50380 : OptReplay.Span certDb 50380 50381 :=
  OptReplay.advanceRup certDb 50380 [(424,339), (34781,283), (24540,275), (27314,512)] (by decide +kernel)
private theorem r50381 : OptReplay.Span certDb 50381 50382 :=
  OptReplay.advanceRup certDb 50381 [(7420,342), (46951,512)] (by decide +kernel)
private theorem r50382 : OptReplay.Span certDb 50382 50383 :=
  OptReplay.advanceRup certDb 50382 [(23538,327), (50381,359), (41290,278), (49402,512)] (by decide +kernel)
private theorem r50383 : OptReplay.Span certDb 50383 50384 :=
  OptReplay.advanceRup certDb 50383 [(7420,342), (4218,327), (4223,279), (41290,512)] (by decide +kernel)
private theorem r50384 : OptReplay.Span certDb 50384 50385 :=
  OptReplay.advanceRup certDb 50384 [(49275,206), (5368,175), (43482,297), (7391,512)] (by decide +kernel)
private theorem r50385 : OptReplay.Span certDb 50385 50386 :=
  OptReplay.advanceRup certDb 50385 [(47770,133), (783,253), (8877,512)] (by decide +kernel)
private theorem r50386 : OptReplay.Span certDb 50386 50387 :=
  OptReplay.advanceRup certDb 50386 [(782,189), (36449,221), (1246,62), (1255,94), (26696,512)] (by decide +kernel)
private theorem r50387 : OptReplay.Span certDb 50387 50388 :=
  OptReplay.advanceRup certDb 50387 [(45746,7), (24611,87), (6998,23), (39476,512)] (by decide +kernel)
private theorem r50388 : OptReplay.Span certDb 50388 50389 :=
  OptReplay.advanceRup certDb 50388 [(44986,63), (49163,103), (20454,7), (1246,188), (7300,38), (41478,126), (41506,110), (37475,87), (34823,512)] (by decide +kernel)
private theorem r50389 : OptReplay.Span certDb 50389 50390 :=
  OptReplay.advanceRup certDb 50389 [(49275,206), (5388,159), (5360,231), (49019,247), (5368,223), (773,191), (45001,215), (50224,199), (41285,150), (1255,220), (48490,78), (50388,31), (1237,156), (788,253), (929,205), (934,189), (1246,62), (45839,111), (1261,236), (5858,173), (47084,181), (5640,245), (5832,229), (44752,15), (1264,118), (1258,102), (1046,127), (25084,6), (6897,47), (33741,512)] (by decide +kernel)
private theorem r50390 : OptReplay.Span certDb 50390 50391 :=
  OptReplay.advanceRup certDb 50390 [(1258,228), (903,181), (899,205), (784,253), (1261,236), (41506,189), (5844,173), (5848,141), (827,245), (43520,512)] (by decide +kernel)
private theorem r50391 : OptReplay.Span certDb 50391 50392 :=
  OptReplay.advanceRup certDb 50391 [(49275,206), (5388,159), (1237,156), (50389,94), (45001,215), (50224,199), (41285,150), (47459,166), (5360,231), (49019,247), (5368,223), (773,191), (40393,143), (48807,39), (50260,103), (50390,110), (44991,79), (35917,63), (48490,221), (44997,118), (49957,23), (41497,512)] (by decide +kernel)
private theorem r50392 : OptReplay.Span certDb 50392 50393 :=
  OptReplay.advanceRup certDb 50392 [(45001,215), (50224,199), (41285,150), (47459,166), (49275,206), (5388,159), (5360,231), (49019,247), (5368,223), (773,191), (40393,143), (44991,79), (48491,102), (48490,221), (44557,119), (44997,512)] (by decide +kernel)
private theorem r50393 : OptReplay.Span certDb 50393 50394 :=
  OptReplay.advanceRup certDb 50393 [(50389,94), (49275,206), (5388,159), (5360,231), (49019,247), (5368,223), (773,191), (50224,199), (1237,156), (50391,7), (50392,111), (1261,236), (44995,78), (50390,102), (44992,118), (6856,63), (44883,512)] (by decide +kernel)
private theorem r50394 : OptReplay.Span certDb 50394 50395 :=
  OptReplay.advanceRup certDb 50394 [(773,191), (50389,94), (50393,30), (32537,63), (1246,188), (1148,79), (49275,206), (5360,231), (49019,247), (5368,223), (45001,215), (48491,102), (37949,87), (37795,111), (6500,119), (49476,39), (1252,212), (1261,236), (1264,244), (38642,165), (39858,512)] (by decide +kernel)
private theorem r50395 : OptReplay.Span certDb 50395 50396 :=
  OptReplay.advanceRup certDb 50395 [(49275,206), (5388,159), (45001,215), (50224,199), (41285,150), (50389,94), (50393,30), (50394,6), (48807,39), (33939,87), (1135,103), (42526,512)] (by decide +kernel)
private theorem r50396 : OptReplay.Span certDb 50396 50397 :=
  OptReplay.advanceRup certDb 50396 [(50395,70), (49275,206), (5388,159), (5360,231), (49019,247), (5368,223), (773,191), (50224,199), (1147,79), (46559,111), (50387,31), (44995,512)] (by decide +kernel)
private theorem r50397 : OptReplay.Span certDb 50397 50398 :=
  OptReplay.advanceRup certDb 50397 [(45001,215), (50224,199), (41285,150), (49275,206), (773,191), (5368,223), (49019,247), (5360,231), (5388,159), (50395,70), (50396,95), (1255,220), (48490,78), (44870,63), (1108,111), (1128,103), (1246,188), (41506,512)] (by decide +kernel)
private theorem r50398 : OptReplay.Span certDb 50398 50399 :=
  OptReplay.advanceRup certDb 50398 [(49275,206), (46171,22), (46162,512)] (by decide +kernel)
private theorem r50399 : OptReplay.Span certDb 50399 50400 :=
  OptReplay.advanceRup certDb 50399 [(45746,7), (42978,62), (42895,78), (42113,512)] (by decide +kernel)
private theorem r50400 : OptReplay.Span certDb 50400 50401 :=
  OptReplay.advanceRup certDb 50400 [(49275,206), (40393,143), (50397,175), (41292,166), (45001,215), (50224,199), (41285,150), (35916,63), (46179,512)] (by decide +kernel)
private theorem r50401 : OptReplay.Span certDb 50401 50402 :=
  OptReplay.advanceRup certDb 50401 [(4255,263), (4211,351), (41299,128), (7427,216), (848,241), (21714,185), (7439,374), (41590,209), (26669,383), (3750,343), (14076,512)] (by decide +kernel)
private theorem r50402 : OptReplay.Span certDb 50402 50403 :=
  OptReplay.advanceRup certDb 50402 [(46969,421), (24,493), (33496,499), (32,445), (34702,501), (47571,476), (48900,443), (1263,114), (45655,467), (1245,58), (16893,512)] (by decide +kernel)
private theorem r50403 : OptReplay.Span certDb 50403 50404 :=
  OptReplay.advanceRup certDb 50403 [(28004,397), (46969,421), (24,493), (33496,499), (32,445), (28038,461), (16942,507), (21382,482), (50402,405), (7542,500), (20,477), (21,469), (19,485), (1413,437), (7555,452), (28219,90), (44803,475), (7571,466), (49396,403), (45655,442), (45511,35), (1233,18), (48803,394), (45569,418), (49101,42), (33475,491), (36335,107), (1260,512)] (by decide +kernel)
private theorem r50404 : OptReplay.Span certDb 50404 50405 :=
  OptReplay.advanceRup certDb 50404 [(7369,400), (41934,441), (23348,416), (2164,497), (7559,488), (14022,232), (2444,457), (881,201), (7415,512)] (by decide +kernel)
private theorem r50405 : OptReplay.Span certDb 50405 50406 :=
  OptReplay.advanceRup certDb 50405 [(40738,457), (2134,465), (2159,433), (7558,512)] (by decide +kernel)
private theorem r50406 : OptReplay.Span certDb 50406 50407 :=
  OptReplay.advanceRup certDb 50406 [(296,433), (24291,496), (34856,441), (19393,512)] (by decide +kernel)
private theorem r50407 : OptReplay.Span certDb 50407 50408 :=
  OptReplay.advanceRup certDb 50407 [(45827,201), (50131,177), (6141,209), (7392,512)] (by decide +kernel)
private theorem r50408 : OptReplay.Span certDb 50408 50409 :=
  OptReplay.advanceRup certDb 50408 [(31127,497), (19407,433), (7570,472), (7558,456), (242,512)] (by decide +kernel)
private theorem r50409 : OptReplay.Span certDb 50409 50410 :=
  OptReplay.advanceRup certDb 50409 [(31127,497), (50408,448), (42024,512)] (by decide +kernel)
private theorem r50410 : OptReplay.Span certDb 50410 50411 :=
  OptReplay.advanceRup certDb 50410 [(36588,217), (5927,233), (43934,512)] (by decide +kernel)
private theorem r50411 : OptReplay.Span certDb 50411 50412 :=
  OptReplay.advanceRup certDb 50411 [(610,315), (607,331), (7315,318), (25949,383), (590,295), (7345,378), (7296,290), (36314,512)] (by decide +kernel)
private theorem r50412 : OptReplay.Span certDb 50412 50413 :=
  OptReplay.advanceRup certDb 50412 [(34100,456), (49451,384), (24416,496), (49091,440), (45020,512)] (by decide +kernel)
private theorem r50413 : OptReplay.Span certDb 50413 50414 :=
  OptReplay.advanceRup certDb 50413 [(27696,385), (22361,481), (7528,512)] (by decide +kernel)
private theorem r50414 : OptReplay.Span certDb 50414 50415 :=
  OptReplay.advanceRup certDb 50414 [(45001,215), (50224,199), (41285,150), (33575,329), (5050,337), (34562,257), (715,305), (50079,265), (41299,262), (41271,310), (48616,512)] (by decide +kernel)
private theorem r50415 : OptReplay.Span certDb 50415 50416 :=
  OptReplay.advanceRup certDb 50415 [(36572,362), (606,339), (20473,512)] (by decide +kernel)
private theorem r50416 : OptReplay.Span certDb 50416 50417 :=
  OptReplay.advanceRup certDb 50416 [(1401,437), (21284,499), (19,485), (20,477), (40361,493), (38172,413), (31634,90), (234,419), (26607,491), (26809,459), (45569,402), (1239,34), (1260,106), (332,411), (43591,99), (48856,82), (37550,512)] (by decide +kernel)
private theorem r50417 : OptReplay.Span certDb 50417 50418 :=
  OptReplay.advanceRup certDb 50417 [(38172,413), (1401,437), (7548,444), (21284,499), (27344,451), (40361,493), (49995,421), (19,485), (20,477), (28038,429), (44827,469), (16942,507), (23190,19), (1233,402), (47039,411), (37733,467), (45022,482), (1236,26), (37976,426), (1251,82), (48513,491), (49157,99), (40493,75), (31578,51), (47643,43), (31529,459), (21394,512)] (by decide +kernel)
private theorem r50418 : OptReplay.Span certDb 50418 50419 :=
  OptReplay.advanceRup certDb 50418 [(47039,411), (37733,467), (2366,491), (1236,26), (1251,82), (24194,115), (1260,106), (49157,99), (21945,91), (7297,50), (27405,512)] (by decide +kernel)
private theorem r50419 : OptReplay.Span certDb 50419 50420 :=
  OptReplay.advanceRup certDb 50419 [(40361,493), (38172,413), (42928,453), (49995,421), (1401,437), (7548,444), (28038,429), (20,477), (44827,469), (49053,123), (21284,499), (27344,451), (19,485), (16942,507), (50416,443), (50417,35), (1239,418), (18475,459), (50418,403), (21381,466), (1233,18), (2590,483), (49101,42), (1257,98), (25092,115), (24608,90), (32136,51), (32491,27), (8885,512)] (by decide +kernel)
private theorem r50420 : OptReplay.Span certDb 50420 50421 :=
  OptReplay.advanceRup certDb 50420 [(33499,271), (664,311), (7360,264), (41271,304), (36803,512)] (by decide +kernel)
private theorem r50421 : OptReplay.Span certDb 50421 50422 :=
  OptReplay.advanceRup certDb 50421 [(507,271), (4216,343), (3249,383), (4232,279), (4229,295), (7328,338), (7345,378), (49099,512)] (by decide +kernel)
private theorem r50422 : OptReplay.Span certDb 50422 50423 :=
  OptReplay.advanceRup certDb 50422 [(14040,198), (21795,175), (50224,255), (40420,207), (41269,512)] (by decide +kernel)
private theorem r50423 : OptReplay.Span certDb 50423 50424 :=
  OptReplay.advanceRup certDb 50423 [(7420,336), (4473,257), (45412,329), (41270,304), (50195,264), (43848,512)] (by decide +kernel)
private theorem r50424 : OptReplay.Span certDb 50424 50425 :=
  OptReplay.advanceRup certDb 50424 [(36555,305), (42727,329), (41270,512)] (by decide +kernel)
private theorem r50425 : OptReplay.Span certDb 50425 50426 :=
  OptReplay.advanceRup certDb 50425 [(44857,191), (7427,222), (14040,198), (5604,512)] (by decide +kernel)
private theorem r50426 : OptReplay.Span certDb 50426 50427 :=
  OptReplay.advanceRup certDb 50426 [(4077,369), (50203,512)] (by decide +kernel)
private theorem r50427 : OptReplay.Span certDb 50427 50428 :=
  OptReplay.advanceRup certDb 50427 [(50322,201), (36878,177), (7392,512)] (by decide +kernel)
private theorem r50428 : OptReplay.Span certDb 50428 50429 :=
  OptReplay.advanceRup certDb 50428 [(7392,176), (21792,192), (40626,512)] (by decide +kernel)
private theorem r50429 : OptReplay.Span certDb 50429 50430 :=
  OptReplay.advanceRup certDb 50429 [(545,265), (50426,321), (14026,368), (23610,512)] (by decide +kernel)
private theorem r50430 : OptReplay.Span certDb 50430 50431 :=
  OptReplay.advanceRup certDb 50430 [(49928,215), (48822,143), (7447,288), (14026,368), (17288,313), (41358,206), (6159,191), (6153,199), (14040,512)] (by decide +kernel)
private theorem r50431 : OptReplay.Span certDb 50431 50432 :=
  OptReplay.advanceRup certDb 50431 [(50430,264), (678,329), (43962,305), (4493,313), (41270,206), (6159,191), (6153,199), (14040,512)] (by decide +kernel)
private theorem r50432 : OptReplay.Span certDb 50432 50433 :=
  OptReplay.advanceRup certDb 50432 [(49928,215), (7420,336), (48822,143), (50431,320), (36684,265), (24842,369), (14026,512)] (by decide +kernel)
private theorem r50433 : OptReplay.Span certDb 50433 50434 :=
  OptReplay.advanceRup certDb 50433 [(49928,215), (7420,336), (48822,143), (50432,296), (40385,345), (50429,512)] (by decide +kernel)
private theorem r50434 : OptReplay.Span certDb 50434 50435 :=
  OptReplay.advanceRup certDb 50434 [(41270,328), (30931,320), (618,512)] (by decide +kernel)
private theorem r50435 : OptReplay.Span certDb 50435 50436 :=
  OptReplay.advanceRup certDb 50435 [(24055,329), (48300,313), (725,289), (7416,200), (7405,184), (7480,320), (5997,225), (4723,353), (7431,512)] (by decide +kernel)
private theorem r50436 : OptReplay.Span certDb 50436 50437 :=
  OptReplay.advanceRup certDb 50436 [(50006,231), (1258,228), (45001,255), (41279,158), (37433,166), (6114,191), (48998,238), (822,247), (45814,207), (49928,175), (49472,127), (48744,22), (1079,119), (43500,512)] (by decide +kernel)
private theorem r50437 : OptReplay.Span certDb 50437 50438 :=
  OptReplay.advanceRup certDb 50437 [(50006,231), (1258,228), (45001,255), (41279,158), (37433,166), (6114,191), (48998,238), (822,247), (45814,207), (49928,175), (48744,22), (43500,118), (50013,95), (1087,87), (1089,55), (41797,63), (49957,7), (34197,512)] (by decide +kernel)
private theorem r50438 : OptReplay.Span certDb 50438 50439 :=
  OptReplay.advanceRup certDb 50438 [(50013,95), (50436,111), (45001,255), (50006,231), (41279,158), (37433,166), (6035,223), (48998,238), (45814,207), (49928,175), (7321,78), (7300,62), (50117,512)] (by decide +kernel)
private theorem r50439 : OptReplay.Span certDb 50439 50440 :=
  OptReplay.advanceRup certDb 50439 [(50437,126), (37950,87), (50006,231), (37433,166), (6114,191), (6035,223), (822,247), (45814,207), (49928,175), (50013,95), (1255,220), (50438,70), (48038,54), (50066,14), (37698,31), (6553,79), (35261,512)] (by decide +kernel)
private theorem r50440 : OptReplay.Span certDb 50440 50441 :=
  OptReplay.advanceRup certDb 50440 [(50006,231), (1258,228), (45001,255), (41279,158), (37433,166), (6114,191), (6035,223), (822,247), (49928,175), (50436,111), (50437,126), (37950,87), (50439,119), (7299,54), (43500,23), (41829,47), (42005,95), (1243,172), (34437,205), (1255,220), (49548,213), (50244,512)] (by decide +kernel)
private theorem r50441 : OptReplay.Span certDb 50441 50442 :=
  OptReplay.advanceRup certDb 50441 [(50440,38), (50006,231), (1258,228), (37433,166), (6114,191), (6035,223), (822,247), (45814,207), (49928,175), (50068,22), (46259,78), (49951,119), (49952,47), (49111,71), (35865,111), (1243,172), (35259,205), (33704,213), (50244,512)] (by decide +kernel)
private theorem r50442 : OptReplay.Span certDb 50442 50443 :=
  OptReplay.advanceRup certDb 50442 [(45001,255), (50006,231), (41279,158), (48998,238), (45814,207), (50440,38), (50441,127), (48744,22), (42192,512)] (by decide +kernel)
private theorem r50443 : OptReplay.Span certDb 50443 50444 :=
  OptReplay.advanceRup certDb 50443 [(50442,102), (50006,231), (37433,166), (6114,191), (6035,223), (822,247), (45814,207), (49928,175), (41374,95), (34845,47), (1255,220), (1243,172), (49835,78), (49548,213), (48886,63), (50012,244), (39517,512)] (by decide +kernel)
private theorem r50444 : OptReplay.Span certDb 50444 50445 :=
  OptReplay.advanceRup certDb 50444 [(1243,172), (5674,221), (1255,94), (46560,15), (50260,7), (7271,512)] (by decide +kernel)
private theorem r50445 : OptReplay.Span certDb 50445 50446 :=
  OptReplay.advanceRup certDb 50445 [(50442,102), (48310,22), (50013,119), (50443,39), (45001,255), (50006,231), (41279,158), (48998,238), (24024,127), (48745,512)] (by decide +kernel)
private theorem r50446 : OptReplay.Span certDb 50446 50447 :=
  OptReplay.advanceRup certDb 50446 [(50012,244), (50006,231), (37433,166), (6035,223), (50244,204), (5674,221), (1255,94), (50445,79), (44738,253), (822,247), (50442,102), (48310,22), (36355,111), (50013,119), (869,237), (45001,255), (41279,158), (6114,191), (45814,207), (8904,86), (50014,63), (1170,71), (1246,188), (33253,196), (6164,512)] (by decide +kernel)
private theorem r50447 : OptReplay.Span certDb 50447 50448 :=
  OptReplay.advanceRup certDb 50447 [(50006,231), (37433,166), (6035,223), (50244,204), (50012,244), (50442,102), (6114,191), (822,247), (45814,207), (5674,221), (869,237), (1255,94), (46560,15), (50260,7), (50446,126), (24307,63), (1053,87), (1246,188), (50245,512)] (by decide +kernel)
private theorem r50448 : OptReplay.Span certDb 50448 50449 :=
  OptReplay.advanceRup certDb 50448 [(23601,509), (34711,453), (325,429), (45496,501), (25132,477), (40585,437), (19952,484), (2320,493), (3167,413), (36874,512)] (by decide +kernel)
private theorem r50449 : OptReplay.Span certDb 50449 50450 :=
  OptReplay.advanceRup certDb 50449 [(280,401), (31661,508), (49975,397), (7359,392), (14014,488), (35658,512)] (by decide +kernel)
private theorem r50450 : OptReplay.Span certDb 50450 50451 :=
  OptReplay.advanceRup certDb 50450 [(62,505), (37919,393), (7442,508), (7359,396), (49975,512)] (by decide +kernel)
private theorem r50451 : OptReplay.Span certDb 50451 50452 :=
  OptReplay.advanceRup certDb 50451 [(47524,453), (93,501), (41778,405), (45711,389), (341,429), (184,485), (24320,477), (1497,509), (40145,492), (23455,461), (40585,397), (49571,445), (36845,512)] (by decide +kernel)
private theorem r50452 : OptReplay.Span certDb 50452 50453 :=
  OptReplay.advanceRup certDb 50452 [(1163,91), (42026,83), (23651,107), (13977,42), (41472,512)] (by decide +kernel)
private theorem r50453 : OptReplay.Span certDb 50453 50454 :=
  OptReplay.advanceRup certDb 50453 [(5283,313), (24052,512)] (by decide +kernel)
private theorem r50454 : OptReplay.Span certDb 50454 50455 :=
  OptReplay.advanceRup certDb 50454 [(48808,83), (39267,107), (41832,91), (45747,123), (7329,512)] (by decide +kernel)
private theorem r50455 : OptReplay.Span certDb 50455 50456 :=
  OptReplay.advanceRup certDb 50455 [(7329,90), (48856,512)] (by decide +kernel)
private theorem r50456 : OptReplay.Span certDb 50456 50457 :=
  OptReplay.advanceRup certDb 50456 [(38976,383), (39190,327), (38459,311), (7319,70), (7312,54), (46555,512)] (by decide +kernel)
private theorem r50457 : OptReplay.Span certDb 50457 50458 :=
  OptReplay.advanceRup certDb 50457 [(46540,395), (7510,464), (7460,392), (280,401), (46310,489), (37919,473), (14095,498), (7520,490), (7516,474), (27828,512)] (by decide +kernel)
private theorem r50458 : OptReplay.Span certDb 50458 50459 :=
  OptReplay.advanceRup certDb 50458 [(21868,507), (27415,427), (7524,504), (27317,451), (7488,424), (59,489), (7502,448), (38689,481), (7520,490), (7518,482), (25190,512)] (by decide +kernel)
private theorem r50459 : OptReplay.Span certDb 50459 50460 :=
  OptReplay.advanceRup certDb 50459 [(50458,467), (46540,395), (7510,464), (7460,392), (279,425), (46310,489), (2971,409), (7488,426), (7520,490), (7476,410), (2365,512)] (by decide +kernel)
private theorem r50460 : OptReplay.Span certDb 50460 50461 :=
  OptReplay.advanceRup certDb 50460 [(753,281), (4915,345), (662,337), (24653,265), (4719,353), (50453,297), (26690,368), (3626,377), (50459,475), (7516,472), (25213,481), (7518,482), (28486,451), (7502,448), (41431,425), (45706,409), (7488,426), (7476,410), (40318,442), (34672,512)] (by decide +kernel)
private theorem r50461 : OptReplay.Span certDb 50461 50462 :=
  OptReplay.advanceRup certDb 50461 [(716,305), (21379,432), (50460,257), (44602,376), (443,297), (25226,345), (3730,265), (3678,353), (37913,337), (3626,369), (50457,466), (27415,427), (27317,451), (7488,424), (7502,448), (38689,481), (41431,473), (7518,482), (7516,474), (45730,489), (2334,491), (7520,512)] (by decide +kernel)
private theorem r50462 : OptReplay.Span certDb 50462 50463 :=
  OptReplay.advanceRup certDb 50462 [(38689,481), (45730,489), (7518,482), (7520,490), (25190,512)] (by decide +kernel)
private theorem r50463 : OptReplay.Span certDb 50463 50464 :=
  OptReplay.advanceRup certDb 50463 [(38362,507), (27415,467), (25713,459), (21382,410), (2365,491), (7520,488), (32086,409), (45730,425), (35117,441), (41940,392), (35658,465), (49988,481), (7510,336), (21391,328), (26699,312), (42311,256), (48722,512)] (by decide +kernel)
private theorem r50464 : OptReplay.Span certDb 50464 50465 :=
  OptReplay.advanceRup certDb 50464 [(26699,312), (33560,377), (48722,257), (21388,512)] (by decide +kernel)
private theorem r50465 : OptReplay.Span certDb 50465 50466 :=
  OptReplay.advanceRup certDb 50465 [(4430,289), (37700,265), (19867,312), (36802,512)] (by decide +kernel)
private theorem r50466 : OptReplay.Span certDb 50466 50467 :=
  OptReplay.advanceRup certDb 50466 [(37351,451), (2025,411), (7502,320), (7476,280), (5050,313), (23531,512)] (by decide +kernel)
private theorem r50467 : OptReplay.Span certDb 50467 50468 :=
  OptReplay.advanceRup certDb 50467 [(25330,311), (7319,70), (7312,54), (46555,512)] (by decide +kernel)
private theorem r50468 : OptReplay.Span certDb 50468 50469 :=
  OptReplay.advanceRup certDb 50468 [(41778,405), (1233,18), (43463,123), (41463,35), (1239,420), (23249,75), (1248,460), (37049,445), (24343,477), (26531,501), (26412,485), (31451,397), (1245,58), (1257,98), (36813,512)] (by decide +kernel)
private theorem r50469 : OptReplay.Span certDb 50469 50470 :=
  OptReplay.advanceRup certDb 50469 [(7297,114), (27426,512)] (by decide +kernel)
private theorem r50470 : OptReplay.Span certDb 50470 50471 :=
  OptReplay.advanceRup certDb 50470 [(413,379), (23671,512)] (by decide +kernel)
private theorem r50471 : OptReplay.Span certDb 50471 50472 :=
  OptReplay.advanceRup certDb 50471 [(7476,280), (582,257), (37521,377), (44664,305), (21378,384), (21388,480), (21379,432), (24043,393), (16954,512)] (by decide +kernel)
private theorem r50472 : OptReplay.Span certDb 50472 50473 :=
  OptReplay.advanceRup certDb 50472 [(21378,384), (19541,361), (7520,488), (47499,449), (31827,497), (7502,320), (32043,441), (4720,313), (7500,512)] (by decide +kernel)
private theorem r50473 : OptReplay.Span certDb 50473 50474 :=
  OptReplay.advanceRup certDb 50473 [(44651,91), (44644,512)] (by decide +kernel)
private theorem r50474 : OptReplay.Span certDb 50474 50475 :=
  OptReplay.advanceRup certDb 50474 [(45746,71), (25742,111), (23486,78), (25129,55), (7319,66), (7339,366), (49166,103), (1157,83), (43423,123), (42173,350), (7328,342), (48856,35), (583,335), (4509,359), (47091,114), (47481,512)] (by decide +kernel)
private theorem r50475 : OptReplay.Span certDb 50475 50476 :=
  OptReplay.advanceRup certDb 50475 [(48431,267), (25780,299), (46262,258), (41790,315), (44642,379), (7492,512)] (by decide +kernel)
private theorem r50476 : OptReplay.Span certDb 50476 50477 :=
  OptReplay.advanceRup certDb 50476 [(46480,19), (44255,98), (23247,58), (34509,67), (6923,51), (7319,70), (7312,54), (45746,7), (46553,512)] (by decide +kernel)
private theorem r50477 : OptReplay.Span certDb 50477 50478 :=
  OptReplay.advanceRup certDb 50477 [(46560,95), (46556,71), (7330,118), (7319,66), (31333,55), (45702,51), (7312,512)] (by decide +kernel)
private theorem r50478 : OptReplay.Span certDb 50478 50479 :=
  OptReplay.advanceRup certDb 50478 [(43000,123), (45702,67), (48343,19), (7320,74), (7033,59), (23244,512)] (by decide +kernel)
private theorem r50479 : OptReplay.Span certDb 50479 50480 :=
  OptReplay.advanceRup certDb 50479 [(1059,127), (29335,15), (7345,378), (7278,266), (3568,512)] (by decide +kernel)
private theorem r50480 : OptReplay.Span certDb 50480 50481 :=
  OptReplay.advanceRup certDb 50480 [(24538,7), (1087,87), (42159,126), (44129,512)] (by decide +kernel)
private theorem r50481 : OptReplay.Span certDb 50481 50482 :=
  OptReplay.advanceRup certDb 50481 [(32799,315), (32632,298), (37917,512)] (by decide +kernel)
private theorem r50482 : OptReplay.Span certDb 50482 50483 :=
  OptReplay.advanceRup certDb 50482 [(3751,367), (34709,318), (4956,512)] (by decide +kernel)
private theorem r50483 : OptReplay.Span certDb 50483 50484 :=
  OptReplay.advanceRup certDb 50483 [(1141,35), (38064,75), (42645,267), (413,379), (480,339), (41850,11), (6409,123), (1182,83), (33436,42), (24608,90), (7278,14), (7345,126), (7328,86), (7057,27), (34743,111), (35075,31), (37475,39), (7291,282), (7296,290), (24655,512)] (by decide +kernel)
private theorem r50484 : OptReplay.Span certDb 50484 50485 :=
  OptReplay.advanceRup certDb 50484 [(38791,71), (38794,23), (7319,322), (7286,274), (50173,259), (607,331), (4024,283), (42341,512)] (by decide +kernel)
private theorem r50485 : OptReplay.Span certDb 50485 50486 :=
  OptReplay.advanceRup certDb 50485 [(48146,47), (31849,7), (35076,123), (480,339), (41898,19), (43515,67), (50484,87), (7328,82), (13944,258), (1181,43), (4026,275), (7305,298), (37732,362), (4062,307), (29655,512)] (by decide +kernel)
private theorem r50486 : OptReplay.Span certDb 50486 50487 :=
  OptReplay.advanceRup certDb 50486 [(42645,267), (413,379), (35076,123), (38415,11), (7345,126), (7278,14), (50485,98), (1118,67), (38302,3), (6781,19), (42337,83), (7269,512)] (by decide +kernel)
private theorem r50487 : OptReplay.Span certDb 50487 50488 :=
  OptReplay.advanceRup certDb 50487 [(480,339), (50484,87), (31849,7), (48146,47), (13944,258), (7305,298), (4026,275), (37732,362), (4062,307), (29655,512)] (by decide +kernel)
private theorem r50488 : OptReplay.Span certDb 50488 50489 :=
  OptReplay.advanceRup certDb 50488 [(50173,323), (4026,275), (7319,70), (7286,22), (48293,512)] (by decide +kernel)
private theorem r50489 : OptReplay.Span certDb 50489 50490 :=
  OptReplay.advanceRup certDb 50489 [(39234,331), (45746,71), (40003,23), (7319,322), (7286,274), (4024,283), (42341,512)] (by decide +kernel)
private theorem r50490 : OptReplay.Span certDb 50490 50491 :=
  OptReplay.advanceRup certDb 50490 [(41855,82), (28439,67), (480,339), (26668,279), (50489,7), (7267,262), (13944,86), (3766,287), (3765,295), (38353,71), (33537,31), (37475,39), (43488,291), (7296,512)] (by decide +kernel)
private theorem r50491 : OptReplay.Span certDb 50491 50492 :=
  OptReplay.advanceRup certDb 50491 [(41855,82), (28439,67), (26668,279), (50490,258), (4025,283), (50488,14), (34743,111), (35075,31), (50487,302), (7291,286), (4211,351), (510,319), (23111,512)] (by decide +kernel)
private theorem r50492 : OptReplay.Span certDb 50492 50493 :=
  OptReplay.advanceRup certDb 50492 [(480,339), (31849,7), (7267,258), (50173,323), (4026,275), (7286,22), (48162,63), (38794,87), (42033,103), (50071,38), (16542,70), (38699,512)] (by decide +kernel)
private theorem r50493 : OptReplay.Span certDb 50493 50494 :=
  OptReplay.advanceRup certDb 50493 [(50492,15), (480,339), (50173,323), (4026,275), (7286,22), (38794,87), (40003,7), (48293,71), (16542,512)] (by decide +kernel)
private theorem r50494 : OptReplay.Span certDb 50494 50495 :=
  OptReplay.advanceRup certDb 50494 [(39203,3), (1095,115), (1141,35), (38064,75), (42645,267), (413,379), (26669,383), (26668,279), (32522,271), (7279,10), (48864,27), (41855,82), (6923,91), (1181,43), (42993,123), (28439,67), (7345,126), (50491,326), (505,335), (48340,319), (31892,311), (19279,302), (32543,286), (31042,263), (4211,351), (4218,343), (50492,15), (50493,259), (39234,331), (7267,6), (40003,23), (40848,95), (1059,31), (7286,274), (16581,282), (4024,512)] (by decide +kernel)
private theorem r50495 : OptReplay.Span certDb 50495 50496 :=
  OptReplay.advanceRup certDb 50495 [(31849,7), (480,339), (48340,319), (31892,311), (19279,302), (31042,263), (4218,343), (7267,258), (7328,86), (50173,323), (4026,275), (38791,71), (38794,23), (13939,512)] (by decide +kernel)
private theorem r50496 : OptReplay.Span certDb 50496 50497 :=
  OptReplay.advanceRup certDb 50496 [(413,379), (26669,383), (7345,126), (34743,111), (35075,31), (50173,323), (4025,283), (7319,70), (7291,286), (48877,103), (3766,263), (48598,331), (13940,354), (50481,362), (475,512)] (by decide +kernel)
private theorem r50497 : OptReplay.Span certDb 50497 50498 :=
  OptReplay.advanceRup certDb 50497 [(42645,267), (413,379), (26669,383), (32522,271), (1141,35), (39203,3), (50494,18), (41850,11), (6409,123), (1182,83), (6949,67), (24608,90), (7278,14), (7345,126), (43046,27), (31849,7), (50495,327), (50496,259), (7267,262), (3766,287), (3751,343), (3765,295), (50483,512)] (by decide +kernel)
private theorem r50498 : OptReplay.Span certDb 50498 50499 :=
  OptReplay.advanceRup certDb 50498 [(480,339), (39234,331), (7267,262), (3764,303), (3766,287), (3751,343), (7291,282), (7328,86), (24655,291), (32199,307), (48800,79), (36157,55), (13977,512)] (by decide +kernel)
private theorem r50499 : OptReplay.Span certDb 50499 50500 :=
  OptReplay.advanceRup certDb 50499 [(447,359), (50495,327), (31849,7), (34743,111), (35075,31), (50498,258), (50173,323), (4026,275), (7319,70), (48877,103), (7336,354), (39250,306), (478,512)] (by decide +kernel)
private theorem r50500 : OptReplay.Span certDb 50500 50501 :=
  OptReplay.advanceRup certDb 50500 [(46556,71), (46560,95), (480,339), (50173,323), (4026,275), (7319,326), (48340,319), (31892,311), (19279,302), (31042,263), (4218,343), (13939,22), (7328,86), (1224,31), (50480,119), (27738,111), (36784,39), (35813,79), (27462,55), (37900,47), (46436,62), (43495,102), (44239,190), (40516,255), (47699,159), (41279,230), (1237,156), (47700,247), (1264,244), (47701,206), (36486,239), (40418,175), (5948,167), (48852,143), (41292,512)] (by decide +kernel)
private theorem r50501 : OptReplay.Span certDb 50501 50502 :=
  OptReplay.advanceRup certDb 50501 [(48340,319), (31892,311), (19279,302), (31042,263), (7315,62), (4218,343), (7267,6), (49986,118), (23785,103), (44419,87), (7328,512)] (by decide +kernel)
private theorem r50502 : OptReplay.Span certDb 50502 50503 :=
  OptReplay.advanceRup certDb 50502 [(46560,95), (49400,78), (17282,118), (32498,62), (23785,512)] (by decide +kernel)
private theorem r50503 : OptReplay.Span certDb 50503 50504 :=
  OptReplay.advanceRup certDb 50503 [(447,359), (13946,286), (7267,262), (3766,512)] (by decide +kernel)
private theorem r50504 : OptReplay.Span certDb 50504 50505 :=
  OptReplay.advanceRup certDb 50504 [(50497,99), (50478,91), (42645,267), (413,379), (480,339), (447,359), (32522,271), (48709,3), (25387,11), (41439,115), (1182,83), (1209,59), (7278,14), (7329,122), (43463,67), (47689,43), (39795,27), (50499,127), (46556,71), (50500,259), (39262,315), (50503,6), (25742,111), (50502,103), (50501,327), (7336,354), (7319,322), (3988,512)] (by decide +kernel)
private theorem r50505 : OptReplay.Span certDb 50505 50506 :=
  OptReplay.advanceRup certDb 50505 [(26669,383), (26668,279), (45746,71), (24538,23), (25334,87), (31849,127), (7345,122), (42993,83), (7328,342), (3751,263), (3750,303), (16551,326), (19279,512)] (by decide +kernel)
private theorem r50506 : OptReplay.Span certDb 50506 50507 :=
  OptReplay.advanceRup certDb 50506 [(26669,383), (7345,122), (50503,26), (39795,512)] (by decide +kernel)
private theorem r50507 : OptReplay.Span certDb 50507 50508 :=
  OptReplay.advanceRup certDb 50507 [(50504,19), (50497,99), (413,379), (480,339), (447,359), (26668,279), (7336,354), (36797,291), (3988,323), (50505,7), (7267,262), (3764,303), (3751,343), (3765,295), (19279,327), (50506,126), (37950,87), (34770,115), (49114,11), (7279,512)] (by decide +kernel)
private theorem r50508 : OptReplay.Span certDb 50508 50509 :=
  OptReplay.advanceRup certDb 50508 [(50507,102), (48877,71), (50504,19), (50497,99), (413,379), (26668,279), (50502,7), (7267,262), (50506,126), (3764,303), (3766,287), (3765,295), (35075,31), (42033,23), (19279,327), (7286,274), (7272,86), (50068,39), (4024,283), (23671,291), (50484,66), (7296,34), (7291,26), (7219,512)] (by decide +kernel)
private theorem r50509 : OptReplay.Span certDb 50509 50510 :=
  OptReplay.advanceRup certDb 50509 [(50497,99), (413,379), (50508,110), (25742,7), (34743,127), (50506,512)] (by decide +kernel)
private theorem r50510 : OptReplay.Span certDb 50510 50511 :=
  OptReplay.advanceRup certDb 50510 [(31849,7), (480,339), (50484,87), (13944,512)] (by decide +kernel)
private theorem r50511 : OptReplay.Span certDb 50511 50512 :=
  OptReplay.advanceRup certDb 50511 [(50504,19), (50497,99), (413,379), (480,339), (26669,383), (26668,279), (50509,2), (37808,67), (21536,11), (7320,74), (7279,114), (6450,123), (7345,126), (50510,326), (31892,311), (19279,302), (42034,295), (4218,343), (34770,290), (23671,275), (36320,512)] (by decide +kernel)
private theorem r50512 : OptReplay.Span certDb 50512 50513 :=
  OptReplay.advanceRup certDb 50512 [(4026,275), (413,379), (7345,126), (27700,362), (42033,103), (475,355), (7336,512)] (by decide +kernel)
private theorem r50513 : OptReplay.Span certDb 50513 50514 :=
  OptReplay.advanceRup certDb 50513 [(45747,114), (37883,58), (6457,512)] (by decide +kernel)
private theorem r50514 : OptReplay.Span certDb 50514 50515 :=
  OptReplay.advanceRup certDb 50514 [(7269,66), (44644,43), (3760,319), (3766,263), (46560,95), (37900,47), (24538,7), (50495,327), (48162,63), (50299,303), (7315,314), (44647,362), (7305,298), (532,512)] (by decide +kernel)
private theorem r50515 : OptReplay.Span certDb 50515 50516 :=
  OptReplay.advanceRup certDb 50515 [(7269,66), (44644,43), (3760,319), (46560,95), (26668,279), (4026,275), (7286,22), (37900,47), (24538,7), (1224,31), (4025,283), (50514,127), (7273,102), (42192,39), (6903,55), (13959,306), (4062,299), (31812,291), (7305,302), (7296,294), (3763,512)] (by decide +kernel)
private theorem r50516 : OptReplay.Span certDb 50516 50517 :=
  OptReplay.advanceRup certDb 50516 [(24538,7), (27738,111), (1224,31), (46556,71), (7273,102), (13987,362), (6883,79), (3962,331), (7324,512)] (by decide +kernel)
private theorem r50517 : OptReplay.Span certDb 50517 50518 :=
  OptReplay.advanceRup certDb 50517 [(50504,19), (50497,99), (50478,91), (447,359), (26669,383), (26668,279), (46560,95), (50511,258), (50173,323), (4026,275), (4025,283), (7286,22), (1224,31), (24538,7), (37900,47), (50512,122), (42993,83), (39795,27), (7291,286), (3766,263), (3754,335), (50513,3), (7269,66), (44644,43), (47679,10), (43352,35), (50515,58), (34476,75), (50516,126), (50495,327), (42033,103), (50299,303), (7336,354), (44647,362), (475,512)] (by decide +kernel)
private theorem r50518 : OptReplay.Span certDb 50518 50519 :=
  OptReplay.advanceRup certDb 50518 [(4026,275), (478,307), (39250,512)] (by decide +kernel)
private theorem r50519 : OptReplay.Span certDb 50519 50520 :=
  OptReplay.advanceRup certDb 50519 [(447,359), (50518,355), (7336,102), (4025,283), (50173,323), (42645,267), (32522,271), (7278,10), (44219,43), (480,339), (26669,383), (38794,87), (48293,71), (7328,342), (3751,263), (3750,303), (3747,335), (7459,286), (3746,351), (44532,111), (13987,362), (40680,38), (3962,331), (41374,95), (16581,30), (1052,512)] (by decide +kernel)
private theorem r50520 : OptReplay.Span certDb 50520 50521 :=
  OptReplay.advanceRup certDb 50520 [(40680,302), (38969,291), (3763,295), (7296,512)] (by decide +kernel)
private theorem r50521 : OptReplay.Span certDb 50521 50522 :=
  OptReplay.advanceRup certDb 50521 [(447,359), (26669,383), (7459,262), (7291,30), (3751,343), (37949,87), (7328,512)] (by decide +kernel)
private theorem r50522 : OptReplay.Span certDb 50522 50523 :=
  OptReplay.advanceRup certDb 50522 [(4025,283), (4026,275), (42645,267), (50520,363), (33358,330), (42209,314), (612,291), (13938,302), (7296,294), (3763,512)] (by decide +kernel)
private theorem r50523 : OptReplay.Span certDb 50523 50524 :=
  OptReplay.advanceRup certDb 50523 [(50504,19), (42645,267), (32522,271), (50517,15), (7278,10), (21536,3), (50497,99), (40774,27), (7270,122), (42993,83), (7269,66), (44219,43), (43352,35), (50478,91), (480,339), (447,359), (26668,279), (4026,275), (4025,283), (7286,22), (50518,355), (7336,102), (49480,7), (50521,286), (3766,263), (3760,319), (50522,38), (34845,47), (38804,63), (36784,87), (42192,126), (7328,342), (50519,74), (3750,303), (7164,59), (44647,362), (7315,314), (3962,331), (42197,512)] (by decide +kernel)
private theorem r50524 : OptReplay.Span certDb 50524 50525 :=
  OptReplay.advanceRup certDb 50524 [(7267,6), (45746,71), (480,339), (447,359), (26668,279), (27225,103), (34627,87), (34843,23), (7336,354), (7328,342), (3988,323), (3750,303), (16551,326), (19279,512)] (by decide +kernel)
private theorem r50525 : OptReplay.Span certDb 50525 50526 :=
  OptReplay.advanceRup certDb 50525 [(413,379), (480,339), (23671,275), (36320,512)] (by decide +kernel)
private theorem r50526 : OptReplay.Span certDb 50526 50527 :=
  OptReplay.advanceRup certDb 50526 [(50525,291), (42645,267), (32522,271), (7278,10), (44219,43), (50524,39), (13938,302), (7296,294), (3763,512)] (by decide +kernel)
private theorem r50527 : OptReplay.Span certDb 50527 50528 :=
  OptReplay.advanceRup certDb 50527 [(42645,267), (413,379), (480,339), (447,359), (32522,271), (50497,99), (50504,19), (50517,15), (7278,10), (40774,27), (43352,35), (21536,3), (7270,122), (42993,83), (50523,259), (50525,291), (50526,262), (3766,287), (3751,343), (3765,295), (7328,86), (7296,38), (33536,31), (34527,512)] (by decide +kernel)
private theorem r50528 : OptReplay.Span certDb 50528 50529 :=
  OptReplay.advanceRup certDb 50528 [(50527,106), (26669,383), (26668,279), (32522,271), (3764,303), (3751,343), (19279,327), (50486,512)] (by decide +kernel)
private theorem r50529 : OptReplay.Span certDb 50529 50530 :=
  OptReplay.advanceRup certDb 50529 [(31849,7), (480,339), (26668,279), (50525,291), (7267,2), (37808,67), (48709,19), (38302,99), (46598,83), (39267,35), (50510,326), (19279,302), (4218,343), (3763,295), (7328,86), (7296,38), (37475,512)] (by decide +kernel)
private theorem r50530 : OptReplay.Span certDb 50530 50531 :=
  OptReplay.advanceRup certDb 50530 [(4026,275), (48709,19), (38302,99), (7286,22), (50512,512)] (by decide +kernel)
private theorem r50531 : OptReplay.Span certDb 50531 50532 :=
  OptReplay.advanceRup certDb 50531 [(447,359), (26669,383), (26668,279), (32522,271), (413,379), (42645,267), (50527,106), (35076,123), (38415,11), (7345,126), (7278,14), (34743,111), (35075,31), (50528,263), (50529,258), (4026,275), (4025,283), (50518,355), (50530,3), (13940,102), (42033,23), (7286,18), (41898,98), (6781,512)] (by decide +kernel)
private theorem r50532 : OptReplay.Span certDb 50532 50533 :=
  OptReplay.advanceRup certDb 50532 [(35076,123), (43107,83), (45702,67), (35073,98), (7269,18), (6781,512)] (by decide +kernel)
private theorem r50533 : OptReplay.Span certDb 50533 50534 :=
  OptReplay.advanceRup certDb 50533 [(447,359), (26669,383), (26668,279), (32522,271), (3754,335), (3746,351), (7333,94), (46560,15), (7278,266), (42251,323), (24540,275), (477,363), (4011,355), (50380,379), (7286,22), (7336,102), (7345,126), (48293,71), (44532,111), (13987,512)] (by decide +kernel)
private theorem r50534 : OptReplay.Span certDb 50534 50535 :=
  OptReplay.advanceRup certDb 50534 [(42251,323), (4011,355), (50380,379), (7319,70), (7336,102), (7345,126), (47681,512)] (by decide +kernel)
private theorem r50535 : OptReplay.Span certDb 50535 50536 :=
  OptReplay.advanceRup certDb 50535 [(46560,95), (48146,47), (7305,298), (24041,291), (41978,355), (13973,38), (7336,102), (50068,22), (6910,512)] (by decide +kernel)
private theorem r50536 : OptReplay.Span certDb 50536 50537 :=
  OptReplay.advanceRup certDb 50536 [(50531,347), (447,359), (26669,383), (32522,271), (35076,123), (38415,11), (50532,91), (38061,99), (38958,34), (26672,19), (43514,43), (43515,67), (7270,26), (6821,75), (1208,59), (50533,287), (7459,262), (3764,303), (19279,327), (50534,267), (7278,14), (46560,95), (7333,350), (3744,319), (50535,127), (46556,71), (7345,378), (7319,322), (45554,307), (37735,512)] (by decide +kernel)
private theorem r50537 : OptReplay.Span certDb 50537 50538 :=
  OptReplay.advanceRup certDb 50537 [(46556,71), (7345,378), (23631,363), (45554,307), (24480,355), (37735,323), (3501,291), (32077,39), (7296,512)] (by decide +kernel)
private theorem r50538 : OptReplay.Span certDb 50538 50539 :=
  OptReplay.advanceRup certDb 50538 [(414,339), (3501,291), (34770,512)] (by decide +kernel)
private theorem r50539 : OptReplay.Span certDb 50539 50540 :=
  OptReplay.advanceRup certDb 50539 [(34743,111), (35075,31), (7296,38), (34770,338), (32075,275), (50068,22), (34122,55), (27739,363), (32720,283), (26905,307), (13959,512)] (by decide +kernel)
private theorem r50540 : OptReplay.Span certDb 50540 50541 :=
  OptReplay.advanceRup certDb 50540 [(50537,126), (34743,111), (50538,379), (50539,290), (572,355), (27756,363), (44670,323), (7336,102), (13987,70), (48877,512)] (by decide +kernel)
private theorem r50541 : OptReplay.Span certDb 50541 50542 :=
  OptReplay.advanceRup certDb 50541 [(25125,291), (42251,323), (4011,355), (23618,339), (50380,379), (34770,127), (7345,512)] (by decide +kernel)
private theorem r50542 : OptReplay.Span certDb 50542 50543 :=
  OptReplay.advanceRup certDb 50542 [(50536,107), (50478,91), (50531,347), (447,359), (26669,383), (26668,279), (32522,271), (7270,26), (40774,11), (1190,75), (1208,59), (7320,66), (37271,42), (7219,35), (1181,83), (32685,114), (7217,19), (50533,287), (7459,262), (3751,343), (3765,295), (50541,267), (7278,14), (46560,95), (7333,350), (23819,335), (3744,319), (50540,512)] (by decide +kernel)
private theorem r50543 : OptReplay.Span certDb 50543 50544 :=
  OptReplay.advanceRup certDb 50543 [(23562,314), (23671,275), (45633,283), (7286,22), (7291,30), (1224,512)] (by decide +kernel)
private theorem r50544 : OptReplay.Span certDb 50544 50545 :=
  OptReplay.advanceRup certDb 50544 [(50543,291), (7296,38), (1216,47), (42192,23), (7305,298), (7286,274), (35318,512)] (by decide +kernel)
private theorem r50545 : OptReplay.Span certDb 50545 50546 :=
  OptReplay.advanceRup certDb 50545 [(49101,19), (48146,47), (28372,87), (7305,298), (7328,338), (652,512)] (by decide +kernel)
private theorem r50546 : OptReplay.Span certDb 50546 50547 :=
  OptReplay.advanceRup certDb 50546 [(414,339), (24480,355), (34781,283), (7328,86), (7336,102), (7291,30), (25334,7), (37949,512)] (by decide +kernel)
private theorem r50547 : OptReplay.Span certDb 50547 50548 :=
  OptReplay.advanceRup certDb 50547 [(39795,27), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50545,127), (50544,512)] (by decide +kernel)
private theorem r50548 : OptReplay.Span certDb 50548 50549 :=
  OptReplay.advanceRup certDb 50548 [(50542,122), (39795,27), (42993,83), (50536,107), (50478,91), (50531,347), (447,359), (26669,383), (26668,279), (46560,95), (7333,350), (3746,287), (3745,303), (3744,319), (7459,262), (26332,327), (7475,310), (23568,295), (3751,343), (50546,379), (50547,18), (1209,59), (43463,67), (41885,43), (50535,127), (46556,71), (49264,322), (649,339), (20051,38), (569,355), (38774,307), (7328,86), (25741,7), (1216,47), (7336,102), (28362,330), (7305,298), (50521,282), (5164,512)] (by decide +kernel)
private theorem r50549 : OptReplay.Span certDb 50549 50550 :=
  OptReplay.advanceRup certDb 50549 [(7291,30), (50521,6), (1135,512)] (by decide +kernel)
private theorem r50550 : OptReplay.Span certDb 50550 50551 :=
  OptReplay.advanceRup certDb 50550 [(24540,275), (26669,383), (37949,87), (1052,127), (39253,71), (7328,342), (46246,326), (3750,303), (19279,512)] (by decide +kernel)
private theorem r50551 : OptReplay.Span certDb 50551 50552 :=
  OptReplay.advanceRup certDb 50551 [(1249,204), (49275,255), (41279,230), (1237,156), (40023,212), (5685,512)] (by decide +kernel)
private theorem r50552 : OptReplay.Span certDb 50552 50553 :=
  OptReplay.advanceRup certDb 50552 [(21385,426), (1251,468), (33949,477), (46551,501), (40349,420), (8880,396), (35769,444), (2320,512)] (by decide +kernel)
private theorem r50553 : OptReplay.Span certDb 50553 50554 :=
  OptReplay.advanceRup certDb 50553 [(45649,451), (23190,509), (45754,461), (46540,395), (1251,468), (21381,402), (7541,474), (41778,405), (50552,493), (1260,490), (37540,445), (21658,421), (47983,512)] (by decide +kernel)
private theorem r50554 : OptReplay.Span certDb 50554 50555 :=
  OptReplay.advanceRup certDb 50554 [(346,401), (296,457), (32086,449), (1662,505), (7470,272), (7502,320), (32575,376), (4918,305), (39026,512)] (by decide +kernel)
private theorem r50555 : OptReplay.Span certDb 50555 50556 :=
  OptReplay.advanceRup certDb 50555 [(22389,507), (7416,200), (46985,169), (881,233), (7391,296), (7434,488), (50554,433), (21379,304), (30923,377), (18545,369), (725,289), (7524,504), (24168,512)] (by decide +kernel)
private theorem r50556 : OptReplay.Span certDb 50556 50557 :=
  OptReplay.advanceRup certDb 50556 [(50555,328), (26033,257), (618,321), (41299,128), (32660,369), (7409,192), (20216,313), (21598,185), (7405,512)] (by decide +kernel)
private theorem r50557 : OptReplay.Span certDb 50557 50558 :=
  OptReplay.advanceRup certDb 50557 [(625,289), (45245,417), (7478,512)] (by decide +kernel)
private theorem r50558 : OptReplay.Span certDb 50558 50559 :=
  OptReplay.advanceRup certDb 50558 [(45649,451), (7476,408), (50556,512)] (by decide +kernel)
private theorem r50559 : OptReplay.Span certDb 50559 50560 :=
  OptReplay.advanceRup certDb 50559 [(22389,507), (49275,255), (45754,461), (45649,451), (21382,482), (1236,412), (50553,466), (27415,427), (45776,403), (49151,394), (1242,428), (23351,499), (33948,493), (1260,490), (2338,475), (2351,419), (7516,344), (50557,265), (7360,136), (50558,280), (26664,377), (45072,329), (624,313), (7443,248), (7416,200), (7405,184), (5551,512)] (by decide +kernel)
private theorem r50560 : OptReplay.Span certDb 50560 50561 :=
  OptReplay.advanceRup certDb 50560 [(50478,91), (1209,59), (45754,461), (41439,115), (25387,11), (37867,445), (35769,500), (20086,483), (37589,485), (1257,512)] (by decide +kernel)
private theorem r50561 : OptReplay.Span certDb 50561 50562 :=
  OptReplay.advanceRup certDb 50561 [(22389,507), (1245,442), (26432,490), (26607,512)] (by decide +kernel)
private theorem r50562 : OptReplay.Span certDb 50562 50563 :=
  OptReplay.advanceRup certDb 50562 [(848,241), (941,201), (946,161), (947,153), (7416,328), (7380,416), (14024,392), (618,321), (42620,425), (7409,192), (7390,168), (938,209), (23900,176), (6091,512)] (by decide +kernel)
private theorem r50563 : OptReplay.Span certDb 50563 50564 :=
  OptReplay.advanceRup certDb 50563 [(49275,255), (50562,137), (7360,264), (41975,377), (40796,321), (7443,248), (7409,192), (33995,512)] (by decide +kernel)
private theorem r50564 : OptReplay.Span certDb 50564 50565 :=
  OptReplay.advanceRup certDb 50564 [(49275,255), (942,185), (939,201), (33995,249), (7405,312), (7416,328), (7443,376), (3730,273), (39847,305), (48788,257), (26532,512)] (by decide +kernel)
private theorem r50565 : OptReplay.Span certDb 50565 50566 :=
  OptReplay.advanceRup certDb 50565 [(50564,193), (7409,320), (7408,448), (33817,257), (29417,329), (36684,361), (41299,128), (7416,200), (7520,488), (48511,145), (40561,401), (7369,512)] (by decide +kernel)
private theorem r50566 : OptReplay.Span certDb 50566 50567 :=
  OptReplay.advanceRup certDb 50566 [(22389,507), (49275,255), (50478,91), (1209,59), (43463,67), (45754,461), (41885,43), (1257,484), (45022,403), (50561,444), (37540,492), (23650,501), (25396,429), (142,453), (49762,405), (2262,421), (2263,413), (1242,426), (21519,491), (50563,345), (50565,265), (7360,136), (848,241), (941,201), (946,161), (947,153), (7380,416), (14024,392), (42620,425), (7390,168), (1030,129), (41299,256), (41326,321), (7409,192), (938,209), (23900,176), (6091,512)] (by decide +kernel)
private theorem r50567 : OptReplay.Span certDb 50567 50568 :=
  OptReplay.advanceRup certDb 50567 [(477,363), (41885,43), (43463,67), (1209,59), (41439,115), (25387,11), (39795,27), (42993,83), (50478,91), (50559,410), (38363,395), (50560,477), (1254,474), (7426,216), (50566,482), (40576,490), (2337,512)] (by decide +kernel)
private theorem r50568 : OptReplay.Span certDb 50568 50569 :=
  OptReplay.advanceRup certDb 50568 [(34747,467), (26809,443), (1251,468), (1245,444), (31518,512)] (by decide +kernel)
private theorem r50569 : OptReplay.Span certDb 50569 50570 :=
  OptReplay.advanceRup certDb 50569 [(1209,59), (41439,115), (50478,91), (50568,475), (1254,476), (21466,410), (50560,512)] (by decide +kernel)
private theorem r50570 : OptReplay.Span certDb 50570 50571 :=
  OptReplay.advanceRup certDb 50570 [(7360,264), (7359,392), (37920,417), (7478,288), (7380,160), (742,257), (736,297), (41299,128), (7391,168), (1029,512)] (by decide +kernel)
private theorem r50571 : OptReplay.Span certDb 50571 50572 :=
  OptReplay.advanceRup certDb 50571 [(7478,288), (7380,160), (1028,169), (1033,129), (7391,296), (41299,256), (737,512)] (by decide +kernel)
private theorem r50572 : OptReplay.Span certDb 50572 50573 :=
  OptReplay.advanceRup certDb 50572 [(49275,255), (50569,459), (22389,507), (50478,91), (1209,59), (45754,461), (41439,115), (25387,11), (37867,445), (50560,411), (35769,500), (45649,451), (1236,412), (21382,482), (44776,428), (24503,493), (24221,421), (27621,397), (50553,466), (1260,490), (49151,394), (2351,419), (50570,136), (50571,416), (244,449), (7502,320), (41326,257), (41299,128), (45246,376), (1044,145), (1030,169), (7370,272), (7391,296), (3725,512)] (by decide +kernel)
private theorem r50573 : OptReplay.Span certDb 50573 50574 :=
  OptReplay.advanceRup certDb 50573 [(1260,490), (37540,445), (26607,443), (1245,512)] (by decide +kernel)
private theorem r50574 : OptReplay.Span certDb 50574 50575 :=
  OptReplay.advanceRup certDb 50574 [(41299,128), (45246,376), (1044,145), (910,225), (21598,185), (7370,272), (7431,352), (7405,312), (3678,512)] (by decide +kernel)
private theorem r50575 : OptReplay.Span certDb 50575 50576 :=
  OptReplay.advanceRup certDb 50575 [(49552,453), (1263,498), (41885,43), (1242,426), (27415,467), (1209,59), (39795,27), (42993,83), (50221,437), (50231,413), (31577,444), (33933,419), (1236,410), (21519,491), (50571,416), (1998,483), (244,449), (7408,192), (50574,256), (42638,377), (7524,504), (1647,489), (62,465), (1673,481), (7520,360), (7510,336), (7518,352), (45765,512)] (by decide +kernel)
private theorem r50576 : OptReplay.Span certDb 50576 50577 :=
  OptReplay.advanceRup certDb 50576 [(42638,377), (38966,361), (7524,504), (7520,488), (1647,512)] (by decide +kernel)
private theorem r50577 : OptReplay.Span certDb 50577 50578 :=
  OptReplay.advanceRup certDb 50577 [(244,449), (7408,192), (50576,257), (41299,128), (45246,376), (997,145), (910,225), (7370,272), (7431,352), (3684,512)] (by decide +kernel)
private theorem r50578 : OptReplay.Span certDb 50578 50579 :=
  OptReplay.advanceRup certDb 50578 [(7336,102), (43463,67), (7319,70), (1128,79), (1249,204), (34982,63), (47681,127), (24611,87), (42993,83), (39795,27), (41885,43), (50569,459), (22389,507), (41374,39), (23618,339), (477,363), (23190,509), (50478,91), (1209,59), (45754,461), (41439,115), (25387,11), (43544,149), (929,221), (5697,165), (982,141), (5400,253), (5685,213), (35264,222), (1240,166), (35055,151), (1252,214), (43686,191), (34156,231), (30409,199), (5805,175), (1246,188), (6172,173), (6165,197), (50567,472), (50572,477), (1254,474), (50573,492), (33948,429), (36550,405), (1242,426), (44776,501), (1263,498), (49552,453), (25185,396), (35769,444), (35353,419), (22840,491), (50448,421), (50575,137), (7360,264), (50577,417), (7478,288), (7380,160), (742,257), (736,297), (41299,128), (7391,168), (1029,512)] (by decide +kernel)
private theorem r50579 : OptReplay.Span certDb 50579 50580 :=
  OptReplay.advanceRup certDb 50579 [(45754,461), (1254,474), (50573,492), (33948,429), (1242,426), (44776,501), (25185,396), (1263,498), (35769,444), (2320,421), (35353,419), (7380,160), (7478,288), (1029,169), (736,297), (7391,512)] (by decide +kernel)
private theorem r50580 : OptReplay.Span certDb 50580 50581 :=
  OptReplay.advanceRup certDb 50580 [(50579,129), (7478,288), (41299,256), (742,512)] (by decide +kernel)
private theorem r50581 : OptReplay.Span certDb 50581 50582 :=
  OptReplay.advanceRup certDb 50581 [(48788,377), (38966,361), (7524,504), (7520,488), (1647,512)] (by decide +kernel)
private theorem r50582 : OptReplay.Span certDb 50582 50583 :=
  OptReplay.advanceRup certDb 50582 [(45754,461), (1254,474), (50573,492), (33948,429), (1242,426), (44776,501), (27415,467), (25185,396), (1263,498), (35769,444), (2320,421), (2322,413), (22840,491), (46253,483), (50581,257), (41299,128), (45246,376), (1030,169), (1042,153), (41975,345), (7391,296), (7376,408), (22758,353), (2637,481), (7518,512)] (by decide +kernel)
private theorem r50583 : OptReplay.Span certDb 50583 50584 :=
  OptReplay.advanceRup certDb 50583 [(244,449), (50569,459), (22389,507), (1209,59), (41439,115), (25387,11), (50478,91), (50582,476), (50560,411), (45649,451), (7502,320), (45245,345), (28492,257), (29417,329), (41299,128), (45246,376), (7416,200), (1030,169), (1033,161), (941,217), (881,233), (34420,193), (37416,240), (7391,296), (7427,222), (7383,184), (41752,225), (22758,353), (33715,231), (7431,512)] (by decide +kernel)
private theorem r50584 : OptReplay.Span certDb 50584 50585 :=
  OptReplay.advanceRup certDb 50584 [(22389,507), (41299,128), (45246,376), (41879,345), (1030,169), (7391,296), (22758,353), (443,313), (3725,273), (46579,177), (32257,329), (41271,304), (27347,512)] (by decide +kernel)
private theorem r50585 : OptReplay.Span certDb 50585 50586 :=
  OptReplay.advanceRup certDb 50585 [(49275,255), (50584,256), (41326,190), (29419,329), (28468,345), (923,223), (7416,200), (7427,216), (941,512)] (by decide +kernel)
private theorem r50586 : OptReplay.Span certDb 50586 50587 :=
  OptReplay.advanceRup certDb 50586 [(7416,200), (7462,280), (46985,169), (21890,297), (7391,512)] (by decide +kernel)
private theorem r50587 : OptReplay.Span certDb 50587 50588 :=
  OptReplay.advanceRup certDb 50587 [(62,465), (1673,481), (31211,409), (7510,336), (7518,352), (50464,512)] (by decide +kernel)
private theorem r50588 : OptReplay.Span certDb 50588 50589 :=
  OptReplay.advanceRup certDb 50588 [(49485,361), (34914,353), (7520,488), (7518,480), (2397,512)] (by decide +kernel)
private theorem r50589 : OptReplay.Span certDb 50589 50590 :=
  OptReplay.advanceRup certDb 50589 [(50588,377), (7524,504), (1647,489), (62,465), (31211,409), (50587,329), (40117,433), (7510,336), (50586,344), (36801,512)] (by decide +kernel)
private theorem r50590 : OptReplay.Span certDb 50590 50591 :=
  OptReplay.advanceRup certDb 50590 [(50569,459), (22389,507), (42251,323), (50380,379), (48154,307), (38399,299), (4011,355), (23618,339), (477,363), (41928,330), (674,283), (1209,59), (50478,91), (244,449), (50583,265), (50585,321), (7502,450), (22749,395), (27344,498), (27317,426), (28486,483), (34957,419), (45649,410), (31259,444), (18210,492), (27415,467), (1257,484), (27328,501), (50560,477), (48375,491), (2263,413), (1254,474), (22932,443), (37351,403), (50589,257), (41299,128), (45246,376), (1030,169), (1042,153), (7391,296), (7376,408), (441,337), (2856,401), (49337,512)] (by decide +kernel)
private theorem r50591 : OptReplay.Span certDb 50591 50592 :=
  OptReplay.advanceRup certDb 50591 [(22749,395), (27344,498), (28486,483), (45649,410), (31259,444), (18210,492), (1257,484), (2262,512)] (by decide +kernel)
private theorem r50592 : OptReplay.Span certDb 50592 50593 :=
  OptReplay.advanceRup certDb 50592 [(22389,507), (21382,410), (1257,484), (7567,490), (50560,477), (33874,429), (48375,427), (1242,512)] (by decide +kernel)
private theorem r50593 : OptReplay.Span certDb 50593 50594 :=
  OptReplay.advanceRup certDb 50593 [(1209,59), (50478,91), (50560,477), (40576,490), (1254,474), (2336,419), (41423,512)] (by decide +kernel)
private theorem r50594 : OptReplay.Span certDb 50594 50595 :=
  OptReplay.advanceRup certDb 50594 [(50569,459), (22389,507), (1209,59), (41439,115), (25387,11), (50478,91), (50591,451), (50592,482), (50593,411), (1236,412), (50553,466), (27415,427), (45776,403), (45655,442), (1242,428), (23351,499), (48865,500), (49456,418), (28635,469), (325,445), (38843,512)] (by decide +kernel)
private theorem r50595 : OptReplay.Span certDb 50595 50596 :=
  OptReplay.advanceRup certDb 50595 [(42993,83), (39795,27), (43463,67), (41885,43), (25387,11), (45701,74), (50594,421), (50569,459), (50478,91), (1209,59), (45754,461), (41439,115), (45404,427), (1242,428), (21385,466), (33948,493), (49271,500), (1260,490), (50573,475), (33475,395), (1254,476), (47426,410), (50560,512)] (by decide +kernel)
private theorem r50596 : OptReplay.Span certDb 50596 50597 :=
  OptReplay.advanceRup certDb 50596 [(49275,255), (1240,166), (41099,214), (49928,175), (50571,137), (50580,265), (7360,512)] (by decide +kernel)
private theorem r50597 : OptReplay.Span certDb 50597 50598 :=
  OptReplay.advanceRup certDb 50597 [(736,297), (742,257), (7391,168), (41299,128), (811,249), (7443,376), (35131,361), (3683,353), (7520,488), (7518,480), (34989,336), (5054,321), (44223,512)] (by decide +kernel)
private theorem r50598 : OptReplay.Span certDb 50598 50599 :=
  OptReplay.advanceRup certDb 50598 [(1030,169), (1042,153), (7391,296), (7376,408), (725,305), (21379,432), (346,401), (48707,336), (7470,272), (5067,512)] (by decide +kernel)
private theorem r50599 : OptReplay.Span certDb 50599 50600 :=
  OptReplay.advanceRup certDb 50599 [(23348,401), (204,385), (7470,272), (7526,392), (50039,361), (2416,489), (7520,512)] (by decide +kernel)
private theorem r50600 : OptReplay.Span certDb 50600 50601 :=
  OptReplay.advanceRup certDb 50600 [(1254,474), (45022,403), (1251,468), (45754,461), (50573,492), (40349,413), (33948,429), (49275,255), (7478,288), (50596,164), (42167,173), (5684,213), (1252,214), (49928,175), (50597,265), (7360,136), (50598,129), (41299,256), (35212,353), (737,297), (7518,480), (7391,168), (46985,201), (7416,328), (4914,345), (38038,337), (7510,464), (42722,425), (50599,409), (7376,152), (947,217), (44224,225), (7427,222), (7431,230), (33715,512)] (by decide +kernel)
private theorem r50601 : OptReplay.Span certDb 50601 50602 :=
  OptReplay.advanceRup certDb 50601 [(22389,507), (44742,449), (201,433), (21379,304), (25752,265), (35985,377), (7360,136), (7524,504), (45827,201), (1673,473), (1678,465), (49342,425), (7416,328), (36307,512)] (by decide +kernel)
private theorem r50602 : OptReplay.Span certDb 50602 50603 :=
  OptReplay.advanceRup certDb 50602 [(50464,337), (575,305), (7510,464), (21379,432), (1721,393), (31369,512)] (by decide +kernel)
private theorem r50603 : OptReplay.Span certDb 50603 50604 :=
  OptReplay.advanceRup certDb 50603 [(22389,507), (23618,339), (7376,152), (50601,481), (7518,352), (34914,377), (7524,504), (50602,329), (7416,200), (45827,137), (984,177), (7360,264), (41271,304), (25752,512)] (by decide +kernel)
private theorem r50604 : OptReplay.Span certDb 50604 50605 :=
  OptReplay.advanceRup certDb 50604 [(959,213), (979,181), (44738,253), (1252,214), (50447,151), (34164,191), (8886,512)] (by decide +kernel)
private theorem r50605 : OptReplay.Span certDb 50605 50606 :=
  OptReplay.advanceRup certDb 50605 [(4727,305), (4732,273), (21379,432), (7470,400), (346,512)] (by decide +kernel)
private theorem r50606 : OptReplay.Span certDb 50606 50607 :=
  OptReplay.advanceRup certDb 50606 [(34914,377), (7524,504), (1749,425), (7390,168), (50605,313), (36495,329), (48700,337), (7416,200), (49330,265), (46985,137), (7360,512)] (by decide +kernel)
private theorem r50607 : OptReplay.Span certDb 50607 50608 :=
  OptReplay.advanceRup certDb 50607 [(22389,507), (50603,408), (50606,353), (7518,480), (201,433), (60,505), (21379,304), (7524,376), (35985,512)] (by decide +kernel)
private theorem r50608 : OptReplay.Span certDb 50608 50609 :=
  OptReplay.advanceRup certDb 50608 [(44742,449), (2679,401), (2677,425), (60,505), (7470,272), (21387,336), (47691,512)] (by decide +kernel)
private theorem r50609 : OptReplay.Span certDb 50609 50610 :=
  OptReplay.advanceRup certDb 50609 [(433,361), (7390,168), (14118,312), (33560,329), (3676,305), (7416,200), (41271,176), (983,512)] (by decide +kernel)
private theorem r50610 : OptReplay.Span certDb 50610 50611 :=
  OptReplay.advanceRup certDb 50610 [(7524,376), (433,361), (7520,488), (50609,424), (345,433), (3212,401), (2450,449), (21379,304), (21387,336), (41515,512)] (by decide +kernel)
private theorem r50611 : OptReplay.Span certDb 50611 50612 :=
  OptReplay.advanceRup certDb 50611 [(45022,403), (49275,255), (50608,481), (7518,352), (50610,504), (1749,425), (7390,168), (1030,137), (811,249), (7360,264), (7443,376), (3684,273), (35131,361), (7470,400), (7520,488), (1666,512)] (by decide +kernel)
private theorem r50612 : OptReplay.Span certDb 50612 50613 :=
  OptReplay.advanceRup certDb 50612 [(49275,255), (863,191), (861,199), (5807,223), (5793,231), (5827,175), (48477,512)] (by decide +kernel)
private theorem r50613 : OptReplay.Span certDb 50613 50614 :=
  OptReplay.advanceRup certDb 50613 [(49275,255), (50594,421), (50569,459), (22389,507), (23618,339), (477,363), (50478,91), (1209,59), (45754,461), (41439,115), (25387,11), (38363,395), (50560,477), (27421,467), (21380,426), (1254,474), (1251,468), (48375,491), (50573,492), (40576,483), (33948,429), (40578,444), (40349,413), (27328,501), (45022,403), (22932,443), (50600,416), (50607,257), (41299,128), (50611,409), (7376,152), (1042,137), (812,249), (1041,145), (7360,264), (7443,376), (35131,361), (7520,488), (7370,272), (3684,353), (41979,337), (7518,480), (34989,512)] (by decide +kernel)
private theorem r50614 : OptReplay.Span certDb 50614 50615 :=
  OptReplay.advanceRup certDb 50614 [(45649,451), (44742,449), (201,433), (48799,385), (116,497), (21379,304), (36019,345), (726,281), (7516,472), (7476,408), (2637,512)] (by decide +kernel)
private theorem r50615 : OptReplay.Span certDb 50615 50616 :=
  OptReplay.advanceRup certDb 50615 [(60,505), (30923,345), (31091,369), (7516,472), (36074,464), (2627,512)] (by decide +kernel)
private theorem r50616 : OptReplay.Span certDb 50616 50617 :=
  OptReplay.advanceRup certDb 50616 [(60,505), (204,385), (50615,305), (21379,432), (346,401), (115,497), (19106,489), (32145,393), (7538,512)] (by decide +kernel)
private theorem r50617 : OptReplay.Span certDb 50617 50618 :=
  OptReplay.advanceRup certDb 50617 [(27415,427), (45649,451), (50614,417), (7478,288), (50616,409), (7476,280), (26664,345), (3738,297), (3726,321), (726,305), (7516,472), (7488,424), (7502,448), (21379,432), (41431,512)] (by decide +kernel)
private theorem r50618 : OptReplay.Span certDb 50618 50619 :=
  OptReplay.advanceRup certDb 50618 [(22389,507), (21382,482), (50617,377), (7443,248), (7524,504), (60,409), (27843,489), (7476,280), (7434,232), (753,257), (726,305), (801,169), (21379,432), (37518,328), (7391,296), (40828,392), (24105,321), (24982,512)] (by decide +kernel)
private theorem r50619 : OptReplay.Span certDb 50619 50620 :=
  OptReplay.advanceRup certDb 50619 [(7476,280), (21388,256), (753,512)] (by decide +kernel)
private theorem r50620 : OptReplay.Span certDb 50620 50621 :=
  OptReplay.advanceRup certDb 50620 [(45649,451), (22389,507), (7524,504), (50619,408), (31211,473), (7516,344), (50557,265), (32291,256), (22365,281), (7360,136), (26033,329), (50555,512)] (by decide +kernel)
private theorem r50621 : OptReplay.Span certDb 50621 50622 :=
  OptReplay.advanceRup certDb 50621 [(26490,321), (35985,305), (445,297), (32449,345), (7502,448), (21379,432), (7488,424), (7516,472), (41431,512)] (by decide +kernel)
private theorem r50622 : OptReplay.Span certDb 50622 50623 :=
  OptReplay.advanceRup certDb 50622 [(31211,505), (2814,465), (45706,449), (36074,368), (7502,320), (41880,512)] (by decide +kernel)
private theorem r50623 : OptReplay.Span certDb 50623 50624 :=
  OptReplay.advanceRup certDb 50623 [(31211,505), (27415,427), (50622,433), (21379,304), (22895,297), (31091,369), (7488,424), (36074,464), (2817,512)] (by decide +kernel)
private theorem r50624 : OptReplay.Span certDb 50624 50625 :=
  OptReplay.advanceRup certDb 50624 [(50557,265), (30923,305), (25226,313), (7360,136), (41271,176), (46579,512)] (by decide +kernel)
private theorem r50625 : OptReplay.Span certDb 50625 50626 :=
  OptReplay.advanceRup certDb 50625 [(27415,427), (22389,507), (21382,482), (49396,403), (45649,451), (23618,339), (50620,376), (50621,257), (41299,128), (50624,345), (7516,472), (50623,409), (7476,280), (3738,297), (7488,424), (37503,369), (45764,465), (37386,505), (36074,512)] (by decide +kernel)
private theorem r50626 : OptReplay.Span certDb 50626 50627 :=
  OptReplay.advanceRup certDb 50626 [(46624,297), (48612,305), (23595,281), (7488,424), (21379,432), (7476,408), (21860,448), (41431,512)] (by decide +kernel)
private theorem r50627 : OptReplay.Span certDb 50627 50628 :=
  OptReplay.advanceRup certDb 50627 [(50478,91), (25387,11), (41439,115), (1209,59), (50569,459), (1236,412), (50553,466), (27415,427), (45649,451), (22389,507), (42251,323), (50380,379), (48154,307), (38399,299), (4011,355), (23618,339), (41928,330), (674,283), (25125,291), (50626,344), (50557,265), (7360,136), (50590,417), (7478,288), (35212,257), (48256,305), (4691,329), (3663,377), (37518,512)] (by decide +kernel)
private theorem r50628 : OptReplay.Span certDb 50628 50629 :=
  OptReplay.advanceRup certDb 50628 [(22389,507), (7524,504), (50619,408), (26734,328), (31216,417), (4691,289), (7478,512)] (by decide +kernel)
private theorem r50629 : OptReplay.Span certDb 50629 50630 :=
  OptReplay.advanceRup certDb 50629 [(45649,451), (34914,257), (37521,281), (3661,329), (7476,408), (50555,512)] (by decide +kernel)
private theorem r50630 : OptReplay.Span certDb 50630 50631 :=
  OptReplay.advanceRup certDb 50630 [(21379,432), (50628,512)] (by decide +kernel)
private theorem r50631 : OptReplay.Span certDb 50631 50632 :=
  OptReplay.advanceRup certDb 50631 [(50478,91), (1209,59), (45754,461), (41439,115), (25387,11), (50569,459), (1236,412), (50553,466), (27415,427), (1242,428), (33948,493), (50573,475), (1260,490), (22389,507), (21382,482), (49396,403), (23351,499), (45649,451), (49151,394), (49275,255), (4011,355), (7336,102), (7333,94), (41374,39), (42251,323), (50380,379), (48154,307), (38399,299), (23618,339), (24540,275), (41928,330), (674,283), (25125,291), (50618,481), (50625,352), (50627,473), (7516,344), (50557,265), (7360,136), (50629,377), (50619,408), (50630,304), (575,329), (4736,257), (44664,281), (50555,512)] (by decide +kernel)
private theorem r50632 : OptReplay.Span certDb 50632 50633 :=
  OptReplay.advanceRup certDb 50632 [(50557,265), (7360,136), (1044,129), (887,233), (41299,256), (7434,488), (28468,321), (40561,449), (7502,512)] (by decide +kernel)
private theorem r50633 : OptReplay.Span certDb 50633 50634 :=
  OptReplay.advanceRup certDb 50633 [(42251,323), (25125,291), (1044,129), (50590,417), (887,233), (41299,256), (7478,288), (7434,488), (693,321), (40561,449), (7502,512)] (by decide +kernel)
private theorem r50634 : OptReplay.Span certDb 50634 50635 :=
  OptReplay.advanceRup certDb 50634 [(7360,264), (742,289), (25752,305), (40744,424), (7478,416), (21379,432), (345,512)] (by decide +kernel)
private theorem r50635 : OptReplay.Span certDb 50635 50636 :=
  OptReplay.advanceRup certDb 50635 [(45246,376), (244,449), (2428,489), (7502,320), (7434,232), (44958,512)] (by decide +kernel)
private theorem r50636 : OptReplay.Span certDb 50636 50637 :=
  OptReplay.advanceRup certDb 50636 [(25387,11), (7278,266), (4011,355), (7336,102), (42251,323), (43463,67), (7319,70), (1128,79), (1249,204), (34982,63), (25983,119), (47681,127), (45621,55), (50478,91), (7333,94), (46559,111), (24611,87), (50595,419), (42993,83), (39795,27), (41885,43), (45701,74), (50594,421), (50569,459), (22389,507), (41374,39), (48310,22), (50380,379), (48154,307), (38399,299), (24540,275), (41928,330), (674,283), (25125,291), (1209,59), (45754,461), (41439,115), (1264,244), (47554,238), (47971,237), (50551,158), (46578,143), (50578,157), (50604,173), (50612,151), (45870,214), (49928,175), (41292,166), (50613,411), (45649,451), (1236,412), (21382,482), (50553,466), (49396,403), (27415,427), (1242,428), (33948,493), (50573,475), (50631,273), (7470,400), (7370,144), (50632,345), (7516,472), (50633,137), (7360,264), (50634,257), (41299,128), (997,193), (50635,417), (7478,288), (736,297), (7391,168), (1029,161), (48520,216), (7380,164), (48511,201), (42705,190), (48323,512)] (by decide +kernel)
private theorem r50637 : OptReplay.Span certDb 50637 50638 :=
  OptReplay.advanceRup certDb 50637 [(49275,255), (38784,175), (34017,231), (36328,223), (33357,191), (41269,214), (48477,198), (49021,512)] (by decide +kernel)
private theorem r50638 : OptReplay.Span certDb 50638 50639 :=
  OptReplay.advanceRup certDb 50638 [(1249,204), (50637,239), (1261,236), (42704,223), (47554,245), (7368,158), (34610,189), (46911,191), (1246,512)] (by decide +kernel)
private theorem r50639 : OptReplay.Span certDb 50639 50640 :=
  OptReplay.advanceRup certDb 50639 [(25387,11), (7278,266), (4011,355), (7336,102), (42251,323), (43463,67), (7319,70), (34982,63), (25983,119), (47681,127), (45621,55), (1128,79), (50478,91), (7333,94), (46559,111), (24611,87), (41374,39), (50260,7), (48310,22), (50636,246), (50638,142), (815,239), (48853,512)] (by decide +kernel)
private theorem r50640 : OptReplay.Span certDb 50640 50641 :=
  OptReplay.advanceRup certDb 50640 [(42993,83), (32522,271), (25387,11), (7278,266), (42251,323), (4011,355), (23618,339), (447,359), (7336,102), (50531,347), (50478,91), (39795,27), (41928,330), (674,283), (50549,286), (3746,351), (7333,94), (48310,22), (50260,7), (50550,31), (41374,39), (3760,319), (3754,335), (3766,263), (3762,311), (43463,67), (26669,383), (26668,279), (19279,327), (7319,70), (24611,87), (46559,111), (47681,127), (1128,79), (45621,55), (25983,119), (34982,63), (50639,206), (33074,212), (47975,247), (33024,214), (1264,244), (33472,191), (33518,239), (45001,255), (49928,175), (7399,512)] (by decide +kernel)
private theorem r50641 : OptReplay.Span certDb 50641 50642 :=
  OptReplay.advanceRup certDb 50641 [(7278,266), (674,283), (7360,264), (50634,257), (7359,392), (50557,345), (41299,128), (37920,417), (7427,216), (7478,288), (7380,160), (26790,369), (41908,249), (44681,232), (14076,208), (49043,512)] (by decide +kernel)
private theorem r50642 : OptReplay.Span certDb 50642 50643 :=
  OptReplay.advanceRup certDb 50642 [(41299,128), (1033,161), (1044,145), (7380,416), (7369,400), (244,449), (2819,465), (7502,320), (7419,208), (41879,345), (808,249), (21791,241), (7427,216), (48609,232), (39276,512)] (by decide +kernel)
private theorem r50643 : OptReplay.Span certDb 50643 50644 :=
  OptReplay.advanceRup certDb 50643 [(22389,507), (27489,377), (42072,305), (29419,329), (7524,504), (21379,432), (31194,512)] (by decide +kernel)
private theorem r50644 : OptReplay.Span certDb 50644 50645 :=
  OptReplay.advanceRup certDb 50644 [(22389,507), (7278,266), (674,283), (50641,136), (50642,256), (50643,321), (7502,448), (244,417), (7478,288), (7380,160), (737,297), (946,217), (7488,424), (7427,344), (30963,512)] (by decide +kernel)
private theorem r50645 : OptReplay.Span certDb 50645 50646 :=
  OptReplay.advanceRup certDb 50645 [(737,297), (4937,273), (7488,424), (7470,400), (1735,512)] (by decide +kernel)
private theorem r50646 : OptReplay.Span certDb 50646 50647 :=
  OptReplay.advanceRup certDb 50646 [(22389,507), (32449,377), (26033,329), (28468,321), (7524,504), (7502,448), (50645,289), (7478,416), (31213,305), (1714,465), (1734,425), (21391,512)] (by decide +kernel)
private theorem r50647 : OptReplay.Span certDb 50647 50648 :=
  OptReplay.advanceRup certDb 50647 [(22389,507), (7278,266), (674,283), (23190,509), (45754,461), (1260,490), (37540,445), (18210,499), (7563,428), (22980,452), (47983,469), (50573,475), (35769,500), (27344,451), (7571,466), (36060,405), (1254,476), (47630,403), (45077,427), (41423,411), (24508,397), (50644,473), (7516,344), (50557,265), (7360,136), (50646,257), (41299,128), (41879,321), (1033,161), (1044,145), (7502,448), (7380,416), (7369,400), (50057,376), (3150,409), (26664,281), (7476,512)] (by decide +kernel)
private theorem r50648 : OptReplay.Span certDb 50648 50649 :=
  OptReplay.advanceRup certDb 50648 [(36761,305), (21379,432), (31246,512)] (by decide +kernel)
private theorem r50649 : OptReplay.Span certDb 50649 50650 :=
  OptReplay.advanceRup certDb 50649 [(44742,481), (7518,352), (21379,432), (50463,360), (31222,328), (35172,512)] (by decide +kernel)
private theorem r50650 : OptReplay.Span certDb 50650 50651 :=
  OptReplay.advanceRup certDb 50650 [(22389,507), (44742,481), (7518,352), (50649,304), (23534,377), (48612,273), (50057,401), (7470,512)] (by decide +kernel)
private theorem r50651 : OptReplay.Span certDb 50651 50652 :=
  OptReplay.advanceRup certDb 50651 [(41908,249), (1029,169), (50410,145), (41753,512)] (by decide +kernel)
private theorem r50652 : OptReplay.Span certDb 50652 50653 :=
  OptReplay.advanceRup certDb 50652 [(50648,345), (50651,161), (7380,416), (44742,481), (50649,304), (50650,320), (7518,352), (41515,377), (49299,512)] (by decide +kernel)
private theorem r50653 : OptReplay.Span certDb 50653 50654 :=
  OptReplay.advanceRup certDb 50653 [(50231,413), (36408,405), (41299,128), (49870,209), (7420,336), (50652,449), (7408,192), (943,161), (997,145), (939,201), (41930,249), (942,185), (43683,232), (7369,400), (36879,152), (36581,512)] (by decide +kernel)
private theorem r50654 : OptReplay.Span certDb 50654 50655 :=
  OptReplay.advanceRup certDb 50654 [(7426,216), (943,161), (34046,321), (939,201), (938,209), (34212,312), (50154,249), (7420,336), (4473,361), (38934,305), (14073,224), (41271,176), (40625,512)] (by decide +kernel)
private theorem r50655 : OptReplay.Span certDb 50655 50656 :=
  OptReplay.advanceRup certDb 50655 [(27415,467), (22389,507), (44742,481), (33529,385), (50649,304), (7518,352), (34366,321), (23534,377), (48257,337), (7524,504), (7510,464), (1714,512)] (by decide +kernel)
private theorem r50656 : OptReplay.Span certDb 50656 50657 :=
  OptReplay.advanceRup certDb 50656 [(50231,413), (36408,405), (7426,216), (50653,256), (50654,193), (7408,448), (50655,417), (7478,288), (7380,160), (742,265), (946,137), (7360,512)] (by decide +kernel)
private theorem r50657 : OptReplay.Span certDb 50657 50658 :=
  OptReplay.advanceRup certDb 50657 [(35212,353), (742,265), (7518,480), (7431,224), (7360,136), (2632,409), (48941,153), (7376,512)] (by decide +kernel)
private theorem r50658 : OptReplay.Span certDb 50658 50659 :=
  OptReplay.advanceRup certDb 50658 [(50231,413), (244,417), (7478,288), (7380,160), (50657,257), (41299,128), (49870,209), (50651,217), (7420,336), (7427,344), (50648,512)] (by decide +kernel)
private theorem r50659 : OptReplay.Span certDb 50659 50660 :=
  OptReplay.advanceRup certDb 50659 [(41299,128), (996,161), (997,145), (910,225), (7380,416), (7369,400), (7431,352), (45246,376), (2428,489), (433,361), (7520,512)] (by decide +kernel)
private theorem r50660 : OptReplay.Span certDb 50660 50661 :=
  OptReplay.advanceRup certDb 50660 [(7380,416), (34212,312), (50588,377), (7524,504), (62,465), (23596,400), (35702,385), (7510,336), (34631,512)] (by decide +kernel)
private theorem r50661 : OptReplay.Span certDb 50661 50662 :=
  OptReplay.advanceRup certDb 50661 [(7336,102), (7333,94), (48310,22), (7328,86), (24880,63), (35467,111), (41374,39), (35813,79), (37196,244), (36034,247), (27462,55), (33472,191), (1246,188), (1087,119), (33256,221), (34439,71), (22389,507), (50260,7), (7271,46), (7278,266), (674,283), (23190,509), (45754,461), (43516,149), (1261,236), (48852,143), (7367,150), (827,229), (777,253), (5643,213), (829,141), (5652,157), (873,173), (871,197), (5651,165), (35717,166), (19185,231), (48998,215), (1237,158), (49854,223), (50303,199), (50647,492), (33948,429), (1242,426), (44776,501), (36408,405), (50231,413), (27415,467), (33949,477), (1263,498), (35769,444), (49552,453), (1236,410), (1254,474), (46253,483), (22840,491), (2025,403), (50656,472), (50658,449), (7408,192), (50659,256), (50643,321), (50660,160), (943,217), (909,225), (994,185), (7427,344), (7431,352), (7405,312), (4697,512)] (by decide +kernel)
private theorem r50662 : OptReplay.Span certDb 50662 50663 :=
  OptReplay.advanceRup certDb 50662 [(943,217), (909,225), (994,185), (7427,344), (7431,352), (7405,312), (4697,512)] (by decide +kernel)
private theorem r50663 : OptReplay.Span certDb 50663 50664 :=
  OptReplay.advanceRup certDb 50663 [(7396,180), (45660,512)] (by decide +kernel)
private theorem r50664 : OptReplay.Span certDb 50664 50665 :=
  OptReplay.advanceRup certDb 50664 [(34914,377), (4727,305), (4697,345), (7443,248), (41271,176), (7427,216), (5535,512)] (by decide +kernel)
private theorem r50665 : OptReplay.Span certDb 50665 50666 :=
  OptReplay.advanceRup certDb 50665 [(50664,353), (7518,480), (7431,224), (44821,129), (911,177), (7346,384), (41271,304), (48799,417), (714,289), (7478,512)] (by decide +kernel)
private theorem r50666 : OptReplay.Span certDb 50666 50667 :=
  OptReplay.advanceRup certDb 50666 [(859,143), (33742,231), (857,199), (42061,223), (858,175), (50662,193), (7408,196), (871,237), (33851,205), (5401,253), (50663,172), (5666,229), (33813,151), (40354,156), (35018,133), (35742,255), (50665,313), (7405,184), (944,217), (1014,169), (1011,177), (7427,344), (41338,377), (24790,265), (7443,248), (7360,136), (41917,144), (5556,512)] (by decide +kernel)
private theorem r50667 : OptReplay.Span certDb 50667 50668 :=
  OptReplay.advanceRup certDb 50667 [(50588,377), (7524,504), (62,465), (1673,481), (1647,489), (7510,336), (7518,352), (7520,360), (45765,512)] (by decide +kernel)
private theorem r50668 : OptReplay.Span certDb 50668 50669 :=
  OptReplay.advanceRup certDb 50668 [(35467,111), (34439,71), (5701,157), (5651,237), (837,181), (990,197), (1237,158), (37320,150), (33253,512)] (by decide +kernel)
private theorem r50669 : OptReplay.Span certDb 50669 50670 :=
  OptReplay.advanceRup certDb 50669 [(33742,231), (5820,159), (33813,204), (1237,156), (33851,197), (43544,149), (7408,192), (50659,512)] (by decide +kernel)
private theorem r50670 : OptReplay.Span certDb 50670 50671 :=
  OptReplay.advanceRup certDb 50670 [(7518,480), (7431,224), (1673,505), (803,249), (7442,512)] (by decide +kernel)
private theorem r50671 : OptReplay.Span certDb 50671 50672 :=
  OptReplay.advanceRup certDb 50671 [(21382,410), (27415,467), (33742,231), (50667,257), (41299,128), (45246,376), (50669,151), (33431,149), (50659,193), (7408,196), (5401,253), (50670,352), (433,361), (7520,488), (2428,401), (1647,505), (2426,425), (7470,272), (21387,336), (47691,512)] (by decide +kernel)
private theorem r50672 : OptReplay.Span certDb 50672 50673 :=
  OptReplay.advanceRup certDb 50672 [(859,143), (33742,231), (42061,223), (22389,507), (23190,509), (48762,389), (1242,426), (44776,501), (7532,396), (27415,467), (1263,498), (35769,444), (35665,405), (18210,492), (46253,483), (22840,491), (34314,477), (142,453), (7567,450), (1254,474), (37351,403), (50671,417), (7478,288), (7380,160), (50666,257), (41299,128), (50669,151), (1033,137), (44821,225), (35742,255), (7360,264), (7431,352), (625,345), (3683,377), (7427,216), (7443,248), (41908,512)] (by decide +kernel)
private theorem r50673 : OptReplay.Span certDb 50673 50674 :=
  OptReplay.advanceRup certDb 50673 [(7478,288), (7380,160), (40822,313), (944,185), (7405,512)] (by decide +kernel)
private theorem r50674 : OptReplay.Span certDb 50674 50675 :=
  OptReplay.advanceRup certDb 50674 [(44821,225), (944,185), (7431,352), (7405,312), (3673,512)] (by decide +kernel)
private theorem r50675 : OptReplay.Span certDb 50675 50676 :=
  OptReplay.advanceRup certDb 50675 [(692,273), (444,281), (7470,400), (7476,408), (2856,512)] (by decide +kernel)
private theorem r50676 : OptReplay.Span certDb 50676 50677 :=
  OptReplay.advanceRup certDb 50676 [(859,143), (33742,231), (42061,223), (858,175), (7336,102), (41374,39), (7328,86), (37196,244), (48310,22), (36034,247), (27462,55), (35813,79), (22389,507), (45754,461), (50672,428), (33948,493), (49271,500), (1260,490), (18210,499), (50573,475), (27344,451), (7571,466), (47630,403), (41423,411), (7502,320), (50643,257), (41299,128), (41879,345), (7427,216), (50673,416), (45246,376), (50674,161), (50675,313), (7405,184), (21714,137), (41920,368), (7360,264), (41297,296), (3633,512)] (by decide +kernel)
private theorem r50677 : OptReplay.Span certDb 50677 50678 :=
  OptReplay.advanceRup certDb 50677 [(946,137), (944,185), (7360,264), (7405,312), (742,257), (26790,369), (714,305), (3728,377), (37518,328), (40824,512)] (by decide +kernel)
private theorem r50678 : OptReplay.Span certDb 50678 50679 :=
  OptReplay.advanceRup certDb 50678 [(737,297), (32449,377), (4914,329), (7488,426), (7524,504), (50247,304), (27415,467), (62,465), (5063,337), (7510,512)] (by decide +kernel)
private theorem r50679 : OptReplay.Span certDb 50679 50680 :=
  OptReplay.advanceRup certDb 50679 [(859,143), (42061,223), (22389,507), (50676,448), (244,417), (7478,288), (7380,160), (50677,217), (7427,344), (30963,425), (50678,257), (625,265), (41299,128), (7360,136), (1033,512)] (by decide +kernel)
private theorem r50680 : OptReplay.Span certDb 50680 50681 :=
  OptReplay.advanceRup certDb 50680 [(50569,459), (22389,507), (1209,59), (41439,115), (25387,11), (50478,91), (7478,288), (7380,160), (50677,217), (7426,476), (7427,344), (50560,411), (625,265), (45649,451), (1236,412), (21382,482), (7360,136), (50553,466), (49396,403), (1033,129), (27415,427), (41299,256), (50646,512)] (by decide +kernel)
private theorem r50681 : OptReplay.Span certDb 50681 50682 :=
  OptReplay.advanceRup certDb 50681 [(50569,459), (22389,507), (1209,59), (41439,115), (25387,11), (50478,91), (7426,476), (7427,344), (50560,411), (45649,451), (1236,412), (21382,482), (50557,265), (50553,466), (49396,403), (7360,136), (27415,427), (49151,394), (50646,257), (41299,128), (41879,321), (50648,337), (1033,161), (7502,448), (7448,272), (14040,312), (44742,481), (544,361), (716,305), (25226,377), (4124,369), (25216,289), (7479,352), (50630,512)] (by decide +kernel)
private theorem r50682 : OptReplay.Span certDb 50682 50683 :=
  OptReplay.advanceRup certDb 50682 [(41879,321), (50648,337), (7448,272), (25226,377), (716,305), (37518,328), (44602,512)] (by decide +kernel)
private theorem r50683 : OptReplay.Span certDb 50683 50684 :=
  OptReplay.advanceRup certDb 50683 [(50648,337), (50682,313), (7405,184), (6078,209), (21714,137), (805,249), (7420,214), (7360,264), (45001,255), (41975,377), (7443,512)] (by decide +kernel)
private theorem r50684 : OptReplay.Span certDb 50684 50685 :=
  OptReplay.advanceRup certDb 50684 [(944,161), (21714,137), (41920,368), (7360,264), (41297,296), (4164,512)] (by decide +kernel)
private theorem r50685 : OptReplay.Span certDb 50685 50686 :=
  OptReplay.advanceRup certDb 50685 [(7524,504), (22360,393), (40828,433), (21379,304), (44624,273), (7470,400), (50684,185), (7405,312), (50195,264), (43962,361), (7520,488), (2413,481), (23861,409), (21388,512)] (by decide +kernel)
private theorem r50686 : OptReplay.Span certDb 50686 50687 :=
  OptReplay.advanceRup certDb 50686 [(434,361), (26341,273), (7520,488), (7470,400), (2413,481), (7518,352), (3676,305), (21379,432), (34758,457), (23350,512)] (by decide +kernel)
private theorem r50687 : OptReplay.Span certDb 50687 50688 :=
  OptReplay.advanceRup certDb 50687 [(21714,137), (41920,368), (50684,305), (7360,264), (31115,512)] (by decide +kernel)
private theorem r50688 : OptReplay.Span certDb 50688 50689 :=
  OptReplay.advanceRup certDb 50688 [(42993,83), (39795,27), (43463,67), (41885,43), (25387,11), (45701,74), (50594,421), (50569,459), (22389,507), (50478,91), (1209,59), (45754,461), (41439,115), (41299,128), (50683,345), (7516,474), (50573,492), (33948,429), (50231,413), (1242,426), (44776,501), (1236,410), (21519,491), (27415,467), (1263,498), (40576,483), (2025,403), (50685,376), (50687,185), (7405,312), (50686,288), (26706,272), (40822,321), (714,305), (5059,337), (50650,449), (21379,432), (37352,512)] (by decide +kernel)
private theorem r50689 : OptReplay.Span certDb 50689 50690 :=
  OptReplay.advanceRup certDb 50689 [(22389,507), (21379,432), (201,481), (7518,352), (34914,377), (50605,409), (4732,273), (7524,504), (7470,400), (50602,329), (45758,512)] (by decide +kernel)
private theorem r50690 : OptReplay.Span certDb 50690 50691 :=
  OptReplay.advanceRup certDb 50690 [(22389,507), (50689,304), (35985,377), (714,289), (42310,337), (24287,353), (7524,504), (44657,512)] (by decide +kernel)
private theorem r50691 : OptReplay.Span certDb 50691 50692 :=
  OptReplay.advanceRup certDb 50691 [(42061,223), (858,175), (50595,419), (42993,83), (39795,27), (43463,67), (41885,43), (25387,11), (45701,74), (50594,421), (50569,459), (22389,507), (23190,509), (50478,91), (1209,59), (45754,461), (41439,115), (7516,474), (50573,492), (33948,429), (50231,413), (1242,426), (44776,501), (1236,410), (21519,491), (22932,443), (27415,467), (33949,477), (1263,498), (49552,453), (40576,483), (50655,449), (16479,450), (2025,403), (50690,313), (7405,184), (942,193), (805,249), (7408,196), (5401,253), (5699,181), (33851,205), (7442,504), (8894,214), (45168,321), (45001,255), (7480,288), (7443,376), (3635,369), (35985,305), (14076,208), (41271,176), (6075,512)] (by decide +kernel)
private theorem r50692 : OptReplay.Span certDb 50692 50693 :=
  OptReplay.advanceRup certDb 50692 [(947,153), (941,201), (805,249), (21714,129), (7443,254), (7350,224), (45001,215), (35490,159), (6000,177), (41271,304), (40457,353), (40462,281), (13998,512)] (by decide +kernel)
private theorem r50693 : OptReplay.Span certDb 50693 50694 :=
  OptReplay.advanceRup certDb 50693 [(42993,83), (7328,86), (7336,102), (50478,91), (7333,94), (48310,22), (27462,55), (1087,119), (41374,39), (24880,63), (33256,221), (35467,111), (37196,244), (36034,247), (35813,79), (50595,419), (39795,27), (43463,67), (41885,43), (25387,11), (45701,74), (50594,421), (50569,459), (50260,7), (7271,46), (7278,266), (674,283), (1209,59), (41439,115), (33472,191), (1246,188), (50661,238), (33518,213), (858,175), (42061,223), (857,199), (33742,231), (859,143), (41292,166), (50668,165), (50679,473), (50680,416), (50681,216), (50688,256), (50691,344), (32449,377), (24790,265), (7360,136), (946,161), (848,241), (50692,185), (7405,312), (4697,353), (624,281), (7431,224), (25212,289), (42507,177), (35920,368), (41271,304), (4122,512)] (by decide +kernel)
private theorem r50694 : OptReplay.Span certDb 50694 50695 :=
  OptReplay.advanceRup certDb 50694 [(22389,507), (23618,339), (35985,377), (25752,265), (714,289), (4727,353), (715,281), (44734,337), (7524,504), (7360,136), (44657,451), (941,201), (7502,448), (7416,328), (1714,465), (1734,425), (36307,512)] (by decide +kernel)
private theorem r50695 : OptReplay.Span certDb 50695 50696 :=
  OptReplay.advanceRup certDb 50695 [(7518,482), (7431,230), (28486,451), (50593,411), (5946,151), (7502,448), (7370,272), (1736,409), (50619,512)] (by decide +kernel)
private theorem r50696 : OptReplay.Span certDb 50696 50697 :=
  OptReplay.advanceRup certDb 50696 [(41271,176), (49928,175), (49275,255), (7524,504), (7443,248), (804,209), (5512,225), (5534,169), (5536,145), (5530,201), (7416,328), (23674,368), (50695,352), (48722,337), (4109,297), (41277,512)] (by decide +kernel)
private theorem r50697 : OptReplay.Span certDb 50697 50698 :=
  OptReplay.advanceRup certDb 50697 [(22389,507), (50478,91), (1209,59), (45754,461), (41439,115), (25387,11), (35637,158), (50694,305), (21379,432), (201,481), (50696,376), (34914,353), (32449,345), (7518,482), (7516,474), (28486,451), (50593,411), (50573,492), (1236,412), (33948,429), (50231,512)] (by decide +kernel)
private theorem r50698 : OptReplay.Span certDb 50698 50699 :=
  OptReplay.advanceRup certDb 50698 [(49959,151), (1087,119), (35749,214), (49928,175), (35813,79), (1249,204), (41929,166), (44230,231), (35680,512)] (by decide +kernel)
private theorem r50699 : OptReplay.Span certDb 50699 50700 :=
  OptReplay.advanceRup certDb 50699 [(1087,119), (35749,214), (50698,222), (5797,512)] (by decide +kernel)
private theorem r50700 : OptReplay.Span certDb 50700 50701 :=
  OptReplay.advanceRup certDb 50700 [(35637,158), (50569,459), (22389,507), (477,363), (1209,59), (50478,91), (50694,305), (50697,472), (21379,432), (244,449), (201,481), (7502,450), (50696,376), (27344,498), (28486,483), (50588,490), (18210,492), (22840,512)] (by decide +kernel)
private theorem r50701 : OptReplay.Span certDb 50701 50702 :=
  OptReplay.advanceRup certDb 50701 [(244,449), (7502,450), (27344,498), (27317,426), (28486,483), (18210,492), (22840,491), (27415,467), (50667,512)] (by decide +kernel)
private theorem r50702 : OptReplay.Span certDb 50702 50703 :=
  OptReplay.advanceRup certDb 50702 [(50594,421), (50569,459), (22389,507), (23618,339), (477,363), (50478,91), (1209,59), (45754,461), (41439,115), (25387,11), (50700,217), (50701,473), (7426,476), (37867,445), (50560,411), (35769,500), (45649,451), (1236,412), (44776,428), (24503,493), (23576,437), (37589,485), (27224,469), (50553,466), (1260,490), (50573,475), (17719,403), (27415,427), (7516,344), (50646,512)] (by decide +kernel)
private theorem r50703 : OptReplay.Span certDb 50703 50704 :=
  OptReplay.advanceRup certDb 50703 [(49928,175), (50594,421), (50702,417), (7478,288), (7380,160), (714,305), (737,297), (742,265), (5285,281), (41271,176), (7360,136), (38043,337), (47529,209), (49183,192), (1020,169), (6180,201), (41277,512)] (by decide +kernel)
private theorem r50704 : OptReplay.Span certDb 50704 50705 :=
  OptReplay.advanceRup certDb 50704 [(7478,288), (7380,160), (742,265), (1014,169), (1011,177), (7360,136), (41271,304), (44852,208), (35985,377), (5543,249), (7443,512)] (by decide +kernel)
private theorem r50705 : OptReplay.Span certDb 50705 50706 :=
  OptReplay.advanceRup certDb 50705 [(49275,255), (35985,377), (25752,265), (7443,248), (7360,136), (805,217), (5556,145), (5551,201), (41917,161), (7416,328), (14040,198), (36309,273), (861,151), (7370,512)] (by decide +kernel)
private theorem r50706 : OptReplay.Span certDb 50706 50707 :=
  OptReplay.advanceRup certDb 50706 [(49275,255), (7443,248), (49931,329), (5551,201), (7416,512)] (by decide +kernel)
private theorem r50707 : OptReplay.Span certDb 50707 50708 :=
  OptReplay.advanceRup certDb 50707 [(50478,91), (1209,59), (45754,461), (41439,115), (25387,11), (34914,353), (32449,345), (7518,482), (7516,474), (28486,451), (50593,411), (50573,492), (1236,412), (33948,429), (50231,512)] (by decide +kernel)
private theorem r50708 : OptReplay.Span certDb 50708 50709 :=
  OptReplay.advanceRup certDb 50708 [(7336,102), (50478,91), (7333,94), (48310,22), (23618,339), (7328,86), (1087,119), (41374,39), (37196,244), (35467,111), (27462,55), (35813,79), (1249,204), (33816,238), (35749,214), (49928,175), (49275,255), (33256,221), (50594,421), (50569,459), (22389,507), (477,363), (1209,59), (1246,188), (41326,321), (50699,143), (41292,166), (50668,165), (50703,313), (7405,184), (50704,416), (50701,473), (50705,305), (21379,432), (41271,176), (201,481), (50707,377), (7443,248), (49931,329), (5550,201), (7416,512)] (by decide +kernel)
private theorem r50709 : OptReplay.Span certDb 50709 50710 :=
  OptReplay.advanceRup certDb 50709 [(49275,255), (22389,507), (7524,504), (7443,248), (49931,329), (7416,200), (26734,409), (31194,473), (907,225), (5530,217), (7431,352), (7426,476), (582,281), (50560,411), (7476,512)] (by decide +kernel)
private theorem r50710 : OptReplay.Span certDb 50710 50711 :=
  OptReplay.advanceRup certDb 50710 [(21379,432), (41271,176), (50709,376), (34914,353), (32449,345), (48788,265), (7431,224), (7427,216), (7360,136), (42507,512)] (by decide +kernel)
private theorem r50711 : OptReplay.Span certDb 50711 50712 :=
  OptReplay.advanceRup certDb 50711 [(7431,224), (46579,129), (42507,217), (907,201), (5524,185), (40530,209), (13996,272), (7427,344), (7416,328), (4915,512)] (by decide +kernel)
private theorem r50712 : OptReplay.Span certDb 50712 50713 :=
  OptReplay.advanceRup certDb 50712 [(42072,321), (50711,352), (36495,329), (4736,273), (7416,200), (46813,129), (967,209), (13996,512)] (by decide +kernel)
private theorem r50713 : OptReplay.Span certDb 50713 50714 :=
  OptReplay.advanceRup certDb 50713 [(42072,321), (36495,329), (4736,273), (7416,200), (7370,144), (941,217), (17539,193), (5551,185), (1044,129), (7383,160), (13996,208), (47422,512)] (by decide +kernel)
private theorem r50714 : OptReplay.Span certDb 50714 50715 :=
  OptReplay.advanceRup certDb 50714 [(49275,255), (50710,304), (35985,377), (25752,265), (7443,248), (7360,136), (50712,177), (50713,353), (7431,224), (41673,145), (802,153), (7371,184), (7370,272), (5551,201), (36309,329), (7416,512)] (by decide +kernel)
private theorem r50715 : OptReplay.Span certDb 50715 50716 :=
  OptReplay.advanceRup certDb 50715 [(35985,377), (25752,265), (716,273), (4727,353), (7443,248), (7360,136), (7370,144), (7431,224), (41673,512)] (by decide +kernel)
private theorem r50716 : OptReplay.Span certDb 50716 50717 :=
  OptReplay.advanceRup certDb 50716 [(5528,145), (907,201), (5512,217), (5527,169), (5516,209), (7370,272), (49826,512)] (by decide +kernel)
private theorem r50717 : OptReplay.Span certDb 50717 50718 :=
  OptReplay.advanceRup certDb 50717 [(41271,176), (34562,321), (49928,175), (49275,255), (7443,248), (50716,225), (7431,352), (35212,289), (4697,345), (7478,416), (7427,216), (201,481), (50696,512)] (by decide +kernel)
private theorem r50718 : OptReplay.Span certDb 50718 50719 :=
  OptReplay.advanceRup certDb 50718 [(7336,102), (50478,91), (7333,94), (48310,22), (23618,339), (7328,86), (1087,119), (41374,39), (37196,244), (35467,111), (27462,55), (35813,79), (1249,204), (33816,238), (35749,214), (49275,255), (33256,221), (50569,459), (22389,507), (50708,190), (48851,158), (49488,231), (923,223), (863,151), (860,199), (50238,143), (50714,312), (50715,305), (21379,432), (41271,176), (50717,376), (34914,353), (32449,345), (48788,265), (7431,224), (7427,216), (7360,136), (42507,512)] (by decide +kernel)
private theorem r50719 : OptReplay.Span certDb 50719 50720 :=
  OptReplay.advanceRup certDb 50719 [(911,161), (42502,137), (41297,512)] (by decide +kernel)
private theorem r50720 : OptReplay.Span certDb 50720 50721 :=
  OptReplay.advanceRup certDb 50720 [(48851,158), (49488,231), (923,223), (863,151), (7427,216), (7431,352), (3677,289), (26474,329), (3678,273), (7416,200), (7370,144), (48511,512)] (by decide +kernel)
private theorem r50721 : OptReplay.Span certDb 50721 50722 :=
  OptReplay.advanceRup certDb 50721 [(23959,137), (48787,161), (41297,512)] (by decide +kernel)
private theorem r50722 : OptReplay.Span certDb 50722 50723 :=
  OptReplay.advanceRup certDb 50722 [(1087,119), (35467,111), (27462,55), (35813,79), (1249,204), (33816,238), (35749,214), (49928,175), (36034,247), (434,361), (443,297), (45761,369), (50719,225), (50720,191), (50699,143), (41292,166), (50721,201), (7416,328), (33575,321), (33560,353), (37913,337), (26532,272), (43638,223), (32241,265), (7427,216), (7360,136), (50401,248), (46920,512)] (by decide +kernel)
private theorem r50723 : OptReplay.Span certDb 50723 50724 :=
  OptReplay.advanceRup certDb 50723 [(50682,345), (22389,507), (21379,432), (41271,176), (50722,377), (7524,504), (37518,328), (40828,392), (33575,321), (44772,369), (40824,289), (22360,417), (7478,512)] (by decide +kernel)
private theorem r50724 : OptReplay.Span certDb 50724 50725 :=
  OptReplay.advanceRup certDb 50724 [(43499,150), (5796,512)] (by decide +kernel)
private theorem r50725 : OptReplay.Span certDb 50725 50726 :=
  OptReplay.advanceRup certDb 50725 [(35467,111), (27462,55), (35813,79), (1249,204), (33816,238), (1087,119), (35749,214), (50724,223), (49928,175), (36034,247), (50682,345), (50723,304), (50195,264), (48300,297), (4159,369), (39847,329), (7416,200), (50721,177), (7427,216), (35082,241), (45498,512)] (by decide +kernel)
private theorem r50726 : OptReplay.Span certDb 50726 50727 :=
  OptReplay.advanceRup certDb 50726 [(49275,255), (41921,249), (7443,376), (7416,200), (27347,264), (941,137), (937,209), (45498,240), (14076,368), (847,161), (3633,297), (41297,512)] (by decide +kernel)
private theorem r50727 : OptReplay.Span certDb 50727 50728 :=
  OptReplay.advanceRup certDb 50727 [(41271,304), (41921,249), (50726,328), (28524,321), (39847,265), (24055,297), (39842,369), (50401,137), (14076,208), (41297,160), (49043,233), (48609,512)] (by decide +kernel)
private theorem r50728 : OptReplay.Span certDb 50728 50729 :=
  OptReplay.advanceRup certDb 50728 [(50401,248), (46920,512)] (by decide +kernel)
private theorem r50729 : OptReplay.Span certDb 50729 50730 :=
  OptReplay.advanceRup certDb 50729 [(49928,175), (41920,185), (7405,190), (48851,158), (50238,143), (49488,231), (50728,137), (7360,264), (31098,337), (677,297), (29417,321), (7448,272), (7511,376), (50719,225), (3684,353), (7431,512)] (by decide +kernel)
private theorem r50730 : OptReplay.Span certDb 50730 50731 :=
  OptReplay.advanceRup certDb 50730 [(1087,119), (35467,111), (27462,55), (35813,79), (1249,204), (33816,238), (35749,214), (50699,190), (50238,159), (48851,512)] (by decide +kernel)
private theorem r50731 : OptReplay.Span certDb 50731 50732 :=
  OptReplay.advanceRup certDb 50731 [(50724,223), (50729,368), (24065,265), (7360,136), (46579,352), (27376,273), (27705,512)] (by decide +kernel)
private theorem r50732 : OptReplay.Span certDb 50732 50733 :=
  OptReplay.advanceRup certDb 50732 [(50724,223), (7368,158), (49928,175), (49275,255), (7427,216), (50727,176), (50731,329), (7416,200), (50721,296), (941,137), (937,209), (46813,249), (7360,264), (7443,376), (14076,368), (3633,512)] (by decide +kernel)
private theorem r50733 : OptReplay.Span certDb 50733 50734 :=
  OptReplay.advanceRup certDb 50733 [(50648,337), (37773,352), (4698,305), (41975,377), (41459,296), (37518,328), (677,512)] (by decide +kernel)
private theorem r50734 : OptReplay.Span certDb 50734 50735 :=
  OptReplay.advanceRup certDb 50734 [(24055,305), (46932,377), (46789,289), (21379,432), (7524,504), (7478,416), (40821,393), (40828,512)] (by decide +kernel)
private theorem r50735 : OptReplay.Span certDb 50735 50736 :=
  OptReplay.advanceRup certDb 50735 [(50734,297), (7447,288), (4931,305), (4691,353), (41271,176), (46579,512)] (by decide +kernel)
private theorem r50736 : OptReplay.Span certDb 50736 50737 :=
  OptReplay.advanceRup certDb 50736 [(50548,15), (50542,122), (39795,27), (42993,83), (50536,107), (50478,91), (50531,347), (447,359), (26669,383), (26668,279), (32522,271), (25387,11), (43463,67), (41885,43), (45701,74), (7268,34), (7278,266), (41928,330), (25125,291), (674,283), (42251,323), (48154,307), (24540,275), (477,363), (4011,355), (23618,339), (38399,299), (50380,379), (7336,102), (50549,286), (3762,311), (3766,263), (3754,335), (3746,351), (3760,319), (7333,94), (48310,22), (50260,7), (41374,39), (7271,46), (50550,31), (50569,459), (22389,507), (50595,419), (50640,302), (3763,295), (3750,343), (7328,86), (35813,79), (27462,55), (24880,63), (1087,119), (36034,247), (37196,244), (35467,111), (50693,207), (49275,255), (1249,204), (33816,238), (35749,214), (50718,257), (41299,128), (50724,223), (50725,313), (50730,143), (7368,158), (50732,344), (41879,321), (50648,337), (7448,272), (50733,265), (7360,136), (50735,329), (7416,200), (23959,177), (34420,193), (41271,304), (47470,249), (30923,377), (7443,512)] (by decide +kernel)
private theorem r50737 : OptReplay.Span certDb 50737 50738 :=
  OptReplay.advanceRup certDb 50737 [(39795,27), (42993,83), (447,359), (26668,279), (7328,86), (33498,39), (37117,63), (7296,290), (31812,307), (23562,314), (572,355), (44670,323), (38969,363), (3501,379), (23561,283), (26703,275), (7336,102), (7291,286), (7286,22), (28791,55), (3754,335), (3760,319), (32012,74), (13959,58), (6448,512)] (by decide +kernel)
private theorem r50738 : OptReplay.Span certDb 50738 50739 :=
  OptReplay.advanceRup certDb 50738 [(48593,363), (32631,330), (48336,512)] (by decide +kernel)
private theorem r50739 : OptReplay.Span certDb 50739 50740 :=
  OptReplay.advanceRup certDb 50739 [(50531,347), (7333,94), (32522,271), (26671,311), (42993,83), (447,359), (26669,383), (26668,279), (32022,295), (50738,339), (7328,86), (50737,30), (37117,63), (1145,79), (34619,119), (20164,38), (6974,55), (35810,23), (34253,103), (7286,274), (7336,354), (22544,512)] (by decide +kernel)
private theorem r50740 : OptReplay.Span certDb 50740 50741 :=
  OptReplay.advanceRup certDb 50740 [(32550,63), (1148,79), (24611,71), (34619,119), (46591,110), (20164,38), (6974,55), (34253,103), (40357,23), (7336,354), (7286,274), (22544,512)] (by decide +kernel)
private theorem r50741 : OptReplay.Span certDb 50741 50742 :=
  OptReplay.advanceRup certDb 50741 [(572,291), (4011,267), (13938,512)] (by decide +kernel)
private theorem r50742 : OptReplay.Span certDb 50742 50743 :=
  OptReplay.advanceRup certDb 50742 [(856,231), (860,191), (44815,512)] (by decide +kernel)
private theorem r50743 : OptReplay.Span certDb 50743 50744 :=
  OptReplay.advanceRup certDb 50743 [(1264,244), (5794,223), (5785,231), (44601,197), (42694,237), (8901,512)] (by decide +kernel)
private theorem r50744 : OptReplay.Span certDb 50744 50745 :=
  OptReplay.advanceRup certDb 50744 [(41299,128), (50733,265), (21598,137), (7360,512)] (by decide +kernel)
private theorem r50745 : OptReplay.Span certDb 50745 50746 :=
  OptReplay.advanceRup certDb 50745 [(49275,255), (995,145), (7370,272), (50744,256), (24790,265), (48447,248), (4915,329), (7360,136), (5551,201), (7416,512)] (by decide +kernel)
private theorem r50746 : OptReplay.Span certDb 50746 50747 :=
  OptReplay.advanceRup certDb 50746 [(49275,255), (41326,257), (41879,512)] (by decide +kernel)
private theorem r50747 : OptReplay.Span certDb 50747 50748 :=
  OptReplay.advanceRup certDb 50747 [(49928,175), (41292,166), (5796,151), (50745,185), (7405,312), (50682,256), (4925,297), (4927,273), (24790,265), (43639,137), (7360,512)] (by decide +kernel)
private theorem r50748 : OptReplay.Span certDb 50748 50749 :=
  OptReplay.advanceRup certDb 50748 [(49928,175), (41292,166), (50743,191), (1264,244), (49275,255), (50746,321), (7409,192), (50747,223), (44601,197), (42694,237), (7368,158), (33253,151), (50745,185), (7405,312), (50682,256), (25226,377), (4925,297), (4927,273), (7443,248), (7391,168), (7370,144), (5553,512)] (by decide +kernel)
private theorem r50749 : OptReplay.Span certDb 50749 50750 :=
  OptReplay.advanceRup certDb 50749 [(1264,244), (41292,166), (49275,255), (44601,197), (42694,237), (7368,158), (7427,216), (50060,377), (33253,151), (939,201), (7443,248), (7416,328), (5533,145), (5532,169), (23674,368), (7370,272), (7391,296), (34719,512)] (by decide +kernel)
private theorem r50750 : OptReplay.Span certDb 50750 50751 :=
  OptReplay.advanceRup certDb 50750 [(5283,297), (24653,265), (4732,353), (7391,168), (7360,136), (7431,224), (48861,512)] (by decide +kernel)
private theorem r50751 : OptReplay.Span certDb 50751 50752 :=
  OptReplay.advanceRup certDb 50751 [(49928,175), (41292,166), (49275,255), (50749,222), (33715,231), (5796,151), (50715,305), (41271,176), (50750,273), (7370,144), (34317,136), (6181,201), (6019,225), (43639,296), (7416,328), (7431,352), (29729,512)] (by decide +kernel)
private theorem r50752 : OptReplay.Span certDb 50752 50753 :=
  OptReplay.advanceRup certDb 50752 [(49928,175), (41292,166), (50743,191), (49275,255), (50751,313), (7405,184), (7480,288), (48447,248), (737,297), (809,169), (7391,512)] (by decide +kernel)
private theorem r50753 : OptReplay.Span certDb 50753 50754 :=
  OptReplay.advanceRup certDb 50753 [(910,225), (7405,184), (7480,288), (882,233), (942,217), (21598,137), (38842,240), (7360,264), (43728,200), (736,297), (6178,169), (7391,512)] (by decide +kernel)
private theorem r50754 : OptReplay.Span certDb 50754 50755 :=
  OptReplay.advanceRup certDb 50754 [(997,145), (49928,175), (49275,255), (1030,137), (811,249), (7360,264), (7443,376), (48470,222), (3730,273), (5796,151), (7370,512)] (by decide +kernel)
private theorem r50755 : OptReplay.Span certDb 50755 50756 :=
  OptReplay.advanceRup certDb 50755 [(50748,345), (49928,175), (41292,166), (50743,191), (7409,192), (50752,257), (41299,128), (50753,312), (50754,169), (7391,296), (48300,305), (443,377), (37518,328), (37259,281), (677,265), (44772,369), (39862,512)] (by decide +kernel)
private theorem r50756 : OptReplay.Span certDb 50756 50757 :=
  OptReplay.advanceRup certDb 50756 [(48300,305), (443,377), (37518,512)] (by decide +kernel)
private theorem r50757 : OptReplay.Span certDb 50757 50758 :=
  OptReplay.advanceRup certDb 50757 [(49928,175), (49275,255), (26669,383), (26668,279), (692,273), (33575,329), (7416,200), (50756,297), (7391,168), (811,249), (983,177), (880,233), (7443,376), (41271,304), (47055,240), (3676,353), (5733,225), (5765,145), (5742,217), (48961,151), (7370,512)] (by decide +kernel)
private theorem r50758 : OptReplay.Span certDb 50758 50759 :=
  OptReplay.advanceRup certDb 50758 [(973,209), (811,249), (6095,217), (1010,177), (7427,222), (7421,240), (48520,145), (41271,304), (33715,231), (5796,151), (5737,225), (48955,353), (7431,512)] (by decide +kernel)
private theorem r50759 : OptReplay.Span certDb 50759 50760 :=
  OptReplay.advanceRup certDb 50759 [(6013,225), (46948,222), (7431,230), (33715,512)] (by decide +kernel)
private theorem r50760 : OptReplay.Span certDb 50760 50761 :=
  OptReplay.advanceRup certDb 50760 [(39256,223), (50612,159), (7368,512)] (by decide +kernel)
private theorem r50761 : OptReplay.Span certDb 50761 50762 :=
  OptReplay.advanceRup certDb 50761 [(49275,255), (28524,329), (4723,353), (7416,200), (22895,273), (7370,144), (41914,249), (50759,377), (7443,512)] (by decide +kernel)
private theorem r50762 : OptReplay.Span certDb 50762 50763 :=
  OptReplay.advanceRup certDb 50762 [(49928,175), (1249,204), (19279,327), (32522,271), (26671,311), (49275,255), (447,359), (26669,383), (26668,279), (50637,247), (41292,166), (50742,199), (50743,191), (50748,345), (50755,320), (41326,257), (41299,128), (50757,313), (7405,184), (50758,169), (7391,296), (50760,151), (50761,305), (41271,176), (1013,145), (44778,249), (7370,272), (7443,376), (3725,512)] (by decide +kernel)
private theorem r50763 : OptReplay.Span certDb 50763 50764 :=
  OptReplay.advanceRup certDb 50763 [(1249,204), (50762,142), (49959,151), (815,247), (5797,223), (1264,244), (44601,197), (42694,237), (8901,230), (22860,188), (34884,159), (33850,165), (41280,190), (1240,166), (33274,512)] (by decide +kernel)
private theorem r50764 : OptReplay.Span certDb 50764 50765 :=
  OptReplay.advanceRup certDb 50764 [(1249,204), (19279,327), (32522,271), (26671,311), (447,359), (26669,383), (50763,215), (48823,143), (41269,174), (50637,247), (50760,151), (38558,512)] (by decide +kernel)
private theorem r50765 : OptReplay.Span certDb 50765 50766 :=
  OptReplay.advanceRup certDb 50765 [(1148,79), (1249,204), (32550,63), (1261,236), (45493,245), (868,197), (1264,246), (34610,189), (44692,512)] (by decide +kernel)
private theorem r50766 : OptReplay.Span certDb 50766 50767 :=
  OptReplay.advanceRup certDb 50766 [(815,143), (50637,512)] (by decide +kernel)
private theorem r50767 : OptReplay.Span certDb 50767 50768 :=
  OptReplay.advanceRup certDb 50767 [(23550,115), (6448,59), (50049,512)] (by decide +kernel)
private theorem r50768 : OptReplay.Span certDb 50768 50769 :=
  OptReplay.advanceRup certDb 50768 [(42251,267), (44670,291), (13938,512)] (by decide +kernel)
private theorem r50769 : OptReplay.Span certDb 50769 50770 :=
  OptReplay.advanceRup certDb 50769 [(50741,355), (13938,290), (42395,379), (31812,307), (24041,299), (23561,283), (50764,512)] (by decide +kernel)
private theorem r50770 : OptReplay.Span certDb 50770 50771 :=
  OptReplay.advanceRup certDb 50770 [(50768,323), (50741,355), (50769,266), (674,283), (48154,307), (38399,299), (50380,379), (50764,512)] (by decide +kernel)
private theorem r50771 : OptReplay.Span certDb 50771 50772 :=
  OptReplay.advanceRup certDb 50771 [(50536,107), (50478,91), (50542,122), (50736,19), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50739,342), (3749,319), (3747,335), (3750,303), (3751,263), (50531,347), (7333,94), (50548,15), (447,359), (26668,279), (1148,79), (1055,127), (32550,63), (50740,87), (33554,39), (50520,363), (50741,355), (7336,102), (48310,22), (50260,7), (37795,111), (39253,71), (6500,119), (50765,238), (50768,323), (7504,330), (13987,74), (50767,459), (50770,338), (19548,291), (4029,267), (13938,512)] (by decide +kernel)
private theorem r50772 : OptReplay.Span certDb 50772 50773 :=
  OptReplay.advanceRup certDb 50772 [(49928,175), (41292,166), (50743,191), (32522,271), (26669,383), (447,359), (26671,311), (19279,327), (50760,151), (49275,255), (26668,279), (50748,345), (50755,320), (41326,257), (41299,128), (50757,313), (7405,184), (50758,169), (7391,296), (50761,305), (41271,176), (1013,145), (44778,249), (7370,272), (7443,376), (3725,512)] (by decide +kernel)
private theorem r50773 : OptReplay.Span certDb 50773 50774 :=
  OptReplay.advanceRup certDb 50773 [(1249,204), (19279,327), (32522,271), (26671,311), (447,359), (26669,383), (50766,247), (46578,143), (1264,244), (50760,151), (33032,214), (49928,175), (41292,166), (50743,191), (50772,198), (916,223), (856,231), (39513,512)] (by decide +kernel)
private theorem r50774 : OptReplay.Span certDb 50774 50775 :=
  OptReplay.advanceRup certDb 50774 [(50260,7), (7271,46), (48310,22), (50741,355), (50768,323), (7504,330), (26668,279), (13938,290), (42395,379), (31812,307), (24041,299), (19548,339), (45536,283), (13959,54), (24308,63), (6260,127), (1081,119), (1185,79), (46577,158), (1249,204), (50773,239), (1261,236), (33786,245), (868,197), (1264,246), (34610,189), (44692,512)] (by decide +kernel)
private theorem r50775 : OptReplay.Span certDb 50775 50776 :=
  OptReplay.advanceRup certDb 50775 [(50260,7), (7271,46), (48310,22), (50741,355), (50768,323), (7504,330), (26668,279), (50774,266), (674,283), (48154,307), (23618,339), (38399,299), (50380,379), (13959,54), (24308,63), (6260,127), (1081,119), (1185,79), (46577,158), (1249,204), (50773,239), (1261,236), (33786,245), (868,197), (1264,246), (34610,189), (44692,512)] (by decide +kernel)
private theorem r50776 : OptReplay.Span certDb 50776 50777 :=
  OptReplay.advanceRup certDb 50776 [(674,283), (48154,307), (13959,512)] (by decide +kernel)
private theorem r50777 : OptReplay.Span certDb 50777 50778 :=
  OptReplay.advanceRup certDb 50777 [(50771,31), (50536,107), (50478,91), (50542,122), (50736,19), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50739,342), (3749,319), (3747,335), (3750,303), (3751,263), (50531,347), (7333,94), (50548,15), (447,359), (26668,279), (50520,363), (50741,355), (50768,323), (7336,102), (7504,330), (13987,74), (6448,59), (50767,459), (50775,86), (37117,63), (28791,55), (50776,267), (13938,290), (31812,307), (45536,283), (13959,512)] (by decide +kernel)
private theorem r50778 : OptReplay.Span certDb 50778 50779 :=
  OptReplay.advanceRup certDb 50778 [(50771,31), (50536,107), (50478,91), (50542,122), (50736,19), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50739,342), (3750,303), (50531,347), (7333,94), (50548,15), (447,359), (50777,38), (41374,103), (34527,87), (49255,47), (7336,354), (7305,298), (41978,512)] (by decide +kernel)
private theorem r50779 : OptReplay.Span certDb 50779 50780 :=
  OptReplay.advanceRup certDb 50779 [(45391,267), (24041,291), (13938,512)] (by decide +kernel)
private theorem r50780 : OptReplay.Span certDb 50780 50781 :=
  OptReplay.advanceRup certDb 50780 [(7443,376), (40115,265), (3725,321), (7360,136), (7409,192), (50131,512)] (by decide +kernel)
private theorem r50781 : OptReplay.Span certDb 50781 50782 :=
  OptReplay.advanceRup certDb 50781 [(49275,255), (21379,432), (41271,176), (50780,248), (811,169), (803,225), (46813,201), (7431,352), (7416,328), (26699,337), (46624,344), (618,321), (677,265), (3661,377), (48707,428), (7409,192), (7460,392), (7360,136), (7524,504), (28038,509), (39024,493), (48556,233), (38893,448), (7434,488), (42724,512)] (by decide +kernel)
private theorem r50782 : OptReplay.Span certDb 50782 50783 :=
  OptReplay.advanceRup certDb 50782 [(7370,272), (50781,304), (24055,329), (22895,352), (7416,200), (4724,321), (48955,248), (46831,193), (7409,512)] (by decide +kernel)
private theorem r50783 : OptReplay.Span certDb 50783 50784 :=
  OptReplay.advanceRup certDb 50783 [(41292,166), (5785,231), (49275,255), (1030,137), (811,249), (7360,264), (7443,376), (41975,345), (48469,193), (3684,353), (7427,216), (48323,200), (7431,224), (5742,241), (49276,512)] (by decide +kernel)
private theorem r50784 : OptReplay.Span certDb 50784 50785 :=
  OptReplay.advanceRup certDb 50784 [(7370,272), (41292,166), (5785,231), (860,199), (22389,507), (41299,128), (50783,169), (7391,296), (50782,312), (50682,345), (443,377), (50756,328), (5058,337), (41933,512)] (by decide +kernel)
private theorem r50785 : OptReplay.Span certDb 50785 50786 :=
  OptReplay.advanceRup certDb 50785 [(24653,265), (7460,392), (40834,289), (49275,255), (7443,248), (50453,329), (5283,313), (5315,305), (7416,200), (34306,369), (21379,432), (41271,176), (7479,352), (50706,185), (46831,129), (939,217), (879,233), (45827,153), (38893,448), (907,225), (7346,384), (47483,465), (34902,425), (21391,512)] (by decide +kernel)
private theorem r50786 : OptReplay.Span certDb 50786 50787 :=
  OptReplay.advanceRup certDb 50786 [(41292,166), (5785,231), (860,199), (22389,507), (49275,255), (7370,272), (50784,256), (42638,377), (26490,321), (24653,265), (7524,504), (7443,248), (7409,192), (7360,136), (50785,297), (7391,168), (46985,201), (5532,217), (7416,328), (7427,344), (4915,512)] (by decide +kernel)
private theorem r50787 : OptReplay.Span certDb 50787 50788 :=
  OptReplay.advanceRup certDb 50787 [(41292,166), (5785,231), (860,199), (49275,255), (50783,129), (41299,256), (42638,377), (26490,321), (7443,248), (7409,192), (5553,512)] (by decide +kernel)
private theorem r50788 : OptReplay.Span certDb 50788 50789 :=
  OptReplay.advanceRup certDb 50788 [(26490,321), (50453,329), (5315,305), (7409,192), (7416,200), (41271,176), (6181,512)] (by decide +kernel)
private theorem r50789 : OptReplay.Span certDb 50789 50790 :=
  OptReplay.advanceRup certDb 50789 [(860,199), (50787,169), (7391,296), (50788,257), (41299,128), (997,193), (1044,137), (7409,320), (7360,264), (44112,376), (3725,512)] (by decide +kernel)
private theorem r50790 : OptReplay.Span certDb 50790 50791 :=
  OptReplay.advanceRup certDb 50790 [(860,199), (41299,128), (997,193), (1044,137), (7409,320), (7360,264), (41879,345), (48323,200), (7427,216), (48511,512)] (by decide +kernel)
private theorem r50791 : OptReplay.Span certDb 50791 50792 :=
  OptReplay.advanceRup certDb 50791 [(661,337), (738,265), (7360,136), (41673,225), (7431,352), (582,281), (24300,369), (7511,344), (32275,512)] (by decide +kernel)
private theorem r50792 : OptReplay.Span certDb 50792 50793 :=
  OptReplay.advanceRup certDb 50792 [(45870,214), (49928,175), (41292,166), (49275,255), (1246,190), (5794,223), (860,199), (5785,231), (35264,157), (50604,173), (7397,252), (779,221), (778,229), (48918,133), (50786,144), (50789,273), (50790,256), (42638,377), (7443,248), (50791,297), (34915,321), (7391,168), (7409,192), (5553,512)] (by decide +kernel)
private theorem r50793 : OptReplay.Span certDb 50793 50794 :=
  OptReplay.advanceRup certDb 50793 [(41292,166), (5785,231), (860,199), (49275,255), (50789,273), (50790,256), (42638,377), (7443,248), (50791,297), (7391,168), (34915,321), (5553,193), (7409,512)] (by decide +kernel)
private theorem r50794 : OptReplay.Span certDb 50794 50795 :=
  OptReplay.advanceRup certDb 50794 [(5532,217), (5549,201), (7427,344), (7416,328), (4915,512)] (by decide +kernel)
private theorem r50795 : OptReplay.Span certDb 50795 50796 :=
  OptReplay.advanceRup certDb 50795 [(45870,214), (49928,175), (41292,166), (22389,507), (49275,255), (5794,223), (860,199), (5785,231), (35264,157), (33850,165), (50604,173), (50793,145), (7370,272), (50784,256), (42638,377), (26490,321), (662,337), (24653,265), (7524,504), (7443,248), (7409,192), (7460,392), (7360,136), (50794,169), (7391,296), (48706,428), (50453,329), (5315,305), (31435,421), (7416,200), (21379,432), (6184,161), (38893,448), (7380,416), (31222,512)] (by decide +kernel)
private theorem r50796 : OptReplay.Span certDb 50796 50797 :=
  OptReplay.advanceRup certDb 50796 [(49928,175), (49275,255), (41326,321), (42638,377), (753,281), (24653,265), (7409,192), (40834,289), (50747,345), (7462,328), (7480,312), (50461,360), (50039,512)] (by decide +kernel)
private theorem r50797 : OptReplay.Span certDb 50797 50798 :=
  OptReplay.advanceRup certDb 50797 [(50746,321), (50747,193), (7409,512)] (by decide +kernel)
private theorem r50798 : OptReplay.Span certDb 50798 50799 :=
  OptReplay.advanceRup certDb 50798 [(49928,175), (657,337), (692,313), (41880,369), (7405,184), (7511,376), (50758,169), (3725,297), (7391,512)] (by decide +kernel)
private theorem r50799 : OptReplay.Span certDb 50799 50800 :=
  OptReplay.advanceRup certDb 50799 [(50797,345), (33715,231), (49928,175), (50796,257), (41299,128), (50798,321), (7409,192), (50753,312), (910,225), (50754,169), (7431,352), (7391,296), (46624,512)] (by decide +kernel)
private theorem r50800 : OptReplay.Span certDb 50800 50801 :=
  OptReplay.advanceRup certDb 50800 [(997,129), (41299,256), (42638,377), (7443,248), (50791,297), (5553,169), (7391,512)] (by decide +kernel)
private theorem r50801 : OptReplay.Span certDb 50801 50802 :=
  OptReplay.advanceRup certDb 50801 [(1147,79), (1249,204), (26696,63), (42663,127), (42780,22), (42086,55), (45746,7), (25097,119), (1151,39), (24611,87), (19279,327), (32522,271), (26671,311), (49275,255), (447,359), (26669,383), (26668,279), (50766,247), (1264,244), (50551,158), (47971,237), (46578,143), (50760,151), (45870,214), (49928,175), (50792,188), (50795,191), (49844,222), (30409,199), (33715,231), (50797,345), (50799,273), (7370,144), (50800,193), (7409,320), (41326,257), (41299,128), (50757,313), (7405,184), (50758,169), (1013,177), (7391,296), (41271,304), (50761,512)] (by decide +kernel)
private theorem r50802 : OptReplay.Span certDb 50802 50803 :=
  OptReplay.advanceRup certDb 50802 [(1249,204), (48853,143), (47554,245), (50638,247), (1264,512)] (by decide +kernel)
private theorem r50803 : OptReplay.Span certDb 50803 50804 :=
  OptReplay.advanceRup certDb 50803 [(1248,460), (50801,512)] (by decide +kernel)
private theorem r50804 : OptReplay.Span certDb 50804 50805 :=
  OptReplay.advanceRup certDb 50804 [(49275,255), (7370,144), (50800,193), (7409,320), (41326,257), (41299,128), (1044,137), (7360,264), (29417,329), (7416,200), (48511,217), (42015,225), (48520,169), (7431,352), (7391,296), (40797,512)] (by decide +kernel)
private theorem r50805 : OptReplay.Span certDb 50805 50806 :=
  OptReplay.advanceRup certDb 50805 [(49928,175), (49275,255), (7409,320), (41326,257), (692,313), (41299,128), (7405,184), (48455,345), (50758,169), (7391,296), (46624,353), (3725,377), (7431,224), (7443,248), (803,512)] (by decide +kernel)
private theorem r50806 : OptReplay.Span certDb 50806 50807 :=
  OptReplay.advanceRup certDb 50806 [(21598,137), (7360,264), (49380,249), (41975,377), (7443,512)] (by decide +kernel)
private theorem r50807 : OptReplay.Span certDb 50807 50808 :=
  OptReplay.advanceRup certDb 50807 [(49275,255), (997,145), (910,225), (7431,352), (46624,344), (50806,185), (7405,312), (41589,201), (32640,329), (7416,512)] (by decide +kernel)
private theorem r50808 : OptReplay.Span certDb 50808 50809 :=
  OptReplay.advanceRup certDb 50808 [(49275,255), (50807,129), (41299,256), (42638,377), (50453,329), (5283,313), (7443,248), (7416,200), (7405,184), (5548,512)] (by decide +kernel)
private theorem r50809 : OptReplay.Span certDb 50809 50810 :=
  OptReplay.advanceRup certDb 50809 [(42638,377), (7443,248), (809,185), (5522,225), (7405,312), (7431,352), (4732,512)] (by decide +kernel)
private theorem r50810 : OptReplay.Span certDb 50810 50811 :=
  OptReplay.advanceRup certDb 50810 [(49928,175), (50766,247), (1147,79), (1249,204), (26696,63), (1151,39), (42663,127), (24611,87), (49275,255), (1246,188), (49844,222), (30409,199), (33715,231), (50804,272), (50805,192), (50808,297), (7391,168), (50809,257), (41299,128), (50754,313), (7405,184), (50758,344), (50806,512)] (by decide +kernel)
private theorem r50811 : OptReplay.Span certDb 50811 50812 :=
  OptReplay.advanceRup certDb 50811 [(41292,166), (5785,231), (860,199), (49275,255), (50783,129), (41299,256), (42638,377), (50794,249), (7443,512)] (by decide +kernel)
private theorem r50812 : OptReplay.Span certDb 50812 50813 :=
  OptReplay.advanceRup certDb 50812 [(28038,509), (39024,493), (31435,421), (7434,488), (7380,416), (1664,512)] (by decide +kernel)
private theorem r50813 : OptReplay.Span certDb 50813 50814 :=
  OptReplay.advanceRup certDb 50813 [(1753,409), (1664,489), (3152,401), (7476,410), (7520,490), (22773,512)] (by decide +kernel)
private theorem r50814 : OptReplay.Span certDb 50814 50815 :=
  OptReplay.advanceRup certDb 50814 [(21531,445), (22518,500), (28425,468), (28635,512)] (by decide +kernel)
private theorem r50815 : OptReplay.Span certDb 50815 50816 :=
  OptReplay.advanceRup certDb 50815 [(7391,296), (34948,451), (42638,377), (26490,321), (662,337), (753,281), (24653,265), (50453,329), (5283,313), (5315,305), (48706,428), (7502,448), (7460,392), (7360,136), (7416,200), (34306,369), (21379,432), (41919,361), (50706,185), (6184,161), (33818,504), (50813,417), (50814,421), (1239,418), (7380,164), (31440,483), (40837,490), (33850,189), (1257,484), (24647,499), (18259,445), (31725,441), (7404,512)] (by decide +kernel)
private theorem r50816 : OptReplay.Span certDb 50816 50817 :=
  OptReplay.advanceRup certDb 50816 [(34948,451), (41292,166), (5785,231), (860,199), (49275,255), (50811,169), (7391,296), (50815,257), (41299,128), (910,225), (996,161), (48469,265), (7431,352), (7460,392), (7360,136), (46624,344), (21598,185), (34420,201), (7416,328), (618,321), (32660,369), (45072,281), (616,337), (3661,377), (24055,305), (32588,361), (7502,448), (48706,428), (21379,432), (50814,421), (33818,504), (1239,418), (50813,417), (31440,483), (40837,490), (7380,164), (1257,484), (24647,499), (33850,189), (18259,445), (31725,441), (7404,512)] (by decide +kernel)
private theorem r50817 : OptReplay.Span certDb 50817 50818 :=
  OptReplay.advanceRup certDb 50817 [(41292,166), (5785,231), (860,199), (49275,255), (50816,193), (7409,320), (26490,257), (41299,128), (50783,169), (48455,345), (7391,296), (46624,353), (3725,377), (7431,224), (7443,248), (803,512)] (by decide +kernel)
private theorem r50818 : OptReplay.Span certDb 50818 50819 :=
  OptReplay.advanceRup certDb 50818 [(7443,248), (50791,257), (41299,128), (48455,345), (44779,177), (7427,216), (41921,512)] (by decide +kernel)
private theorem r50819 : OptReplay.Span certDb 50819 50820 :=
  OptReplay.advanceRup certDb 50819 [(49275,255), (50818,376), (445,257), (32297,345), (32257,329), (41299,128), (7427,216), (7416,200), (48511,512)] (by decide +kernel)
private theorem r50820 : OptReplay.Span certDb 50820 50821 :=
  OptReplay.advanceRup certDb 50820 [(41292,166), (5785,231), (860,199), (49275,255), (7370,144), (50800,193), (7409,320), (50819,297), (7391,168), (34915,257), (41299,128), (1030,137), (48520,216), (7360,264), (48511,201), (48323,512)] (by decide +kernel)
private theorem r50821 : OptReplay.Span certDb 50821 50822 :=
  OptReplay.advanceRup certDb 50821 [(32522,271), (26668,279), (26669,383), (447,359), (50536,107), (50478,91), (50542,122), (50736,19), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50739,342), (3751,263), (3750,303), (3747,335), (19279,327), (50548,15), (26671,311), (3749,319), (50771,31), (50778,70), (45746,7), (50531,347), (7333,94), (24611,87), (42780,22), (42663,127), (1151,39), (25097,119), (42086,55), (26696,63), (1147,79), (41509,102), (50802,238), (50766,247), (1264,244), (50551,158), (46578,143), (50612,151), (45870,214), (49928,175), (50810,190), (5794,223), (50820,272), (1249,204), (35264,157), (50604,173), (50779,299), (50520,363), (50741,355), (50768,323), (7504,330), (48762,389), (39795,27), (13938,290), (42395,379), (31812,307), (19548,339), (23807,275), (45536,283), (13959,58), (23551,115), (34476,75), (50109,395), (50803,458), (50817,512)] (by decide +kernel)
private theorem r50822 : OptReplay.Span certDb 50822 50823 :=
  OptReplay.advanceRup certDb 50822 [(860,199), (50783,129), (50811,193), (41299,256), (7409,320), (26490,512)] (by decide +kernel)
private theorem r50823 : OptReplay.Span certDb 50823 50824 :=
  OptReplay.advanceRup certDb 50823 [(34948,451), (7391,296), (37570,443), (42638,377), (26490,321), (662,337), (24653,265), (5283,313), (5315,305), (7502,448), (48706,428), (34306,369), (21379,432), (50814,421), (1239,418), (31440,483), (45307,466), (21868,507), (19984,499), (7524,504), (40838,393), (34728,512)] (by decide +kernel)
private theorem r50824 : OptReplay.Span certDb 50824 50825 :=
  OptReplay.advanceRup certDb 50824 [(44644,43), (50109,395), (50823,257), (34948,451), (7391,296), (37570,443), (49275,255), (7409,192), (7502,448), (910,225), (48469,265), (7431,352), (7360,136), (46624,344), (34420,201), (7416,328), (32660,369), (20216,313), (616,337), (3661,377), (24055,305), (48706,428), (21379,432), (50814,421), (22421,401), (1239,418), (45404,427), (31440,483), (45307,466), (20147,490), (21868,507), (45653,410), (7524,504), (42724,489), (22773,512)] (by decide +kernel)
private theorem r50825 : OptReplay.Span certDb 50825 50826 :=
  OptReplay.advanceRup certDb 50825 [(7391,296), (50109,395), (49275,255), (44644,43), (50823,257), (41299,128), (50824,320), (3725,377), (7443,248), (44112,265), (44960,329), (7360,136), (7416,200), (47470,192), (34420,512)] (by decide +kernel)
private theorem r50826 : OptReplay.Span certDb 50826 50827 :=
  OptReplay.advanceRup certDb 50826 [(41879,345), (657,337), (41880,369), (3725,377), (7511,512)] (by decide +kernel)
private theorem r50827 : OptReplay.Span certDb 50827 50828 :=
  OptReplay.advanceRup certDb 50827 [(22389,507), (7391,296), (49275,255), (41299,128), (50826,321), (7409,192), (910,225), (48469,265), (7431,352), (7360,136), (46624,344), (50133,176), (34420,201), (50648,337), (48556,233), (7416,328), (3661,377), (50734,418), (7524,504), (48706,428), (34957,451), (28038,509), (39024,493), (7502,448), (7434,488), (42724,512)] (by decide +kernel)
private theorem r50828 : OptReplay.Span certDb 50828 50829 :=
  OptReplay.advanceRup certDb 50828 [(50771,31), (50536,107), (50478,91), (50542,122), (50736,19), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50739,342), (3750,303), (19279,327), (3749,319), (3747,335), (3751,263), (50531,347), (7333,94), (32522,271), (26671,311), (50548,15), (39795,27), (447,359), (26669,383), (26668,279), (50778,70), (45746,7), (24611,87), (42780,22), (42663,127), (1151,39), (25097,119), (42086,55), (26696,63), (1147,79), (41509,102), (50520,363), (50741,355), (50768,323), (1249,204), (7504,330), (50779,299), (50802,238), (50766,247), (1264,244), (50551,158), (47971,237), (46578,143), (50612,151), (45870,214), (49928,175), (41292,166), (50810,190), (5794,223), (860,199), (5785,231), (35264,157), (50604,173), (50820,272), (50821,266), (25125,291), (674,283), (48154,307), (24540,275), (23618,339), (50380,379), (50776,58), (23551,115), (34476,75), (50822,169), (7391,296), (50825,459), (22389,507), (1248,460), (50827,256), (42638,377), (662,337), (753,281), (24653,265), (50453,329), (5315,305), (7524,504), (48706,428), (7360,136), (7416,200), (21379,432), (26734,409), (28038,509), (39024,493), (31435,421), (260,469), (45827,153), (7476,410), (7376,412), (1260,490), (1251,466), (22107,477), (21568,512)] (by decide +kernel)
private theorem r50829 : OptReplay.Span certDb 50829 50830 :=
  OptReplay.advanceRup certDb 50829 [(24653,265), (7360,136), (7391,296), (50453,329), (7416,200), (45827,153), (5315,305), (753,281), (662,337), (42638,377), (7504,330), (50478,91), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (39795,27), (25125,291), (674,283), (48154,307), (24540,275), (23618,339), (50380,379), (50776,58), (21379,432), (48706,428), (23551,115), (34476,75), (50825,459), (22389,507), (1248,460), (7524,504), (28038,509), (39024,493), (31435,421), (260,469), (26734,409), (1260,490), (1251,466), (7476,410), (7376,412), (21568,476), (22107,512)] (by decide +kernel)
private theorem r50830 : OptReplay.Span certDb 50830 50831 :=
  OptReplay.advanceRup certDb 50830 [(7368,158), (35264,157), (50604,173), (50478,91), (42993,83), (7269,66), (44644,43), (50741,355), (50768,323), (7504,330), (50612,151), (49275,255), (7425,214), (49928,175), (47679,10), (43352,35), (48762,389), (39795,27), (13938,290), (42395,379), (31812,307), (19548,339), (23807,275), (45536,283), (13959,58), (23551,115), (34476,75), (50109,395), (50817,459), (1248,460), (50792,188), (50795,512)] (by decide +kernel)
private theorem r50831 : OptReplay.Span certDb 50831 50832 :=
  OptReplay.advanceRup certDb 50831 [(32522,271), (26669,383), (447,359), (26671,311), (50536,107), (50478,91), (50542,122), (50736,19), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50739,342), (3751,263), (3750,303), (3747,335), (19279,327), (49275,255), (7425,214), (49928,175), (50822,169), (41292,166), (5785,231), (860,199), (7368,158), (50828,110), (50771,31), (3749,319), (50531,347), (7333,94), (50548,15), (39795,27), (26668,279), (50520,363), (50741,355), (50768,323), (50779,299), (49472,127), (7336,102), (7504,330), (7305,46), (50260,7), (1106,79), (44587,55), (23547,63), (44557,119), (6711,87), (1249,204), (1264,244), (47971,237), (35264,157), (50604,173), (50830,266), (25125,291), (674,283), (48154,307), (24540,275), (23618,339), (50380,379), (50776,58), (50829,257), (23551,115), (34476,75), (50825,459), (1248,460), (50827,512)] (by decide +kernel)
private theorem r50832 : OptReplay.Span certDb 50832 50833 :=
  OptReplay.advanceRup certDb 50832 [(41374,103), (38304,7), (34527,87), (49169,22), (37786,79), (48498,512)] (by decide +kernel)
private theorem r50833 : OptReplay.Span certDb 50833 50834 :=
  OptReplay.advanceRup certDb 50833 [(32522,271), (26669,383), (447,359), (26671,311), (50536,107), (50478,91), (50542,122), (50736,19), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50739,342), (3751,263), (3747,335), (3749,319), (3750,303), (19279,327), (50828,110), (50548,15), (50531,347), (7333,94), (50771,31), (50832,39), (49472,127), (50741,355), (7336,102), (48310,22), (44557,119), (1106,79), (50779,299), (7305,46), (6711,87), (50766,247), (1264,244), (50551,158), (46578,143), (50612,151), (1249,204), (23547,63), (44587,55), (35264,157), (50831,191), (8886,180), (1246,188), (33282,512)] (by decide +kernel)
private theorem r50834 : OptReplay.Span certDb 50834 50835 :=
  OptReplay.advanceRup certDb 50834 [(32522,271), (26669,383), (447,359), (26671,311), (50536,107), (50478,91), (50542,122), (50736,19), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50739,342), (3751,263), (3750,303), (3747,335), (3749,319), (19279,327), (50531,347), (7333,94), (50548,15), (50771,31), (50828,110), (50832,39), (50741,355), (7336,102), (48310,22), (50766,247), (49472,127), (1106,79), (50779,299), (7305,46), (6711,87), (44557,119), (1264,244), (50551,158), (46578,143), (50612,151), (45870,214), (49928,175), (1249,204), (23547,63), (49275,255), (26668,279), (50833,222), (30409,199), (33715,231), (37182,191), (50805,192), (50808,297), (7391,168), (50809,257), (41299,128), (811,249), (1030,137), (910,225), (7443,376), (7360,264), (7431,352), (3684,512)] (by decide +kernel)
private theorem r50835 : OptReplay.Span certDb 50835 50836 :=
  OptReplay.advanceRup certDb 50835 [(1249,204), (30409,199), (33715,231), (37182,191), (50804,512)] (by decide +kernel)
private theorem r50836 : OptReplay.Span certDb 50836 50837 :=
  OptReplay.advanceRup certDb 50836 [(50828,110), (447,359), (50548,15), (50736,19), (50536,107), (50478,91), (50542,122), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50739,342), (3751,263), (3750,303), (50531,347), (7333,94), (50771,31), (50832,39), (50741,355), (7336,102), (1106,79), (1249,204), (50779,299), (7305,46), (6711,87), (44557,119), (23547,63), (44587,55), (48310,22), (49472,127), (19279,327), (3749,319), (3747,335), (32522,271), (26671,311), (26669,383), (26668,279), (50766,247), (1264,244), (50551,158), (46578,143), (50612,151), (45870,214), (49928,175), (50834,273), (50835,223), (50820,191), (35264,157), (1246,188), (8886,180), (33282,512)] (by decide +kernel)
private theorem r50837 : OptReplay.Span certDb 50837 50838 :=
  OptReplay.advanceRup certDb 50837 [(50536,107), (50736,19), (50478,91), (50542,122), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (50548,15), (50531,347), (447,359), (7333,94), (50739,342), (3751,263), (3750,303), (50771,31), (50828,110), (48859,71), (50832,39), (50741,355), (50779,299), (49472,127), (7336,102), (7305,46), (48310,22), (1106,79), (44587,55), (23547,63), (44557,119), (6711,87), (1249,204), (50836,239), (47556,247), (1264,244), (50551,158), (47557,157), (44934,215), (1252,212), (41269,174), (45870,150), (47012,149), (36054,166), (6207,512)] (by decide +kernel)
private theorem r50838 : OptReplay.Span certDb 50838 50839 :=
  OptReplay.advanceRup certDb 50838 [(447,359), (23562,314), (572,355), (38969,363), (19548,339), (45633,283), (7336,102), (50549,512)] (by decide +kernel)
private theorem r50839 : OptReplay.Span certDb 50839 50840 :=
  OptReplay.advanceRup certDb 50839 [(48807,7), (41374,95), (49476,31), (1131,71), (1132,55), (47636,119), (35947,87), (42617,512)] (by decide +kernel)
private theorem r50840 : OptReplay.Span certDb 50840 50841 :=
  OptReplay.advanceRup certDb 50840 [(22544,275), (41978,299), (7286,22), (7305,46), (49952,512)] (by decide +kernel)
private theorem r50841 : OptReplay.Span certDb 50841 50842 :=
  OptReplay.advanceRup certDb 50841 [(447,359), (26669,383), (26668,279), (3746,287), (3745,303), (3744,319), (7459,262), (23568,295), (3751,343), (50838,291), (7296,38), (50840,355), (7336,102), (41374,95), (34845,47), (35947,87), (7305,298), (7328,338), (652,512)] (by decide +kernel)
private theorem r50842 : OptReplay.Span certDb 50842 50843 :=
  OptReplay.advanceRup certDb 50842 [(50840,355), (41374,103), (7336,512)] (by decide +kernel)
private theorem r50843 : OptReplay.Span certDb 50843 50844 :=
  OptReplay.advanceRup certDb 50843 [(45880,247), (1264,244), (50260,7), (49472,127), (23639,79), (23547,63), (33074,212), (33518,512)] (by decide +kernel)
private theorem r50844 : OptReplay.Span certDb 50844 50845 :=
  OptReplay.advanceRup certDb 50844 [(45880,247), (1264,244), (13959,58), (34476,75), (50843,111), (13987,70), (42663,127), (26696,63), (1147,79), (33074,212), (33518,512)] (by decide +kernel)
private theorem r50845 : OptReplay.Span certDb 50845 50846 :=
  OptReplay.advanceRup certDb 50845 [(1260,490), (7434,488), (59,425), (27843,481), (7488,426), (7518,482), (27415,467), (28426,419), (99,499), (48875,385), (7478,416), (36185,512)] (by decide +kernel)
private theorem r50846 : OptReplay.Span certDb 50846 50847 :=
  OptReplay.advanceRup certDb 50846 [(33947,477), (50030,397), (25396,445), (1245,442), (48865,500), (26574,420), (1885,512)] (by decide +kernel)
private theorem r50847 : OptReplay.Span certDb 50847 50848 :=
  OptReplay.advanceRup certDb 50847 [(7269,66), (44644,43), (48762,389), (41299,128), (41879,345), (811,249), (1030,137), (1029,161), (973,209), (48520,216), (50758,185), (7443,376), (7442,504), (7360,264), (48511,201), (21816,241), (7405,312), (35131,361), (32257,329), (28549,304), (35380,177), (34474,297), (40822,289), (4156,369), (50079,281), (3673,353), (38941,337), (7382,224), (44657,451), (36002,233), (50845,492), (50846,429), (1242,426), (27415,467), (1251,468), (7510,464), (47445,453), (7408,448), (1714,417), (1715,409), (1651,489), (277,401), (40804,512)] (by decide +kernel)
private theorem r50848 : OptReplay.Span certDb 50848 50849 :=
  OptReplay.advanceRup certDb 50848 [(42638,377), (34915,296), (50791,249), (7443,512)] (by decide +kernel)
private theorem r50849 : OptReplay.Span certDb 50849 50850 :=
  OptReplay.advanceRup certDb 50849 [(7370,144), (50800,193), (7409,320), (50848,257), (41299,128), (41879,345), (50847,169), (7427,216), (7391,296), (21599,185), (50818,376), (443,313), (7405,512)] (by decide +kernel)
private theorem r50850 : OptReplay.Span certDb 50850 50851 :=
  OptReplay.advanceRup certDb 50850 [(41299,128), (50826,321), (7409,192), (910,225), (7431,352), (46624,344), (50682,313), (50744,185), (7405,512)] (by decide +kernel)
private theorem r50851 : OptReplay.Span certDb 50851 50852 :=
  OptReplay.advanceRup certDb 50851 [(41299,128), (50850,297), (7391,168), (811,249), (1030,137), (7443,376), (7360,264), (3730,313), (41975,345), (7405,184), (50758,512)] (by decide +kernel)
private theorem r50852 : OptReplay.Span certDb 50852 50853 :=
  OptReplay.advanceRup certDb 50852 [(22389,507), (50849,272), (50851,256), (42638,377), (26490,321), (7443,248), (7524,504), (7409,192), (50809,169), (7391,296), (50453,329), (5283,313), (5315,305), (7405,184), (21379,432), (45758,401), (995,145), (810,153), (26734,409), (7369,404), (7376,412), (41778,469), (326,445), (46570,501), (31654,443), (1245,512)] (by decide +kernel)
private theorem r50853 : OptReplay.Span certDb 50853 50854 :=
  OptReplay.advanceRup certDb 50853 [(26490,321), (5283,313), (5315,305), (7409,192), (7405,184), (21379,432), (21598,129), (5548,201), (7346,384), (7415,456), (39227,512)] (by decide +kernel)
private theorem r50854 : OptReplay.Span certDb 50854 50855 :=
  OptReplay.advanceRup certDb 50854 [(738,265), (7360,136), (50853,273), (7370,144), (50791,512)] (by decide +kernel)
private theorem r50855 : OptReplay.Span certDb 50855 50856 :=
  OptReplay.advanceRup certDb 50855 [(42638,377), (7443,248), (7524,504), (50854,297), (7391,168), (34915,321), (7409,192), (50809,273), (5553,145), (7370,512)] (by decide +kernel)
private theorem r50856 : OptReplay.Span certDb 50856 50857 :=
  OptReplay.advanceRup certDb 50856 [(41299,128), (7269,66), (44644,43), (48762,389), (7391,168), (811,249), (1030,137), (1029,161), (973,209), (7443,376), (7442,504), (7360,264), (41975,345), (7427,216), (6095,185), (7405,312), (3730,273), (45761,369), (26706,289), (7370,144), (50800,193), (48511,201), (21816,241), (7409,320), (35380,177), (7415,456), (28549,304), (3673,353), (7382,224), (22888,337), (44657,451), (36002,233), (50845,492), (50846,429), (1242,426), (27415,467), (1251,468), (7510,464), (47445,453), (24984,449), (7408,512)] (by decide +kernel)
private theorem r50857 : OptReplay.Span certDb 50857 50858 :=
  OptReplay.advanceRup certDb 50857 [(22389,507), (45880,247), (42061,223), (1264,244), (36486,191), (1246,188), (39520,197), (859,143), (33742,231), (857,199), (858,175), (7269,66), (44644,43), (48762,389), (47012,149), (44189,253), (5643,237), (5690,157), (50852,205), (47550,228), (40560,133), (50855,257), (41299,128), (50856,296), (50850,273), (7370,144), (50800,193), (1044,137), (7409,320), (7360,264), (50818,376), (34474,313), (46948,185), (7405,512)] (by decide +kernel)
private theorem r50858 : OptReplay.Span certDb 50858 50859 :=
  OptReplay.advanceRup certDb 50858 [(27415,467), (7476,410), (32710,417), (50207,419), (7478,512)] (by decide +kernel)
private theorem r50859 : OptReplay.Span certDb 50859 50860 :=
  OptReplay.advanceRup certDb 50859 [(27415,467), (7510,464), (50858,408), (2962,393), (41982,433), (7359,396), (7400,436), (45804,512)] (by decide +kernel)
private theorem r50860 : OptReplay.Span certDb 50860 50861 :=
  OptReplay.advanceRup certDb 50860 [(7269,66), (44644,43), (47445,453), (7408,448), (50859,427), (27317,451), (1242,428), (50846,512)] (by decide +kernel)
private theorem r50861 : OptReplay.Span certDb 50861 50862 :=
  OptReplay.advanceRup certDb 50861 [(7269,66), (44644,43), (50097,461), (47679,10), (48762,389), (41778,405), (1233,402), (50860,493), (1260,490), (156,443), (100,499), (1245,444), (1263,500), (48058,418), (34853,484), (29176,512)] (by decide +kernel)
private theorem r50862 : OptReplay.Span certDb 50862 50863 :=
  OptReplay.advanceRup certDb 50862 [(7269,66), (44644,43), (47679,10), (50109,395), (50097,461), (48762,389), (41299,128), (50851,273), (7370,144), (50800,193), (974,209), (1044,137), (7409,320), (48455,345), (7360,264), (29417,329), (7427,216), (21599,185), (48511,201), (21816,241), (7405,312), (34474,297), (50079,281), (40822,289), (7391,168), (811,249), (1029,161), (35380,177), (7443,376), (41271,304), (7382,224), (3673,353), (22888,337), (36002,233), (50861,469), (1251,466), (7419,464), (27415,427), (27317,451), (1242,428), (7488,424), (28552,490), (50846,493), (46320,489), (7434,512)] (by decide +kernel)
private theorem r50863 : OptReplay.Span certDb 50863 50864 :=
  OptReplay.advanceRup certDb 50863 [(26490,273), (50848,145), (7370,512)] (by decide +kernel)
private theorem r50864 : OptReplay.Span certDb 50864 50865 :=
  OptReplay.advanceRup certDb 50864 [(50863,321), (7409,192), (42638,377), (7443,248), (22389,507), (7370,272), (753,281), (50809,169), (7391,296), (50453,329), (5283,313), (5315,305), (7405,184), (21379,432), (45758,401), (810,153), (26734,409), (7369,404), (7476,410), (7376,412), (326,445), (46570,501), (31259,499), (1263,512)] (by decide +kernel)
private theorem r50865 : OptReplay.Span certDb 50865 50866 :=
  OptReplay.advanceRup certDb 50865 [(45880,247), (36486,191), (859,143), (33742,231), (857,199), (42061,223), (858,175), (50478,91), (42993,83), (7269,66), (44644,43), (13938,266), (50380,379), (24540,275), (7504,330), (674,283), (7333,94), (7336,102), (50260,7), (7305,46), (47679,10), (39795,27), (1264,244), (50844,54), (23493,111), (6859,71), (24308,63), (6260,127), (1185,79), (13987,74), (1246,188), (46577,158), (23550,115), (6448,59), (50097,461), (50767,459), (39520,197), (35639,214), (5820,151), (5347,255), (50109,395), (50103,509), (22389,507), (50857,213), (43689,252), (33782,204), (782,237), (5400,157), (5398,181), (5406,149), (33749,141), (50862,256), (42638,377), (7443,248), (7524,504), (50863,321), (7409,192), (50662,161), (50864,144), (50800,272), (5555,153), (995,185), (5523,225), (48824,136), (49845,176), (7405,312), (50750,512)] (by decide +kernel)
private theorem r50866 : OptReplay.Span certDb 50866 50867 :=
  OptReplay.advanceRup certDb 50866 [(7504,330), (50478,91), (42993,83), (7269,66), (44644,43), (13938,266), (674,283), (7333,94), (7336,102), (48310,22), (50865,118), (1089,55), (49479,74), (13959,58), (6448,512)] (by decide +kernel)
private theorem r50867 : OptReplay.Span certDb 50867 50868 :=
  OptReplay.advanceRup certDb 50867 [(26490,321), (24653,265), (7409,192), (7360,136), (995,185), (48895,176), (7405,312), (50750,512)] (by decide +kernel)
private theorem r50868 : OptReplay.Span certDb 50868 50869 :=
  OptReplay.advanceRup certDb 50868 [(854,241), (48895,176), (6200,169), (39809,248), (7391,296), (50791,512)] (by decide +kernel)
private theorem r50869 : OptReplay.Span certDb 50869 50870 :=
  OptReplay.advanceRup certDb 50869 [(50868,137), (7360,264), (34317,177), (25752,305), (41271,512)] (by decide +kernel)
private theorem r50870 : OptReplay.Span certDb 50870 50871 :=
  OptReplay.advanceRup certDb 50870 [(42638,377), (50867,273), (50869,193), (7409,320), (28468,345), (42072,305), (28492,265), (7427,216), (41271,176), (7360,136), (35116,512)] (by decide +kernel)
private theorem r50871 : OptReplay.Span certDb 50871 50872 :=
  OptReplay.advanceRup certDb 50871 [(28468,345), (34562,313), (28492,265), (7427,216), (7405,184), (7360,136), (50692,512)] (by decide +kernel)
private theorem r50872 : OptReplay.Span certDb 50872 50873 :=
  OptReplay.advanceRup certDb 50872 [(7427,216), (50692,185), (40360,225), (7431,352), (582,281), (24287,305), (41281,512)] (by decide +kernel)
private theorem r50873 : OptReplay.Span certDb 50873 50874 :=
  OptReplay.advanceRup certDb 50873 [(7431,352), (582,281), (4697,313), (7405,184), (7471,304), (39424,169), (23895,297), (7391,512)] (by decide +kernel)
private theorem r50874 : OptReplay.Span certDb 50874 50875 :=
  OptReplay.advanceRup certDb 50874 [(50872,344), (50873,224), (910,129), (6020,169), (7391,296), (661,337), (21890,281), (4925,313), (39996,369), (32275,353), (7405,184), (13998,248), (5521,512)] (by decide +kernel)
private theorem r50875 : OptReplay.Span certDb 50875 50876 :=
  OptReplay.advanceRup certDb 50875 [(858,175), (42061,223), (33742,231), (859,143), (45880,247), (36486,191), (50871,321), (7370,150), (5820,159), (50874,137), (7360,264), (24790,345), (25752,305), (754,281), (7427,216), (41281,184), (942,512)] (by decide +kernel)
private theorem r50876 : OptReplay.Span certDb 50876 50877 :=
  OptReplay.advanceRup certDb 50876 [(40834,289), (44624,305), (7480,312), (41271,176), (50750,512)] (by decide +kernel)
private theorem r50877 : OptReplay.Span certDb 50877 50878 :=
  OptReplay.advanceRup certDb 50877 [(47012,213), (5406,253), (43689,512)] (by decide +kernel)
private theorem r50878 : OptReplay.Span certDb 50878 50879 :=
  OptReplay.advanceRup certDb 50878 [(39520,197), (5669,229), (35264,205), (5652,237), (7413,512)] (by decide +kernel)
private theorem r50879 : OptReplay.Span certDb 50879 50880 :=
  OptReplay.advanceRup certDb 50879 [(22389,507), (45880,247), (36486,191), (859,143), (33742,231), (857,199), (42061,223), (858,175), (42638,377), (50870,145), (7524,504), (50871,321), (7409,192), (50875,272), (753,281), (24653,265), (50876,344), (7360,136), (4927,313), (4915,329), (7405,184), (942,217), (21747,201), (21745,153), (16677,158), (5820,151), (5347,255), (50864,512)] (by decide +kernel)
private theorem r50880 : OptReplay.Span certDb 50880 50881 :=
  OptReplay.advanceRup certDb 50880 [(45880,247), (42061,223), (36486,191), (1246,188), (39520,197), (859,143), (858,175), (41292,166), (33742,231), (857,199), (45817,214), (35742,255), (7370,272), (50851,205), (50850,297), (33820,237), (33855,253), (50856,512)] (by decide +kernel)
private theorem r50881 : OptReplay.Span certDb 50881 50882 :=
  OptReplay.advanceRup certDb 50881 [(41299,128), (50850,297), (7391,168), (1030,137), (7360,264), (50733,345), (7427,216), (6095,185), (7405,312), (3730,377), (44602,329), (716,305), (37518,512)] (by decide +kernel)
private theorem r50882 : OptReplay.Span certDb 50882 50883 :=
  OptReplay.advanceRup certDb 50882 [(910,225), (21815,241), (6091,177), (39429,512)] (by decide +kernel)
private theorem r50883 : OptReplay.Span certDb 50883 50884 :=
  OptReplay.advanceRup certDb 50883 [(1030,137), (7360,264), (50733,345), (7427,216), (6095,185), (7405,312), (50882,193), (7409,320), (45815,336), (45909,304), (26477,376), (22888,352), (41515,512)] (by decide +kernel)
private theorem r50884 : OptReplay.Span certDb 50884 50885 :=
  OptReplay.advanceRup certDb 50884 [(7409,320), (45815,336), (659,305), (441,377), (32084,329), (37518,512)] (by decide +kernel)
private theorem r50885 : OptReplay.Span certDb 50885 50886 :=
  OptReplay.advanceRup certDb 50885 [(7427,216), (942,185), (7405,312), (29729,329), (50756,512)] (by decide +kernel)
private theorem r50886 : OptReplay.Span certDb 50886 50887 :=
  OptReplay.advanceRup certDb 50886 [(41879,321), (50648,337), (7448,512)] (by decide +kernel)
private theorem r50887 : OptReplay.Span certDb 50887 50888 :=
  OptReplay.advanceRup certDb 50887 [(910,225), (50885,353), (7431,512)] (by decide +kernel)
private theorem r50888 : OptReplay.Span certDb 50888 50889 :=
  OptReplay.advanceRup certDb 50888 [(50886,345), (7427,216), (50887,193), (7409,320), (50884,144), (1044,137), (21599,185), (7360,264), (7405,312), (34474,512)] (by decide +kernel)
private theorem r50889 : OptReplay.Span certDb 50889 50890 :=
  OptReplay.advanceRup certDb 50889 [(45814,151), (45001,255), (857,199), (41299,128), (42061,223), (858,175), (33742,231), (859,143), (45880,247), (36486,191), (50881,273), (50886,345), (7427,216), (50888,297), (7391,168), (50882,193), (7409,320), (1246,188), (50877,149), (7269,66), (44644,43), (50097,461), (39520,197), (33783,237), (33282,181), (50847,252), (5455,213), (33749,141), (50862,512)] (by decide +kernel)
private theorem r50890 : OptReplay.Span certDb 50890 50891 :=
  OptReplay.advanceRup certDb 50890 [(857,199), (7269,66), (44644,43), (47679,10), (50109,395), (45880,247), (36486,191), (1246,188), (50877,149), (42061,223), (50878,157), (50879,257), (41299,128), (858,175), (33742,231), (859,143), (50881,273), (50886,345), (7427,216), (50888,297), (7391,168), (50882,193), (7409,320), (6095,185), (7405,312), (1030,137), (7360,264), (50097,461), (39520,197), (48511,201), (35380,177), (41271,304), (23737,337), (14064,214), (45001,255), (45814,151), (50889,205), (33820,237), (33855,253), (50856,512)] (by decide +kernel)
private theorem r50891 : OptReplay.Span certDb 50891 50892 :=
  OptReplay.advanceRup certDb 50891 [(50478,91), (42993,83), (7269,66), (44644,43), (13938,266), (50380,379), (24540,275), (7504,330), (674,283), (7333,94), (7336,102), (50260,7), (48310,22), (47679,10), (39795,27), (45880,247), (858,175), (42061,223), (857,199), (33742,231), (859,143), (36486,191), (50866,30), (1055,127), (32550,63), (35107,111), (39253,71), (6500,119), (32935,221), (1246,188), (13987,74), (1264,244), (23550,115), (6448,59), (50097,461), (50767,459), (50109,395), (50103,509), (50877,149), (50878,157), (50879,257), (41299,128), (50881,273), (50888,297), (7391,168), (50890,145), (50880,150), (5820,159), (45814,215), (50883,512)] (by decide +kernel)
private theorem r50892 : OptReplay.Span certDb 50892 50893 :=
  OptReplay.advanceRup certDb 50892 [(28549,377), (37518,512)] (by decide +kernel)
private theorem r50893 : OptReplay.Span certDb 50893 50894 :=
  OptReplay.advanceRup certDb 50893 [(41299,128), (41267,166), (47181,150), (49959,143), (48998,215), (40422,254), (50224,199), (50397,175), (50881,273), (7391,168), (50886,345), (1030,137), (7427,216), (7360,264), (6095,185), (50882,193), (7405,312), (7409,320), (33575,329), (50892,304), (4720,353), (23737,337), (7431,224), (41290,144), (35371,177), (42015,201), (14064,512)] (by decide +kernel)
private theorem r50894 : OptReplay.Span certDb 50894 50895 :=
  OptReplay.advanceRup certDb 50894 [(7370,272), (41290,336), (50648,345), (25732,305), (45831,353), (7427,216), (41271,176), (7431,224), (21714,137), (40794,512)] (by decide +kernel)
private theorem r50895 : OptReplay.Span certDb 50895 50896 :=
  OptReplay.advanceRup certDb 50895 [(41914,249), (46948,377), (7443,512)] (by decide +kernel)
private theorem r50896 : OptReplay.Span certDb 50896 50897 :=
  OptReplay.advanceRup certDb 50896 [(48823,143), (41299,128), (7405,184), (50895,145), (50894,192), (942,217), (50744,345), (7427,512)] (by decide +kernel)
private theorem r50897 : OptReplay.Span certDb 50897 50898 :=
  OptReplay.advanceRup certDb 50897 [(997,145), (910,225), (41930,249), (7370,272), (7431,352), (7443,376), (3678,512)] (by decide +kernel)
private theorem r50898 : OptReplay.Span certDb 50898 50899 :=
  OptReplay.advanceRup certDb 50898 [(7370,272), (41290,336), (716,305), (5059,289), (21379,432), (7447,264), (26341,377), (26735,328), (23736,512)] (by decide +kernel)
private theorem r50899 : OptReplay.Span certDb 50899 50900 :=
  OptReplay.advanceRup certDb 50899 [(41299,128), (42993,83), (7269,66), (44644,43), (47679,10), (39795,27), (41860,74), (50097,461), (50767,459), (50893,246), (40725,215), (46165,111), (48823,143), (1252,212), (1261,236), (46162,158), (5625,167), (5326,255), (5626,151), (36035,205), (50896,312), (50682,345), (7427,216), (50897,193), (50898,144), (1044,137), (21599,185), (48511,201), (7360,264), (14050,288), (7415,456), (17288,369), (714,305), (3728,377), (50084,328), (40824,512)] (by decide +kernel)
private theorem r50900 : OptReplay.Span certDb 50900 50901 :=
  OptReplay.advanceRup certDb 50900 [(40725,215), (46165,111), (1252,212), (13987,70), (42663,127), (26696,63), (47975,512)] (by decide +kernel)
private theorem r50901 : OptReplay.Span certDb 50901 50902 :=
  OptReplay.advanceRup certDb 50901 [(1252,212), (1261,236), (13987,70), (5641,205), (1147,79), (46555,55), (33781,512)] (by decide +kernel)
private theorem r50902 : OptReplay.Span certDb 50902 50903 :=
  OptReplay.advanceRup certDb 50902 [(50380,379), (23618,339), (48154,307), (7504,330), (674,283), (7336,102), (48310,22), (50478,91), (42993,83), (7269,66), (44644,43), (47679,10), (50899,114), (6662,75), (49479,119), (50900,247), (47181,150), (1264,244), (48998,215), (7425,254), (50397,175), (50901,110), (40357,31), (44587,55), (50776,512)] (by decide +kernel)
private theorem r50903 : OptReplay.Span certDb 50903 50904 :=
  OptReplay.advanceRup certDb 50903 [(48511,201), (35380,177), (41271,304), (14064,336), (23737,512)] (by decide +kernel)
private theorem r50904 : OptReplay.Span certDb 50904 50905 :=
  OptReplay.advanceRup certDb 50904 [(60,481), (31211,473), (346,401), (7430,484), (7516,474), (7470,402), (25408,512)] (by decide +kernel)
private theorem r50905 : OptReplay.Span certDb 50905 50906 :=
  OptReplay.advanceRup certDb 50905 [(811,249), (7409,320), (40796,345), (29417,329), (692,273), (7427,216), (50079,281), (50903,145), (45815,336), (23737,305), (41271,176), (28549,377), (21379,432), (6096,153), (49280,232), (42714,504), (5893,225), (50904,409), (7476,410), (7376,412), (45023,483), (45307,466), (20159,490), (34747,475), (22107,477), (1254,512)] (by decide +kernel)
private theorem r50906 : OptReplay.Span certDb 50906 50907 :=
  OptReplay.advanceRup certDb 50906 [(973,209), (1029,161), (811,249), (50905,192), (910,225), (50882,217), (7431,352), (43670,240), (7427,344), (4696,305), (5769,177), (41271,512)] (by decide +kernel)
private theorem r50907 : OptReplay.Span certDb 50907 50908 :=
  OptReplay.advanceRup certDb 50907 [(41299,128), (50380,379), (23618,339), (24540,275), (48154,307), (7504,330), (674,283), (50478,91), (7333,94), (7336,102), (50260,7), (48310,22), (42993,83), (7269,66), (44644,43), (50842,39), (47679,10), (50902,58), (23551,115), (34476,75), (50109,395), (49479,119), (50900,247), (47181,150), (50893,458), (1264,244), (49959,143), (48998,215), (1252,212), (7425,254), (780,253), (50224,199), (50397,175), (7391,168), (50901,110), (1030,137), (40357,31), (23639,79), (44587,55), (7360,264), (33408,229), (35269,157), (50906,313), (7405,184), (6095,217), (1010,177), (7427,344), (41271,304), (36803,512)] (by decide +kernel)
private theorem r50908 : OptReplay.Span certDb 50908 50909 :=
  OptReplay.advanceRup certDb 50908 [(50478,91), (7333,94), (7336,102), (48310,22), (50907,190), (43577,247), (33090,159), (41279,254), (40516,30), (40509,220), (40537,119), (1055,127), (32935,512)] (by decide +kernel)
private theorem r50909 : OptReplay.Span certDb 50909 50910 :=
  OptReplay.advanceRup certDb 50909 [(50260,7), (48310,22), (1055,127), (32550,63), (35107,111), (39253,71), (6500,119), (32935,221), (1261,236), (39316,205), (1264,244), (33820,512)] (by decide +kernel)
private theorem r50910 : OptReplay.Span certDb 50910 50911 :=
  OptReplay.advanceRup certDb 50910 [(34982,71), (44270,111), (24308,55), (13987,74), (13959,58), (6448,512)] (by decide +kernel)
private theorem r50911 : OptReplay.Span certDb 50911 50912 :=
  OptReplay.advanceRup certDb 50911 [(1237,156), (43544,149), (50260,7), (1264,244), (837,181), (5701,189), (41289,54), (23493,111), (6859,71), (39401,512)] (by decide +kernel)
private theorem r50912 : OptReplay.Span certDb 50912 50913 :=
  OptReplay.advanceRup certDb 50912 [(46163,247), (890,159), (50260,7), (48310,22), (40418,175), (5949,151), (5948,167), (1240,164), (46185,79), (50909,31), (50910,63), (50911,118), (1089,55), (49479,74), (13959,58), (6448,512)] (by decide +kernel)
private theorem r50913 : OptReplay.Span certDb 50913 50914 :=
  OptReplay.advanceRup certDb 50913 [(1237,156), (50910,63), (5690,189), (1246,512)] (by decide +kernel)
private theorem r50914 : OptReplay.Span certDb 50914 50915 :=
  OptReplay.advanceRup certDb 50914 [(50260,7), (48310,22), (890,159), (46163,247), (888,199), (50912,191), (41280,150), (7389,166), (48998,215), (21805,175), (1252,212), (35462,119), (1264,244), (50913,30), (1148,79), (50909,512)] (by decide +kernel)
private theorem r50915 : OptReplay.Span certDb 50915 50916 :=
  OptReplay.advanceRup certDb 50915 [(1148,79), (50909,512)] (by decide +kernel)
private theorem r50916 : OptReplay.Span certDb 50916 50917 :=
  OptReplay.advanceRup certDb 50916 [(41279,254), (45001,215), (50397,175), (40516,191), (40390,512)] (by decide +kernel)
private theorem r50917 : OptReplay.Span certDb 50917 50918 :=
  OptReplay.advanceRup certDb 50917 [(41271,304), (36803,345), (43360,320), (7427,216), (48476,201), (17541,512)] (by decide +kernel)
private theorem r50918 : OptReplay.Span certDb 50918 50919 :=
  OptReplay.advanceRup certDb 50918 [(7405,184), (545,361), (50917,176), (1010,169), (44778,249), (14055,512)] (by decide +kernel)
private theorem r50919 : OptReplay.Span certDb 50919 50920 :=
  OptReplay.advanceRup certDb 50919 [(7405,184), (50918,265), (7360,136), (21598,193), (21714,217), (38612,177), (7409,320), (7427,344), (41271,304), (31210,512)] (by decide +kernel)
private theorem r50920 : OptReplay.Span certDb 50920 50921 :=
  OptReplay.advanceRup certDb 50920 [(543,361), (23959,201), (42502,225), (14073,320), (7431,352), (4721,512)] (by decide +kernel)
private theorem r50921 : OptReplay.Span certDb 50921 50922 :=
  OptReplay.advanceRup certDb 50921 [(41267,166), (50915,31), (50916,158), (33090,191), (978,143), (44934,215), (45869,199), (50919,312), (48300,305), (41271,176), (50920,137), (7360,264), (34474,321), (25701,352), (4924,345), (7409,192), (7427,216), (910,225), (939,201), (45952,512)] (by decide +kernel)
private theorem r50922 : OptReplay.Span certDb 50922 50923 :=
  OptReplay.advanceRup certDb 50922 [(48310,22), (49479,119), (50900,512)] (by decide +kernel)
private theorem r50923 : OptReplay.Span certDb 50923 50924 :=
  OptReplay.advanceRup certDb 50923 [(443,377), (48300,305), (50682,345), (50756,328), (7443,248), (41271,176), (50887,193), (656,337), (44779,145), (41290,512)] (by decide +kernel)
private theorem r50924 : OptReplay.Span certDb 50924 50925 :=
  OptReplay.advanceRup certDb 50924 [(41299,128), (50478,91), (42993,83), (7269,66), (44644,43), (7333,94), (50842,39), (50768,323), (50380,379), (50741,355), (23618,339), (48154,307), (7504,330), (674,283), (7336,102), (48310,22), (50779,299), (7305,46), (50914,231), (50908,296), (50921,246), (40725,215), (46165,111), (43577,191), (48823,143), (46162,158), (5326,255), (50922,74), (50767,459), (50923,313), (7405,184), (50918,265), (50895,145), (7360,136), (21598,193), (21714,217), (41290,336), (7427,344), (50648,512)] (by decide +kernel)
private theorem r50925 : OptReplay.Span certDb 50925 50926 :=
  OptReplay.advanceRup certDb 50925 [(915,215), (917,199), (41285,150), (6038,191), (918,159), (5368,175), (42978,62), (42895,78), (35462,119), (50119,512)] (by decide +kernel)
private theorem r50926 : OptReplay.Span certDb 50926 50927 :=
  OptReplay.advanceRup certDb 50926 [(48310,22), (1089,55), (49479,74), (6500,31), (6448,59), (50776,512)] (by decide +kernel)
private theorem r50927 : OptReplay.Span certDb 50927 50928 :=
  OptReplay.advanceRup certDb 50927 [(33820,204), (33783,512)] (by decide +kernel)
private theorem r50928 : OptReplay.Span certDb 50928 50929 :=
  OptReplay.advanceRup certDb 50928 [(1264,244), (50260,7), (23493,111), (6859,71), (6260,127), (1261,236), (32935,221), (50927,512)] (by decide +kernel)
private theorem r50929 : OptReplay.Span certDb 50929 50930 :=
  OptReplay.advanceRup certDb 50929 [(41271,304), (40457,353), (49845,224), (44657,451), (6020,169), (7502,448), (48706,428), (23331,385), (50812,393), (28038,509), (39024,493), (34479,489), (7434,512)] (by decide +kernel)
private theorem r50930 : OptReplay.Span certDb 50930 50931 :=
  OptReplay.advanceRup certDb 50930 [(7405,184), (661,337), (737,289), (4920,321), (7409,192), (50662,161), (21747,201), (882,233), (21745,153), (50929,176), (6015,225), (7431,352), (50873,272), (14073,360), (4450,512)] (by decide +kernel)
private theorem r50931 : OptReplay.Span certDb 50931 50932 :=
  OptReplay.advanceRup certDb 50931 [(737,289), (7405,184), (50930,345), (7427,216), (7480,320), (942,193), (805,249), (44873,361), (40731,169), (14055,512)] (by decide +kernel)
private theorem r50932 : OptReplay.Span certDb 50932 50933 :=
  OptReplay.advanceRup certDb 50932 [(661,337), (34562,321), (5283,273), (4925,345), (7409,192), (21890,281), (40332,512)] (by decide +kernel)
private theorem r50933 : OptReplay.Span certDb 50933 50934 :=
  OptReplay.advanceRup certDb 50933 [(7427,216), (7480,320), (942,193), (805,249), (44873,361), (40731,169), (14055,512)] (by decide +kernel)
private theorem r50934 : OptReplay.Span certDb 50934 50935 :=
  OptReplay.advanceRup certDb 50934 [(37446,305), (14073,224), (41271,176), (6015,512)] (by decide +kernel)
private theorem r50935 : OptReplay.Span certDb 50935 50936 :=
  OptReplay.advanceRup certDb 50935 [(50870,145), (42638,377), (37570,443), (737,289), (661,337), (738,265), (7360,136), (50932,313), (7405,184), (24052,329), (50933,344), (4920,321), (7409,192), (50662,161), (21747,201), (50934,360), (44062,304), (5315,273), (23895,353), (50873,224), (6020,169), (5521,249), (48706,428), (42714,504), (50931,461), (44657,451), (1248,458), (7502,448), (50814,421), (1239,418), (7380,416), (31440,483), (44742,481), (7518,512)] (by decide +kernel)
private theorem r50936 : OptReplay.Span certDb 50936 50937 :=
  OptReplay.advanceRup certDb 50936 [(1010,177), (6178,201), (6016,225), (41271,304), (40457,353), (7431,512)] (by decide +kernel)
private theorem r50937 : OptReplay.Span certDb 50937 50938 :=
  OptReplay.advanceRup certDb 50937 [(7431,352), (14073,360), (4697,345), (28580,336), (45765,512)] (by decide +kernel)
private theorem r50938 : OptReplay.Span certDb 50938 50939 :=
  OptReplay.advanceRup certDb 50938 [(6020,137), (6018,177), (7360,264), (41271,304), (25752,512)] (by decide +kernel)
private theorem r50939 : OptReplay.Span certDb 50939 50940 :=
  OptReplay.advanceRup certDb 50939 [(50935,297), (34915,321), (7391,168), (7409,192), (50936,185), (7405,312), (50938,225), (7431,352), (50937,200), (4697,345), (939,217), (7427,512)] (by decide +kernel)
private theorem r50940 : OptReplay.Span certDb 50940 50941 :=
  OptReplay.advanceRup certDb 50940 [(50478,91), (7333,94), (42993,83), (7269,66), (44644,43), (50842,39), (50768,323), (50741,355), (7336,102), (7504,330), (13938,266), (50926,119), (1264,244), (50779,299), (7305,46), (50260,7), (674,283), (48154,307), (50910,63), (23618,339), (50891,239), (50928,55), (47679,10), (50776,58), (34476,75), (13987,110), (49472,127), (33074,212), (780,253), (32935,221), (50927,237), (23639,79), (23551,115), (50380,379), (43352,35), (39795,27), (47557,157), (5684,165), (959,173), (1237,158), (1240,166), (918,223), (33090,191), (890,231), (978,143), (44934,215), (6161,175), (45869,199), (50924,256), (50939,512)] (by decide +kernel)
private theorem r50941 : OptReplay.Span certDb 50941 50942 :=
  OptReplay.advanceRup certDb 50941 [(50478,91), (42993,83), (7269,66), (44644,43), (47679,10), (7333,94), (50842,39), (50741,355), (50768,323), (7504,330), (13938,266), (7336,102), (50779,299), (7305,46), (50926,119), (48154,307), (23618,339), (50891,239), (50260,7), (674,283), (50910,63), (50928,55), (50776,58), (34476,75), (1264,244), (13987,110), (49472,127), (23639,79), (32935,221), (33074,212), (50927,237), (33408,229), (50940,205), (7413,196), (47550,189), (5687,165), (1246,190), (47710,254), (40516,512)] (by decide +kernel)
private theorem r50942 : OptReplay.Span certDb 50942 50943 :=
  OptReplay.advanceRup certDb 50942 [(50478,91), (7333,94), (42993,83), (7269,66), (44644,43), (50842,39), (50768,323), (50741,355), (7336,102), (7504,330), (13938,266), (50926,119), (1264,244), (50779,299), (48154,307), (23618,339), (50891,239), (674,283), (50260,7), (7305,46), (50910,63), (50928,55), (50941,70), (46559,111), (42663,127), (1147,79), (1261,236), (33472,191), (33074,212), (1246,188), (5643,512)] (by decide +kernel)
private theorem r50943 : OptReplay.Span certDb 50943 50944 :=
  OptReplay.advanceRup certDb 50943 [(50478,91), (42993,83), (7269,66), (44644,43), (7333,94), (50842,39), (50741,355), (50768,323), (50779,299), (13938,266), (48154,307), (23618,339), (50891,239), (7336,102), (7504,330), (50926,119), (50260,7), (48310,22), (1264,244), (50942,30), (1055,127), (32550,63), (35107,111), (39253,71), (32935,221), (50927,237), (1261,512)] (by decide +kernel)
private theorem r50944 : OptReplay.Span certDb 50944 50945 :=
  OptReplay.advanceRup certDb 50944 [(39588,31), (50910,512)] (by decide +kernel)
private theorem r50945 : OptReplay.Span certDb 50945 50946 :=
  OptReplay.advanceRup certDb 50945 [(50478,91), (42993,83), (7269,66), (44644,43), (7333,94), (50842,39), (50768,323), (50741,355), (7336,102), (50779,299), (7305,46), (48310,22), (50260,7), (7504,330), (13938,266), (674,283), (48154,307), (50944,63), (50926,119), (50943,246), (40725,215), (46165,111), (50922,74), (1252,212), (6448,59), (47975,126), (1052,31), (41829,55), (13959,512)] (by decide +kernel)
private theorem r50946 : OptReplay.Span certDb 50946 50947 :=
  OptReplay.advanceRup certDb 50946 [(50478,91), (7333,94), (42993,83), (7269,66), (44644,43), (50842,39), (50741,355), (7336,102), (50260,7), (48310,22), (50779,299), (7305,46), (50768,323), (7504,330), (13938,266), (674,283), (48154,307), (50944,63), (50945,86), (20164,31), (28791,55), (32012,74), (50776,58), (6448,512)] (by decide +kernel)
private theorem r50947 : OptReplay.Span certDb 50947 50948 :=
  OptReplay.advanceRup certDb 50947 [(28791,55), (32012,74), (13959,58), (6448,512)] (by decide +kernel)
private theorem r50948 : OptReplay.Span certDb 50948 50949 :=
  OptReplay.advanceRup certDb 50948 [(13987,70), (1261,236), (1147,79), (5643,189), (33472,191), (1246,512)] (by decide +kernel)
private theorem r50949 : OptReplay.Span certDb 50949 50950 :=
  OptReplay.advanceRup certDb 50949 [(34915,321), (7391,168), (7409,192), (50936,185), (50938,225), (7405,312), (7431,352), (50937,200), (4697,345), (939,217), (7427,512)] (by decide +kernel)
private theorem r50950 : OptReplay.Span certDb 50950 50951 :=
  OptReplay.advanceRup certDb 50950 [(42638,377), (50870,145), (50949,296), (737,289), (661,337), (738,265), (7360,136), (7460,392), (50932,313), (7405,184), (24052,329), (50933,344), (4920,321), (39996,369), (7409,192), (21890,281), (50662,161), (50936,169), (21747,201), (882,233), (48706,428), (50934,360), (34674,304), (5315,273), (23895,353), (50873,224), (5521,249), (42714,504), (50812,461), (1248,458), (34948,451), (50814,421), (7502,448), (1239,418), (7380,416), (31440,483), (44742,481), (7518,512)] (by decide +kernel)
private theorem r50951 : OptReplay.Span certDb 50951 50952 :=
  OptReplay.advanceRup certDb 50951 [(50478,91), (7333,94), (7336,102), (48310,22), (49479,119), (44644,43), (7305,46), (50260,7), (50944,63), (50947,87), (50900,247), (1264,244), (780,253), (50109,395), (43352,35), (39795,27), (42993,83), (47181,150), (50913,158), (1246,188), (49959,143), (48998,215), (918,223), (890,231), (6156,199), (6162,175), (5689,165), (5690,157), (5688,173), (50950,257), (41299,128), (50921,297), (50893,458), (7391,168), (1030,137), (7360,264), (50906,313), (7405,184), (1010,177), (6095,217), (41271,304), (7427,344), (36803,512)] (by decide +kernel)
private theorem r50952 : OptReplay.Span certDb 50952 50953 :=
  OptReplay.advanceRup certDb 50952 [(48310,22), (50260,7), (50944,63), (50947,87), (45690,223), (33090,159), (50914,231), (50916,512)] (by decide +kernel)
private theorem r50953 : OptReplay.Span certDb 50953 50954 :=
  OptReplay.advanceRup certDb 50953 [(7336,102), (50478,91), (7333,94), (48310,22), (42993,83), (7269,66), (44644,43), (7305,46), (50260,7), (50944,63), (50947,87), (47679,10), (13959,58), (23551,115), (34476,75), (49479,119), (50900,247), (50844,239), (1264,244), (50952,191), (47181,150), (1246,188), (48998,215), (1252,212), (50948,110), (5643,237), (23639,79), (50951,228), (33408,512)] (by decide +kernel)
private theorem r50954 : OptReplay.Span certDb 50954 50955 :=
  OptReplay.advanceRup certDb 50954 [(1081,119), (6260,127), (50260,7), (23493,111), (48310,22), (50928,246), (44934,215), (47975,213), (1252,512)] (by decide +kernel)
private theorem r50955 : OptReplay.Span certDb 50955 50956 :=
  OptReplay.advanceRup certDb 50955 [(1242,426), (36408,405), (27415,467), (1233,402), (1251,468), (7510,464), (47445,453), (31171,481), (7408,448), (7518,482), (1651,489), (25393,491), (7520,512)] (by decide +kernel)
private theorem r50956 : OptReplay.Span certDb 50956 50957 :=
  OptReplay.advanceRup certDb 50956 [(27344,498), (27317,426), (28486,483), (45649,410), (27415,467), (7518,480), (31259,444), (1251,468), (34989,489), (20257,491), (7520,512)] (by decide +kernel)
private theorem r50957 : OptReplay.Span certDb 50957 50958 :=
  OptReplay.advanceRup certDb 50957 [(22389,507), (7269,66), (44644,43), (7567,490), (7518,480), (21382,410), (41423,418), (28426,427), (48766,403), (1242,428), (1233,404), (7470,400), (50846,493), (41778,469), (7434,488), (7419,464), (2402,512)] (by decide +kernel)
private theorem r50958 : OptReplay.Span certDb 50958 50959 :=
  OptReplay.advanceRup certDb 50958 [(99,499), (25785,443), (1263,500), (1245,444), (33422,474), (41861,512)] (by decide +kernel)
private theorem r50959 : OptReplay.Span certDb 50959 50960 :=
  OptReplay.advanceRup certDb 50959 [(7269,66), (44644,43), (47679,10), (50109,395), (48762,389), (43689,252), (33782,204), (5398,181), (50957,482), (50958,491), (28552,467), (1260,492), (40576,411), (1251,468), (1236,412), (7476,408), (40349,420), (41982,433), (50451,437), (7400,512)] (by decide +kernel)
private theorem r50960 : OptReplay.Span certDb 50960 50961 :=
  OptReplay.advanceRup certDb 50960 [(7269,66), (44644,43), (50955,428), (50846,512)] (by decide +kernel)
private theorem r50961 : OptReplay.Span certDb 50961 50962 :=
  OptReplay.advanceRup certDb 50961 [(857,199), (858,175), (45880,247), (22389,507), (7269,66), (44644,43), (47679,10), (50109,395), (48762,389), (1246,188), (50878,157), (39520,197), (50877,149), (50879,257), (41299,128), (50881,273), (50886,345), (50888,297), (7370,144), (7427,216), (7391,168), (997,193), (974,209), (1044,137), (50895,185), (48511,201), (21816,241), (811,249), (1029,161), (7409,320), (7360,264), (7405,312), (35380,177), (7382,224), (7443,376), (36684,361), (3673,353), (28549,304), (23737,337), (444,281), (8617,233), (50956,451), (50959,212), (780,253), (7442,504), (50960,493), (1260,490), (7434,488), (50958,483), (27843,481), (7518,512)] (by decide +kernel)
private theorem r50962 : OptReplay.Span certDb 50962 50963 :=
  OptReplay.advanceRup certDb 50962 [(7336,102), (50478,91), (42993,83), (7269,66), (44644,43), (7305,46), (7333,94), (48310,22), (50260,7), (50944,63), (47679,10), (43352,35), (39795,27), (50947,87), (50953,54), (23493,111), (6859,71), (6260,127), (1081,119), (1185,79), (46577,158), (13987,74), (918,223), (890,231), (978,143), (23550,115), (6448,59), (50097,461), (50767,459), (50103,509), (50954,238), (45880,247), (5820,151), (5347,255), (1264,244), (32935,221), (50927,237), (50961,190), (36486,512)] (by decide +kernel)
private theorem r50963 : OptReplay.Span certDb 50963 50964 :=
  OptReplay.advanceRup certDb 50963 [(7269,66), (44644,43), (47679,10), (50109,395), (1264,244), (32935,221), (50927,237), (1261,238), (45017,188), (858,175), (42061,223), (857,199), (33742,231), (859,143), (36486,191), (50878,157), (50877,149), (50879,257), (41299,128), (50881,273), (50886,345), (50888,297), (7427,216), (7391,168), (6095,185), (50882,193), (1030,137), (7405,312), (7409,320), (7360,264), (29417,329), (50892,304), (23737,337), (45815,144), (50903,214), (45001,255), (45814,151), (50961,512)] (by decide +kernel)
private theorem r50964 : OptReplay.Span certDb 50964 50965 :=
  OptReplay.advanceRup certDb 50964 [(50536,107), (50531,347), (447,359), (26669,383), (26668,279), (32522,271), (50478,91), (50542,122), (42993,83), (39795,27), (50548,15), (50736,19), (7269,66), (44644,43), (47679,10), (43352,35), (50841,351), (26671,311), (7333,94), (50739,342), (50837,206), (3751,263), (3750,303), (3747,335), (3749,319), (19279,327), (50842,39), (50520,363), (50741,355), (50768,323), (50779,299), (7336,102), (7504,330), (7305,46), (48310,22), (50260,7), (42209,314), (50946,290), (31812,307), (25125,267), (3501,379), (19548,339), (23671,275), (45633,283), (50944,63), (50962,30), (1148,79), (1055,127), (50740,87), (35107,111), (39253,71), (6500,119), (13987,74), (23550,115), (6448,59), (50097,461), (50767,459), (50103,509), (50963,246), (40725,215), (47975,213), (1252,512)] (by decide +kernel)
private theorem r50965 : OptReplay.Span certDb 50965 50966 :=
  OptReplay.advanceRup certDb 50965 [(26669,383), (19279,327), (7319,70), (45746,7), (48293,127), (7345,378), (31788,39), (35766,267), (3501,291), (42395,262), (7296,294), (3765,512)] (by decide +kernel)
private theorem r50966 : OptReplay.Span certDb 50966 50967 :=
  OptReplay.advanceRup certDb 50966 [(7286,22), (40003,7), (42663,71), (1053,87), (16542,512)] (by decide +kernel)
private theorem r50967 : OptReplay.Span certDb 50967 50968 :=
  OptReplay.advanceRup certDb 50967 [(26668,279), (7286,22), (26669,383), (3764,263), (3763,295), (3745,351), (3750,343), (7333,94), (50966,127), (7345,378), (42192,39), (3501,291), (7296,512)] (by decide +kernel)
private theorem r50968 : OptReplay.Span certDb 50968 50969 :=
  OptReplay.advanceRup certDb 50968 [(26668,279), (7286,22), (50967,303), (19279,327), (50965,14), (7319,70), (46556,126), (38699,39), (48877,103), (19062,63), (50071,512)] (by decide +kernel)
private theorem r50969 : OptReplay.Span certDb 50969 50970 :=
  OptReplay.advanceRup certDb 50969 [(19279,327), (7305,46), (7319,70), (48146,15), (1051,111), (41960,23), (42014,39), (50066,119), (47562,512)] (by decide +kernel)
private theorem r50970 : OptReplay.Span certDb 50970 50971 :=
  OptReplay.advanceRup certDb 50970 [(26669,383), (7504,330), (42209,314), (50968,274), (47018,283), (38619,299), (3492,379), (26703,291), (7345,126), (50969,302), (3763,295), (3745,351), (7296,38), (7333,94), (41374,103), (1055,31), (50276,512)] (by decide +kernel)
private theorem r50971 : OptReplay.Span certDb 50971 50972 :=
  OptReplay.advanceRup certDb 50971 [(1252,212), (50224,199), (40510,191), (41285,150), (41596,237), (35889,239), (1261,512)] (by decide +kernel)
private theorem r50972 : OptReplay.Span certDb 50972 50973 :=
  OptReplay.advanceRup certDb 50972 [(1264,244), (48823,143), (50971,255), (7425,222), (40422,167), (32457,175), (41292,512)] (by decide +kernel)
private theorem r50973 : OptReplay.Span certDb 50973 50974 :=
  OptReplay.advanceRup certDb 50973 [(46159,247), (50972,214), (49928,175), (45814,151), (915,223), (49860,167), (41292,142), (859,239), (978,159), (46185,512)] (by decide +kernel)
private theorem r50974 : OptReplay.Span certDb 50974 50975 :=
  OptReplay.advanceRup certDb 50974 [(621,345), (692,273), (33575,329), (7427,216), (7370,144), (7416,200), (48511,512)] (by decide +kernel)
private theorem r50975 : OptReplay.Span certDb 50975 50976 :=
  OptReplay.advanceRup certDb 50975 [(50974,321), (7448,272), (544,361), (716,305), (7520,488), (21379,432), (35658,393), (7460,264), (31806,376), (3730,512)] (by decide +kernel)
private theorem r50976 : OptReplay.Span certDb 50976 50977 :=
  OptReplay.advanceRup certDb 50976 [(41271,176), (21379,432), (275,457), (280,401), (23589,480), (36331,417), (7508,328), (49398,489), (2634,473), (7478,288), (7520,360), (7426,216), (41597,369), (539,297), (22784,345), (50728,137), (35082,241), (14014,512)] (by decide +kernel)
private theorem r50977 : OptReplay.Span certDb 50977 50978 :=
  OptReplay.advanceRup certDb 50977 [(36555,377), (19541,353), (7449,512)] (by decide +kernel)
private theorem r50978 : OptReplay.Span certDb 50978 50979 :=
  OptReplay.advanceRup certDb 50978 [(41299,128), (27535,335), (7448,272), (50976,304), (45235,265), (39842,369), (726,281), (7460,392), (50977,361), (7520,488), (2421,473), (2434,385), (47658,457), (2457,417), (7426,216), (7508,328), (7478,288), (24055,297), (4931,345), (50727,176), (50728,137), (41920,185), (41297,160), (14047,192), (49179,512)] (by decide +kernel)
private theorem r50979 : OptReplay.Span certDb 50979 50980 :=
  OptReplay.advanceRup certDb 50979 [(41299,128), (27535,335), (46540,395), (7510,464), (50975,313), (7500,440), (50978,320), (47563,329), (7508,456), (275,433), (2948,401), (2947,417), (21379,304), (7470,272), (7478,288), (5249,512)] (by decide +kernel)
private theorem r50980 : OptReplay.Span certDb 50980 50981 :=
  OptReplay.advanceRup certDb 50980 [(25732,305), (21379,432), (38017,369), (50976,441), (275,457), (31103,473), (7404,184), (7508,328), (7426,216), (41920,344), (616,512)] (by decide +kernel)
private theorem r50981 : OptReplay.Span certDb 50981 50982 :=
  OptReplay.advanceRup certDb 50981 [(510,319), (25732,305), (41271,176), (50980,465), (7419,208), (808,249), (974,145), (6142,185), (48527,376), (41281,280), (3711,512)] (by decide +kernel)
private theorem r50982 : OptReplay.Span certDb 50982 50983 :=
  OptReplay.advanceRup certDb 50982 [(49275,255), (46540,395), (41299,128), (50979,336), (50981,273), (7470,400), (7370,144), (997,193), (974,209), (1044,137), (50895,185), (7419,464), (7359,392), (7404,440), (2978,417), (2846,473), (14047,512)] (by decide +kernel)
private theorem r50983 : OptReplay.Span certDb 50983 50984 :=
  OptReplay.advanceRup certDb 50983 [(7470,400), (7370,144), (974,209), (1044,137), (50895,185), (7419,464), (7359,392), (7404,440), (277,449), (121,497), (27696,385), (26546,481), (19371,512)] (by decide +kernel)
private theorem r50984 : OptReplay.Span certDb 50984 50985 :=
  OptReplay.advanceRup certDb 50984 [(277,449), (121,497), (26546,481), (19371,512)] (by decide +kernel)
private theorem r50985 : OptReplay.Span certDb 50985 50986 :=
  OptReplay.advanceRup certDb 50985 [(662,337), (35985,377), (4736,353), (5318,289), (7524,504), (44657,512)] (by decide +kernel)
private theorem r50986 : OptReplay.Span certDb 50986 50987 :=
  OptReplay.advanceRup certDb 50986 [(46540,395), (662,337), (24653,265), (7510,464), (7460,392), (50985,305), (41919,361), (21379,432), (7520,488), (35658,512)] (by decide +kernel)
private theorem r50987 : OptReplay.Span certDb 50987 50988 :=
  OptReplay.advanceRup certDb 50987 [(49928,175), (1243,172), (49275,255), (46540,395), (41267,230), (48978,189), (47110,159), (42307,199), (8898,196), (45483,238), (1237,156), (37568,165), (43544,149), (17629,237), (50236,141), (41289,180), (835,213), (8576,133), (50982,256), (34444,321), (50986,273), (7470,400), (7370,144), (50983,129), (13996,208), (7346,384), (972,177), (27380,393), (41271,304), (7460,264), (25752,512)] (by decide +kernel)
private theorem r50988 : OptReplay.Span certDb 50988 50989 :=
  OptReplay.advanceRup certDb 50988 [(49928,175), (44970,230), (44230,512)] (by decide +kernel)
private theorem r50989 : OptReplay.Span certDb 50989 50990 :=
  OptReplay.advanceRup certDb 50989 [(43516,149), (50326,512)] (by decide +kernel)
private theorem r50990 : OptReplay.Span certDb 50990 50991 :=
  OptReplay.advanceRup certDb 50990 [(50988,190), (38836,512)] (by decide +kernel)
private theorem r50991 : OptReplay.Span certDb 50991 50992 :=
  OptReplay.advanceRup certDb 50991 [(46540,395), (41299,256), (7346,384), (34444,321), (50986,273), (7470,400), (7370,144), (13996,208), (27380,393), (972,177), (7460,264), (41271,304), (25752,512)] (by decide +kernel)
private theorem r50992 : OptReplay.Span certDb 50992 50993 :=
  OptReplay.advanceRup certDb 50992 [(50986,273), (50983,512)] (by decide +kernel)
private theorem r50993 : OptReplay.Span certDb 50993 50994 :=
  OptReplay.advanceRup certDb 50993 [(36761,345), (36069,329), (25732,273), (7427,216), (7416,200), (7370,144), (48511,512)] (by decide +kernel)
private theorem r50994 : OptReplay.Span certDb 50994 50995 :=
  OptReplay.advanceRup certDb 50994 [(7470,400), (7370,144), (280,465), (974,209), (7419,512)] (by decide +kernel)
private theorem r50995 : OptReplay.Span certDb 50995 50996 :=
  OptReplay.advanceRup certDb 50995 [(49275,255), (27535,335), (46540,395), (1258,228), (831,165), (35259,205), (827,237), (33704,213), (5668,189), (32948,149), (5671,133), (778,253), (36976,156), (42107,141), (50991,128), (50992,257), (50979,336), (50993,305), (41271,176), (21379,432), (50994,272), (50980,465), (7419,208), (808,249), (6142,185), (849,241), (48527,376), (41590,137), (41979,265), (7360,512)] (by decide +kernel)
private theorem r50996 : OptReplay.Span certDb 50996 50997 :=
  OptReplay.advanceRup certDb 50996 [(808,249), (6142,185), (849,241), (48527,376), (7405,312), (41590,137), (3730,265), (7360,512)] (by decide +kernel)
private theorem r50997 : OptReplay.Span certDb 50997 50998 :=
  OptReplay.advanceRup certDb 50997 [(510,319), (27535,335), (41271,176), (21379,432), (50996,209), (7419,464), (275,457), (50976,441), (7508,328), (7500,312), (44602,376), (37913,337), (50975,512)] (by decide +kernel)
private theorem r50998 : OptReplay.Span certDb 50998 50999 :=
  OptReplay.advanceRup certDb 50998 [(510,319), (46540,395), (50986,257), (50997,304), (716,313), (31091,369), (726,281), (7500,440), (7405,184), (50977,361), (7520,488), (58,505), (7524,376), (30923,345), (7427,216), (41920,512)] (by decide +kernel)
private theorem r50999 : OptReplay.Span certDb 50999 51000 :=
  OptReplay.advanceRup certDb 50999 [(49217,199), (49928,175), (1243,172), (7345,126), (48139,119), (1264,244), (38794,87), (40003,7), (23639,111), (50973,207), (49275,255), (510,319), (27535,335), (50987,166), (50990,143), (7368,158), (50995,230), (49488,191), (1246,188), (5688,213), (33431,149), (873,237), (1004,181), (36033,156), (35014,133), (50991,128), (50998,273), (7370,144), (50994,433), (997,193), (1044,137), (50895,185), (21379,304), (7400,176), (7360,264), (7405,312), (49185,161), (25752,257), (48300,297), (41297,512)] (by decide +kernel)
private theorem r51000 : OptReplay.Span certDb 51000 51001 :=
  OptReplay.advanceRup certDb 51000 [(7345,126), (38794,87), (48139,119), (41374,103), (1152,63), (1151,71), (46259,78), (34824,47), (40003,7), (23639,111), (50973,207), (46560,15), (33554,31), (33552,55), (36429,221), (49928,175), (50443,151), (50989,238), (50999,222), (38780,512)] (by decide +kernel)
private theorem r51001 : OptReplay.Span certDb 51001 51002 :=
  OptReplay.advanceRup certDb 51001 [(7345,126), (38794,87), (48139,119), (41374,103), (1152,63), (1151,71), (46259,78), (34824,47), (40003,7), (23639,111), (50973,207), (49275,255), (33554,31), (33552,55), (1264,244), (51000,215), (1252,212), (41269,174), (7425,222), (38785,239), (38988,191), (1261,236), (41596,512)] (by decide +kernel)
private theorem r51002 : OptReplay.Span certDb 51002 51003 :=
  OptReplay.advanceRup certDb 51002 [(1033,137), (44821,225), (996,193), (7359,392), (7430,480), (7408,448), (2666,512)] (by decide +kernel)
private theorem r51003 : OptReplay.Span certDb 51003 51004 :=
  OptReplay.advanceRup certDb 51003 [(714,313), (48256,353), (7500,440), (7405,184), (7518,480), (312,449), (21603,193), (7408,512)] (by decide +kernel)
private theorem r51004 : OptReplay.Span certDb 51004 51005 :=
  OptReplay.advanceRup certDb 51004 [(7470,400), (51002,161), (7381,288), (51003,305), (41271,176), (21379,432), (40381,441), (123,497), (7500,312), (7438,240), (26706,377), (5769,193), (39041,249), (7443,512)] (by decide +kernel)
private theorem r51005 : OptReplay.Span certDb 51005 51006 :=
  OptReplay.advanceRup certDb 51005 [(40561,489), (312,441), (7520,360), (7500,312), (544,512)] (by decide +kernel)
private theorem r51006 : OptReplay.Span certDb 51006 51007 :=
  OptReplay.advanceRup certDb 51006 [(544,361), (4731,353), (5286,265), (7520,488), (7518,480), (7460,392), (35117,441), (49988,512)] (by decide +kernel)
private theorem r51007 : OptReplay.Span certDb 51007 51008 :=
  OptReplay.advanceRup certDb 51007 [(7500,440), (7405,184), (35117,489), (243,473), (7520,360), (7426,216), (546,265), (21714,137), (7360,512)] (by decide +kernel)
private theorem r51008 : OptReplay.Span certDb 51008 51009 :=
  OptReplay.advanceRup certDb 51008 [(51007,312), (544,361), (716,305), (51006,289), (7520,488), (21379,432), (7478,416), (40164,512)] (by decide +kernel)
private theorem r51009 : OptReplay.Span certDb 51009 51010 :=
  OptReplay.advanceRup certDb 51009 [(48823,143), (51004,272), (51008,449), (7408,192), (996,161), (970,209), (7381,288), (7420,336), (657,321), (5059,313), (43633,512)] (by decide +kernel)
private theorem r51010 : OptReplay.Span certDb 51010 51011 :=
  OptReplay.advanceRup certDb 51010 [(1261,236), (41269,174), (1252,212), (49275,255), (28486,483), (46540,395), (45354,197), (38988,191), (819,167), (48769,133), (44164,230), (32459,181), (44692,188), (41596,245), (46618,159), (33867,150), (5592,199), (1237,156), (44163,141), (5839,229), (51009,129), (41299,256), (7346,384), (50986,273), (7470,400), (26481,449), (27696,465), (27380,393), (7408,192), (7510,336), (7460,264), (26552,377), (25752,305), (742,289), (7524,504), (21379,432), (34520,480), (1690,512)] (by decide +kernel)
private theorem r51011 : OptReplay.Span certDb 51011 51012 :=
  OptReplay.advanceRup certDb 51011 [(46540,395), (41299,256), (7346,384), (50986,273), (7470,400), (26481,449), (27696,465), (27380,393), (370,409), (7408,192), (7510,336), (7460,264), (7376,152), (27442,281), (48576,512)] (by decide +kernel)
private theorem r51012 : OptReplay.Span certDb 51012 51013 :=
  OptReplay.advanceRup certDb 51012 [(996,161), (997,145), (970,209), (910,225), (7381,288), (7420,336), (7431,352), (48256,305), (4701,329), (41271,176), (7416,200), (6177,185), (41589,512)] (by decide +kernel)
private theorem r51013 : OptReplay.Span certDb 51013 51014 :=
  OptReplay.advanceRup certDb 51013 [(40561,489), (312,441), (7520,360), (7500,312), (434,377), (7443,248), (7524,504), (811,169), (1735,425), (7390,512)] (by decide +kernel)
private theorem r51014 : OptReplay.Span certDb 51014 51015 :=
  OptReplay.advanceRup certDb 51014 [(7443,248), (7524,504), (811,169), (812,153), (47470,137), (7390,424), (48706,336), (7376,408), (7360,264), (34723,465), (47647,457), (1751,393), (31374,512)] (by decide +kernel)
private theorem r51015 : OptReplay.Span certDb 51015 51016 :=
  OptReplay.advanceRup certDb 51015 [(48823,143), (1030,137), (973,209), (7360,264), (7420,336), (41979,512)] (by decide +kernel)
private theorem r51016 : OptReplay.Span certDb 51016 51017 :=
  OptReplay.advanceRup certDb 51016 [(25732,305), (41979,265), (40663,353), (41271,176), (7360,136), (7431,224), (42502,512)] (by decide +kernel)
private theorem r51017 : OptReplay.Span certDb 51017 51018 :=
  OptReplay.advanceRup certDb 51017 [(49275,255), (28486,483), (1242,426), (27415,467), (46540,395), (48823,143), (1252,212), (41269,174), (47012,149), (38784,239), (1261,236), (51010,223), (7368,158), (46618,231), (7414,198), (1258,228), (47501,167), (5835,173), (34351,133), (36811,197), (8898,188), (5839,157), (51011,128), (51012,193), (7408,448), (51013,401), (7470,272), (50986,257), (51008,190), (35704,151), (51014,376), (51015,169), (7390,424), (51016,337), (7510,464), (50975,313), (47692,441), (7500,512)] (by decide +kernel)
private theorem r51018 : OptReplay.Span certDb 51018 51019 :=
  OptReplay.advanceRup certDb 51018 [(26669,383), (7345,126), (48139,119), (38794,87), (40003,7), (690,275), (1254,474), (37351,403), (1242,426), (27415,467), (447,359), (26668,279), (32522,271), (27535,335), (510,319), (3764,263), (3761,311), (3763,295), (3745,351), (3750,343), (7459,286), (7296,38), (7333,94), (41374,103), (1152,63), (1151,71), (36429,221), (46259,78), (34824,47), (33554,31), (33552,55), (23639,111), (50276,282), (31768,298), (5148,331), (5231,315), (50973,207), (51001,246), (51017,214), (49928,175), (49050,158), (49021,199), (1243,172), (46618,231), (5618,191), (44242,166), (1258,228), (1246,188), (17255,512)] (by decide +kernel)
private theorem r51019 : OptReplay.Span certDb 51019 51020 :=
  OptReplay.advanceRup certDb 51019 [(43837,351), (38177,512)] (by decide +kernel)
private theorem r51020 : OptReplay.Span certDb 51020 51021 :=
  OptReplay.advanceRup certDb 51020 [(27738,15), (37786,95), (13956,512)] (by decide +kernel)
private theorem r51021 : OptReplay.Span certDb 51021 51022 :=
  OptReplay.advanceRup certDb 51021 [(19279,327), (48139,119), (447,359), (26669,383), (32522,271), (7457,262), (7296,38), (3766,287), (3751,343), (46259,78), (51019,310), (3752,335), (51020,111), (13979,62), (50119,95), (48162,15), (13956,512)] (by decide +kernel)
private theorem r51022 : OptReplay.Span certDb 51022 51023 :=
  OptReplay.advanceRup certDb 51022 [(40003,7), (447,359), (26669,383), (32799,315), (51021,294), (3765,263), (3753,335), (7459,286), (7324,78), (3746,351), (7333,94), (35024,63), (23639,111), (13979,512)] (by decide +kernel)
private theorem r51023 : OptReplay.Span certDb 51023 51024 :=
  OptReplay.advanceRup certDb 51023 [(1242,426), (27415,467), (1236,410), (50207,419), (26669,383), (26668,279), (50970,322), (3489,379), (42251,267), (44670,291), (38774,307), (690,275), (7345,126), (7286,22), (51018,303), (51022,330), (42209,314), (5136,299), (7305,46), (48146,15), (49952,39), (50768,262), (7296,294), (3765,512)] (by decide +kernel)
private theorem r51024 : OptReplay.Span certDb 51024 51025 :=
  OptReplay.advanceRup certDb 51024 [(51023,362), (3977,323), (476,275), (50968,512)] (by decide +kernel)
private theorem r51025 : OptReplay.Span certDb 51025 51026 :=
  OptReplay.advanceRup certDb 51025 [(26669,383), (51024,338), (649,323), (653,275), (48593,363), (32720,283), (32631,330), (23196,299), (414,379), (23803,291), (7345,126), (50969,302), (3763,295), (3745,351), (7296,38), (7333,94), (1055,31), (41374,103), (50276,512)] (by decide +kernel)
private theorem r51026 : OptReplay.Span certDb 51026 51027 :=
  OptReplay.advanceRup certDb 51026 [(51025,354), (569,323), (40283,363), (22544,275), (4011,267), (50968,338), (44237,512)] (by decide +kernel)
private theorem r51027 : OptReplay.Span certDb 51027 51028 :=
  OptReplay.advanceRup certDb 51027 [(50964,98), (1095,115), (1141,35), (38064,75), (50536,107), (50531,347), (38400,10), (48864,27), (41855,82), (6923,91), (1181,43), (42993,123), (28439,67), (45750,508), (38742,445), (48762,389), (16942,507), (28415,429), (1242,426), (27415,467), (35842,459), (1248,460), (44827,469), (38172,413), (38171,437), (1236,410), (48512,397), (7548,404), (44215,450), (50207,419), (7532,420), (37384,501), (27344,498), (28486,483), (35901,443), (48249,491), (45708,477), (31439,492), (1438,453), (36392,485), (51026,512)] (by decide +kernel)
private theorem r51028 : OptReplay.Span certDb 51028 51029 :=
  OptReplay.advanceRup certDb 51028 [(40692,395), (28552,467), (1260,492), (1251,468), (1873,389), (41935,412), (1882,512)] (by decide +kernel)
private theorem r51029 : OptReplay.Span certDb 51029 51030 :=
  OptReplay.advanceRup certDb 51029 [(1209,59), (1095,115), (1141,35), (24608,90), (41452,443), (1245,444), (41455,500), (6409,123), (49126,42), (1182,83), (1882,493), (33,509), (25337,469), (21322,459), (31642,483), (32136,512)] (by decide +kernel)
private theorem r51030 : OptReplay.Span certDb 51030 51031 :=
  OptReplay.advanceRup certDb 51030 [(26669,383), (32522,271), (572,291), (4011,267), (573,283), (412,379), (7278,14), (44237,339), (7345,126), (46560,95), (34743,111), (35075,31), (7291,286), (3760,319), (48252,326), (19279,302), (4218,343), (3763,295), (7328,86), (7296,38), (37475,512)] (by decide +kernel)
private theorem r51031 : OptReplay.Span certDb 51031 51032 :=
  OptReplay.advanceRup certDb 51031 [(3764,263), (3763,295), (3750,343), (7296,38), (7328,86), (38699,71), (36784,23), (13939,512)] (by decide +kernel)
private theorem r51032 : OptReplay.Span certDb 51032 51033 :=
  OptReplay.advanceRup certDb 51032 [(46560,95), (51031,303), (19279,327), (7319,70), (37347,111), (46556,126), (38699,39), (48252,318), (7296,294), (3759,512)] (by decide +kernel)
private theorem r51033 : OptReplay.Span certDb 51033 51034 :=
  OptReplay.advanceRup certDb 51033 [(26669,383), (51032,290), (3501,379), (45633,283), (7345,126), (34743,111), (35075,31), (7291,286), (3766,263), (13940,102), (48877,71), (42033,23), (7319,326), (13939,342), (19279,302), (4218,512)] (by decide +kernel)
private theorem r51034 : OptReplay.Span certDb 51034 51035 :=
  OptReplay.advanceRup certDb 51034 [(3763,295), (3750,343), (7296,38), (7328,86), (37475,512)] (by decide +kernel)
private theorem r51035 : OptReplay.Span certDb 51035 51036 :=
  OptReplay.advanceRup certDb 51035 [(48164,23), (42014,39), (47562,118), (50066,512)] (by decide +kernel)
private theorem r51036 : OptReplay.Span certDb 51036 51037 :=
  OptReplay.advanceRup certDb 51036 [(25251,111), (51035,512)] (by decide +kernel)
private theorem r51037 : OptReplay.Span certDb 51037 51038 :=
  OptReplay.advanceRup certDb 51037 [(26669,383), (32522,271), (51033,15), (7278,266), (25125,291), (50380,379), (7345,126), (51034,303), (19279,327), (7319,70), (51036,512)] (by decide +kernel)
private theorem r51038 : OptReplay.Span certDb 51038 51039 :=
  OptReplay.advanceRup certDb 51038 [(51030,355), (7504,330), (42209,314), (26669,383), (32522,271), (51037,338), (32720,283), (414,379), (41378,267), (23803,291), (7345,126), (7278,14), (34743,111), (35075,31), (46560,95), (7291,286), (3766,263), (3760,319), (23476,102), (48252,326), (48877,71), (42033,23), (19279,302), (4218,343), (32265,512)] (by decide +kernel)
private theorem r51039 : OptReplay.Span certDb 51039 51040 :=
  OptReplay.advanceRup certDb 51039 [(26669,383), (32522,271), (51030,355), (7504,330), (42209,314), (51038,274), (47018,283), (653,339), (488,267), (3492,379), (26703,291), (7278,14), (7345,126), (46560,95), (34743,111), (35075,31), (51034,303), (7291,286), (19279,327), (3760,319), (48252,512)] (by decide +kernel)
private theorem r51040 : OptReplay.Span certDb 51040 51041 :=
  OptReplay.advanceRup certDb 51040 [(32522,271), (42251,267), (7278,14), (26669,383), (3489,379), (7345,126), (34743,111), (35075,31), (48146,47), (31849,7), (44670,291), (569,355), (42209,314), (5148,283), (5136,299), (7291,286), (3766,263), (13940,102), (16540,38), (42033,23), (50068,512)] (by decide +kernel)
private theorem r51041 : OptReplay.Span certDb 51041 51042 :=
  OptReplay.advanceRup certDb 51041 [(3754,335), (3760,319), (7324,78), (7315,62), (6316,512)] (by decide +kernel)
private theorem r51042 : OptReplay.Span certDb 51042 51043 :=
  OptReplay.advanceRup certDb 51042 [(447,359), (26669,383), (32522,271), (51039,322), (649,339), (3489,379), (42251,267), (44670,291), (7345,126), (7278,14), (51034,303), (51040,331), (32799,315), (51041,287), (7459,262), (3751,343), (3765,295), (7328,86), (7296,38), (37475,512)] (by decide +kernel)
private theorem r51043 : OptReplay.Span certDb 51043 51044 :=
  OptReplay.advanceRup certDb 51043 [(51042,362), (3977,323), (476,275), (475,355), (38969,291), (48593,339), (51037,315), (7482,512)] (by decide +kernel)
private theorem r51044 : OptReplay.Span certDb 51044 51045 :=
  OptReplay.advanceRup certDb 51044 [(50531,347), (50536,107), (50964,98), (38064,75), (1141,35), (51027,18), (41850,11), (6409,123), (1182,83), (6949,67), (1209,59), (24608,90), (43046,27), (51043,512)] (by decide +kernel)
private theorem r51045 : OptReplay.Span certDb 51045 51046 :=
  OptReplay.advanceRup certDb 51045 [(476,275), (475,355), (43511,379), (477,267), (7286,22), (7336,102), (7345,126), (7278,14), (42033,512)] (by decide +kernel)
private theorem r51046 : OptReplay.Span certDb 51046 51047 :=
  OptReplay.advanceRup certDb 51046 [(44532,111), (47681,71), (13987,334), (7319,326), (505,512)] (by decide +kernel)
private theorem r51047 : OptReplay.Span certDb 51047 51048 :=
  OptReplay.advanceRup certDb 51047 [(447,359), (42192,39), (7296,294), (3753,335), (27738,111), (13987,512)] (by decide +kernel)
private theorem r51048 : OptReplay.Span certDb 51048 51049 :=
  OptReplay.advanceRup certDb 51048 [(3489,379), (42251,267), (569,355), (690,275), (7345,126), (7278,14), (7336,102), (7286,22), (42033,512)] (by decide +kernel)
private theorem r51049 : OptReplay.Span certDb 51049 51050 :=
  OptReplay.advanceRup certDb 51049 [(26668,279), (32522,271), (1052,31), (47681,71), (47092,55), (7319,326), (48340,319), (19279,302), (50776,267), (3763,295), (7278,14), (42033,23), (7286,274), (50068,39), (3492,379), (26703,291), (7296,512)] (by decide +kernel)
private theorem r51050 : OptReplay.Span certDb 51050 51051 :=
  OptReplay.advanceRup certDb 51050 [(32522,271), (26668,279), (26669,383), (447,359), (51048,323), (51045,363), (51030,355), (7336,102), (7504,330), (42209,314), (51049,127), (7345,378), (414,339), (35766,267), (45554,307), (34781,283), (3604,275), (50549,286), (7278,14), (7286,22), (3760,319), (1224,31), (6903,55), (13959,512)] (by decide +kernel)
private theorem r51051 : OptReplay.Span certDb 51051 51052 :=
  OptReplay.advanceRup certDb 51051 [(32522,271), (26668,279), (26669,383), (447,359), (51048,323), (51045,363), (7345,378), (35766,267), (24480,355), (3501,291), (33502,275), (7278,14), (7336,102), (7286,22), (48877,71), (51047,512)] (by decide +kernel)
private theorem r51052 : OptReplay.Span certDb 51052 51053 :=
  OptReplay.advanceRup certDb 51052 [(32522,271), (26668,279), (26669,383), (447,359), (51044,2), (48709,19), (39203,99), (21536,11), (51048,323), (51045,363), (48599,35), (37808,67), (50531,347), (7298,90), (43107,83), (50478,106), (51050,26), (6825,75), (7057,43), (51051,126), (51046,103), (7336,354), (572,291), (4011,267), (41978,299), (44237,339), (50969,302), (51034,512)] (by decide +kernel)
private theorem r51053 : OptReplay.Span certDb 51053 51054 :=
  OptReplay.advanceRup certDb 51053 [(51052,58), (1206,43), (32522,271), (26668,279), (26669,383), (447,359), (51044,2), (48709,19), (39203,99), (21536,11), (51048,323), (51045,363), (48599,35), (37808,67), (572,291), (4011,267), (41978,299), (44237,339), (50969,302), (3763,295), (3750,343), (51034,82), (34770,115), (31814,512)] (by decide +kernel)
private theorem r51054 : OptReplay.Span certDb 51054 51055 :=
  OptReplay.advanceRup certDb 51054 [(51052,58), (32522,271), (26668,279), (26669,383), (447,359), (51044,2), (48709,19), (39203,99), (21536,11), (51048,323), (51045,363), (37808,67), (50531,347), (51053,355), (7336,102), (7504,330), (51046,74), (47681,71), (34678,83), (7033,91), (7319,326), (19279,302), (4218,343), (4206,351), (7333,94), (48333,339), (1053,87), (7328,512)] (by decide +kernel)
private theorem r51055 : OptReplay.Span certDb 51055 51056 :=
  OptReplay.advanceRup certDb 51055 [(51044,2), (48709,19), (48599,35), (21536,11), (39203,99), (50531,347), (447,359), (26669,383), (26668,279), (32522,271), (51048,323), (51052,58), (1208,27), (51054,127), (7345,378), (51051,74), (414,339), (35766,267), (24480,355), (34781,283), (34678,83), (7033,91), (7278,14), (7336,102), (46560,95), (50549,286), (7333,350), (3746,512)] (by decide +kernel)
private theorem r51056 : OptReplay.Span certDb 51056 51057 :=
  OptReplay.advanceRup certDb 51056 [(51044,2), (51055,122), (44633,91), (35800,107), (50513,512)] (by decide +kernel)
private theorem r51057 : OptReplay.Span certDb 51057 51058 :=
  OptReplay.advanceRup certDb 51057 [(3766,263), (3746,351), (7267,6), (7333,94), (50260,512)] (by decide +kernel)
private theorem r51058 : OptReplay.Span certDb 51058 51059 :=
  OptReplay.advanceRup certDb 51058 [(7451,274), (50549,282), (476,363), (42094,512)] (by decide +kernel)
private theorem r51059 : OptReplay.Span certDb 51059 51060 :=
  OptReplay.advanceRup certDb 51059 [(26669,383), (447,359), (7459,262), (3764,303), (19279,327), (26668,279), (51058,338), (26709,275), (414,379), (50503,6), (49480,23), (45746,71), (7286,18), (7319,66), (43463,512)] (by decide +kernel)
private theorem r51060 : OptReplay.Span certDb 51060 51061 :=
  OptReplay.advanceRup certDb 51060 [(51056,259), (42993,83), (39795,27), (43000,91), (49159,99), (35076,107), (50513,3), (50531,347), (51057,287), (51059,322), (26669,383), (447,359), (7459,262), (3765,295), (3764,303), (26668,279), (23137,298), (26709,275), (414,379), (5021,267), (23196,282), (28490,315), (23802,291), (4387,363), (50503,6), (27225,39), (50260,95), (49480,23), (49955,118), (1135,31), (33556,47), (7296,34), (7333,350), (7286,18), (44557,111), (49005,43), (3744,319), (1209,59), (16606,512)] (by decide +kernel)
private theorem r51061 : OptReplay.Span certDb 51061 51062 :=
  OptReplay.advanceRup certDb 51061 [(51056,259), (3502,275), (43511,363), (33363,298), (3613,267), (426,315), (26669,383), (447,359), (50531,347), (43000,91), (35076,107), (50513,3), (51057,287), (7459,262), (3764,303), (19279,327), (3751,343), (42993,83), (49159,99), (32522,271), (25387,11), (1209,59), (43463,67), (41885,43), (7278,14), (45625,318), (46560,95), (3744,351), (7333,512)] (by decide +kernel)
private theorem r51062 : OptReplay.Span certDb 51062 51063 :=
  OptReplay.advanceRup certDb 51062 [(35076,107), (43000,91), (50513,3), (42993,83), (49159,99), (39795,27), (51056,259), (50531,347), (447,359), (26669,383), (26668,279), (51057,287), (7459,262), (3751,343), (3765,295), (51059,322), (51060,339), (50549,282), (7328,86), (20463,7), (50506,378), (43511,363), (3502,275), (33363,298), (51061,19), (7269,66), (28376,34), (7168,75), (47164,512)] (by decide +kernel)
private theorem r51063 : OptReplay.Span certDb 51063 51064 :=
  OptReplay.advanceRup certDb 51063 [(26668,279), (7269,66), (7286,22), (44644,43), (1175,87), (7328,342), (3751,263), (3750,303), (37884,512)] (by decide +kernel)
private theorem r51064 : OptReplay.Span certDb 51064 51065 :=
  OptReplay.advanceRup certDb 51064 [(42993,83), (43000,91), (49159,99), (39795,27), (51056,259), (35076,107), (50513,3), (447,359), (51062,103), (7336,354), (412,379), (50503,6), (50531,347), (22544,275), (36797,291), (32522,271), (22774,315), (29172,267), (51063,18), (25387,11), (1209,59), (43463,67), (7278,14), (46560,95), (25742,111), (25741,39), (7333,350), (50501,327), (13973,318), (3744,512)] (by decide +kernel)
private theorem r51065 : OptReplay.Span certDb 51065 51066 :=
  OptReplay.advanceRup certDb 51065 [(45746,71), (43000,91), (42993,83), (32522,271), (25387,11), (43463,67), (7319,326), (505,335), (31892,311), (19279,302), (4218,343), (4206,351), (31875,263), (7333,94), (35781,22), (45402,512)] (by decide +kernel)
private theorem r51066 : OptReplay.Span certDb 51066 51067 :=
  OptReplay.advanceRup certDb 51066 [(35076,107), (43000,91), (50513,3), (42993,83), (49159,99), (39795,27), (51056,259), (50531,347), (447,359), (26668,279), (51062,103), (7336,354), (36797,291), (22544,275), (412,379), (50503,6), (51064,338), (3994,299), (49373,283), (23137,323), (39236,331), (51065,19), (7269,66), (7286,22), (44644,43), (42192,39), (22088,47), (47679,10), (7305,302), (43352,35), (3763,295), (7296,512)] (by decide +kernel)
private theorem r51067 : OptReplay.Span certDb 51067 51068 :=
  OptReplay.advanceRup certDb 51067 [(447,359), (26668,279), (40848,95), (40003,23), (34721,103), (1059,31), (49954,118), (7333,350), (7286,18), (7336,354), (40779,47), (3745,303), (41885,43), (3994,299), (7305,512)] (by decide +kernel)
private theorem r51068 : OptReplay.Span certDb 51068 51069 :=
  OptReplay.advanceRup certDb 51068 [(23137,323), (50969,512)] (by decide +kernel)
private theorem r51069 : OptReplay.Span certDb 51069 51070 :=
  OptReplay.advanceRup certDb 51069 [(51056,259), (35076,107), (43000,91), (50513,3), (50531,347), (42993,83), (49159,99), (51066,126), (26709,275), (51067,7), (7267,262), (3751,343), (3764,303), (483,307), (447,359), (32522,271), (25387,11), (43463,67), (41885,43), (51068,298), (23196,282), (3994,355), (647,331), (49165,267), (7336,102), (7278,14), (47681,71), (47092,55), (42033,23), (13977,78), (7272,86), (48800,512)] (by decide +kernel)
private theorem r51070 : OptReplay.Span certDb 51070 51071 :=
  OptReplay.advanceRup certDb 51070 [(50531,347), (43000,91), (42993,83), (49159,99), (51066,126), (51056,259), (26709,275), (51067,7), (447,359), (7336,102), (26668,279), (51069,19), (7286,22), (42033,15), (24307,63), (414,379), (7452,282), (23618,267), (35076,107), (50513,3), (7269,66), (44644,43), (47679,10), (43352,35), (7267,262), (3765,295), (3766,287), (39795,27), (23802,291), (28490,315), (7296,38), (41374,95), (7333,350), (3742,335), (3744,319), (13956,74), (7315,58), (6448,512)] (by decide +kernel)
private theorem r51071 : OptReplay.Span certDb 51071 51072 :=
  OptReplay.advanceRup certDb 51071 [(35076,107), (43000,91), (50513,3), (51069,19), (42993,83), (7269,66), (44644,43), (47679,10), (43352,35), (51056,259), (26709,275), (26668,279), (7286,22), (50531,347), (49159,99), (51066,126), (51067,7), (7267,262), (3765,295), (3764,303), (447,359), (32522,271), (7336,102), (23618,267), (42033,15), (51070,299), (16541,38), (7305,46), (34845,512)] (by decide +kernel)
private theorem r51072 : OptReplay.Span certDb 51072 51073 :=
  OptReplay.advanceRup certDb 51072 [(51066,126), (35076,107), (43000,91), (50513,3), (42993,83), (49159,99), (51056,259), (50531,347), (26668,279), (26709,275), (51067,7), (7267,262), (3764,303), (3765,295), (51069,19), (7269,66), (7286,22), (44644,43), (47679,10), (43352,35), (51071,354), (36797,291), (3994,299), (7296,38), (7305,46), (49952,512)] (by decide +kernel)
private theorem r51073 : OptReplay.Span certDb 51073 51074 :=
  OptReplay.advanceRup certDb 51073 [(37475,87), (50068,22), (7328,342), (40003,7), (3751,263), (7267,512)] (by decide +kernel)
private theorem r51074 : OptReplay.Span certDb 51074 51075 :=
  OptReplay.advanceRup certDb 51074 [(50531,347), (22544,275), (36797,291), (51056,259), (42993,83), (35076,107), (43000,91), (50513,3), (51066,126), (51072,339), (51073,39), (26668,279), (7267,262), (3764,303), (3751,343), (3765,295), (19279,327), (7328,86), (7296,34), (38353,71), (38794,23), (36126,18), (7220,67), (16543,512)] (by decide +kernel)
private theorem r51075 : OptReplay.Span certDb 51075 51076 :=
  OptReplay.advanceRup certDb 51075 [(51072,339), (51066,126), (35076,107), (43000,91), (50513,3), (42993,83), (50531,347), (32522,271), (36797,291), (22544,275), (412,379), (29172,267), (51074,6), (31849,15), (51063,18), (7278,10), (25387,512)] (by decide +kernel)
private theorem r51076 : OptReplay.Span certDb 51076 51077 :=
  OptReplay.advanceRup certDb 51076 [(35076,107), (43000,91), (50513,3), (42993,83), (47164,74), (7168,67), (6448,59), (16543,274), (20046,512)] (by decide +kernel)
private theorem r51077 : OptReplay.Span certDb 51077 51078 :=
  OptReplay.advanceRup certDb 51077 [(51056,259), (50531,347), (447,359), (26668,279), (32522,271), (42993,83), (35076,107), (43000,91), (39795,27), (49159,99), (50513,3), (51066,126), (51072,339), (51073,39), (51075,355), (7336,102), (1052,31), (34721,7), (47681,71), (47092,55), (51057,287), (7291,282), (7267,262), (51058,322), (3764,303), (3751,343), (3765,295), (19279,327), (7328,86), (1053,95), (48800,79), (38794,23), (32419,14), (7333,350), (3742,335), (3744,319), (51076,35), (7296,290), (30318,363), (31812,307), (33406,267), (4043,331), (5242,275), (13977,42), (16576,10), (16543,66), (44209,512)] (by decide +kernel)
private theorem r51078 : OptReplay.Span certDb 51078 51079 :=
  OptReplay.advanceRup certDb 51078 [(7451,322), (25203,331), (7286,18), (16543,66), (13977,42), (7217,512)] (by decide +kernel)
private theorem r51079 : OptReplay.Span certDb 51079 51080 :=
  OptReplay.advanceRup certDb 51079 [(7305,42), (49098,11), (1214,35), (13942,512)] (by decide +kernel)
private theorem r51080 : OptReplay.Span certDb 51080 51081 :=
  OptReplay.advanceRup certDb 51080 [(31812,307), (4066,275), (51078,512)] (by decide +kernel)
private theorem r51081 : OptReplay.Span certDb 51081 51082 :=
  OptReplay.advanceRup certDb 51081 [(51056,259), (7267,262), (3764,303), (19279,327), (3765,295), (3751,343), (51077,123), (26668,279), (32522,271), (51073,39), (7328,86), (38353,71), (1056,47), (36157,55), (48800,79), (38794,23), (51079,298), (51080,291), (34770,115), (7296,34), (50455,512)] (by decide +kernel)
private theorem r51082 : OptReplay.Span certDb 51082 51083 :=
  OptReplay.advanceRup certDb 51082 [(3764,303), (1053,95), (1056,47), (37475,39), (48800,79), (36126,274), (7333,350), (7305,298), (24152,379), (42572,315), (38691,331), (3742,335), (7324,512)] (by decide +kernel)
private theorem r51083 : OptReplay.Span certDb 51083 51084 :=
  OptReplay.advanceRup certDb 51083 [(1181,43), (1182,19), (49150,99), (49114,11), (13944,66), (47679,106), (43515,512)] (by decide +kernel)
private theorem r51084 : OptReplay.Span certDb 51084 51085 :=
  OptReplay.advanceRup certDb 51084 [(51077,123), (51056,259), (50531,347), (26668,279), (7267,262), (3764,303), (3751,343), (19279,327), (51081,82), (1182,19), (43107,91), (1181,43), (1177,75), (51083,86), (1056,47), (37475,39), (36126,274), (7305,298), (476,363), (4066,291), (45040,322), (51082,512)] (by decide +kernel)
private theorem r51085 : OptReplay.Span certDb 51085 51086 :=
  OptReplay.advanceRup certDb 51085 [(21536,11), (39203,99), (1183,43), (1100,115), (34678,75), (34362,90), (43107,512)] (by decide +kernel)
private theorem r51086 : OptReplay.Span certDb 51086 51087 :=
  OptReplay.advanceRup certDb 51086 [(26668,279), (45694,322), (51034,303), (19279,327), (13944,86), (37475,39), (48800,79), (38794,23), (7296,294), (7286,274), (3753,335), (4044,331), (7324,512)] (by decide +kernel)
private theorem r51087 : OptReplay.Span certDb 51087 51088 :=
  OptReplay.advanceRup certDb 51087 [(447,359), (26668,279), (32522,271), (51086,290), (32652,267), (36797,355), (7278,14), (7336,102), (42033,23), (51046,322), (7286,274), (3487,379), (4066,299), (32405,512)] (by decide +kernel)
private theorem r51088 : OptReplay.Span certDb 51088 51089 :=
  OptReplay.advanceRup certDb 51088 [(447,359), (26668,279), (32522,271), (32652,267), (36797,355), (7278,14), (7336,102), (42033,23), (48146,47), (7286,274), (4066,299), (7305,302), (13942,294), (3763,512)] (by decide +kernel)
private theorem r51089 : OptReplay.Span certDb 51089 51090 :=
  OptReplay.advanceRup certDb 51089 [(50531,347), (51056,259), (51084,2), (37808,67), (48709,19), (39203,99), (21536,11), (48599,35), (32522,271), (26668,279), (26669,383), (447,359), (51077,123), (51045,363), (51085,83), (51087,74), (45694,322), (51034,303), (19279,327), (13944,86), (1053,95), (37475,39), (38794,23), (7296,294), (7286,274), (3759,319), (3765,263), (20046,58), (7459,286), (7033,91), (3746,351), (7333,512)] (by decide +kernel)
private theorem r51090 : OptReplay.Span certDb 51090 51091 :=
  OptReplay.advanceRup certDb 51090 [(51077,123), (51056,259), (50531,347), (447,359), (26669,383), (26668,279), (32522,271), (51084,2), (37808,67), (48709,19), (39203,99), (21536,11), (48599,35), (51045,363), (51085,83), (51087,74), (51089,290), (1189,43), (51088,512)] (by decide +kernel)
private theorem r51091 : OptReplay.Span certDb 51091 51092 :=
  OptReplay.advanceRup certDb 51091 [(51090,6), (1059,31), (49954,118), (40779,47), (34721,103), (40003,23), (40848,95), (31849,15), (50531,347), (447,359), (26668,279), (32522,271), (32652,267), (36797,355), (7278,10), (7336,98), (43352,35), (46099,19), (48746,58), (6923,91), (7286,274), (1206,43), (7333,350), (4066,299), (3745,303), (7305,512)] (by decide +kernel)
private theorem r51092 : OptReplay.Span certDb 51092 51093 :=
  OptReplay.advanceRup certDb 51092 [(50531,347), (447,359), (26669,383), (32522,271), (488,267), (22544,355), (7278,10), (7336,98), (43352,35), (6923,91), (7296,294), (7333,350), (3765,263), (3746,287), (7459,512)] (by decide +kernel)
private theorem r51093 : OptReplay.Span certDb 51093 51094 :=
  OptReplay.advanceRup certDb 51093 [(51077,123), (50531,347), (26668,279), (51090,6), (31849,15), (26813,87), (40848,95), (40003,23), (34721,103), (44438,111), (49954,118), (49400,78), (32498,62), (50068,39), (51091,291), (51092,275), (7286,18), (1182,83), (1209,59), (49126,42), (41463,35), (7217,67), (7328,342), (51034,303), (3749,319), (19279,327), (38534,512)] (by decide +kernel)
private theorem r51094 : OptReplay.Span certDb 51094 51095 :=
  OptReplay.advanceRup certDb 51094 [(26669,383), (48763,78), (36206,118), (50344,87), (32498,62), (7328,342), (3751,263), (3750,303), (3749,319), (13940,30), (19279,327), (7233,39), (13973,512)] (by decide +kernel)
private theorem r51095 : OptReplay.Span certDb 51095 51096 :=
  OptReplay.advanceRup certDb 51095 [(45694,322), (26669,383), (7345,378), (412,355), (26668,279), (32522,271), (7278,266), (28708,306), (3494,299), (23703,283), (51094,7), (7267,262), (18587,30), (3764,303), (3751,343), (3765,295), (19279,327), (7328,86), (13942,46), (7296,38), (16543,70), (38596,110), (6481,119), (38700,512)] (by decide +kernel)
private theorem r51096 : OptReplay.Span certDb 51096 51097 :=
  OptReplay.advanceRup certDb 51096 [(26668,279), (7267,262), (3764,303), (3751,343), (19279,327), (16543,512)] (by decide +kernel)
private theorem r51097 : OptReplay.Span certDb 51097 51098 :=
  OptReplay.advanceRup certDb 51097 [(26669,383), (7345,378), (412,355), (51095,14), (46556,71), (51096,6), (25741,39), (51094,282), (25742,111), (7296,294), (426,315), (50501,327), (3759,319), (13973,512)] (by decide +kernel)
private theorem r51098 : OptReplay.Span certDb 51098 51099 :=
  OptReplay.advanceRup certDb 51098 [(32522,271), (20463,87), (46573,55), (27225,39), (48763,78), (7328,342), (42150,62), (7296,294), (1106,111), (3749,319), (23438,327), (34756,512)] (by decide +kernel)
private theorem r51099 : OptReplay.Span certDb 51099 51100 :=
  OptReplay.advanceRup certDb 51099 [(26669,383), (7345,378), (43511,363), (51097,102), (51098,7), (7267,262), (51096,70), (3751,343), (46556,15), (44598,87), (7328,512)] (by decide +kernel)
private theorem r51100 : OptReplay.Span certDb 51100 51101 :=
  OptReplay.advanceRup certDb 51100 [(7267,262), (51096,70), (3751,343), (24611,87), (7328,512)] (by decide +kernel)
private theorem r51101 : OptReplay.Span certDb 51101 51102 :=
  OptReplay.advanceRup certDb 51101 [(26669,383), (7345,378), (45694,322), (3481,331), (412,355), (43511,363), (32522,271), (51099,94), (46560,15), (7278,266), (4052,315), (28708,306), (23703,283), (51100,6), (38304,39), (7296,294), (3753,335), (3763,303), (3759,319), (47639,119), (47632,110), (7324,78), (19279,327), (7315,62), (48801,512)] (by decide +kernel)
private theorem r51102 : OptReplay.Span certDb 51102 51103 :=
  OptReplay.advanceRup certDb 51102 [(42192,39), (7296,294), (3765,263), (3753,335), (7267,6), (7324,78), (49401,512)] (by decide +kernel)
private theorem r51103 : OptReplay.Span certDb 51103 51104 :=
  OptReplay.advanceRup certDb 51103 [(3481,331), (42341,282), (3502,512)] (by decide +kernel)
private theorem r51104 : OptReplay.Span certDb 51104 51105 :=
  OptReplay.advanceRup certDb 51104 [(51056,259), (51077,123), (26669,383), (51093,127), (7345,378), (50531,347), (45694,322), (51103,275), (3481,331), (7269,18), (25387,11), (48330,115), (1209,59), (49126,42), (41463,35), (7329,90), (1189,75), (50532,107), (43046,27), (51102,23), (51101,512)] (by decide +kernel)
private theorem r51105 : OptReplay.Span certDb 51105 51106 :=
  OptReplay.advanceRup certDb 51105 [(51056,259), (51077,123), (26669,383), (51093,127), (7345,378), (50531,347), (45694,322), (51103,275), (3481,331), (412,355), (43511,363), (447,359), (26668,279), (51104,2), (48709,19), (39203,99), (48599,35), (7286,22), (7336,102), (42192,39), (49480,7), (7296,294), (3765,263), (3753,335), (457,311), (3763,303), (3759,319), (32022,342), (7459,286), (19279,327), (47603,86), (3746,351), (37949,31), (35813,79), (35467,111), (7324,74), (1189,43), (1190,27), (16562,282), (33363,298), (426,315), (48497,62), (38429,58), (6971,95), (7033,91), (7333,512)] (by decide +kernel)
private theorem r51106 : OptReplay.Span certDb 51106 51107 :=
  OptReplay.advanceRup certDb 51106 [(51056,259), (51077,123), (26669,383), (51093,127), (7345,378), (50531,347), (45694,322), (51103,275), (3481,331), (26668,279), (51105,66), (37808,3), (45702,91), (7329,114), (48330,19), (1102,35), (23550,75), (7286,22), (51102,512)] (by decide +kernel)
private theorem r51107 : OptReplay.Span certDb 51107 51108 :=
  OptReplay.advanceRup certDb 51107 [(51077,123), (26669,383), (51093,127), (7345,378), (412,355), (43511,363), (51056,259), (50531,347), (447,359), (26668,279), (32522,271), (45694,322), (3481,331), (51103,275), (51106,82), (1182,19), (43107,91), (1181,43), (1177,75), (51085,3), (7286,22), (51102,34), (1141,99), (43352,11), (7270,26), (7336,102), (7219,67), (51057,287), (49480,7), (7459,262), (3764,303), (19279,327), (13944,86), (1170,71), (35813,79), (35467,111), (7324,334), (23819,351), (7333,94), (48306,282), (37117,63), (426,315), (13979,512)] (by decide +kernel)
private theorem r51108 : OptReplay.Span certDb 51108 51109 :=
  OptReplay.advanceRup certDb 51108 [(1177,75), (43107,91), (1141,99), (43352,11), (7336,102), (7278,14), (46560,95), (48877,71), (27738,111), (7333,350), (39873,512)] (by decide +kernel)
private theorem r51109 : OptReplay.Span certDb 51109 51110 :=
  OptReplay.advanceRup certDb 51109 [(7333,350), (3746,287), (3742,335), (7291,30), (13956,14), (1224,512)] (by decide +kernel)
private theorem r51110 : OptReplay.Span certDb 51110 51111 :=
  OptReplay.advanceRup certDb 51110 [(26669,383), (3746,287), (3745,303), (7291,30), (31823,512)] (by decide +kernel)
private theorem r51111 : OptReplay.Span certDb 51111 51112 :=
  OptReplay.advanceRup certDb 51111 [(447,359), (26669,383), (7459,262), (7291,30), (3764,303), (31823,512)] (by decide +kernel)
private theorem r51112 : OptReplay.Span certDb 51112 51113 :=
  OptReplay.advanceRup certDb 51112 [(51085,3), (1177,75), (1181,43), (43107,91), (51077,123), (26669,383), (51093,127), (7345,378), (51107,290), (23445,274), (3502,283), (4066,299), (3487,323), (51056,259), (33400,315), (32652,267), (412,355), (43511,363), (50531,347), (447,359), (26668,279), (32522,271), (51108,35), (7268,10), (41959,98), (40845,27), (51109,94), (51111,286), (3766,263), (51057,103), (7267,6), (13940,30), (1225,512)] (by decide +kernel)
private theorem r51113 : OptReplay.Span certDb 51113 51114 :=
  OptReplay.advanceRup certDb 51113 [(51085,3), (1181,43), (43107,91), (51077,123), (26669,383), (51093,127), (7345,378), (51107,290), (23445,274), (3502,283), (4066,299), (3487,323), (51056,259), (33400,315), (32652,267), (412,355), (43511,363), (447,359), (32522,271), (46560,15), (48310,103), (7278,10), (7336,98), (43352,35), (40845,27), (51110,351), (51111,286), (3766,263), (7267,6), (13940,30), (45746,71), (31823,302), (32550,63), (3763,295), (13969,512)] (by decide +kernel)
private theorem r51114 : OptReplay.Span certDb 51114 51115 :=
  OptReplay.advanceRup certDb 51114 [(1177,75), (1181,43), (43107,91), (51077,123), (26669,383), (51093,127), (7345,378), (51107,290), (3487,323), (32652,267), (50531,347), (447,359), (32522,271), (51112,23), (51113,95), (7333,350), (3746,287), (3742,335), (26332,327), (7319,70), (46556,15), (7278,10), (13956,26), (41959,98), (40845,512)] (by decide +kernel)
private theorem r51115 : OptReplay.Span certDb 51115 51116 :=
  OptReplay.advanceRup certDb 51115 [(51077,123), (1181,43), (51085,3), (51114,66), (28439,11), (49153,26), (7268,34), (7219,512)] (by decide +kernel)
private theorem r51116 : OptReplay.Span certDb 51116 51117 :=
  OptReplay.advanceRup certDb 51116 [(1208,59), (1190,75), (51093,127), (46556,71), (46560,95), (51115,83), (51077,123), (26669,383), (7345,378), (51107,290), (3487,323), (51056,259), (33400,315), (412,355), (43511,363), (50531,347), (447,359), (49126,19), (37271,106), (17080,2), (18505,99), (6829,67), (48599,35), (7319,326), (505,335), (48340,319), (19279,302), (4206,351), (32077,39), (16595,294), (3763,512)] (by decide +kernel)
private theorem r51117 : OptReplay.Span certDb 51117 51118 :=
  OptReplay.advanceRup certDb 51117 [(51093,127), (51107,290), (32652,267), (32522,271), (7278,14), (46556,71), (46560,95), (51115,83), (51077,123), (26669,383), (7345,378), (23445,274), (50531,347), (24119,330), (3487,323), (31812,307), (43511,363), (447,359), (1190,75), (51116,42), (1214,35), (7057,91), (49159,99), (7333,350), (3746,287), (3742,335), (7459,262), (13987,110), (3751,343), (3765,295), (38968,47), (47364,512)] (by decide +kernel)
private theorem r51118 : OptReplay.Span certDb 51118 51119 :=
  OptReplay.advanceRup certDb 51118 [(51117,27), (51093,127), (51107,290), (32652,267), (32522,271), (7278,14), (46556,71), (46560,95), (51115,83), (51077,123), (26669,383), (7345,378), (23445,274), (4066,299), (3487,323), (51056,259), (33400,315), (50531,347), (1206,59), (1189,75), (1214,35), (7280,90), (45702,67), (7319,326), (48340,319), (19279,302), (4218,343), (4206,351), (7315,62), (3763,295), (7328,86), (45066,31), (16595,38), (50344,7), (47544,47), (13942,512)] (by decide +kernel)
private theorem r51119 : OptReplay.Span certDb 51119 51120 :=
  OptReplay.advanceRup certDb 51119 [(51117,27), (51093,127), (51107,290), (32652,267), (32522,271), (7278,14), (46556,71), (46560,95), (51115,83), (51077,123), (26669,383), (7345,378), (23445,274), (3502,283), (3487,323), (412,355), (51056,259), (447,359), (37808,67), (39203,99), (7319,326), (7336,102), (19279,302), (4218,343), (4206,351), (23632,263), (7328,86), (50344,7), (37949,31), (16562,512)] (by decide +kernel)
private theorem r51120 : OptReplay.Span certDb 51120 51121 :=
  OptReplay.advanceRup certDb 51120 [(51115,83), (51077,123), (51118,43), (49126,19), (51119,3), (49118,99), (47679,106), (35073,512)] (by decide +kernel)
private theorem r51121 : OptReplay.Span certDb 51121 51122 :=
  OptReplay.advanceRup certDb 51121 [(51077,123), (51115,83), (51120,10), (38415,107), (43352,35), (46099,19), (21536,3), (49141,67), (7269,512)] (by decide +kernel)
private theorem r51122 : OptReplay.Span certDb 51122 51123 :=
  OptReplay.advanceRup certDb 51122 [(38415,107), (43352,35), (46099,19), (21536,3), (49141,67), (7269,512)] (by decide +kernel)
private theorem r51123 : OptReplay.Span certDb 51123 51124 :=
  OptReplay.advanceRup certDb 51123 [(51077,123), (51122,11), (26669,383), (51121,338), (414,379), (7345,126), (51056,259), (26709,275), (447,359), (26668,279), (32522,271), (7286,22), (7269,66), (40003,7), (45702,91), (7267,262), (49159,99), (7329,114), (3765,295), (51045,363), (1102,35), (19548,291), (7296,38), (49952,47), (13942,298), (23196,282), (3994,355), (49165,267), (7336,102), (7278,14), (42033,512)] (by decide +kernel)
private theorem r51124 : OptReplay.Span certDb 51124 51125 :=
  OptReplay.advanceRup certDb 51124 [(85,485), (32654,437), (87,397), (25396,429), (142,453), (38177,512)] (by decide +kernel)
private theorem r51125 : OptReplay.Span certDb 51125 51126 :=
  OptReplay.advanceRup certDb 51125 [(48330,115), (7329,90), (49126,42), (32116,107), (41455,500), (41452,443), (41463,35), (1189,75), (7217,67), (1209,59), (49158,418), (34957,451), (1245,444), (51028,490), (26520,98), (21322,459), (31642,483), (32136,512)] (by decide +kernel)
private theorem r51126 : OptReplay.Span certDb 51126 51127 :=
  OptReplay.advanceRup certDb 51126 [(48330,115), (7329,90), (49126,42), (32116,107), (1209,59), (41452,443), (1245,444), (37866,477), (41455,500), (51125,508), (19,485), (43508,461), (7568,512)] (by decide +kernel)
private theorem r51127 : OptReplay.Span certDb 51127 51128 :=
  OptReplay.advanceRup certDb 51127 [(7409,320), (34892,257), (48456,264), (21378,384), (48578,153), (7377,280), (27442,337), (46947,209), (7420,512)] (by decide +kernel)
private theorem r51128 : OptReplay.Span certDb 51128 51129 :=
  OptReplay.advanceRup certDb 51128 [(21378,384), (42608,425), (34717,512)] (by decide +kernel)
private theorem r51129 : OptReplay.Span certDb 51129 51130 :=
  OptReplay.advanceRup certDb 51129 [(51127,192), (996,161), (997,145), (910,225), (7381,288), (7369,400), (7430,480), (51128,256), (742,265), (26546,393), (7460,512)] (by decide +kernel)
private theorem r51130 : OptReplay.Span certDb 51130 51131 :=
  OptReplay.advanceRup certDb 51130 [(483,307), (414,379), (26546,393), (49296,504), (7460,264), (1688,441), (27843,489), (41813,329), (24790,345), (7500,312), (30442,512)] (by decide +kernel)
private theorem r51131 : OptReplay.Span certDb 51131 51132 :=
  OptReplay.advanceRup certDb 51131 [(34520,288), (7518,352), (35212,512)] (by decide +kernel)
private theorem r51132 : OptReplay.Span certDb 51132 51133 :=
  OptReplay.advanceRup certDb 51132 [(23618,267), (34892,321), (7409,192), (51131,480), (51130,401), (7470,272), (7369,144), (753,281), (48584,512)] (by decide +kernel)
private theorem r51133 : OptReplay.Span certDb 51133 51134 :=
  OptReplay.advanceRup certDb 51133 [(969,209), (5555,153), (7420,336), (7377,280), (3711,512)] (by decide +kernel)
private theorem r51134 : OptReplay.Span certDb 51134 51135 :=
  OptReplay.advanceRup certDb 51134 [(7524,376), (7442,248), (51133,193), (7409,320), (657,337), (692,313), (7420,208), (7500,440), (972,177), (807,169), (5518,225), (49026,512)] (by decide +kernel)
private theorem r51135 : OptReplay.Span certDb 51135 51136 :=
  OptReplay.advanceRup certDb 51135 [(7470,272), (7369,144), (51134,504), (35701,425), (61,481), (7390,168), (7518,352), (7430,224), (49059,209), (7420,336), (657,321), (40663,377), (7409,192), (7443,248), (5553,512)] (by decide +kernel)
private theorem r51136 : OptReplay.Span certDb 51136 51137 :=
  OptReplay.advanceRup certDb 51136 [(48330,115), (7329,90), (49126,42), (32116,107), (41455,500), (41452,443), (41463,35), (1189,75), (7217,67), (1209,59), (49158,418), (34957,451), (1245,444), (51028,490), (43046,27), (1236,410), (41424,466), (21868,507), (38363,395), (414,379), (7345,126), (51122,11), (23618,267), (7278,14), (7452,282), (23802,291), (7296,38), (6324,63), (34743,111), (50068,22), (6910,103), (48146,47), (49951,119), (35075,31), (34122,55), (37475,87), (46560,95), (44193,207), (38699,71), (42591,174), (49928,215), (1252,212), (22849,236), (32452,221), (1255,222), (38988,191), (1246,188), (46259,78), (47012,149), (48322,246), (38781,239), (40053,230), (46618,159), (1237,156), (44163,141), (5839,229), (33867,150), (5592,199), (819,167), (782,253), (873,173), (32459,181), (48822,143), (49275,255), (28490,315), (7315,318), (28504,322), (4387,363), (647,331), (45496,421), (37866,477), (48344,427), (483,307), (26709,275), (51124,493), (51126,452), (1953,397), (36061,405), (1952,437), (1405,509), (1902,485), (48943,388), (21322,459), (31642,483), (31519,403), (38418,429), (51129,129), (51132,257), (21378,384), (51135,400), (27380,393), (7460,264), (7359,136), (41813,329), (37541,489), (7508,456), (23194,433), (39209,473), (7400,176), (7426,216), (38542,153), (946,161), (42507,225), (7377,280), (41282,376), (7381,288), (36606,360), (27442,337), (25627,512)] (by decide +kernel)
private theorem r51137 : OptReplay.Span certDb 51137 51138 :=
  OptReplay.advanceRup certDb 51137 [(36692,453), (21,509), (27833,460), (31982,485), (7430,480), (51130,257), (21378,384), (51128,289), (26481,449), (27380,393), (7381,160), (7408,192), (7359,136), (47529,177), (49522,512)] (by decide +kernel)
private theorem r51138 : OptReplay.Span certDb 51138 51139 :=
  OptReplay.advanceRup certDb 51138 [(970,129), (938,217), (47385,201), (7426,472), (47443,512)] (by decide +kernel)
private theorem r51139 : OptReplay.Span certDb 51139 51140 :=
  OptReplay.advanceRup certDb 51139 [(31284,389), (51138,512)] (by decide +kernel)
private theorem r51140 : OptReplay.Span certDb 51140 51141 :=
  OptReplay.advanceRup certDb 51140 [(93,437), (21,509), (938,217), (7426,472), (51139,460), (32036,397), (51137,224), (6004,177), (5515,249), (7400,432), (7442,504), (39226,457), (1690,481), (50018,512)] (by decide +kernel)
private theorem r51141 : OptReplay.Span certDb 51141 51142 :=
  OptReplay.advanceRup certDb 51141 [(7409,320), (7408,448), (26481,385), (312,441), (21378,256), (7500,312), (34562,512)] (by decide +kernel)
private theorem r51142 : OptReplay.Span certDb 51142 51143 :=
  OptReplay.advanceRup certDb 51142 [(26481,385), (21378,256), (661,297), (26552,377), (49413,512)] (by decide +kernel)
private theorem r51143 : OptReplay.Span certDb 51143 51144 :=
  OptReplay.advanceRup certDb 51143 [(7500,312), (14116,488), (23002,512)] (by decide +kernel)
private theorem r51144 : OptReplay.Span certDb 51144 51145 :=
  OptReplay.advanceRup certDb 51144 [(658,321), (662,273), (661,297), (26552,377), (7524,504), (37660,497), (51143,440), (1741,393), (7460,264), (28485,512)] (by decide +kernel)
private theorem r51145 : OptReplay.Span certDb 51145 51146 :=
  OptReplay.advanceRup certDb 51145 [(7443,248), (7524,504), (19995,296), (41360,161), (736,289), (7381,512)] (by decide +kernel)
private theorem r51146 : OptReplay.Span certDb 51146 51147 :=
  OptReplay.advanceRup certDb 51146 [(4387,363), (28490,315), (21378,384), (27380,393), (7460,264), (51145,376), (441,297), (438,345), (34799,416), (7516,472), (34599,456), (41570,512)] (by decide +kernel)
private theorem r51147 : OptReplay.Span certDb 51147 51148 :=
  OptReplay.advanceRup certDb 51147 [(48330,115), (26520,98), (1189,75), (46584,483), (19967,459), (32136,512)] (by decide +kernel)
private theorem r51148 : OptReplay.Span certDb 51148 51149 :=
  OptReplay.advanceRup certDb 51148 [(36692,453), (28490,315), (28504,322), (4387,363), (483,307), (414,379), (51141,192), (51140,209), (7420,336), (51146,256), (51144,512)] (by decide +kernel)
private theorem r51149 : OptReplay.Span certDb 51149 51150 :=
  OptReplay.advanceRup certDb 51149 [(753,281), (48584,512)] (by decide +kernel)
private theorem r51150 : OptReplay.Span certDb 51150 51151 :=
  OptReplay.advanceRup certDb 51150 [(7377,152), (1040,137), (1021,177), (7360,264), (41271,304), (41813,329), (25732,337), (45235,320), (5249,289), (14017,216), (7420,208), (7381,160), (6083,512)] (by decide +kernel)
private theorem r51151 : OptReplay.Span certDb 51151 51152 :=
  OptReplay.advanceRup certDb 51151 [(414,379), (7345,126), (51122,11), (23618,267), (7278,14), (41463,35), (7452,282), (23802,291), (7296,38), (6324,63), (34743,111), (50068,22), (6910,103), (48146,47), (49951,119), (35075,31), (34122,55), (37475,87), (46560,95), (44193,207), (38699,71), (42591,174), (49928,215), (1252,212), (22849,236), (32452,221), (1255,222), (38988,191), (1246,188), (46259,78), (47012,149), (48322,246), (38781,239), (40053,230), (46618,159), (1237,156), (44163,141), (5839,229), (33867,150), (5592,199), (819,167), (782,253), (32459,181), (45354,197), (48822,143), (49275,255), (48330,115), (7329,90), (49126,42), (32116,107), (41455,500), (41452,443), (1189,75), (7217,67), (1209,59), (49158,418), (34957,451), (1245,444), (51028,490), (37866,477), (48344,427), (43046,27), (26709,275), (1236,410), (38363,395), (41424,466), (21868,507), (51136,468), (41778,405), (36692,453), (38364,493), (44714,475), (51147,403), (51148,401), (7470,272), (7369,144), (51149,257), (51150,280), (726,305), (41271,176), (972,209), (7420,336), (3711,377), (7443,248), (48858,512)] (by decide +kernel)
private theorem r51152 : OptReplay.Span certDb 51152 51153 :=
  OptReplay.advanceRup certDb 51152 [(326,405), (1905,485), (1882,493), (323,437), (1962,397), (51029,452), (40492,460), (3013,512)] (by decide +kernel)
private theorem r51153 : OptReplay.Span certDb 51153 51154 :=
  OptReplay.advanceRup certDb 51153 [(49126,42), (1189,75), (48330,115), (7329,90), (26520,98), (41455,500), (1209,59), (41452,443), (1245,444), (32116,107), (37866,477), (41463,35), (7217,67), (49158,418), (34957,451), (51028,490), (51152,413), (3994,355), (51151,512)] (by decide +kernel)
private theorem r51154 : OptReplay.Span certDb 51154 51155 :=
  OptReplay.advanceRup certDb 51154 [(23137,323), (13942,46), (7319,70), (48146,15), (51036,512)] (by decide +kernel)
private theorem r51155 : OptReplay.Span certDb 51155 51156 :=
  OptReplay.advanceRup certDb 51155 [(51077,123), (51123,18), (49126,42), (7217,67), (41463,35), (1209,59), (51122,11), (26669,383), (51121,338), (414,379), (7345,126), (51056,259), (50531,347), (447,359), (26668,279), (32522,271), (7267,262), (3764,303), (3766,287), (3751,343), (3765,295), (19279,327), (51154,298), (23196,282), (23802,291), (49165,267), (28490,315), (7296,38), (7278,14), (6324,63), (7315,318), (3758,311), (3744,351), (51153,512)] (by decide +kernel)
private theorem r51156 : OptReplay.Span certDb 51156 51157 :=
  OptReplay.advanceRup certDb 51156 [(51077,123), (51122,11), (26669,383), (51121,338), (414,379), (7345,126), (51056,259), (26709,275), (50531,347), (32522,271), (51123,18), (48330,115), (1209,59), (49126,42), (41463,35), (7217,67), (7329,90), (32116,107), (43046,27), (51155,6), (31849,15), (40848,95), (40003,23), (1059,31), (44438,111), (7278,266), (50068,39), (477,363), (23618,354), (4039,283), (31857,291), (32068,314), (7291,286), (7296,294), (4000,323), (3760,319), (23438,327), (48252,512)] (by decide +kernel)
private theorem r51157 : OptReplay.Span certDb 51157 51158 :=
  OptReplay.advanceRup certDb 51157 [(48293,71), (7278,266), (7319,322), (23137,298), (5021,512)] (by decide +kernel)
private theorem r51158 : OptReplay.Span certDb 51158 51159 :=
  OptReplay.advanceRup certDb 51158 [(51157,14), (42033,103), (48162,63), (7336,354), (50071,38), (3994,299), (38699,71), (23137,323), (7319,512)] (by decide +kernel)
private theorem r51159 : OptReplay.Span certDb 51159 51160 :=
  OptReplay.advanceRup certDb 51159 [(51077,123), (26669,383), (51121,338), (414,379), (7345,126), (51056,259), (26709,275), (447,359), (26668,279), (32522,271), (51122,11), (51156,2), (37808,67), (48709,19), (39203,99), (48599,35), (7286,22), (51045,363), (40003,7), (19548,291), (51158,326), (19279,302), (3763,295), (7296,38), (49952,47), (13942,298), (23196,282), (3994,355), (49165,267), (7336,102), (7278,14), (42033,512)] (by decide +kernel)
private theorem r51160 : OptReplay.Span certDb 51160 51161 :=
  OptReplay.advanceRup certDb 51160 [(34743,111), (48162,63), (13979,512)] (by decide +kernel)
private theorem r51161 : OptReplay.Span certDb 51161 51162 :=
  OptReplay.advanceRup certDb 51161 [(51056,259), (51159,82), (51085,3), (51077,123), (26669,383), (51121,338), (414,379), (7345,126), (26709,275), (26668,279), (1182,19), (7286,22), (40003,7), (7267,262), (3765,295), (3764,303), (1177,75), (1181,43), (43107,91), (1100,115), (50531,347), (32522,271), (51068,298), (23196,282), (23802,291), (49165,267), (28490,315), (28504,322), (4387,363), (51160,15), (7278,10), (38415,107), (43352,35), (45750,508), (40774,27), (48762,389), (34536,445), (28415,429), (1242,426), (27415,467), (35842,459), (1248,460), (44827,469), (38172,413), (38171,437), (1236,410), (7548,404), (48512,397), (44215,450), (50207,419), (45575,420), (27344,498), (28486,483), (35901,443), (48262,491), (45708,477), (31439,492), (1438,453), (36795,485), (51021,512)] (by decide +kernel)
private theorem r51162 : OptReplay.Span certDb 51162 51163 :=
  OptReplay.advanceRup certDb 51162 [(51077,123), (51159,82), (1181,43), (51161,66), (49153,26), (17000,34), (7219,512)] (by decide +kernel)
private theorem r51163 : OptReplay.Span certDb 51163 51164 :=
  OptReplay.advanceRup certDb 51163 [(42993,123), (1181,43), (49153,26), (17000,34), (7219,512)] (by decide +kernel)
private theorem r51164 : OptReplay.Span certDb 51164 51165 :=
  OptReplay.advanceRup certDb 51164 [(652,259), (5021,323), (7267,262), (7319,326), (3764,303), (19279,512)] (by decide +kernel)
private theorem r51165 : OptReplay.Span certDb 51165 51166 :=
  OptReplay.advanceRup certDb 51165 [(51085,3), (51163,67), (40003,7), (51164,299), (48139,119), (38794,87), (1177,75), (1181,43), (32522,271), (19279,327), (50969,322), (7305,46), (606,347), (645,331), (49255,39), (24876,102), (38693,283), (20166,79), (1052,31), (49156,350), (7324,334), (3742,512)] (by decide +kernel)
private theorem r51166 : OptReplay.Span certDb 51166 51167 :=
  OptReplay.advanceRup certDb 51166 [(51036,71), (43352,11), (32522,271), (7278,266), (1177,75), (38949,26), (1208,59), (1141,99), (51163,67), (51085,3), (43107,91), (1182,19), (51162,371), (447,359), (26668,279), (40003,7), (51164,299), (51165,302), (510,319), (3764,263), (3745,351), (7267,258), (47680,55), (48333,331), (649,323), (751,283), (41376,314), (31856,354), (4637,347), (4390,363), (42220,307), (7333,94), (13959,30), (1055,512)] (by decide +kernel)
private theorem r51167 : OptReplay.Span certDb 51167 51168 :=
  OptReplay.advanceRup certDb 51167 [(43352,11), (32522,271), (7278,266), (1141,99), (51163,67), (1177,75), (43107,91), (1182,19), (26668,279), (51036,71), (51166,23), (41949,111), (40008,95), (7286,274), (653,259), (24629,323), (535,363), (5038,299), (32170,347), (39873,351), (7333,512)] (by decide +kernel)
private theorem r51168 : OptReplay.Span certDb 51168 51169 :=
  OptReplay.advanceRup certDb 51168 [(447,359), (7319,326), (505,335), (19279,302), (4206,351), (13987,110), (7324,78), (7333,94), (6716,512)] (by decide +kernel)
private theorem r51169 : OptReplay.Span certDb 51169 51170 :=
  OptReplay.advanceRup certDb 51169 [(32522,271), (45746,7), (7271,46), (7267,262), (7140,79), (7324,334), (23819,351), (45401,95), (7333,512)] (by decide +kernel)
private theorem r51170 : OptReplay.Span certDb 51170 51171 :=
  OptReplay.advanceRup certDb 51170 [(1182,19), (3582,291), (43324,275), (7286,22), (3573,331), (3584,283), (3515,363), (423,299), (25298,347), (43352,11), (1177,75), (38949,26), (51163,67), (42993,123), (1181,43), (43107,91), (48306,87), (7333,94), (31823,31), (49156,78), (1109,111), (44795,63), (49136,512)] (by decide +kernel)
private theorem r51171 : OptReplay.Span certDb 51171 51172 :=
  OptReplay.advanceRup certDb 51171 [(43352,11), (1177,75), (38949,26), (1208,59), (1141,99), (51163,67), (51085,3), (42993,123), (43107,91), (1182,19), (447,359), (26669,383), (26668,279), (32522,271), (7278,266), (51167,127), (7345,378), (25298,347), (424,259), (3515,363), (3582,291), (3584,283), (3573,331), (43324,275), (7286,22), (42192,39), (51169,71), (51168,322), (3574,315), (3537,355), (7336,102), (51057,287), (49480,7), (7459,262), (7271,46), (3764,303), (19279,327), (51170,350), (3742,335), (3744,319), (7324,78), (7315,62), (34756,512)] (by decide +kernel)
private theorem r51172 : OptReplay.Span certDb 51172 51173 :=
  OptReplay.advanceRup certDb 51172 [(649,259), (5021,299), (7267,262), (7305,302), (3764,512)] (by decide +kernel)
private theorem r51173 : OptReplay.Span certDb 51173 51174 :=
  OptReplay.advanceRup certDb 51173 [(24538,7), (46560,95), (37900,47), (51172,323), (1224,31), (447,359), (26669,383), (7267,262), (3764,303), (3766,287), (19279,327), (7305,298), (7319,70), (23106,283), (423,379), (48877,103), (16545,512)] (by decide +kernel)
private theorem r51174 : OptReplay.Span certDb 51174 51175 :=
  OptReplay.advanceRup certDb 51174 [(46560,95), (37900,47), (27738,111), (26669,383), (26668,279), (51173,258), (424,379), (652,299), (751,283), (41376,314), (7345,126), (7305,302), (48228,354), (4637,347), (3745,351), (7333,512)] (by decide +kernel)
private theorem r51175 : OptReplay.Span certDb 51175 51176 :=
  OptReplay.advanceRup certDb 51175 [(51174,267), (46560,95), (37900,47), (1224,31), (26669,383), (649,323), (653,275), (424,379), (652,299), (7463,362), (7345,126), (7305,302), (48258,355), (42033,103), (48272,283), (50276,512)] (by decide +kernel)
private theorem r51176 : OptReplay.Span certDb 51176 51177 :=
  OptReplay.advanceRup certDb 51176 [(46560,95), (26669,383), (24538,7), (37900,47), (51174,267), (51175,259), (7267,262), (3764,303), (19279,327), (7305,298), (31046,323), (423,379), (7319,70), (7345,126), (38699,39), (48877,103), (48162,63), (50071,512)] (by decide +kernel)
private theorem r51177 : OptReplay.Span certDb 51177 51178 :=
  OptReplay.advanceRup certDb 51177 [(24629,323), (653,259), (447,359), (26669,383), (19279,327), (7305,298), (7319,70), (647,331), (28490,315), (423,379), (5036,283), (45746,7), (46556,126), (48877,103), (41954,111), (51041,287), (35075,31), (16545,512)] (by decide +kernel)
private theorem r51178 : OptReplay.Span certDb 51178 51179 :=
  OptReplay.advanceRup certDb 51178 [(46560,95), (26669,383), (3764,263), (3745,351), (7267,6), (7333,346), (31849,127), (25298,379), (7345,512)] (by decide +kernel)
private theorem r51179 : OptReplay.Span certDb 51179 51180 :=
  OptReplay.advanceRup certDb 51179 [(43352,11), (1177,75), (38949,26), (1208,59), (1141,99), (51163,67), (51085,3), (42993,123), (1181,43), (43107,91), (1182,19), (1100,115), (51162,371), (26668,279), (51171,14), (51176,23), (7286,274), (653,259), (24629,323), (51178,303), (19279,327), (7319,70), (46556,126), (48146,47), (50969,298), (51177,266), (5038,512)] (by decide +kernel)
private theorem r51180 : OptReplay.Span certDb 51180 51181 :=
  OptReplay.advanceRup certDb 51180 [(31849,7), (13944,86), (38353,71), (38794,23), (7319,322), (7286,274), (45399,512)] (by decide +kernel)
private theorem r51181 : OptReplay.Span certDb 51181 51182 :=
  OptReplay.advanceRup certDb 51181 [(46560,95), (51179,339), (43352,11), (1177,75), (38949,26), (1208,59), (1141,99), (51163,67), (42993,123), (1181,43), (43107,91), (1182,19), (447,359), (26669,383), (26668,279), (19279,327), (7305,298), (733,291), (51180,127), (7345,378), (46556,71), (3553,355), (39788,275), (24283,347), (7336,102), (7286,22), (7333,350), (6910,39), (3744,319), (13973,512)] (by decide +kernel)
private theorem r51182 : OptReplay.Span certDb 51182 51183 :=
  OptReplay.advanceRup certDb 51182 [(46560,95), (447,359), (26669,383), (26668,279), (27535,335), (3764,263), (3745,351), (7267,6), (7333,346), (24538,23), (23039,363), (7286,274), (27698,512)] (by decide +kernel)
private theorem r51183 : OptReplay.Span certDb 51183 51184 :=
  OptReplay.advanceRup certDb 51183 [(46560,95), (43352,11), (1177,75), (38949,26), (1208,59), (1141,99), (51163,67), (51085,3), (42993,123), (43107,91), (1182,19), (26669,383), (26668,279), (51182,303), (19279,327), (51181,46), (48146,127), (37900,23), (1216,39), (38397,79), (7345,378), (46556,71), (7286,274), (48763,7), (7319,322), (3560,347), (7267,262), (47545,318), (7333,350), (43837,310), (3758,512)] (by decide +kernel)
private theorem r51184 : OptReplay.Span certDb 51184 51185 :=
  OptReplay.advanceRup certDb 51184 [(427,379), (50205,512)] (by decide +kernel)
private theorem r51185 : OptReplay.Span certDb 51185 51186 :=
  OptReplay.advanceRup certDb 51185 [(51179,339), (1141,99), (51085,3), (42993,123), (1181,43), (43107,91), (1182,19), (26669,383), (26668,279), (46560,95), (51183,258), (751,283), (24540,275), (7286,22), (27738,111), (37900,47), (51184,299), (7305,302), (3745,351), (7333,346), (3570,379), (7345,126), (29172,355), (48228,512)] (by decide +kernel)
private theorem r51186 : OptReplay.Span certDb 51186 51187 :=
  OptReplay.advanceRup certDb 51186 [(24540,275), (7345,126), (29148,323), (29172,355), (31856,512)] (by decide +kernel)
private theorem r51187 : OptReplay.Span certDb 51187 51188 :=
  OptReplay.advanceRup certDb 51187 [(51184,299), (24540,275), (447,359), (26669,383), (7305,302), (27535,335), (510,319), (3745,351), (51186,378), (3570,347), (3594,331), (24480,355), (40836,315), (7333,94), (7324,78), (7336,102), (7315,62), (39303,119), (50119,512)] (by decide +kernel)
private theorem r51188 : OptReplay.Span certDb 51188 51189 :=
  OptReplay.advanceRup certDb 51188 [(24540,275), (27535,335), (510,319), (51186,378), (3570,347), (3594,331), (40836,315), (7324,78), (7315,62), (44795,512)] (by decide +kernel)
private theorem r51189 : OptReplay.Span certDb 51189 51190 :=
  OptReplay.advanceRup certDb 51189 [(23498,335), (38398,79), (7324,512)] (by decide +kernel)
private theorem r51190 : OptReplay.Span certDb 51190 51191 :=
  OptReplay.advanceRup certDb 51190 [(19279,327), (26668,279), (24540,275), (7286,22), (51184,299), (751,283), (447,359), (26669,383), (32522,271), (50380,322), (3570,347), (3530,363), (3594,331), (24480,355), (37735,306), (40836,315), (7336,102), (49480,7), (51189,318), (3744,351), (7333,94), (31823,31), (45401,71), (13952,78), (48306,87), (1109,111), (44795,63), (48603,512)] (by decide +kernel)
private theorem r51191 : OptReplay.Span certDb 51191 51192 :=
  OptReplay.advanceRup certDb 51191 [(447,359), (26669,383), (26668,279), (24540,275), (51184,299), (7286,22), (51187,46), (51188,303), (51190,379), (7345,126), (29148,323), (50969,512)] (by decide +kernel)
private theorem r51192 : OptReplay.Span certDb 51192 51193 :=
  OptReplay.advanceRup certDb 51192 [(7512,346), (7345,126), (23566,323), (51036,71), (7319,512)] (by decide +kernel)
private theorem r51193 : OptReplay.Span certDb 51193 51194 :=
  OptReplay.advanceRup certDb 51193 [(7451,274), (7319,70), (3555,355), (45746,7), (7336,102), (13944,86), (44598,512)] (by decide +kernel)
private theorem r51194 : OptReplay.Span certDb 51194 51195 :=
  OptReplay.advanceRup certDb 51194 [(45746,7), (13944,86), (1170,23), (44598,103), (7286,274), (7336,354), (3555,512)] (by decide +kernel)
private theorem r51195 : OptReplay.Span certDb 51195 51196 :=
  OptReplay.advanceRup certDb 51195 [(13944,86), (32419,94), (37117,63), (6711,111), (38429,318), (47607,512)] (by decide +kernel)
private theorem r51196 : OptReplay.Span certDb 51196 51197 :=
  OptReplay.advanceRup certDb 51196 [(48311,54), (46573,512)] (by decide +kernel)
private theorem r51197 : OptReplay.Span certDb 51197 51198 :=
  OptReplay.advanceRup certDb 51197 [(1182,19), (51163,67), (1141,99), (51194,71), (51193,322), (28708,306), (43352,11), (1177,75), (38949,26), (1208,59), (42993,123), (1181,43), (535,363), (39788,46), (3560,347), (3555,355), (23805,291), (46317,315), (7336,102), (34845,39), (51195,6), (50260,95), (51196,512)] (by decide +kernel)
private theorem r51198 : OptReplay.Span certDb 51198 51199 :=
  OptReplay.advanceRup certDb 51198 [(35467,111), (26669,383), (32522,271), (7315,318), (13979,362), (3744,351), (527,331), (31771,283), (48306,512)] (by decide +kernel)
private theorem r51199 : OptReplay.Span certDb 51199 51200 :=
  OptReplay.advanceRup certDb 51199 [(19279,327), (26668,279), (32522,271), (49480,7), (13944,86), (37949,31), (35813,79), (24880,63), (51198,314), (3586,331), (426,283), (13952,350), (7324,334), (3742,512)] (by decide +kernel)
private theorem r51200 : OptReplay.Span certDb 51200 51201 :=
  OptReplay.advanceRup certDb 51200 [(51162,371), (1182,19), (43107,91), (1181,43), (1177,75), (42993,123), (51163,67), (1141,99), (43352,11), (38949,26), (1208,59), (51179,339), (51185,15), (51191,259), (447,359), (26669,383), (26668,279), (19279,327), (51192,378), (51193,322), (28708,306), (51194,71), (51197,275), (7286,22), (51199,103), (7336,354), (29321,291), (22839,315), (23638,299), (23704,347), (49418,363), (7305,46), (49952,39), (22088,7), (51195,512)] (by decide +kernel)
private theorem r51201 : OptReplay.Span certDb 51201 51202 :=
  OptReplay.advanceRup certDb 51201 [(3764,263), (7267,6), (3745,351), (27535,335), (17189,286), (510,319), (447,359), (26668,279), (7451,322), (7286,22), (49480,103), (42552,94), (1225,31), (49401,79), (7336,354), (50277,291), (7324,330), (47655,512)] (by decide +kernel)
private theorem r51202 : OptReplay.Span certDb 51202 51203 :=
  OptReplay.advanceRup certDb 51202 [(3745,351), (27535,335), (17189,286), (447,359), (51201,274), (3568,347), (3555,355), (51057,103), (7336,512)] (by decide +kernel)
private theorem r51203 : OptReplay.Span certDb 51203 51204 :=
  OptReplay.advanceRup certDb 51203 [(51179,339), (43352,11), (1177,75), (38949,26), (1208,59), (1141,99), (51163,67), (51085,3), (42993,123), (1181,43), (43107,91), (1182,19), (51162,371), (447,359), (26669,383), (51185,15), (51191,259), (51200,302), (27535,335), (3764,263), (7267,6), (45746,71), (51202,379), (7512,346), (7345,126), (23566,323), (23039,363), (44438,111), (13987,512)] (by decide +kernel)
private theorem r51204 : OptReplay.Span certDb 51204 51205 :=
  OptReplay.advanceRup certDb 51204 [(4866,331), (49315,315), (51041,512)] (by decide +kernel)
private theorem r51205 : OptReplay.Span certDb 51205 51206 :=
  OptReplay.advanceRup certDb 51205 [(447,359), (26668,279), (31849,7), (7267,258), (51204,275), (7286,22), (42033,103), (48162,63), (7463,362), (7336,354), (7315,314), (29403,306), (22839,512)] (by decide +kernel)
private theorem r51206 : OptReplay.Span certDb 51206 51207 :=
  OptReplay.advanceRup certDb 51206 [(7345,378), (3569,275), (35839,102), (3558,331), (7286,22), (6883,79), (7324,512)] (by decide +kernel)
private theorem r51207 : OptReplay.Span certDb 51207 51208 :=
  OptReplay.advanceRup certDb 51207 [(46560,95), (26669,383), (26668,279), (27535,335), (510,319), (3764,263), (3745,351), (17189,286), (7333,346), (51205,127), (7345,378), (43398,283), (24281,315), (7315,62), (45066,31), (51206,259), (7267,6), (41786,307), (25129,55), (13959,512)] (by decide +kernel)
private theorem r51208 : OptReplay.Span certDb 51208 51209 :=
  OptReplay.advanceRup certDb 51208 [(45746,7), (38791,87), (13944,512)] (by decide +kernel)
private theorem r51209 : OptReplay.Span certDb 51209 51210 :=
  OptReplay.advanceRup certDb 51209 [(51162,371), (1182,19), (43107,91), (1177,75), (42993,123), (51085,3), (1141,99), (43352,11), (38949,26), (1208,59), (51179,339), (51203,267), (32522,271), (7278,14), (51207,303), (19279,327), (46560,95), (51163,67), (1181,43), (447,359), (26668,279), (7319,322), (23496,363), (49317,307), (7463,274), (29086,355), (39788,46), (3560,347), (7336,102), (7481,290), (37900,23), (38968,111), (7333,350), (37778,55), (51196,7), (24401,283), (7272,86), (46591,31), (3744,319), (13959,512)] (by decide +kernel)
private theorem r51210 : OptReplay.Span certDb 51210 51211 :=
  OptReplay.advanceRup certDb 51210 [(51162,371), (1182,19), (43107,91), (1177,75), (42993,123), (51085,3), (1141,99), (43352,11), (38949,26), (1208,59), (51179,339), (51203,267), (32522,271), (7278,14), (51207,303), (19279,327), (51163,67), (447,359), (26668,279), (51209,70), (48877,103), (51208,258), (7336,354), (24480,512)] (by decide +kernel)
private theorem r51211 : OptReplay.Span certDb 51211 51212 :=
  OptReplay.advanceRup certDb 51211 [(48146,47), (7305,298), (31849,7), (34743,111), (35075,31), (19279,327), (447,359), (26669,383), (32522,271), (4864,331), (4888,283), (37929,315), (4871,323), (51041,287), (7319,70), (7459,262), (48877,103), (7336,354), (4361,363), (13979,62), (42113,79), (7324,334), (13952,350), (23819,512)] (by decide +kernel)
private theorem r51212 : OptReplay.Span certDb 51212 51213 :=
  OptReplay.advanceRup certDb 51212 [(51163,67), (51085,3), (42993,123), (1177,75), (1181,43), (43107,91), (1182,19), (51162,371), (26669,383), (26668,279), (32522,271), (1141,99), (43352,11), (38949,26), (1208,59), (51179,339), (51203,267), (7278,14), (46560,95), (51207,303), (19279,327), (51210,379), (7512,346), (7345,126), (48146,47), (34743,111), (35075,31), (31849,7), (7305,298), (51211,259), (42096,274), (51208,71), (13944,86), (48466,354), (7319,322), (45736,55), (1048,119), (46436,62), (37475,39), (48800,79), (24878,307), (568,291), (565,331), (34671,283), (13959,318), (34254,350), (3744,512)] (by decide +kernel)
private theorem r51213 : OptReplay.Span certDb 51213 51214 :=
  OptReplay.advanceRup certDb 51213 [(46560,95), (690,275), (31072,306), (7286,22), (37926,299), (37900,47), (7305,512)] (by decide +kernel)
private theorem r51214 : OptReplay.Span certDb 51214 51215 :=
  OptReplay.advanceRup certDb 51214 [(427,299), (7305,46), (26668,279), (3558,331), (3569,275), (36314,291), (7286,22), (47690,262), (31788,39), (3765,295), (7296,512)] (by decide +kernel)
private theorem r51215 : OptReplay.Span certDb 51215 51216 :=
  OptReplay.advanceRup certDb 51215 [(427,299), (34781,283), (19279,327), (447,359), (32522,271), (3766,287), (3751,343), (51019,310), (51111,95), (33095,334), (3752,512)] (by decide +kernel)
private theorem r51216 : OptReplay.Span certDb 51216 51217 :=
  OptReplay.advanceRup certDb 51216 [(19279,327), (447,359), (26669,383), (7319,70), (51036,127), (7345,378), (424,339), (34781,283), (50380,267), (51214,347), (23631,363), (23914,274), (7464,330), (3604,315), (51215,263), (7459,286), (3746,351), (7333,94), (46559,111), (26696,63), (13979,512)] (by decide +kernel)
private theorem r51217 : OptReplay.Span certDb 51217 51218 :=
  OptReplay.advanceRup certDb 51217 [(49952,39), (649,339), (37926,299), (37922,331), (690,275), (447,359), (26669,383), (3561,347), (48378,291), (40781,315), (7296,294), (3765,263), (3753,335), (3759,319), (7459,286), (7324,78), (3746,351), (7140,71), (44795,63), (16596,512)] (by decide +kernel)
private theorem r51218 : OptReplay.Span certDb 51218 51219 :=
  OptReplay.advanceRup certDb 51218 [(26668,279), (19279,327), (51216,322), (649,339), (690,275), (31072,306), (7286,22), (37926,299), (7305,46), (49952,39), (51217,379), (7512,346), (23566,267), (40832,291), (13938,262), (7296,294), (3765,512)] (by decide +kernel)
private theorem r51219 : OptReplay.Span certDb 51219 51220 :=
  OptReplay.advanceRup certDb 51219 [(1148,31), (41374,103), (42116,512)] (by decide +kernel)
private theorem r51220 : OptReplay.Span certDb 51220 51221 :=
  OptReplay.advanceRup certDb 51220 [(7420,208), (1242,426), (27415,467), (7510,464), (5839,157), (5838,165), (48823,143), (867,197), (51012,193), (973,169), (48601,153), (7408,448), (7390,424), (48707,433), (7376,408), (278,385), (2959,417), (19357,185), (2817,473), (14047,512)] (by decide +kernel)
private theorem r51221 : OptReplay.Span certDb 51221 51222 :=
  OptReplay.advanceRup certDb 51221 [(1242,426), (27415,467), (7510,464), (7420,208), (51220,129), (41299,256), (7346,384), (50985,305), (281,425), (41271,176), (7390,168), (971,512)] (by decide +kernel)
private theorem r51222 : OptReplay.Span certDb 51222 51223 :=
  OptReplay.advanceRup certDb 51222 [(5839,157), (48823,143), (49275,255), (7470,272), (51221,336), (662,257), (41299,128), (51012,193), (51016,377), (51014,512)] (by decide +kernel)
private theorem r51223 : OptReplay.Span certDb 51223 51224 :=
  OptReplay.advanceRup certDb 51223 [(48823,143), (41299,128), (51012,193), (7408,448), (312,441), (50057,376), (7500,312), (51016,273), (48610,305), (26706,289), (7370,144), (41271,176), (7381,160), (22864,512)] (by decide +kernel)
private theorem r51224 : OptReplay.Span certDb 51224 51225 :=
  OptReplay.advanceRup certDb 51224 [(51012,193), (1041,153), (811,169), (41914,185), (7376,408), (7390,424), (46740,512)] (by decide +kernel)
private theorem r51225 : OptReplay.Span certDb 51225 51226 :=
  OptReplay.advanceRup certDb 51225 [(49275,255), (51223,256), (662,273), (26552,377), (7370,144), (7443,248), (7524,504), (51224,129), (7346,384), (26481,449), (370,409), (7408,192), (7376,152), (5555,512)] (by decide +kernel)
private theorem r51226 : OptReplay.Span certDb 51226 51227 :=
  OptReplay.advanceRup certDb 51226 [(49163,103), (1242,426), (27415,467), (50325,231), (32481,207), (48291,239), (1258,228), (7414,198), (49275,255), (1261,236), (43516,149), (867,197), (41279,158), (827,245), (44934,215), (1264,246), (1252,212), (45869,167), (44692,188), (19227,151), (5849,221), (33704,173), (34351,133), (5838,165), (5839,157), (51222,400), (51225,337), (7510,464), (51220,129), (27696,385), (7346,512)] (by decide +kernel)
private theorem r51227 : OptReplay.Span certDb 51227 51228 :=
  OptReplay.advanceRup certDb 51227 [(7345,126), (48139,119), (38794,87), (40003,7), (51036,71), (1242,426), (27415,467), (1236,410), (50207,419), (649,339), (569,355), (4875,267), (607,331), (610,315), (43485,283), (20473,291), (7324,78), (7296,38), (49952,47), (51219,95), (16581,30), (40357,111), (51226,62), (39588,512)] (by decide +kernel)
private theorem r51228 : OptReplay.Span certDb 51228 51229 :=
  OptReplay.advanceRup certDb 51228 [(7345,126), (51036,71), (27535,335), (7286,22), (40813,362), (40003,7), (38794,87), (48139,119), (51227,323), (47861,338), (24082,331), (4371,267), (4855,283), (4390,315), (7324,78), (13969,62), (50119,95), (44248,31), (16581,512)] (by decide +kernel)
private theorem r51229 : OptReplay.Span certDb 51229 51230 :=
  OptReplay.advanceRup certDb 51229 [(27535,335), (7345,126), (51036,71), (51228,274), (690,323), (24540,267), (47018,283), (4866,331), (49315,315), (45501,291), (13969,62), (7296,38), (35024,95), (50068,22), (16581,30), (39588,512)] (by decide +kernel)
private theorem r51230 : OptReplay.Span certDb 51230 51231 :=
  OptReplay.advanceRup certDb 51230 [(27535,335), (51229,378), (424,339), (3561,323), (3558,331), (3569,275), (7324,78), (36314,291), (7286,22), (7296,38), (49401,7), (35813,87), (42189,71), (47861,512)] (by decide +kernel)
private theorem r51231 : OptReplay.Span certDb 51231 51232 :=
  OptReplay.advanceRup certDb 51231 [(6856,79), (1249,204), (50224,255), (50260,7), (32550,31), (37117,87), (1152,39), (35024,127), (1252,212), (33032,245), (957,197), (926,221), (1264,246), (33837,239), (29542,236), (48999,150), (5417,253), (5604,223), (16486,512)] (by decide +kernel)
private theorem r51232 : OptReplay.Span certDb 51232 51233 :=
  OptReplay.advanceRup certDb 51232 [(6856,79), (48310,22), (32550,31), (37117,87), (1152,39), (35024,127), (1249,204), (51231,214), (49928,175), (916,223), (49021,247), (951,151), (42307,231), (1264,244), (41267,166), (44970,190), (33832,238), (50743,512)] (by decide +kernel)
private theorem r51233 : OptReplay.Span certDb 51233 51234 :=
  OptReplay.advanceRup certDb 51233 [(7510,464), (7420,208), (278,449), (281,425), (7408,192), (7390,168), (50662,161), (938,217), (47385,201), (49022,153), (971,177), (6005,225), (7382,240), (7362,136), (45614,512)] (by decide +kernel)
private theorem r51234 : OptReplay.Span certDb 51234 51235 :=
  OptReplay.advanceRup certDb 51234 [(44144,208), (278,449), (969,193), (7408,512)] (by decide +kernel)
private theorem r51235 : OptReplay.Span certDb 51235 51236 :=
  OptReplay.advanceRup certDb 51235 [(7518,352), (7430,224), (48257,305), (5528,177), (41271,512)] (by decide +kernel)
private theorem r51236 : OptReplay.Span certDb 51236 51237 :=
  OptReplay.advanceRup certDb 51236 [(41299,256), (7346,384), (51233,336), (662,273), (26552,377), (7370,144), (7443,248), (51235,480), (200,449), (7408,192), (995,185), (5533,217), (5485,241), (7404,440), (21594,512)] (by decide +kernel)
private theorem r51237 : OptReplay.Span certDb 51237 51238 :=
  OptReplay.advanceRup certDb 51237 [(997,145), (970,209), (996,161), (910,225), (7370,272), (7420,336), (7381,288), (7431,352), (5059,313), (5067,297), (45831,512)] (by decide +kernel)
private theorem r51238 : OptReplay.Span certDb 51238 51239 :=
  OptReplay.advanceRup certDb 51238 [(803,249), (44821,161), (7443,376), (7381,288), (51016,273), (26706,313), (7370,144), (7405,184), (50895,512)] (by decide +kernel)
private theorem r51239 : OptReplay.Span certDb 51239 51240 :=
  OptReplay.advanceRup certDb 51239 [(48256,305), (4701,329), (33509,512)] (by decide +kernel)
private theorem r51240 : OptReplay.Span certDb 51240 51241 :=
  OptReplay.advanceRup certDb 51240 [(51238,225), (7431,352), (7430,480), (51239,289), (7381,160), (1033,137), (1029,169), (7359,392), (7390,424), (2663,512)] (by decide +kernel)
private theorem r51241 : OptReplay.Span certDb 51241 51242 :=
  OptReplay.advanceRup certDb 51241 [(6856,79), (50260,7), (25084,119), (48310,22), (23547,111), (37117,87), (1152,39), (35024,127), (50224,255), (51232,206), (40420,167), (948,215), (917,223), (888,231), (857,239), (40388,143), (41267,246), (1240,164), (1252,212), (41279,158), (1261,236), (43577,191), (5621,151), (47012,149), (46154,173), (19297,229), (36035,205), (44856,253), (34186,156), (45970,221), (16486,244), (47592,133), (5690,189), (829,141), (5642,197), (51236,128), (51237,193), (7408,448), (51240,337), (7510,464), (7420,208), (277,401), (34065,440), (973,169), (47692,425), (7390,512)] (by decide +kernel)
private theorem r51242 : OptReplay.Span certDb 51242 51243 :=
  OptReplay.advanceRup certDb 51242 [(41267,246), (49928,175), (40725,207), (44242,190), (36454,512)] (by decide +kernel)
private theorem r51243 : OptReplay.Span certDb 51243 51244 :=
  OptReplay.advanceRup certDb 51243 [(41267,246), (51242,215), (48823,143), (41285,150), (41292,174), (814,239), (5624,207), (7414,512)] (by decide +kernel)
private theorem r51244 : OptReplay.Span certDb 51244 51245 :=
  OptReplay.advanceRup certDb 51244 [(49275,255), (7414,238), (41269,174), (41279,158), (5827,512)] (by decide +kernel)
private theorem r51245 : OptReplay.Span certDb 51245 51246 :=
  OptReplay.advanceRup certDb 51245 [(25084,119), (23547,111), (1252,212), (51244,206), (35883,239), (1261,236), (16483,204), (47554,245), (870,141), (5863,133), (5417,253), (1264,246), (33184,159), (8877,512)] (by decide +kernel)
private theorem r51246 : OptReplay.Span certDb 51246 51247 :=
  OptReplay.advanceRup certDb 51246 [(25084,119), (23547,111), (51245,214), (50375,223), (45814,207), (822,247), (1249,204), (8901,236), (1264,244), (42694,512)] (by decide +kernel)
private theorem r51247 : OptReplay.Span certDb 51247 51248 :=
  OptReplay.advanceRup certDb 51247 [(1264,244), (50743,191), (43506,512)] (by decide +kernel)
private theorem r51248 : OptReplay.Span certDb 51248 51249 :=
  OptReplay.advanceRup certDb 51248 [(1242,426), (27415,467), (7510,464), (24984,457), (7390,424), (48707,433), (2643,481), (34723,505), (2960,393), (2959,417), (40314,489), (48376,512)] (by decide +kernel)
private theorem r51249 : OptReplay.Span certDb 51249 51250 :=
  OptReplay.advanceRup certDb 51249 [(1242,426), (27415,467), (7510,464), (278,385), (7346,128), (51248,168), (811,249), (1030,137), (7443,376), (7360,264), (7359,392), (35131,361), (2432,489), (7520,512)] (by decide +kernel)
private theorem r51250 : OptReplay.Span certDb 51250 51251 :=
  OptReplay.advanceRup certDb 51250 [(41299,256), (7346,384), (44144,208), (50938,225), (49022,153), (807,249), (7350,512)] (by decide +kernel)
private theorem r51251 : OptReplay.Span certDb 51251 51252 :=
  OptReplay.advanceRup certDb 51251 [(51250,128), (997,145), (910,225), (811,249), (1030,137), (7370,272), (7431,352), (7443,376), (7360,264), (3684,512)] (by decide +kernel)
private theorem r51252 : OptReplay.Span certDb 51252 51253 :=
  OptReplay.advanceRup certDb 51252 [(45001,255), (41279,158), (1242,426), (27415,467), (7510,464), (49070,149), (7354,212), (958,181), (51249,449), (7408,192), (51251,169), (7390,424), (48707,433), (47031,497), (281,385), (7400,176), (7438,240), (7346,128), (5769,512)] (by decide +kernel)
private theorem r51253 : OptReplay.Span certDb 51253 51254 :=
  OptReplay.advanceRup certDb 51253 [(1242,426), (27415,467), (7510,464), (7390,424), (48707,433), (47031,497), (21379,304), (7438,240), (36842,225), (7431,352), (7430,480), (575,329), (2646,417), (2647,409), (7416,200), (14045,176), (7376,152), (984,512)] (by decide +kernel)
private theorem r51254 : OptReplay.Span certDb 51254 51255 :=
  OptReplay.advanceRup certDb 51254 [(6200,145), (5489,249), (6018,225), (48955,353), (7431,512)] (by decide +kernel)
private theorem r51255 : OptReplay.Span certDb 51255 51256 :=
  OptReplay.advanceRup certDb 51255 [(41285,214), (45001,255), (51254,177), (48611,377), (7443,248), (25755,265), (21818,137), (7360,512)] (by decide +kernel)
private theorem r51256 : OptReplay.Span certDb 51256 51257 :=
  OptReplay.advanceRup certDb 51256 [(48611,377), (39429,224), (7443,248), (5522,512)] (by decide +kernel)
private theorem r51257 : OptReplay.Span certDb 51257 51258 :=
  OptReplay.advanceRup certDb 51257 [(7438,496), (40368,161), (121,401), (51256,176), (971,209), (6018,225), (13995,128), (43670,248), (811,512)] (by decide +kernel)
private theorem r51258 : OptReplay.Span certDb 51258 51259 :=
  OptReplay.advanceRup certDb 51258 [(41285,214), (45001,255), (1242,426), (27415,467), (7510,464), (7408,192), (51253,168), (51257,240), (51255,305), (41271,176), (21379,432), (971,209), (5769,129), (280,401), (13995,512)] (by decide +kernel)
private theorem r51259 : OptReplay.Span certDb 51259 51260 :=
  OptReplay.advanceRup certDb 51259 [(41285,214), (45001,255), (51255,305), (41271,176), (5769,129), (5489,249), (45005,152), (41299,256), (7443,376), (41911,512)] (by decide +kernel)
private theorem r51260 : OptReplay.Span certDb 51260 51261 :=
  OptReplay.advanceRup certDb 51260 [(24984,457), (56,505), (2127,393), (2088,481), (47322,433), (2063,489), (2126,417), (48376,512)] (by decide +kernel)
private theorem r51261 : OptReplay.Span certDb 51261 51262 :=
  OptReplay.advanceRup certDb 51261 [(41285,214), (45001,255), (41279,158), (44934,238), (424,339), (1242,426), (27415,467), (7510,464), (51243,166), (32550,31), (37117,87), (35024,127), (23631,363), (1249,204), (8901,236), (870,141), (869,173), (51247,246), (819,223), (5575,191), (42325,245), (51252,132), (35058,157), (47069,149), (47070,165), (51258,448), (51248,168), (51260,497), (23413,376), (7438,240), (48611,176), (51259,193), (39028,512)] (by decide +kernel)
private theorem r51262 : OptReplay.Span certDb 51262 51263 :=
  OptReplay.advanceRup certDb 51262 [(835,213), (838,149), (43689,252), (7354,132), (50151,512)] (by decide +kernel)
private theorem r51263 : OptReplay.Span certDb 51263 51264 :=
  OptReplay.advanceRup certDb 51263 [(424,339), (1242,426), (27415,467), (7510,464), (51243,166), (6856,79), (50260,7), (25084,119), (48310,22), (23547,111), (32550,31), (37117,87), (1152,39), (35024,127), (23631,363), (51246,151), (41285,214), (45001,255), (41279,158), (44934,238), (46578,143), (51261,206), (5612,247), (915,223), (6101,191), (1264,244), (32935,221), (51262,181), (8886,156), (43544,149), (35264,205), (50878,189), (7413,236), (7387,164), (19349,141), (47592,133), (35951,212), (5691,173), (51249,449), (7408,192), (51251,169), (7390,424), (48707,433), (281,385), (276,457), (7400,176), (14052,208), (7346,128), (35389,248), (808,512)] (by decide +kernel)
private theorem r51264 : OptReplay.Span certDb 51264 51265 :=
  OptReplay.advanceRup certDb 51264 [(19318,237), (1261,238), (42318,247), (8901,206), (1264,244), (35883,151), (36486,191), (831,165), (33243,213), (778,253), (36941,512)] (by decide +kernel)
private theorem r51265 : OptReplay.Span certDb 51265 51266 :=
  OptReplay.advanceRup certDb 51265 [(21379,304), (7400,176), (25732,273), (7370,144), (997,129), (1013,185), (34317,136), (7346,384), (7404,440), (37583,512)] (by decide +kernel)
private theorem r51266 : OptReplay.Span certDb 51266 51267 :=
  OptReplay.advanceRup certDb 51266 [(34740,393), (21860,409), (295,457), (7359,136), (7539,472), (43679,441), (7500,312), (7404,184), (33992,209), (21598,129), (13995,400), (7346,384), (23194,488), (23749,512)] (by decide +kernel)
private theorem r51267 : OptReplay.Span certDb 51267 51268 :=
  OptReplay.advanceRup certDb 51267 [(41285,214), (45001,255), (41279,158), (5612,247), (44934,238), (36486,191), (42061,223), (41299,256), (50662,161), (34028,321), (662,273), (34212,312), (13996,208), (33992,512)] (by decide +kernel)
private theorem r51268 : OptReplay.Span certDb 51268 51269 :=
  OptReplay.advanceRup certDb 51268 [(41285,214), (45001,255), (41279,158), (44934,238), (42061,223), (7408,192), (51265,432), (51266,425), (7390,168), (51267,128), (997,145), (811,249), (7370,272), (7443,376), (51016,512)] (by decide +kernel)
private theorem r51269 : OptReplay.Span certDb 51269 51270 :=
  OptReplay.advanceRup certDb 51269 [(427,299), (24480,355), (34781,283), (424,339), (25732,305), (51016,377), (662,257), (30660,329), (21379,432), (7443,248), (45053,385), (31221,481), (42165,409), (21421,512)] (by decide +kernel)
private theorem r51270 : OptReplay.Span certDb 51270 51271 :=
  OptReplay.advanceRup certDb 51270 [(41285,214), (45001,255), (51269,273), (7370,144), (974,209), (1044,137), (50895,185), (7360,264), (7404,440), (35117,489), (243,473), (7520,360), (7426,216), (45606,248), (41922,512)] (by decide +kernel)
private theorem r51271 : OptReplay.Span certDb 51271 51272 :=
  OptReplay.advanceRup certDb 51271 [(41285,214), (45001,255), (41279,158), (44934,238), (51243,166), (24480,355), (5612,247), (42061,223), (36486,191), (1264,244), (32935,221), (51262,181), (8886,156), (43544,149), (35264,205), (50878,189), (7413,236), (33855,253), (7387,164), (19349,141), (47592,133), (35951,212), (5691,173), (51268,448), (51270,129), (41299,256), (7346,384), (662,273), (26552,377), (200,481), (7370,144), (7443,248), (51235,512)] (by decide +kernel)
private theorem r51272 : OptReplay.Span certDb 51272 51273 :=
  OptReplay.advanceRup certDb 51272 [(41285,214), (45001,255), (41299,256), (41326,321), (662,273), (26552,377), (13996,208), (7370,144), (7443,248), (972,177), (5544,185), (41271,304), (7405,312), (50715,512)] (by decide +kernel)
private theorem r51273 : OptReplay.Span certDb 51273 51274 :=
  OptReplay.advanceRup certDb 51273 [(1044,137), (50895,185), (7359,392), (7404,440), (3138,425), (2147,497), (7390,168), (7438,240), (48520,216), (21816,512)] (by decide +kernel)
private theorem r51274 : OptReplay.Span certDb 51274 51275 :=
  OptReplay.advanceRup certDb 51274 [(25732,305), (51016,377), (30660,329), (41271,176), (7443,248), (7416,200), (46813,512)] (by decide +kernel)
private theorem r51275 : OptReplay.Span certDb 51275 51276 :=
  OptReplay.advanceRup certDb 51275 [(1242,426), (27415,467), (424,339), (24480,355), (427,299), (51241,199), (6856,79), (50260,7), (25084,119), (48310,22), (23547,111), (32550,31), (37117,87), (1152,39), (35024,127), (23631,363), (51243,166), (51264,229), (51246,151), (51263,336), (41285,214), (45001,255), (41279,158), (44934,238), (46578,143), (51271,207), (1249,204), (8901,236), (870,141), (869,173), (51247,246), (819,223), (5575,191), (42325,245), (34610,189), (51272,128), (51274,273), (7370,144), (997,193), (51273,449), (7408,512)] (by decide +kernel)
private theorem r51276 : OptReplay.Span certDb 51276 51277 :=
  OptReplay.advanceRup certDb 51276 [(6856,79), (48310,22), (32550,31), (37117,87), (1152,39), (35024,127), (41285,214), (48999,238), (49928,175), (5776,223), (34017,247), (42688,143), (49645,190), (47521,512)] (by decide +kernel)
private theorem r51277 : OptReplay.Span certDb 51277 51278 :=
  OptReplay.advanceRup certDb 51277 [(997,193), (1041,153), (1044,137), (31444,497), (7360,264), (7438,240), (852,177), (21816,217), (842,233), (41271,304), (47080,329), (40616,281), (14017,512)] (by decide +kernel)
private theorem r51278 : OptReplay.Span certDb 51278 51279 :=
  OptReplay.advanceRup certDb 51278 [(36069,329), (7360,264), (5062,289), (40616,281), (7381,160), (14017,216), (48783,153), (17511,233), (44681,512)] (by decide +kernel)
private theorem r51279 : OptReplay.Span certDb 51279 51280 :=
  OptReplay.advanceRup certDb 51279 [(36069,329), (7416,200), (7400,432), (51278,136), (1030,169), (941,217), (7390,424), (7426,472), (41431,512)] (by decide +kernel)
private theorem r51280 : OptReplay.Span certDb 51280 51281 :=
  OptReplay.advanceRup certDb 51280 [(49275,255), (36069,329), (7416,200), (51279,176), (49185,161), (46813,249), (7381,288), (7443,376), (3708,512)] (by decide +kernel)
private theorem r51281 : OptReplay.Span certDb 51281 51282 :=
  OptReplay.advanceRup certDb 51281 [(983,169), (907,225), (7390,424), (7430,480), (38689,512)] (by decide +kernel)
private theorem r51282 : OptReplay.Span certDb 51282 51283 :=
  OptReplay.advanceRup certDb 51282 [(49275,255), (7408,448), (51280,305), (41271,176), (21379,432), (51281,201), (7416,328), (19323,377), (7443,248), (803,225), (39041,241), (812,153), (42946,497), (7438,512)] (by decide +kernel)
private theorem r51283 : OptReplay.Span certDb 51283 51284 :=
  OptReplay.advanceRup certDb 51283 [(996,161), (910,225), (7381,288), (7430,480), (21603,185), (7405,312), (41589,201), (31926,329), (7416,512)] (by decide +kernel)
private theorem r51284 : OptReplay.Span certDb 51284 51285 :=
  OptReplay.advanceRup certDb 51284 [(51277,145), (51283,193), (7408,448), (51282,272), (51280,305), (657,321), (51007,312), (41271,176), (21379,432), (51006,289), (544,361), (51281,201), (7381,160), (14073,224), (44821,512)] (by decide +kernel)
private theorem r51285 : OptReplay.Span certDb 51285 51286 :=
  OptReplay.advanceRup certDb 51285 [(49275,255), (1242,426), (27415,467), (46540,395), (51284,337), (7420,208), (51249,449), (970,193), (7408,512)] (by decide +kernel)
private theorem r51286 : OptReplay.Span certDb 51286 51287 :=
  OptReplay.advanceRup certDb 51286 [(7408,448), (51249,336), (200,481), (26552,377), (7518,352), (7430,224), (7443,248), (48257,305), (799,233), (796,241), (51235,145), (41271,176), (39808,137), (7361,512)] (by decide +kernel)
private theorem r51287 : OptReplay.Span certDb 51287 51288 :=
  OptReplay.advanceRup certDb 51287 [(200,481), (278,465), (49188,161), (34023,425), (7518,352), (7381,288), (48245,512)] (by decide +kernel)
private theorem r51288 : OptReplay.Span certDb 51288 51289 :=
  OptReplay.advanceRup certDb 51288 [(7518,352), (7430,224), (35212,289), (909,161), (7381,512)] (by decide +kernel)
private theorem r51289 : OptReplay.Span certDb 51289 51290 :=
  OptReplay.advanceRup certDb 51289 [(7346,384), (61,505), (41299,256), (49275,255), (26552,377), (7443,248), (48448,136), (49181,305), (41271,176), (21379,432), (51287,449), (115,497), (7438,240), (36524,488), (849,209), (2417,401), (13995,512)] (by decide +kernel)
private theorem r51290 : OptReplay.Span certDb 51290 51291 :=
  OptReplay.advanceRup certDb 51290 [(6856,79), (50260,7), (32550,31), (37117,87), (35024,127), (1242,426), (27415,467), (49275,255), (1249,204), (51276,150), (49959,143), (50006,215), (1252,212), (41269,174), (33032,245), (47012,149), (958,181), (926,221), (959,173), (1264,246), (33837,239), (42318,236), (5633,167), (44857,191), (46618,159), (866,229), (870,141), (5863,133), (5861,189), (5417,253), (51285,129), (41299,256), (7346,384), (41326,321), (51286,192), (51288,480), (51289,337), (7510,464), (51250,169), (281,425), (7390,512)] (by decide +kernel)
private theorem r51291 : OptReplay.Span certDb 51291 51292 :=
  OptReplay.advanceRup certDb 51291 [(7346,384), (51250,169), (281,425), (7390,512)] (by decide +kernel)
private theorem r51292 : OptReplay.Span certDb 51292 51293 :=
  OptReplay.advanceRup certDb 51292 [(200,449), (7390,168), (34717,401), (807,209), (13995,512)] (by decide +kernel)
private theorem r51293 : OptReplay.Span certDb 51293 51294 :=
  OptReplay.advanceRup certDb 51293 [(24480,355), (424,339), (27415,467), (41299,256), (7346,384), (51288,480), (61,505), (51291,465), (7510,336), (662,273), (26552,377), (7443,248), (51292,424), (358,393), (33520,489), (34897,497), (34896,457), (19037,441), (21858,433), (48380,512)] (by decide +kernel)
private theorem r51294 : OptReplay.Span certDb 51294 51295 :=
  OptReplay.advanceRup certDb 51294 [(46163,247), (49959,143), (50006,215), (5949,191), (33781,174), (5360,255), (5950,167), (51293,128), (970,209), (996,161), (910,225), (7420,336), (7381,288), (7430,480), (21603,185), (7405,312), (5059,273), (714,305), (31926,329), (26706,377), (40826,345), (41271,176), (49851,369), (7443,248), (5769,241), (41930,217), (16725,512)] (by decide +kernel)
private theorem r51295 : OptReplay.Span certDb 51295 51296 :=
  OptReplay.advanceRup certDb 51295 [(910,225), (811,169), (812,153), (41930,217), (7390,424), (7426,472), (67,505), (46222,385), (14006,512)] (by decide +kernel)
private theorem r51296 : OptReplay.Span certDb 51296 51297 :=
  OptReplay.advanceRup certDb 51296 [(622,321), (26665,361), (14073,512)] (by decide +kernel)
private theorem r51297 : OptReplay.Span certDb 51297 51298 :=
  OptReplay.advanceRup certDb 51297 [(997,145), (970,209), (996,161), (910,225), (7370,272), (7381,288), (7430,480), (21603,185), (7404,440), (41589,201), (51295,249), (7443,376), (51296,345), (14076,368), (31091,305), (32292,328), (23881,281), (41281,512)] (by decide +kernel)
private theorem r51298 : OptReplay.Span certDb 51298 51299 :=
  OptReplay.advanceRup certDb 51298 [(7443,376), (48447,185), (35985,305), (48788,265), (27489,321), (7404,440), (21379,432), (26740,512)] (by decide +kernel)
private theorem r51299 : OptReplay.Span certDb 51299 51300 :=
  OptReplay.advanceRup certDb 51299 [(46163,247), (33742,239), (890,159), (50380,267), (24480,355), (27415,467), (46540,395), (51294,151), (41348,255), (35962,223), (40421,167), (51297,129), (41299,256), (7346,384), (51288,480), (48799,417), (51298,248), (51292,424), (358,393), (33520,489), (7460,264), (21858,433), (47075,512)] (by decide +kernel)
private theorem r51300 : OptReplay.Span certDb 51300 51301 :=
  OptReplay.advanceRup certDb 51300 [(41299,256), (7346,384), (200,481), (278,465), (7518,352), (7510,336), (45765,361), (48257,305), (48700,312), (48722,329), (662,273), (7520,488), (21379,432), (21391,424), (36804,512)] (by decide +kernel)
private theorem r51301 : OptReplay.Span certDb 51301 51302 :=
  OptReplay.advanceRup certDb 51301 [(45765,361), (48257,305), (48700,312), (48722,329), (662,273), (7520,488), (21379,432), (21391,424), (36804,512)] (by decide +kernel)
private theorem r51302 : OptReplay.Span certDb 51302 51303 :=
  OptReplay.advanceRup certDb 51302 [(278,465), (200,481), (34023,425), (47486,409), (27355,376), (50464,329), (41515,305), (21391,512)] (by decide +kernel)
private theorem r51303 : OptReplay.Span certDb 51303 51304 :=
  OptReplay.advanceRup certDb 51303 [(200,481), (278,465), (7518,352), (7510,336), (51301,257), (51302,433), (21379,304), (47499,489), (49417,361), (7520,512)] (by decide +kernel)
private theorem r51304 : OptReplay.Span certDb 51304 51305 :=
  OptReplay.advanceRup certDb 51304 [(890,159), (32550,31), (5932,223), (35364,512)] (by decide +kernel)
private theorem r51305 : OptReplay.Span certDb 51305 51306 :=
  OptReplay.advanceRup certDb 51305 [(7381,288), (48256,353), (725,297), (714,313), (7518,480), (41297,136), (50719,225), (7500,440), (1042,153), (14006,504), (1683,512)] (by decide +kernel)
private theorem r51306 : OptReplay.Span certDb 51306 51307 :=
  OptReplay.advanceRup certDb 51306 [(44821,225), (44709,233), (48787,201), (7410,512)] (by decide +kernel)
private theorem r51307 : OptReplay.Span certDb 51307 51308 :=
  OptReplay.advanceRup certDb 51307 [(21379,304), (7400,176), (51306,161), (7381,288), (51305,174), (714,313), (48822,143), (40418,191), (5360,255), (51249,336), (7405,184), (3708,377), (5062,265), (45208,512)] (by decide +kernel)
private theorem r51308 : OptReplay.Span certDb 51308 51309 :=
  OptReplay.advanceRup certDb 51308 [(48256,353), (714,313), (7518,480), (7500,440), (22420,504), (1683,512)] (by decide +kernel)
private theorem r51309 : OptReplay.Span certDb 51309 51310 :=
  OptReplay.advanceRup certDb 51309 [(19457,504), (41900,392), (1683,481), (23869,465), (67,425), (7518,352), (48245,512)] (by decide +kernel)
private theorem r51310 : OptReplay.Span certDb 51310 51311 :=
  OptReplay.advanceRup certDb 51310 [(46540,395), (51308,305), (41271,176), (51309,441), (7500,312), (7404,184), (51006,273), (38612,137), (1012,153), (1010,169), (40794,225), (26706,377), (7359,392), (14006,504), (7390,424), (46581,512)] (by decide +kernel)
private theorem r51311 : OptReplay.Span certDb 51311 51312 :=
  OptReplay.advanceRup certDb 51311 [(1242,426), (27415,467), (51307,432), (51310,289), (7381,160), (44821,225), (1029,169), (44709,233), (41739,216), (44681,512)] (by decide +kernel)
private theorem r51312 : OptReplay.Span certDb 51312 51313 :=
  OptReplay.advanceRup certDb 51312 [(1033,137), (44821,225), (1029,169), (7359,392), (7430,480), (7390,424), (2663,512)] (by decide +kernel)
private theorem r51313 : OptReplay.Span certDb 51313 51314 :=
  OptReplay.advanceRup certDb 51313 [(45612,329), (31172,512)] (by decide +kernel)
private theorem r51314 : OptReplay.Span certDb 51314 51315 :=
  OptReplay.advanceRup certDb 51314 [(1242,426), (27415,467), (424,339), (24480,355), (427,299), (50380,267), (26815,307), (51241,199), (6856,79), (50260,7), (25084,119), (23547,111), (32550,31), (37117,87), (1152,39), (35024,127), (23631,363), (7504,330), (36522,315), (7463,274), (34781,283), (46540,395), (51275,230), (51290,206), (890,159), (33742,239), (46163,247), (1237,156), (1261,236), (1264,244), (32935,221), (43544,149), (40023,212), (5663,229), (5690,189), (5654,181), (47592,133), (829,141), (5644,173), (47554,205), (777,253), (51299,193), (7408,448), (51300,128), (51303,385), (51304,167), (51311,256), (51312,161), (7381,288), (742,265), (35212,353), (7460,392), (7518,480), (2663,425), (7390,168), (811,249), (1030,137), (973,209), (7360,142), (5361,255), (919,223), (7443,376), (51313,512)] (by decide +kernel)
private theorem r51315 : OptReplay.Span certDb 51315 51316 :=
  OptReplay.advanceRup certDb 51315 [(26552,337), (35985,305), (49485,361), (7510,464), (21379,432), (7520,488), (49398,512)] (by decide +kernel)
private theorem r51316 : OptReplay.Span certDb 51316 51317 :=
  OptReplay.advanceRup certDb 51316 [(28486,483), (35212,353), (7518,480), (742,265), (47204,385), (46541,336), (19106,489), (5063,305), (38038,329), (33509,449), (14124,512)] (by decide +kernel)
private theorem r51317 : OptReplay.Span certDb 51317 51318 :=
  OptReplay.advanceRup certDb 51317 [(28486,483), (46540,395), (742,265), (35212,353), (737,297), (7460,392), (7518,480), (51315,377), (40834,273), (51316,433), (21379,304), (5063,337), (714,313), (499,369), (24035,449), (7500,440), (50249,408), (7490,360), (42596,329), (2459,489), (14124,512)] (by decide +kernel)
private theorem r51318 : OptReplay.Span certDb 51318 51319 :=
  OptReplay.advanceRup certDb 51318 [(21379,304), (28486,483), (46540,395), (7510,464), (24035,449), (50143,489), (7520,360), (14124,328), (22852,273), (676,281), (34693,344), (39421,313), (50249,408), (2627,473), (2090,497), (39047,512)] (by decide +kernel)
private theorem r51319 : OptReplay.Span certDb 51319 51320 :=
  OptReplay.advanceRup certDb 51319 [(7463,274), (28486,483), (46540,395), (21379,304), (25752,265), (7460,392), (51318,336), (42310,344), (22888,313), (36069,329), (36801,408), (7500,440), (2665,449), (2459,489), (14124,512)] (by decide +kernel)
private theorem r51320 : OptReplay.Span certDb 51320 51321 :=
  OptReplay.advanceRup certDb 51320 [(28486,483), (25752,265), (7460,392), (47204,385), (46541,336), (19106,489), (22888,313), (36069,329), (14124,448), (7500,440), (33818,504), (1683,512)] (by decide +kernel)
private theorem r51321 : OptReplay.Span certDb 51321 51322 :=
  OptReplay.advanceRup certDb 51321 [(7479,368), (25761,312), (23662,328), (22555,361), (48451,265), (7520,488), (47204,385), (19106,512)] (by decide +kernel)
private theorem r51322 : OptReplay.Span certDb 51322 51323 :=
  OptReplay.advanceRup certDb 51322 [(28486,483), (46540,395), (51319,432), (115,497), (51320,305), (51321,337), (7510,464), (46541,393), (23413,449), (49398,489), (45799,512)] (by decide +kernel)
private theorem r51323 : OptReplay.Span certDb 51323 51324 :=
  OptReplay.advanceRup certDb 51323 [(115,497), (7510,464), (14127,472), (49398,489), (37065,440), (2634,512)] (by decide +kernel)
private theorem r51324 : OptReplay.Span certDb 51324 51325 :=
  OptReplay.advanceRup certDb 51324 [(115,497), (51323,336), (662,273), (45765,361), (14097,392), (7520,488), (34600,385), (19106,512)] (by decide +kernel)
private theorem r51325 : OptReplay.Span certDb 51325 51326 :=
  OptReplay.advanceRup certDb 51325 [(51322,352), (51324,433), (21379,304), (48257,337), (4727,313), (4736,273), (7510,464), (50249,408), (2627,473), (2090,497), (39047,512)] (by decide +kernel)
private theorem r51326 : OptReplay.Span certDb 51326 51327 :=
  OptReplay.advanceRup certDb 51326 [(46540,395), (21379,304), (25752,265), (48257,337), (4727,313), (4736,273), (7460,392), (7510,464), (46530,417), (7500,440), (50249,408), (2130,497), (7550,512)] (by decide +kernel)
private theorem r51327 : OptReplay.Span certDb 51327 51328 :=
  OptReplay.advanceRup certDb 51327 [(578,321), (46540,395), (7510,464), (25347,265), (47456,505), (279,425), (47322,497), (46310,489), (7460,392), (23256,512)] (by decide +kernel)
private theorem r51328 : OptReplay.Span certDb 51328 51329 :=
  OptReplay.advanceRup certDb 51328 [(14097,392), (21411,416), (168,425), (35658,465), (50269,408), (31755,512)] (by decide +kernel)
private theorem r51329 : OptReplay.Span certDb 51329 51330 :=
  OptReplay.advanceRup certDb 51329 [(51317,289), (28486,483), (51325,481), (7518,352), (51326,432), (51327,336), (662,273), (45765,361), (48257,305), (48700,312), (4103,369), (48722,329), (7520,488), (51328,496), (47322,465), (36794,425), (21391,512)] (by decide +kernel)
private theorem r51330 : OptReplay.Span certDb 51330 51331 :=
  OptReplay.advanceRup certDb 51330 [(28486,483), (51329,376), (34914,353), (51315,481), (7518,512)] (by decide +kernel)
private theorem r51331 : OptReplay.Span certDb 51331 51332 :=
  OptReplay.advanceRup certDb 51331 [(433,361), (23589,441), (47322,497), (35658,393), (7500,312), (14097,272), (3678,512)] (by decide +kernel)
private theorem r51332 : OptReplay.Span certDb 51332 51333 :=
  OptReplay.advanceRup certDb 51332 [(7518,352), (430,369), (433,361), (51331,465), (7510,336), (41515,305), (40663,273), (35411,312), (39050,329), (26706,289), (21391,424), (51328,496), (36794,512)] (by decide +kernel)
private theorem r51333 : OptReplay.Span certDb 51333 51334 :=
  OptReplay.advanceRup certDb 51333 [(28486,483), (7518,352), (433,361), (7520,488), (51332,433), (21379,304), (41515,337), (3676,313), (3680,273), (7510,464), (7500,440), (50249,408), (2130,497), (2459,393), (14097,512)] (by decide +kernel)
private theorem r51334 : OptReplay.Span certDb 51334 51335 :=
  OptReplay.advanceRup certDb 51334 [(21379,304), (41515,337), (3676,313), (3680,273), (7510,464), (7500,440), (50249,408), (2090,497), (2647,425), (23726,392), (2459,512)] (by decide +kernel)
private theorem r51335 : OptReplay.Span certDb 51335 51336 :=
  OptReplay.advanceRup certDb 51335 [(47693,304), (41515,512)] (by decide +kernel)
private theorem r51336 : OptReplay.Span certDb 51336 51337 :=
  OptReplay.advanceRup certDb 51336 [(27344,498), (46540,395), (433,361), (7520,488), (51334,432), (115,497), (19106,384), (49398,465), (34600,393), (33520,425), (7510,336), (7460,264), (51335,512)] (by decide +kernel)
private theorem r51337 : OptReplay.Span certDb 51337 51338 :=
  OptReplay.advanceRup certDb 51337 [(438,345), (46540,395), (27843,505), (47513,449), (7570,472), (2396,441), (2399,393), (50208,264), (45438,328), (19436,512)] (by decide +kernel)
private theorem r51338 : OptReplay.Span certDb 51338 51339 :=
  OptReplay.advanceRup certDb 51338 [(7520,360), (36555,305), (48592,280), (42727,329), (33509,449), (14124,512)] (by decide +kernel)
private theorem r51339 : OptReplay.Span certDb 51339 51340 :=
  OptReplay.advanceRup certDb 51339 [(28486,483), (51337,464), (49398,433), (21379,304), (38941,313), (36555,361), (25732,273), (7500,440), (50249,408), (14097,392), (2459,512)] (by decide +kernel)
private theorem r51340 : OptReplay.Span certDb 51340 51341 :=
  OptReplay.advanceRup certDb 51340 [(51339,496), (115,433), (21379,304), (38941,313), (25732,273), (7500,440), (50249,408), (23529,392), (2156,512)] (by decide +kernel)
private theorem r51341 : OptReplay.Span certDb 51341 51342 :=
  OptReplay.advanceRup certDb 51341 [(51333,480), (51336,353), (28486,483), (51338,488), (51340,512)] (by decide +kernel)
private theorem r51342 : OptReplay.Span certDb 51342 51343 :=
  OptReplay.advanceRup certDb 51342 [(2402,401), (49398,433), (2090,409), (2064,441), (7546,512)] (by decide +kernel)
private theorem r51343 : OptReplay.Span certDb 51343 51344 :=
  OptReplay.advanceRup certDb 51343 [(7500,312), (49988,393), (716,273), (14097,512)] (by decide +kernel)
private theorem r51344 : OptReplay.Span certDb 51344 51345 :=
  OptReplay.advanceRup certDb 51344 [(1264,244), (33822,205), (7427,216), (1249,206), (41920,185), (32935,221), (33854,175), (33781,214), (45814,151), (7370,144), (997,193), (1041,153), (1044,137), (48511,201), (14047,164), (16663,140), (839,512)] (by decide +kernel)
private theorem r51345 : OptReplay.Span certDb 51345 51346 :=
  OptReplay.advanceRup certDb 51345 [(829,237), (45802,205), (1261,238), (1249,206), (42061,512)] (by decide +kernel)
private theorem r51346 : OptReplay.Span certDb 51346 51347 :=
  OptReplay.advanceRup certDb 51346 [(33854,175), (49854,167), (915,215), (42160,512)] (by decide +kernel)
private theorem r51347 : OptReplay.Span certDb 51347 51348 :=
  OptReplay.advanceRup certDb 51347 [(30923,345), (1264,244), (51344,222), (51345,141), (51346,207), (1249,204), (50551,158), (868,237), (5694,149), (33032,214), (5930,231), (34096,151), (48610,512)] (by decide +kernel)
private theorem r51348 : OptReplay.Span certDb 51348 51349 :=
  OptReplay.advanceRup certDb 51348 [(819,167), (818,215), (51243,230), (40096,207), (7381,160), (7420,208), (7416,200), (34385,512)] (by decide +kernel)
private theorem r51349 : OptReplay.Span certDb 51349 51350 :=
  OptReplay.advanceRup certDb 51349 [(1249,204), (50974,150), (957,213), (822,215), (1252,512)] (by decide +kernel)
private theorem r51350 : OptReplay.Span certDb 51350 51351 :=
  OptReplay.advanceRup certDb 51350 [(21379,304), (46540,395), (7448,320), (14103,312), (26706,289), (47563,329), (4155,369), (51347,246), (51348,223), (51349,206), (46163,231), (40094,159), (46162,512)] (by decide +kernel)
private theorem r51351 : OptReplay.Span certDb 51351 51352 :=
  OptReplay.advanceRup certDb 51351 [(46163,231), (40094,159), (46162,512)] (by decide +kernel)
private theorem r51352 : OptReplay.Span certDb 51352 51353 :=
  OptReplay.advanceRup certDb 51352 [(42502,137), (40794,512)] (by decide +kernel)
private theorem r51353 : OptReplay.Span certDb 51353 51354 :=
  OptReplay.advanceRup certDb 51353 [(51351,207), (1249,204), (957,213), (868,237), (1252,214), (1261,238), (822,151), (34017,231), (33357,191), (7431,224), (7405,184), (51352,177), (818,223), (48611,512)] (by decide +kernel)
private theorem r51354 : OptReplay.Span certDb 51354 51355 :=
  OptReplay.advanceRup certDb 51354 [(1264,244), (1249,204), (50551,158), (44601,222), (33032,214), (5692,181), (5930,231), (49928,175), (7400,176), (7431,224), (50719,512)] (by decide +kernel)
private theorem r51355 : OptReplay.Span certDb 51355 51356 :=
  OptReplay.advanceRup certDb 51355 [(7510,464), (41299,128), (27885,457), (49398,433), (2395,473), (21379,304), (30923,345), (36555,361), (51342,497), (51343,440), (2405,417), (23529,392), (2459,409), (51350,272), (716,313), (49042,297), (31091,369), (51353,247), (1264,244), (51354,206), (33821,205), (32935,221), (51346,223), (33854,175), (7426,216), (33781,214), (41920,185), (7405,190), (5808,239), (6101,167), (1261,236), (1240,164), (5649,512)] (by decide +kernel)
private theorem r51356 : OptReplay.Span certDb 51356 51357 :=
  OptReplay.advanceRup certDb 51356 [(1264,244), (510,319), (32935,221), (51346,223), (33854,175), (7426,216), (50719,225), (41920,185), (50728,137), (7431,230), (41297,160), (33742,239), (44964,144), (22864,512)] (by decide +kernel)
private theorem r51357 : OptReplay.Span certDb 51357 51358 :=
  OptReplay.advanceRup certDb 51357 [(41299,128), (510,319), (27535,335), (51333,480), (51336,353), (51341,337), (7510,464), (51355,489), (7520,360), (36555,305), (434,313), (35131,265), (429,369), (26665,345), (435,297), (25627,281), (41271,176), (21379,432), (51353,247), (38517,473), (1264,244), (51356,207), (1249,204), (50551,158), (47554,238), (46578,143), (46579,137), (7360,512)] (by decide +kernel)
private theorem r51358 : OptReplay.Span certDb 51358 51359 :=
  OptReplay.advanceRup certDb 51358 [(51276,150), (50006,512)] (by decide +kernel)
private theorem r51359 : OptReplay.Span certDb 51359 51360 :=
  OptReplay.advanceRup certDb 51359 [(957,213), (1252,214), (5796,223), (814,247), (44601,512)] (by decide +kernel)
private theorem r51360 : OptReplay.Span certDb 51360 51361 :=
  OptReplay.advanceRup certDb 51360 [(868,237), (1261,238), (957,213), (1252,214), (928,221), (1264,244), (50743,191), (45802,141), (5692,181), (7405,184), (47469,137), (44778,177), (805,217), (7359,392), (7400,432), (7426,472), (40732,512)] (by decide +kernel)
private theorem r51361 : OptReplay.Span certDb 51361 51362 :=
  OptReplay.advanceRup certDb 51361 [(868,237), (1261,238), (51359,151), (957,213), (1252,214), (49275,255), (7443,248), (51360,246), (818,223), (33357,191), (7405,184), (47469,137), (50895,145), (44778,177), (7360,264), (7370,272), (41271,304), (25753,512)] (by decide +kernel)
private theorem r51362 : OptReplay.Span certDb 51362 51363 :=
  OptReplay.advanceRup certDb 51362 [(41271,304), (41921,217), (49847,264), (4923,345), (7427,512)] (by decide +kernel)
private theorem r51363 : OptReplay.Span certDb 51363 51364 :=
  OptReplay.advanceRup certDb 51363 [(44779,145), (46813,201), (7370,272), (7416,328), (44602,512)] (by decide +kernel)
private theorem r51364 : OptReplay.Span certDb 51364 51365 :=
  OptReplay.advanceRup certDb 51364 [(6856,79), (48310,22), (32550,31), (37117,87), (35024,127), (49275,255), (1249,204), (7443,248), (957,213), (868,237), (928,221), (897,229), (803,225), (808,209), (1252,214), (1261,238), (7430,480), (7419,464), (51358,231), (51243,166), (7431,352), (41279,158), (46578,143), (51359,151), (51361,312), (51363,177), (41271,304), (41921,217), (19541,361), (7426,472), (7520,488), (2395,512)] (by decide +kernel)
private theorem r51365 : OptReplay.Span certDb 51365 51366 :=
  OptReplay.advanceRup certDb 51365 [(41271,304), (41921,217), (51362,353), (43919,345), (7427,512)] (by decide +kernel)
private theorem r51366 : OptReplay.Span certDb 51366 51367 :=
  OptReplay.advanceRup certDb 51366 [(51365,176), (44779,145), (44778,185), (7370,272), (7404,440), (716,305), (544,361), (44602,329), (21379,432), (7520,488), (45053,385), (19106,481), (23589,465), (58,505), (45741,473), (34794,512)] (by decide +kernel)
private theorem r51367 : OptReplay.Span certDb 51367 51368 :=
  OptReplay.advanceRup certDb 51367 [(5808,239), (6101,167), (1261,236), (1240,164), (5649,512)] (by decide +kernel)
private theorem r51368 : OptReplay.Span certDb 51368 51369 :=
  OptReplay.advanceRup certDb 51368 [(23631,363), (427,299), (24480,355), (34781,283), (424,339), (7333,94), (510,319), (27535,335), (27344,498), (7548,404), (36795,485), (1254,474), (28486,483), (1242,426), (27415,467), (50380,267), (7504,330), (7463,274), (26815,307), (36522,315), (24153,290), (13969,62), (35024,127), (1152,39), (37117,87), (32550,31), (13940,102), (50260,7), (23547,111), (48310,22), (25084,119), (28378,55), (6856,79), (51241,199), (51314,196), (51330,257), (41299,128), (51357,377), (51364,206), (51351,247), (1264,244), (33821,205), (51346,223), (33854,175), (39520,189), (33781,214), (45001,255), (45814,151), (7443,248), (51366,313), (51367,191), (44229,143), (7405,184), (47469,137), (50895,145), (44778,177), (7360,264), (7370,272), (41271,304), (25753,512)] (by decide +kernel)
private theorem r51369 : OptReplay.Span certDb 51369 51370 :=
  OptReplay.advanceRup certDb 51369 [(7333,94), (27535,335), (34781,283), (24480,355), (51368,322), (690,275), (35807,331), (48378,291), (7324,78), (7296,38), (1148,31), (41374,103), (13940,512)] (by decide +kernel)
private theorem r51370 : OptReplay.Span certDb 51370 51371 :=
  OptReplay.advanceRup certDb 51370 [(7443,248), (47469,137), (50895,145), (44778,177), (805,217), (7370,272), (41917,161), (41271,304), (7427,344), (7426,472), (41297,296), (44661,329), (4931,289), (32291,352), (23894,361), (7508,456), (7478,416), (7520,488), (2422,512)] (by decide +kernel)
private theorem r51371 : OptReplay.Span certDb 51371 51372 :=
  OptReplay.advanceRup certDb 51371 [(812,153), (41271,304), (41921,217), (7371,144), (44661,329), (50993,337), (7426,472), (7508,456), (47456,465), (39226,433), (1696,425), (50365,512)] (by decide +kernel)
private theorem r51372 : OptReplay.Span certDb 51372 51373 :=
  OptReplay.advanceRup certDb 51372 [(49275,255), (7443,248), (49928,175), (50443,151), (51370,185), (51371,176), (44779,145), (46813,201), (7370,272), (7416,328), (30660,337), (36309,305), (49277,361), (41933,344), (47456,465), (21379,432), (7520,488), (31125,289), (36810,417), (7478,512)] (by decide +kernel)
private theorem r51373 : OptReplay.Span certDb 51373 51374 :=
  OptReplay.advanceRup certDb 51373 [(49275,255), (48823,143), (41285,150), (51244,230), (7425,246), (7368,158), (46618,512)] (by decide +kernel)
private theorem r51374 : OptReplay.Span certDb 51374 51375 :=
  OptReplay.advanceRup certDb 51374 [(49050,158), (46618,231), (5618,191), (1258,228), (1246,188), (5984,512)] (by decide +kernel)
private theorem r51375 : OptReplay.Span certDb 51375 51376 :=
  OptReplay.advanceRup certDb 51375 [(50443,151), (49275,255), (7524,504), (7443,248), (51372,256), (808,209), (50983,272), (7419,464), (662,337), (47456,512)] (by decide +kernel)
private theorem r51376 : OptReplay.Span certDb 51376 51377 :=
  OptReplay.advanceRup certDb 51376 [(50983,272), (35985,305), (48788,265), (34914,353), (3638,369), (41271,176), (7360,136), (26690,313), (46579,512)] (by decide +kernel)
private theorem r51377 : OptReplay.Span certDb 51377 51378 :=
  OptReplay.advanceRup certDb 51377 [(1030,169), (42502,225), (23959,201), (49018,209), (7431,352), (7416,328), (41277,296), (3661,345), (29729,512)] (by decide +kernel)
private theorem r51378 : OptReplay.Span certDb 51378 51379 :=
  OptReplay.advanceRup certDb 51378 [(3684,353), (40115,297), (7431,224), (50719,512)] (by decide +kernel)
private theorem r51379 : OptReplay.Span certDb 51379 51380 :=
  OptReplay.advanceRup certDb 51379 [(51378,265), (7360,136), (42502,225), (23959,201), (51377,304), (7431,352), (7416,328), (575,512)] (by decide +kernel)
private theorem r51380 : OptReplay.Span certDb 51380 51381 :=
  OptReplay.advanceRup certDb 51380 [(27535,335), (41271,304), (30923,345), (7427,216), (50727,512)] (by decide +kernel)
private theorem r51381 : OptReplay.Span certDb 51381 51382 :=
  OptReplay.advanceRup certDb 51381 [(49275,255), (51274,337), (51379,512)] (by decide +kernel)
private theorem r51382 : OptReplay.Span certDb 51382 51383 :=
  OptReplay.advanceRup certDb 51382 [(49952,47), (51373,214), (49928,175), (1243,172), (50443,151), (49275,255), (36429,221), (41374,103), (510,319), (27535,335), (1258,228), (51243,166), (41279,158), (44971,190), (36329,189), (897,205), (867,237), (36811,213), (5439,253), (5667,149), (36976,156), (50990,143), (37100,141), (51375,376), (51376,257), (51380,176), (51381,273), (32297,345), (7370,144), (7427,216), (48511,201), (49927,512)] (by decide +kernel)
private theorem r51383 : OptReplay.Span certDb 51383 51384 :=
  OptReplay.advanceRup certDb 51383 [(49275,255), (27535,335), (50983,257), (50994,433), (32297,345), (7370,144), (51380,176), (21379,304), (7427,216), (852,241), (48511,201), (35371,225), (22864,161), (21809,232), (50993,337), (44958,321), (7448,512)] (by decide +kernel)
private theorem r51384 : OptReplay.Span certDb 51384 51385 :=
  OptReplay.advanceRup certDb 51384 [(997,193), (974,209), (50895,185), (44779,249), (22864,161), (48523,369), (14076,512)] (by decide +kernel)
private theorem r51385 : OptReplay.Span certDb 51385 51386 :=
  OptReplay.advanceRup certDb 51385 [(510,319), (50728,137), (14076,248), (41920,185), (35082,241), (41297,296), (42165,409), (50449,433), (36622,321), (39852,512)] (by decide +kernel)
private theorem r51386 : OptReplay.Span certDb 51386 51387 :=
  OptReplay.advanceRup certDb 51386 [(510,319), (27535,335), (27415,467), (7419,464), (41889,385), (51385,368), (31091,305), (42725,297), (27376,353), (23881,281), (31122,337), (41314,153), (38543,168), (50719,225), (41283,248), (811,512)] (by decide +kernel)
private theorem r51387 : OptReplay.Span certDb 51387 51388 :=
  OptReplay.advanceRup certDb 51387 [(510,319), (7381,288), (51386,208), (808,249), (48609,232), (6142,185), (23764,137), (41906,321), (41297,296), (39852,512)] (by decide +kernel)
private theorem r51388 : OptReplay.Span certDb 51388 51389 :=
  OptReplay.advanceRup certDb 51388 [(1011,185), (41908,249), (6079,209), (7404,440), (14076,368), (7419,464), (50976,304), (31091,512)] (by decide +kernel)
private theorem r51389 : OptReplay.Span certDb 51389 51390 :=
  OptReplay.advanceRup certDb 51389 [(7427,216), (51373,214), (49928,175), (49275,255), (510,319), (27535,335), (7416,328), (51384,145), (51387,512)] (by decide +kernel)
private theorem r51390 : OptReplay.Span certDb 51390 51391 :=
  OptReplay.advanceRup certDb 51390 [(51373,214), (49928,175), (510,319), (27415,467), (50207,419), (7427,216), (51388,161), (51389,200), (48511,145), (50721,296), (6085,185), (3725,321), (32294,328), (39852,512)] (by decide +kernel)
private theorem r51391 : OptReplay.Span certDb 51391 51392 :=
  OptReplay.advanceRup certDb 51391 [(51373,214), (49928,175), (51390,344), (30923,305), (25226,313), (26665,361), (21379,432), (7520,488), (45069,457), (7508,328), (3661,353), (46932,297), (50719,225), (7430,480), (201,417), (115,497), (21390,512)] (by decide +kernel)
private theorem r51392 : OptReplay.Span certDb 51392 51393 :=
  OptReplay.advanceRup certDb 51392 [(32449,345), (35985,305), (49485,361), (3638,369), (7427,216), (21379,432), (7520,488), (41920,185), (7404,440), (47684,400), (40381,512)] (by decide +kernel)
private theorem r51393 : OptReplay.Span certDb 51393 51394 :=
  OptReplay.advanceRup certDb 51393 [(51373,214), (50443,151), (49928,175), (36429,221), (41374,103), (27535,335), (27415,467), (50207,419), (1246,190), (5785,167), (49488,159), (1237,156), (43544,149), (17519,237), (50236,141), (41289,180), (835,213), (49287,253), (903,229), (8576,133), (51375,376), (51383,272), (51392,257), (51380,176), (51391,512)] (by decide +kernel)
private theorem r51394 : OptReplay.Span certDb 51394 51395 :=
  OptReplay.advanceRup certDb 51394 [(41975,265), (25226,313), (7360,136), (7405,184), (38612,512)] (by decide +kernel)
private theorem r51395 : OptReplay.Span certDb 51395 51396 :=
  OptReplay.advanceRup certDb 51395 [(510,319), (51394,345), (7427,216), (50687,185), (7405,312), (45761,369), (3730,265), (50728,137), (7360,512)] (by decide +kernel)
private theorem r51396 : OptReplay.Span certDb 51396 51397 :=
  OptReplay.advanceRup certDb 51396 [(7524,504), (51372,512)] (by decide +kernel)
private theorem r51397 : OptReplay.Span certDb 51397 51398 :=
  OptReplay.advanceRup certDb 51397 [(50443,151), (49928,175), (510,319), (27535,335), (51396,376), (51394,345), (51395,273), (7427,216), (50687,185), (50994,433), (7405,312), (21379,304), (50974,321), (50087,512)] (by decide +kernel)
private theorem r51398 : OptReplay.Span certDb 51398 51399 :=
  OptReplay.advanceRup certDb 51398 [(35985,305), (48788,265), (34914,353), (21379,432), (7360,136), (46579,312), (50994,272), (3626,369), (31740,512)] (by decide +kernel)
private theorem r51399 : OptReplay.Span certDb 51399 51400 :=
  OptReplay.advanceRup certDb 51399 [(50443,151), (41280,158), (49275,255), (510,319), (51397,256), (51398,377), (7524,504), (7443,248), (808,209), (44779,145), (7419,464), (7370,272), (47456,336), (662,512)] (by decide +kernel)
private theorem r51400 : OptReplay.Span certDb 51400 51401 :=
  OptReplay.advanceRup certDb 51400 [(7405,184), (49275,255), (41326,321), (50705,512)] (by decide +kernel)
private theorem r51401 : OptReplay.Span certDb 51401 51402 :=
  OptReplay.advanceRup certDb 51401 [(41374,103), (51373,214), (49952,47), (49928,175), (1243,172), (51374,247), (50443,151), (36429,221), (510,319), (27535,335), (27415,467), (50207,419), (51382,230), (51393,188), (5688,213), (48978,166), (1004,181), (5785,191), (50990,143), (51399,177), (41271,304), (7400,432), (50994,272), (716,313), (51400,257), (51380,377), (51396,512)] (by decide +kernel)
private theorem r51402 : OptReplay.Span certDb 51402 51403 :=
  OptReplay.advanceRup certDb 51402 [(41271,304), (51373,214), (49928,175), (1246,188), (44242,166), (50988,143), (1004,181), (51400,312), (8886,156), (7400,432), (716,273), (35014,133), (7470,400), (7346,384), (1748,512)] (by decide +kernel)
private theorem r51403 : OptReplay.Span certDb 51403 51404 :=
  OptReplay.advanceRup certDb 51403 [(49275,255), (41299,256), (35985,377), (7443,248), (25752,265), (47521,231), (7360,136), (1258,228), (36329,189), (50715,313), (50713,353), (5986,181), (901,133), (5667,149), (7431,224), (7400,432), (7346,384), (802,153), (1748,401), (1635,497), (14034,440), (24071,512)] (by decide +kernel)
private theorem r51404 : OptReplay.Span certDb 51404 51405 :=
  OptReplay.advanceRup certDb 51404 [(41299,256), (51373,214), (49928,175), (1243,172), (51374,247), (49275,255), (41271,304), (35985,377), (7524,504), (7443,248), (51402,190), (51403,142), (38836,167), (50238,159), (37568,165), (48978,189), (1237,156), (43544,149), (50236,141), (41289,180), (835,213), (8576,133), (7346,384), (66,465), (7419,208), (807,169), (804,217), (49796,473), (7426,512)] (by decide +kernel)
private theorem r51405 : OptReplay.Span certDb 51405 51406 :=
  OptReplay.advanceRup certDb 51405 [(49928,175), (1243,172), (38836,167), (50238,159), (48978,189), (1237,156), (43544,149), (41289,180), (835,213), (903,229), (8576,133), (7346,384), (61,481), (66,465), (7430,224), (7419,208), (5516,512)] (by decide +kernel)
private theorem r51406 : OptReplay.Span certDb 51406 51407 :=
  OptReplay.advanceRup certDb 51406 [(1258,228), (36329,189), (897,205), (867,237), (36811,213), (900,165), (901,133), (5667,149), (36976,156), (36927,141), (7346,384), (66,465), (7419,208), (971,169), (804,217), (49796,473), (7426,512)] (by decide +kernel)
private theorem r51407 : OptReplay.Span certDb 51407 51408 :=
  OptReplay.advanceRup certDb 51407 [(51405,143), (47521,512)] (by decide +kernel)
private theorem r51408 : OptReplay.Span certDb 51408 51409 :=
  OptReplay.advanceRup certDb 51408 [(49928,175), (1243,172), (51374,247), (49275,255), (7524,504), (7443,248), (51406,230), (51407,191), (1246,188), (5688,213), (1004,181), (5668,229), (8886,156), (35014,133), (7346,384), (61,481), (66,465), (7430,224), (7419,208), (5516,512)] (by decide +kernel)
private theorem r51409 : OptReplay.Span certDb 51409 51410 :=
  OptReplay.advanceRup certDb 51409 [(804,209), (5534,169), (5530,201), (41277,512)] (by decide +kernel)
private theorem r51410 : OptReplay.Span certDb 51410 51411 :=
  OptReplay.advanceRup certDb 51410 [(36429,221), (41374,103), (49952,47), (510,319), (27535,335), (51373,214), (49928,175), (50443,151), (1243,172), (51374,247), (1264,244), (50989,238), (51401,129), (41299,256), (51404,176), (51408,376), (26552,337), (32449,345), (35985,305), (445,297), (27489,321), (41911,153), (7427,216), (51409,249), (7350,224), (5994,209), (13996,272), (14076,368), (3638,512)] (by decide +kernel)
private theorem r51411 : OptReplay.Span certDb 51411 51412 :=
  OptReplay.advanceRup certDb 51411 [(50443,151), (49217,239), (40803,158), (44934,512)] (by decide +kernel)
private theorem r51412 : OptReplay.Span certDb 51412 51413 :=
  OptReplay.advanceRup certDb 51412 [(41374,103), (49952,47), (50973,207), (49275,255), (45354,223), (51410,198), (51411,215), (48823,143), (1252,212), (7425,246), (7368,158), (36811,229), (46618,231), (1258,512)] (by decide +kernel)
private theorem r51413 : OptReplay.Span certDb 51413 51414 :=
  OptReplay.advanceRup certDb 51413 [(26552,337), (32449,345), (34914,353), (7420,208), (7427,216), (7431,224), (5994,512)] (by decide +kernel)
private theorem r51414 : OptReplay.Span certDb 51414 51415 :=
  OptReplay.advanceRup certDb 51414 [(51413,377), (7524,504), (7443,248), (24397,409), (41912,153), (7376,512)] (by decide +kernel)
private theorem r51415 : OptReplay.Span certDb 51415 51416 :=
  OptReplay.advanceRup certDb 51415 [(41299,256), (7346,384), (51414,177), (41271,304), (7400,432), (35985,377), (25081,328), (7524,504), (36309,273), (1748,401), (7470,512)] (by decide +kernel)
private theorem r51416 : OptReplay.Span certDb 51416 51417 :=
  OptReplay.advanceRup certDb 51416 [(48823,143), (49275,255), (7524,504), (7443,248), (51224,145), (808,209), (7370,272), (7420,336), (51274,512)] (by decide +kernel)
private theorem r51417 : OptReplay.Span certDb 51417 51418 :=
  OptReplay.advanceRup certDb 51417 [(41271,304), (7400,432), (35985,257), (30923,345), (36555,361), (50993,337), (7427,216), (7520,488), (7420,208), (35117,441), (40561,401), (32086,409), (974,145), (6078,185), (16679,512)] (by decide +kernel)
private theorem r51418 : OptReplay.Span certDb 51418 51419 :=
  OptReplay.advanceRup certDb 51418 [(974,145), (808,249), (39215,216), (47642,232), (5994,225), (7370,272), (23764,137), (7431,352), (7360,264), (3684,512)] (by decide +kernel)
private theorem r51419 : OptReplay.Span certDb 51419 51420 :=
  OptReplay.advanceRup certDb 51419 [(49275,255), (7425,246), (48823,143), (7368,158), (46618,231), (51373,198), (47501,167), (51415,128), (51012,193), (7408,448), (51416,376), (51417,176), (51413,257), (51418,209), (7420,336), (438,345), (50993,305), (51016,273), (7427,216), (7370,144), (26532,329), (48511,201), (7416,512)] (by decide +kernel)
private theorem r51420 : OptReplay.Span certDb 51420 51421 :=
  OptReplay.advanceRup certDb 51420 [(31122,369), (51016,273), (7470,400), (19323,329), (40561,489), (7508,456), (7520,360), (2139,497), (3079,393), (35131,265), (16769,512)] (by decide +kernel)
private theorem r51421 : OptReplay.Span certDb 51421 51422 :=
  OptReplay.advanceRup certDb 51421 [(5838,165), (26481,385), (3148,417), (346,433), (2839,473), (19357,185), (14047,512)] (by decide +kernel)
private theorem r51422 : OptReplay.Span certDb 51422 51423 :=
  OptReplay.advanceRup certDb 51422 [(21379,304), (7400,176), (716,313), (6142,185), (7405,512)] (by decide +kernel)
private theorem r51423 : OptReplay.Span certDb 51423 51424 :=
  OptReplay.advanceRup certDb 51423 [(5839,157), (5838,165), (873,173), (973,169), (48601,153), (7390,424), (7376,408), (51421,401), (7470,272), (51422,432), (345,417), (41431,473), (7426,216), (14047,184), (6078,512)] (by decide +kernel)
private theorem r51424 : OptReplay.Span certDb 51424 51425 :=
  OptReplay.advanceRup certDb 51424 [(873,173), (48823,143), (49275,255), (51012,193), (7408,448), (51423,209), (7420,336), (51274,273), (51420,377), (7470,400), (7524,504), (7443,248), (1735,425), (811,169), (7390,512)] (by decide +kernel)
private theorem r51425 : OptReplay.Span certDb 51425 51426 :=
  OptReplay.advanceRup certDb 51425 [(26552,377), (662,273), (7524,504), (7470,400), (40362,497), (1748,433), (7438,240), (22866,512)] (by decide +kernel)
private theorem r51426 : OptReplay.Span certDb 51426 51427 :=
  OptReplay.advanceRup certDb 51426 [(26481,449), (370,409), (7408,192), (7376,152), (49022,512)] (by decide +kernel)
private theorem r51427 : OptReplay.Span certDb 51427 51428 :=
  OptReplay.advanceRup certDb 51427 [(938,217), (50662,161), (7427,344), (7381,288), (4937,512)] (by decide +kernel)
private theorem r51428 : OptReplay.Span certDb 51428 51429 :=
  OptReplay.advanceRup certDb 51428 [(47012,149), (48823,143), (49275,255), (7425,246), (51373,198), (7368,158), (47501,167), (44692,188), (46618,231), (873,173), (5643,245), (41773,133), (5866,181), (1258,228), (5838,165), (5839,157), (51419,150), (988,191), (51424,129), (41299,256), (7346,384), (51425,337), (7420,208), (51426,401), (7470,272), (51427,193), (7408,448), (33529,417), (7478,288), (40834,376), (5318,305), (51413,177), (41271,512)] (by decide +kernel)
private theorem r51429 : OptReplay.Span certDb 51429 51430 :=
  OptReplay.advanceRup certDb 51429 [(33529,417), (7478,288), (35212,353), (5318,305), (4505,361), (21390,496), (25228,512)] (by decide +kernel)
private theorem r51430 : OptReplay.Span certDb 51430 51431 :=
  OptReplay.advanceRup certDb 51430 [(49275,255), (51429,449), (7408,192), (47385,201), (969,145), (49022,153), (7416,328), (50039,361), (14073,224), (5515,249), (6004,177), (48447,185), (7371,512)] (by decide +kernel)
private theorem r51431 : OptReplay.Span certDb 51431 51432 :=
  OptReplay.advanceRup certDb 51431 [(51430,273), (7470,400), (26481,449), (7408,192), (938,217), (47385,201), (7426,472), (7416,328), (35702,505), (39209,457), (7524,376), (34599,417), (35985,305), (31674,289), (7478,512)] (by decide +kernel)
private theorem r51432 : OptReplay.Span certDb 51432 51433 :=
  OptReplay.advanceRup certDb 51432 [(48823,143), (49275,255), (41299,256), (7346,384), (41326,321), (51431,209), (7420,336), (26552,377), (662,273), (7524,504), (7470,400), (35701,425), (61,481), (26481,449), (7390,168), (7430,224), (7408,192), (50938,512)] (by decide +kernel)
private theorem r51433 : OptReplay.Span certDb 51433 51434 :=
  OptReplay.advanceRup certDb 51433 [(970,209), (51283,337), (7420,512)] (by decide +kernel)
private theorem r51434 : OptReplay.Span certDb 51434 51435 :=
  OptReplay.advanceRup certDb 51434 [(51002,161), (7381,288), (48823,143), (49275,255), (742,265), (7360,136), (1044,145), (51433,193), (7408,448), (47470,249), (40561,489), (7443,376), (7520,360), (49485,512)] (by decide +kernel)
private theorem r51435 : OptReplay.Span certDb 51435 51436 :=
  OptReplay.advanceRup certDb 51435 [(7420,208), (7448,320), (808,249), (34481,377), (7443,512)] (by decide +kernel)
private theorem r51436 : OptReplay.Span certDb 51436 51437 :=
  OptReplay.advanceRup certDb 51436 [(51282,192), (997,145), (51283,512)] (by decide +kernel)
private theorem r51437 : OptReplay.Span certDb 51437 51438 :=
  OptReplay.advanceRup certDb 51437 [(48823,143), (49275,255), (7470,400), (51434,257), (51436,337), (7420,208), (51435,361), (970,193), (7520,488), (7408,448), (40561,512)] (by decide +kernel)
private theorem r51438 : OptReplay.Span certDb 51438 51439 :=
  OptReplay.advanceRup certDb 51438 [(973,169), (51422,432), (7390,424), (41431,473), (45730,512)] (by decide +kernel)
private theorem r51439 : OptReplay.Span certDb 51439 51440 :=
  OptReplay.advanceRup certDb 51439 [(7520,488), (51438,209), (7420,336), (25732,305), (5059,313), (5067,297), (41271,176), (7405,184), (7490,376), (45831,353), (1012,153), (44778,249), (51352,225), (3711,281), (41283,512)] (by decide +kernel)
private theorem r51440 : OptReplay.Span certDb 51440 51441 :=
  OptReplay.advanceRup certDb 51440 [(544,313), (546,265), (542,321), (7405,184), (14040,216), (7360,136), (21714,512)] (by decide +kernel)
private theorem r51441 : OptReplay.Span certDb 51441 51442 :=
  OptReplay.advanceRup certDb 51441 [(48823,143), (51312,161), (7381,288), (51440,361), (7520,488), (51439,256), (51438,209), (662,337), (7420,512)] (by decide +kernel)
private theorem r51442 : OptReplay.Span certDb 51442 51443 :=
  OptReplay.advanceRup certDb 51442 [(40008,22), (1047,119), (35024,63), (32527,38), (41374,103), (1055,31), (40848,7), (42652,111), (49952,47), (50973,207), (49275,255), (7463,266), (36429,221), (42005,55), (1252,212), (41269,174), (47012,149), (48791,239), (1261,236), (51428,222), (38988,191), (32459,181), (1246,188), (41596,245), (873,173), (48322,246), (41773,133), (782,253), (819,167), (44164,230), (5581,199), (46618,159), (1237,156), (44163,141), (5839,229), (51432,128), (51437,272), (51441,449), (7408,192), (997,145), (51433,512)] (by decide +kernel)
private theorem r51443 : OptReplay.Span certDb 51443 51444 :=
  OptReplay.advanceRup certDb 51443 [(1246,188), (33431,149), (1004,181), (7354,212), (36033,156), (6127,512)] (by decide +kernel)
private theorem r51444 : OptReplay.Span certDb 51444 51445 :=
  OptReplay.advanceRup certDb 51444 [(873,237), (1261,238), (42318,247), (8901,230), (1264,244), (5785,167), (48978,512)] (by decide +kernel)
private theorem r51445 : OptReplay.Span certDb 51445 51446 :=
  OptReplay.advanceRup certDb 51445 [(38988,223), (51444,189), (44692,247), (22860,236), (7387,164), (1264,244), (5655,512)] (by decide +kernel)
private theorem r51446 : OptReplay.Span certDb 51446 51447 :=
  OptReplay.advanceRup certDb 51446 [(7333,94), (510,319), (27535,335), (27344,498), (1254,474), (2025,403), (7548,404), (36795,485), (28486,483), (1242,426), (27415,467), (50207,419), (46540,395), (51369,379), (7512,338), (24101,331), (7345,126), (48786,307), (649,323), (653,275), (652,299), (7324,78), (34967,87), (40008,22), (40848,7), (35024,63), (1047,119), (42005,55), (1055,31), (42652,111), (32527,38), (13969,314), (49952,47), (41374,103), (36429,221), (4390,363), (34983,354), (39188,283), (50973,207), (572,291), (51412,197), (51442,214), (49928,175), (50443,151), (1243,172), (51445,191), (1246,188), (51443,132), (1004,181), (35014,157), (36033,512)] (by decide +kernel)
private theorem r51447 : OptReplay.Span certDb 51447 51448 :=
  OptReplay.advanceRup certDb 51447 [(26696,63), (1246,188), (24611,87), (46555,55), (964,213), (50237,149), (1004,181), (35014,157), (1252,214), (50447,151), (1234,22), (8886,30), (6998,512)] (by decide +kernel)
private theorem r51448 : OptReplay.Span certDb 51448 51449 :=
  OptReplay.advanceRup certDb 51448 [(1234,148), (41280,158), (47012,213), (1007,181), (5991,229), (1252,214), (7396,204), (1258,230), (34156,252), (50210,164), (8529,512)] (by decide +kernel)
private theorem r51449 : OptReplay.Span certDb 51449 51450 :=
  OptReplay.advanceRup certDb 51449 [(51447,173), (26696,63), (1246,188), (24611,87), (46555,55), (46559,111), (1151,39), (1147,79), (48310,103), (47463,223), (51448,150), (50442,215), (1252,212), (41773,237), (1261,238), (21804,175), (41269,206), (33087,157), (33742,231), (1258,228), (42181,205), (44843,512)] (by decide +kernel)
private theorem r51450 : OptReplay.Span certDb 51450 51451 :=
  OptReplay.advanceRup certDb 51450 [(1252,212), (41773,237), (1261,238), (21804,175), (33813,204), (814,247), (41269,206), (33836,244), (33518,512)] (by decide +kernel)
private theorem r51451 : OptReplay.Span certDb 51451 51452 :=
  OptReplay.advanceRup certDb 51451 [(910,225), (50807,297), (7431,352), (7430,480), (51336,377), (51323,433), (43674,305), (21379,512)] (by decide +kernel)
private theorem r51452 : OptReplay.Span certDb 51452 51453 :=
  OptReplay.advanceRup certDb 51452 [(28486,483), (27415,467), (46540,395), (51274,337), (7510,464), (51451,193), (7408,448), (51007,312), (51006,289), (51260,497), (26341,377), (23413,512)] (by decide +kernel)
private theorem r51453 : OptReplay.Span certDb 51453 51454 :=
  OptReplay.advanceRup certDb 51453 [(27535,335), (1242,426), (27415,467), (46540,395), (7510,464), (7448,320), (51248,168), (51260,497), (47563,329), (23413,376), (7416,200), (51380,176), (983,512)] (by decide +kernel)
private theorem r51454 : OptReplay.Span certDb 51454 51455 :=
  OptReplay.advanceRup certDb 51454 [(28486,483), (1242,426), (27415,467), (51453,336), (51341,377), (7443,248), (811,169), (803,225), (7390,424), (7430,480), (2663,393), (2660,441), (196,457), (38689,433), (44737,489), (1684,505), (48380,512)] (by decide +kernel)
private theorem r51455 : OptReplay.Span certDb 51455 51456 :=
  OptReplay.advanceRup certDb 51455 [(510,319), (27535,335), (1242,426), (27415,467), (46540,395), (5660,229), (8568,141), (51452,273), (51454,449), (7408,192), (997,145), (910,225), (7431,352), (7430,480), (51336,377), (21603,185), (7443,248), (7405,312), (41589,201), (41930,217), (7416,328), (7427,344), (47563,321), (44772,369), (20216,512)] (by decide +kernel)
private theorem r51456 : OptReplay.Span certDb 51456 51457 :=
  OptReplay.advanceRup certDb 51456 [(1246,188), (510,319), (27535,335), (1242,426), (27415,467), (46540,395), (49959,143), (45795,223), (51450,214), (45001,255), (49928,175), (45814,207), (48998,238), (822,247), (50006,231), (1249,204), (7368,158), (1264,244), (50878,157), (33282,181), (33281,221), (51455,213), (34074,252), (33410,229), (5406,149), (33749,141), (51452,273), (51454,449), (7408,192), (997,145), (910,225), (7431,352), (7430,480), (51336,377), (21603,185), (7443,248), (7405,312), (41589,201), (41930,217), (7416,328), (7427,344), (47563,321), (44772,369), (20216,512)] (by decide +kernel)
private theorem r51457 : OptReplay.Span certDb 51457 51458 :=
  OptReplay.advanceRup certDb 51457 [(7370,144), (997,193), (974,209), (1044,137), (7408,448), (7419,464), (7360,264), (51260,497), (18582,425), (7390,168), (811,249), (1029,161), (48520,216), (7443,376), (41297,296), (32297,345), (443,313), (50435,305), (3633,369), (45756,512)] (by decide +kernel)
private theorem r51458 : OptReplay.Span certDb 51458 51459 :=
  OptReplay.advanceRup certDb 51458 [(1246,188), (33431,149), (28486,483), (1249,204), (33513,213), (49121,253), (35103,231), (49113,229), (51457,272), (51452,220), (34390,244), (5638,237), (47593,157), (5678,181), (48537,512)] (by decide +kernel)
private theorem r51459 : OptReplay.Span certDb 51459 51460 :=
  OptReplay.advanceRup certDb 51459 [(41280,158), (45001,255), (49928,175), (44934,238), (46578,143), (41292,166), (51458,206), (40420,199), (33074,212), (51351,247), (1264,244), (33518,512)] (by decide +kernel)
private theorem r51460 : OptReplay.Span certDb 51460 51461 :=
  OptReplay.advanceRup certDb 51460 [(41299,128), (51036,127), (7345,378), (23631,363), (427,299), (24480,355), (34781,283), (424,339), (1151,39), (45746,7), (7271,46), (24611,87), (46555,55), (26696,63), (46559,111), (1147,79), (510,319), (27535,335), (1242,426), (1246,188), (51447,173), (51449,22), (6998,31), (35839,102), (25097,119), (51456,151), (41280,158), (51459,215), (1252,212), (45870,246), (33513,205), (41773,237), (33824,512)] (by decide +kernel)
private theorem r51461 : OptReplay.Span certDb 51461 51462 :=
  OptReplay.advanceRup certDb 51461 [(36056,205), (1249,512)] (by decide +kernel)
private theorem r51462 : OptReplay.Span certDb 51462 51463 :=
  OptReplay.advanceRup certDb 51462 [(48823,143), (1252,212), (41285,198), (47012,149), (50224,255), (30409,223), (40803,158), (987,167), (6150,207), (41292,174), (51461,512)] (by decide +kernel)
private theorem r51463 : OptReplay.Span certDb 51463 51464 :=
  OptReplay.advanceRup certDb 51463 [(1147,79), (1151,39), (26696,63), (24611,87), (51462,214), (49928,175), (41292,142), (50238,159), (1240,164), (1032,141), (46555,55), (46559,111), (1234,22), (47070,237), (7365,244), (6998,31), (33276,512)] (by decide +kernel)
private theorem r51464 : OptReplay.Span certDb 51464 51465 :=
  OptReplay.advanceRup certDb 51464 [(1151,39), (1240,164), (51463,148), (47012,213), (48832,188), (6062,221), (47067,245), (8529,253), (7424,512)] (by decide +kernel)
private theorem r51465 : OptReplay.Span certDb 51465 51466 :=
  OptReplay.advanceRup certDb 51465 [(47012,213), (48832,188), (47058,229), (43686,252), (50210,164), (8529,512)] (by decide +kernel)
private theorem r51466 : OptReplay.Span certDb 51466 51467 :=
  OptReplay.advanceRup certDb 51466 [(1264,244), (35264,157), (33850,189), (42330,181), (7374,512)] (by decide +kernel)
private theorem r51467 : OptReplay.Span certDb 51467 51468 :=
  OptReplay.advanceRup certDb 51467 [(7397,252), (48918,512)] (by decide +kernel)
private theorem r51468 : OptReplay.Span certDb 51468 51469 :=
  OptReplay.advanceRup certDb 51468 [(1242,426), (27415,467), (7510,464), (51248,168), (51260,497), (51312,161), (1030,137), (23413,376), (41297,296), (7360,264), (40115,512)] (by decide +kernel)
private theorem r51469 : OptReplay.Span certDb 51469 51470 :=
  OptReplay.advanceRup certDb 51469 [(49928,175), (45001,255), (28486,483), (1242,426), (27415,467), (51274,337), (51468,449), (7408,192), (997,145), (910,225), (7431,352), (7430,480), (51336,377), (21603,185), (51323,433), (41589,201), (21379,304), (7416,328), (575,512)] (by decide +kernel)
private theorem r51470 : OptReplay.Span certDb 51470 51471 :=
  OptReplay.advanceRup certDb 51470 [(49928,175), (45001,255), (27535,335), (778,229), (33749,141), (51469,273), (7370,144), (51454,449), (997,193), (7408,512)] (by decide +kernel)
private theorem r51471 : OptReplay.Span certDb 51471 51472 :=
  OptReplay.advanceRup certDb 51471 [(1147,79), (1151,39), (26696,63), (24611,87), (51462,214), (49928,175), (45001,255), (46555,55), (45746,7), (27535,335), (1249,204), (51464,166), (5617,247), (922,223), (51465,149), (1234,22), (50327,238), (6998,31), (50990,143), (40052,158), (5785,231), (25097,119), (1264,244), (42694,237), (35264,157), (50604,173), (51467,188), (33281,221), (33282,181), (51470,253), (34167,212), (5660,229), (8568,141), (51469,273), (7370,144), (51454,449), (997,193), (7408,512)] (by decide +kernel)
private theorem r51472 : OptReplay.Span certDb 51472 51473 :=
  OptReplay.advanceRup certDb 51472 [(24611,87), (26696,63), (46559,111), (1151,39), (1147,79), (51462,214), (51471,206), (5808,239), (6101,167), (1261,236), (1240,164), (47589,253), (47592,157), (904,229), (43689,212), (39628,512)] (by decide +kernel)
private theorem r51473 : OptReplay.Span certDb 51473 51474 :=
  OptReplay.advanceRup certDb 51473 [(41299,128), (51036,127), (7345,378), (23631,363), (427,299), (24480,355), (34781,283), (424,339), (24611,87), (46559,111), (1151,39), (1147,79), (51460,190), (51472,150), (44857,247), (863,239), (1261,236), (48998,215), (47592,157), (1252,212), (40029,159), (1237,30), (5863,205), (6998,23), (1249,206), (48310,103), (5949,231), (40502,512)] (by decide +kernel)
private theorem r51474 : OptReplay.Span certDb 51474 51475 :=
  OptReplay.advanceRup certDb 51474 [(8532,141), (50157,512)] (by decide +kernel)
private theorem r51475 : OptReplay.Span certDb 51475 51476 :=
  OptReplay.advanceRup certDb 51475 [(961,213), (1252,214), (6101,191), (43689,252), (1246,188), (49282,180), (51474,512)] (by decide +kernel)
private theorem r51476 : OptReplay.Span certDb 51476 51477 :=
  OptReplay.advanceRup certDb 51476 [(868,237), (5467,157), (48918,188), (5466,512)] (by decide +kernel)
private theorem r51477 : OptReplay.Span certDb 51477 51478 :=
  OptReplay.advanceRup certDb 51477 [(24611,87), (46555,55), (26696,63), (46559,111), (1151,39), (1147,79), (51036,127), (51473,196), (961,213), (992,165), (1240,166), (51475,207), (1249,204), (868,237), (928,221), (1261,238), (51476,253), (43686,191), (7424,244), (51449,22), (35055,151), (5692,181), (45807,157), (6998,31), (8886,512)] (by decide +kernel)
private theorem r51478 : OptReplay.Span certDb 51478 51479 :=
  OptReplay.advanceRup certDb 51478 [(24611,87), (26696,63), (957,213), (928,221), (897,229), (7424,244), (7355,156), (5693,165), (6165,189), (48360,191), (1246,512)] (by decide +kernel)
private theorem r51479 : OptReplay.Span certDb 51479 51480 :=
  OptReplay.advanceRup certDb 51479 [(24611,87), (46555,55), (26696,63), (46559,111), (1147,79), (45746,7), (51478,205), (1249,206), (43689,212), (47012,149), (47538,189), (36811,229), (1246,190), (7355,156), (40418,175), (43577,247), (6125,181), (33090,159), (36486,239), (8894,214), (8877,230), (1261,236), (48998,151), (19186,22), (41289,30), (6998,512)] (by decide +kernel)
private theorem r51480 : OptReplay.Span certDb 51480 51481 :=
  OptReplay.advanceRup certDb 51480 [(33742,231), (45880,247), (42061,223), (36486,191), (1246,188), (47538,213), (991,149), (5401,245), (5466,205), (5438,229), (1252,214), (50244,151), (1264,118), (1258,102), (1234,22), (6510,512)] (by decide +kernel)
private theorem r51481 : OptReplay.Span certDb 51481 51482 :=
  OptReplay.advanceRup certDb 51481 [(45746,7), (6998,31), (25097,512)] (by decide +kernel)
private theorem r51482 : OptReplay.Span certDb 51482 51483 :=
  OptReplay.advanceRup certDb 51482 [(24611,87), (26696,63), (46559,111), (1147,79), (51479,252), (43682,237), (1261,238), (51480,207), (1249,204), (957,213), (897,229), (5467,157), (5397,245), (5466,189), (1252,214), (50012,151), (1246,190), (33357,247), (5794,223), (44601,118), (51481,23), (48310,103), (1234,148), (1258,230), (6167,181), (49488,159), (37183,512)] (by decide +kernel)
private theorem r51483 : OptReplay.Span certDb 51483 51484 :=
  OptReplay.advanceRup certDb 51483 [(49275,255), (7425,214), (49928,175), (7370,144), (51454,449), (997,193), (7408,512)] (by decide +kernel)
private theorem r51484 : OptReplay.Span certDb 51484 51485 :=
  OptReplay.advanceRup certDb 51484 [(811,169), (23607,241), (7390,424), (7438,496), (47031,512)] (by decide +kernel)
private theorem r51485 : OptReplay.Span certDb 51485 51486 :=
  OptReplay.advanceRup certDb 51485 [(49275,255), (7425,214), (49928,175), (7408,192), (970,209), (7419,464), (51484,249), (7443,376), (51380,176), (5769,241), (38537,153), (50131,137), (7438,496), (7376,408), (7359,392), (47031,425), (50405,512)] (by decide +kernel)
private theorem r51486 : OptReplay.Span certDb 51486 51487 :=
  OptReplay.advanceRup certDb 51486 [(47012,213), (49275,255), (8895,180), (37404,221), (838,245), (51485,448), (51273,145), (51312,161), (7381,288), (51006,313), (7500,440), (35117,489), (243,473), (7520,360), (7426,216), (546,265), (7460,392), (3138,425), (3140,409), (2147,497), (7390,168), (7376,152), (7438,240), (50882,193), (48402,512)] (by decide +kernel)
private theorem r51487 : OptReplay.Span certDb 51487 51488 :=
  OptReplay.advanceRup certDb 51487 [(49275,255), (7425,214), (49928,175), (811,249), (39028,177), (7443,376), (51380,512)] (by decide +kernel)
private theorem r51488 : OptReplay.Span certDb 51488 51489 :=
  OptReplay.advanceRup certDb 51488 [(28486,483), (1242,426), (27415,467), (7438,240), (51487,169), (7390,424), (51248,336), (18582,465), (19378,392), (51341,377), (42024,504), (46581,512)] (by decide +kernel)
private theorem r51489 : OptReplay.Span certDb 51489 51490 :=
  OptReplay.advanceRup certDb 51489 [(7510,336), (7419,208), (51341,377), (808,249), (7443,512)] (by decide +kernel)
private theorem r51490 : OptReplay.Span certDb 51490 51491 :=
  OptReplay.advanceRup certDb 51490 [(1242,426), (27415,467), (49275,255), (47012,213), (51489,464), (43539,157), (7425,214), (50442,151), (49928,175), (44738,173), (28486,483), (46540,395), (1258,230), (50210,164), (49894,141), (51483,272), (51486,166), (5785,239), (49055,245), (51485,448), (51005,401), (51260,497), (7438,240), (51488,192), (5769,177), (23607,249), (51380,377), (7443,512)] (by decide +kernel)
private theorem r51491 : OptReplay.Span certDb 51491 51492 :=
  OptReplay.advanceRup certDb 51491 [(1242,426), (27415,467), (49275,255), (47012,213), (51489,464), (7425,214), (49928,175), (44738,173), (28486,483), (5665,245), (43645,141), (51485,448), (277,401), (51260,497), (7438,240), (51488,192), (5769,177), (23607,249), (51380,377), (7443,512)] (by decide +kernel)
private theorem r51492 : OptReplay.Span certDb 51492 51493 :=
  OptReplay.advanceRup certDb 51492 [(43539,157), (51491,229), (50210,164), (1258,230), (47012,213), (51490,188), (49488,159), (5702,245), (5869,237), (1007,181), (1261,238), (37183,512)] (by decide +kernel)
private theorem r51493 : OptReplay.Span certDb 51493 51494 :=
  OptReplay.advanceRup certDb 51493 [(44738,173), (7288,30), (48310,103), (510,319), (27535,335), (28486,483), (1242,426), (27415,467), (49275,255), (7425,214), (49928,175), (50442,151), (1234,148), (47012,213), (43539,157), (51489,464), (51491,229), (1258,230), (50210,164), (51483,272), (42307,199), (51492,191), (49808,221), (47502,245), (1246,188), (44242,166), (34388,141), (44230,143), (51485,448), (51249,336), (51007,312), (51260,497), (51341,377), (50993,305), (38017,369), (30660,329), (5059,289), (21379,432), (31222,417), (46243,481), (21411,512)] (by decide +kernel)
private theorem r51494 : OptReplay.Span certDb 51494 51495 :=
  OptReplay.advanceRup certDb 51494 [(36486,239), (49855,167), (1261,236), (1240,164), (17520,512)] (by decide +kernel)
private theorem r51495 : OptReplay.Span certDb 51495 51496 :=
  OptReplay.advanceRup certDb 51495 [(48310,103), (51493,206), (51494,191), (1246,188), (49857,215), (5455,213), (1252,512)] (by decide +kernel)
private theorem r51496 : OptReplay.Span certDb 51496 51497 :=
  OptReplay.advanceRup certDb 51496 [(48310,103), (51495,253), (8904,212), (47012,149), (1234,150), (50013,215), (7425,254), (49275,206), (40510,191), (1246,188), (5861,237), (1261,238), (33742,231), (42181,512)] (by decide +kernel)
private theorem r51497 : OptReplay.Span certDb 51497 51498 :=
  OptReplay.advanceRup certDb 51497 [(48310,103), (51482,197), (24611,87), (46555,55), (26696,63), (46559,111), (1151,39), (1147,79), (45746,7), (51496,222), (47463,190), (922,167), (37182,239), (45690,207), (39305,237), (1261,512)] (by decide +kernel)
private theorem r51498 : OptReplay.Span certDb 51498 51499 :=
  OptReplay.advanceRup certDb 51498 [(24611,87), (47463,190), (33310,512)] (by decide +kernel)
private theorem r51499 : OptReplay.Span certDb 51499 51500 :=
  OptReplay.advanceRup certDb 51499 [(811,169), (803,225), (812,153), (23607,193), (49735,512)] (by decide +kernel)
private theorem r51500 : OptReplay.Span certDb 51500 51501 :=
  OptReplay.advanceRup certDb 51500 [(7408,448), (51248,168), (34987,505), (28581,440), (39028,177), (19457,433), (7400,512)] (by decide +kernel)
private theorem r51501 : OptReplay.Span certDb 51501 51502 :=
  OptReplay.advanceRup certDb 51501 [(866,229), (869,173), (28486,483), (1242,426), (27415,467), (51499,249), (7443,376), (51333,480), (51341,337), (51500,192), (910,225), (21815,217), (5769,177), (21689,137), (7426,472), (42042,512)] (by decide +kernel)
private theorem r51502 : OptReplay.Span certDb 51502 51503 :=
  OptReplay.advanceRup certDb 51502 [(49275,255), (28486,483), (1242,426), (27415,467), (33357,239), (33360,151), (1261,236), (1234,148), (874,189), (42057,245), (869,173), (870,141), (40718,181), (47012,213), (43539,157), (51489,464), (51501,241), (7438,496), (51260,449), (117,473), (7408,192), (47031,425), (7426,216), (50882,169), (7390,512)] (by decide +kernel)
private theorem r51503 : OptReplay.Span certDb 51503 51504 :=
  OptReplay.advanceRup certDb 51503 [(5870,157), (34610,244), (44812,512)] (by decide +kernel)
private theorem r51504 : OptReplay.Span certDb 51504 51505 :=
  OptReplay.advanceRup certDb 51504 [(26696,63), (1147,79), (46559,111), (1151,39), (24611,87), (32970,221), (48310,103), (46555,55), (51498,223), (51502,191), (1246,188), (51503,237), (1261,238), (42181,230), (34017,512)] (by decide +kernel)
private theorem r51505 : OptReplay.Span certDb 51505 51506 :=
  OptReplay.advanceRup certDb 51505 [(48496,190), (43577,512)] (by decide +kernel)
private theorem r51506 : OptReplay.Span certDb 51506 51507 :=
  OptReplay.advanceRup certDb 51506 [(51036,127), (1151,39), (45746,7), (7271,46), (51482,197), (46559,111), (1147,79), (27344,498), (7548,404), (36795,485), (48310,103), (7281,118), (51497,246), (51504,206), (51505,512)] (by decide +kernel)
private theorem r51507 : OptReplay.Span certDb 51507 51508 :=
  OptReplay.advanceRup certDb 51507 [(33074,212), (47975,247), (1264,244), (47554,238), (33518,512)] (by decide +kernel)
private theorem r51508 : OptReplay.Span certDb 51508 51509 :=
  OptReplay.advanceRup certDb 51508 [(780,253), (5685,157), (5660,229), (7355,512)] (by decide +kernel)
private theorem r51509 : OptReplay.Span certDb 51509 51510 :=
  OptReplay.advanceRup certDb 51509 [(27535,335), (1264,244), (47554,238), (50551,158), (46578,143), (51508,213), (1252,214), (7354,148), (49928,175), (43539,157), (5675,221), (5696,173), (5665,229), (840,141), (838,181), (41292,166), (7355,252), (50210,164), (47502,190), (37182,223), (863,151), (5785,231), (51483,272), (51469,512)] (by decide +kernel)
private theorem r51510 : OptReplay.Span certDb 51510 51511 :=
  OptReplay.advanceRup certDb 51510 [(47554,238), (51508,213), (42017,149), (7354,512)] (by decide +kernel)
private theorem r51511 : OptReplay.Span certDb 51511 51512 :=
  OptReplay.advanceRup certDb 51511 [(1252,214), (7354,148), (50012,151), (42017,239), (33788,512)] (by decide +kernel)
private theorem r51512 : OptReplay.Span certDb 51512 51513 :=
  OptReplay.advanceRup certDb 51512 [(926,221), (1261,236), (33788,150), (42704,223), (5417,253), (822,215), (16486,512)] (by decide +kernel)
private theorem r51513 : OptReplay.Span certDb 51513 51514 :=
  OptReplay.advanceRup certDb 51513 [(51512,238), (814,151), (42333,191), (1246,188), (33513,512)] (by decide +kernel)
private theorem r51514 : OptReplay.Span certDb 51514 51515 :=
  OptReplay.advanceRup certDb 51514 [(51036,127), (1151,39), (45746,7), (7271,46), (51482,197), (24611,87), (46555,55), (26696,63), (46559,111), (1147,79), (27344,498), (7548,404), (36795,485), (51506,22), (6998,31), (51481,119), (51507,207), (49275,255), (51509,246), (51510,245), (51511,212), (51513,512)] (by decide +kernel)
private theorem r51515 : OptReplay.Span certDb 51515 51516 :=
  OptReplay.advanceRup certDb 51515 [(51505,102), (40725,215), (48310,22), (28364,119), (1252,212), (47975,512)] (by decide +kernel)
private theorem r51516 : OptReplay.Span certDb 51516 51517 :=
  OptReplay.advanceRup certDb 51516 [(1249,206), (51036,127), (45746,7), (34277,31), (33845,244), (33074,212), (33472,191), (33408,229), (47550,189), (1246,512)] (by decide +kernel)
private theorem r51517 : OptReplay.Span certDb 51517 51518 :=
  OptReplay.advanceRup certDb 51517 [(1249,206), (33061,157), (33781,174), (44799,237), (858,239), (1261,512)] (by decide +kernel)
private theorem r51518 : OptReplay.Span certDb 51518 51519 :=
  OptReplay.advanceRup certDb 51518 [(1240,166), (7387,188), (40422,254), (48493,174), (50397,512)] (by decide +kernel)
private theorem r51519 : OptReplay.Span certDb 51519 51520 :=
  OptReplay.advanceRup certDb 51519 [(7366,140), (46183,512)] (by decide +kernel)
private theorem r51520 : OptReplay.Span certDb 51520 51521 :=
  OptReplay.advanceRup certDb 51520 [(51519,156), (47012,149), (875,173), (42329,181), (5846,229), (44163,189), (44690,512)] (by decide +kernel)
private theorem r51521 : OptReplay.Span certDb 51521 51522 :=
  OptReplay.advanceRup certDb 51521 [(33090,159), (51494,253), (5949,231), (8877,512)] (by decide +kernel)
private theorem r51522 : OptReplay.Span certDb 51522 51523 :=
  OptReplay.advanceRup certDb 51522 [(1246,188), (1261,236), (30860,221), (51518,164), (48491,230), (48493,174), (17622,166), (23606,512)] (by decide +kernel)
private theorem r51523 : OptReplay.Span certDb 51523 51524 :=
  OptReplay.advanceRup certDb 51523 [(51481,23), (48310,103), (24611,87), (46555,55), (26696,63), (46559,111), (1151,39), (1147,79), (45746,7), (47012,149), (1234,150), (50013,215), (51521,191), (47463,223), (7425,254), (51522,238), (33742,231), (35490,159), (1258,228), (8877,252), (49876,512)] (by decide +kernel)
private theorem r51524 : OptReplay.Span certDb 51524 51525 :=
  OptReplay.advanceRup certDb 51524 [(1236,410), (27344,498), (1254,474), (2025,403), (7548,404), (36795,485), (1242,426), (27415,467), (50207,419), (1248,460), (447,359), (26669,383), (26668,279), (32522,271), (51218,302), (27535,335), (3764,263), (3761,311), (3763,295), (3745,351), (3750,343), (17189,286), (51230,347), (7333,94), (51446,70), (45746,7), (51036,127), (1147,79), (1151,39), (46559,111), (26696,63), (46555,55), (24611,87), (7271,46), (7345,378), (7324,330), (7296,290), (424,339), (34781,283), (24480,355), (427,299), (23631,363), (32700,267), (36522,315), (32916,274), (37338,307), (31219,323), (51330,257), (41299,128), (51477,133), (51482,197), (51514,205), (1249,206), (51515,247), (51516,118), (51481,23), (48310,103), (51523,213), (1252,214), (43689,252), (49857,190), (51494,512)] (by decide +kernel)
private theorem r51525 : OptReplay.Span certDb 51525 51526 :=
  OptReplay.advanceRup certDb 51525 [(36314,347), (24119,512)] (by decide +kernel)
private theorem r51526 : OptReplay.Span certDb 51526 51527 :=
  OptReplay.advanceRup certDb 51526 [(2112,473), (38704,433), (38852,393), (7426,216), (7400,176), (7359,136), (42507,512)] (by decide +kernel)
private theorem r51527 : OptReplay.Span certDb 51527 51528 :=
  OptReplay.advanceRup certDb 51527 [(33293,167), (45880,239), (46163,231), (1240,164), (1258,228), (17530,512)] (by decide +kernel)
private theorem r51528 : OptReplay.Span certDb 51528 51529 :=
  OptReplay.advanceRup certDb 51528 [(49928,175), (50442,151), (1243,172), (1234,148), (50237,512)] (by decide +kernel)
private theorem r51529 : OptReplay.Span certDb 51529 51530 :=
  OptReplay.advanceRup certDb 51529 [(36061,445), (36060,501), (7404,440), (7438,496), (36018,413), (2130,409), (7376,512)] (by decide +kernel)
private theorem r51530 : OptReplay.Span certDb 51530 51531 :=
  OptReplay.advanceRup certDb 51530 [(1033,129), (47468,192), (5504,512)] (by decide +kernel)
private theorem r51531 : OptReplay.Span certDb 51531 51532 :=
  OptReplay.advanceRup certDb 51531 [(34711,421), (1904,485), (40521,507), (1251,82), (47046,475), (37976,426), (40493,75), (37931,419), (1248,458), (40492,51), (37769,512)] (by decide +kernel)
private theorem r51532 : OptReplay.Span certDb 51532 51533 :=
  OptReplay.advanceRup certDb 51532 [(27415,427), (21380,394), (1239,34), (41460,482), (46595,403), (45527,442), (1233,18), (49272,99), (23034,512)] (by decide +kernel)
private theorem r51533 : OptReplay.Span certDb 51533 51534 :=
  OptReplay.advanceRup certDb 51533 [(34711,421), (43680,437), (40521,507), (51532,418), (47052,59), (2927,459), (24895,115), (1248,74), (26331,90), (31306,18), (26581,2), (48709,512)] (by decide +kernel)
private theorem r51534 : OptReplay.Span certDb 51534 51535 :=
  OptReplay.advanceRup certDb 51534 [(828,245), (47012,213), (1249,206), (43689,86), (40725,247), (915,223), (6101,167), (48850,110), (49642,63), (35446,512)] (by decide +kernel)
private theorem r51535 : OptReplay.Span certDb 51535 51536 :=
  OptReplay.advanceRup certDb 51535 [(45001,255), (44934,159), (41279,230), (36449,253), (828,245), (47012,213), (51534,78), (49050,247), (1264,118), (37002,87), (44253,206), (32964,512)] (by decide +kernel)
private theorem r51536 : OptReplay.Span certDb 51536 51537 :=
  OptReplay.advanceRup certDb 51536 [(47012,213), (828,245), (50012,151), (45001,255), (876,141), (44934,159), (41279,230), (1237,30), (51535,126), (1055,95), (33537,87), (47757,111), (43571,207), (35075,15), (44253,119), (8883,512)] (by decide +kernel)
private theorem r51537 : OptReplay.Span certDb 51537 51538 :=
  OptReplay.advanceRup certDb 51537 [(45001,255), (36449,253), (828,245), (876,141), (40718,181), (47012,213), (51536,238), (5808,207), (42333,247), (5794,223), (1249,78), (1264,118), (37002,87), (40102,23), (8904,126), (50239,158), (50240,62), (50068,39), (1046,103), (49488,231), (44870,71), (23622,55), (41272,512)] (by decide +kernel)
private theorem r51538 : OptReplay.Span certDb 51538 51539 :=
  OptReplay.advanceRup certDb 51538 [(44870,71), (23622,55), (8886,30), (1059,7), (20453,512)] (by decide +kernel)
private theorem r51539 : OptReplay.Span certDb 51539 51540 :=
  OptReplay.advanceRup certDb 51539 [(35024,95), (1057,47), (51538,79), (1249,206), (46259,39), (48763,7), (40725,247), (7271,14), (1264,118), (47113,87), (45066,31), (37031,512)] (by decide +kernel)
private theorem r51540 : OptReplay.Span certDb 51540 51541 :=
  OptReplay.advanceRup certDb 51540 [(47012,213), (43689,86), (40725,247), (49642,512)] (by decide +kernel)
private theorem r51541 : OptReplay.Span certDb 51541 51542 :=
  OptReplay.advanceRup certDb 51541 [(44621,247), (49642,512)] (by decide +kernel)
private theorem r51542 : OptReplay.Span certDb 51542 51543 :=
  OptReplay.advanceRup certDb 51542 [(24342,303), (32340,375), (635,279), (7391,296), (7439,368), (7370,272), (34719,512)] (by decide +kernel)
private theorem r51543 : OptReplay.Span certDb 51543 51544 :=
  OptReplay.advanceRup certDb 51543 [(49275,255), (40803,158), (44934,238), (5811,143), (49928,175), (6107,191), (916,223), (42307,231), (44971,220), (1258,228), (38549,78), (44609,205), (40102,23), (44614,70), (1234,148), (44615,512)] (by decide +kernel)
private theorem r51544 : OptReplay.Span certDb 51544 51545 :=
  OptReplay.advanceRup certDb 51544 [(49928,175), (49275,255), (916,223), (40803,158), (42307,231), (6107,191), (44971,220), (51543,102), (1046,127), (40326,23), (1081,55), (8904,252), (1234,148), (39211,157), (5453,181), (8886,30), (49163,79), (48739,6), (46341,512)] (by decide +kernel)
private theorem r51545 : OptReplay.Span certDb 51545 51546 :=
  OptReplay.advanceRup certDb 51545 [(44883,62), (7291,282), (38710,71), (4039,371), (23106,299), (3584,379), (25080,347), (7319,322), (38693,512)] (by decide +kernel)
private theorem r51546 : OptReplay.Span certDb 51546 51547 :=
  OptReplay.advanceRup certDb 51546 [(7321,110), (7272,22), (40357,512)] (by decide +kernel)
private theorem r51547 : OptReplay.Span certDb 51547 51548 :=
  OptReplay.advanceRup certDb 51547 [(1249,204), (1264,118), (49928,175), (44284,111), (31788,39), (42086,55), (41797,63), (51481,95), (42064,190), (48548,238), (37191,220), (46558,231), (41477,512)] (by decide +kernel)
private theorem r51548 : OptReplay.Span certDb 51548 51549 :=
  OptReplay.advanceRup certDb 51548 [(943,217), (7392,176), (7362,152), (6201,512)] (by decide +kernel)
private theorem r51549 : OptReplay.Span certDb 51549 51550 :=
  OptReplay.advanceRup certDb 51549 [(46831,129), (5549,169), (7348,512)] (by decide +kernel)
private theorem r51550 : OptReplay.Span certDb 51550 51551 :=
  OptReplay.advanceRup certDb 51550 [(371,409), (34600,481), (13997,512)] (by decide +kernel)
private theorem r51551 : OptReplay.Span certDb 51551 51552 :=
  OptReplay.advanceRup certDb 51551 [(49928,175), (45001,255), (7399,190), (1261,110), (37193,512)] (by decide +kernel)
private theorem r51552 : OptReplay.Span certDb 51552 51553 :=
  OptReplay.advanceRup certDb 51552 [(45649,451), (446,281), (27489,321), (7476,282), (7502,322), (4039,371), (23106,299), (3584,379), (25080,347), (38693,512)] (by decide +kernel)
private theorem r51553 : OptReplay.Span certDb 51553 51554 :=
  OptReplay.advanceRup certDb 51553 [(786,221), (780,245), (47012,149), (40580,197), (7365,140), (49876,229), (49939,512)] (by decide +kernel)
private theorem r51554 : OptReplay.Span certDb 51554 51555 :=
  OptReplay.advanceRup certDb 51554 [(51553,236), (5419,181), (43682,197), (7400,176), (7408,192), (34317,512)] (by decide +kernel)
private theorem r51555 : OptReplay.Span certDb 51555 51556 :=
  OptReplay.advanceRup certDb 51555 [(7430,224), (13997,128), (910,512)] (by decide +kernel)
private theorem r51556 : OptReplay.Span certDb 51556 51557 :=
  OptReplay.advanceRup certDb 51556 [(7442,252), (47589,133), (783,173), (36449,221), (777,245), (142,493), (34711,421), (43680,437), (24642,469), (3116,397), (7400,176), (14075,208), (47774,232), (6079,161), (47793,137), (14002,512)] (by decide +kernel)
private theorem r51557 : OptReplay.Span certDb 51557 51558 :=
  OptReplay.advanceRup certDb 51557 [(35117,441), (28581,465), (47513,512)] (by decide +kernel)
private theorem r51558 : OptReplay.Span certDb 51558 51559 :=
  OptReplay.advanceRup certDb 51558 [(46235,389), (19952,421), (7534,412), (40349,493), (290,461), (7568,512)] (by decide +kernel)
private theorem r51559 : OptReplay.Span certDb 51559 51560 :=
  OptReplay.advanceRup certDb 51559 [(50131,177), (50133,512)] (by decide +kernel)
private theorem r51560 : OptReplay.Span certDb 51560 51561 :=
  OptReplay.advanceRup certDb 51560 [(812,153), (46831,201), (41930,217), (7362,512)] (by decide +kernel)
private theorem r51561 : OptReplay.Span certDb 51561 51562 :=
  OptReplay.advanceRup certDb 51561 [(224,413), (24331,512)] (by decide +kernel)
private theorem r51562 : OptReplay.Span certDb 51562 51563 :=
  OptReplay.advanceRup certDb 51562 [(933,189), (5452,253), (6063,205), (902,229), (21633,236), (47086,512)] (by decide +kernel)
private theorem r51563 : OptReplay.Span certDb 51563 51564 :=
  OptReplay.advanceRup certDb 51563 [(7369,148), (14030,180), (48832,188), (1007,512)] (by decide +kernel)
private theorem r51564 : OptReplay.Span certDb 51564 51565 :=
  OptReplay.advanceRup certDb 51564 [(46972,204), (49867,512)] (by decide +kernel)
private theorem r51565 : OptReplay.Span certDb 51565 51566 :=
  OptReplay.advanceRup certDb 51565 [(992,197), (48832,188), (47069,237), (933,221), (7413,204), (7424,252), (8529,512)] (by decide +kernel)
private theorem r51566 : OptReplay.Span certDb 51566 51567 :=
  OptReplay.advanceRup certDb 51566 [(51564,229), (7386,164), (1032,141), (51565,149), (7365,236), (49866,173), (47070,205), (7396,512)] (by decide +kernel)
private theorem r51567 : OptReplay.Span certDb 51567 51568 :=
  OptReplay.advanceRup certDb 51567 [(48907,157), (51566,212), (47012,149), (964,173), (7374,188), (41773,237), (7365,140), (49939,228), (49867,205), (44843,512)] (by decide +kernel)
private theorem r51568 : OptReplay.Span certDb 51568 51569 :=
  OptReplay.advanceRup certDb 51568 [(23629,59), (1245,442), (27770,90), (27750,512)] (by decide +kernel)
private theorem r51569 : OptReplay.Span certDb 51569 51570 :=
  OptReplay.advanceRup certDb 51569 [(51568,43), (49100,19), (1242,426), (42337,99), (27415,467), (1257,482), (28486,451), (40288,411), (1236,26), (42111,3), (7268,34), (27813,512)] (by decide +kernel)
private theorem r51570 : OptReplay.Span certDb 51570 51571 :=
  OptReplay.advanceRup certDb 51570 [(647,299), (25298,379), (47686,259), (23238,275), (7450,290), (32578,362), (4373,512)] (by decide +kernel)
private theorem r51571 : OptReplay.Span certDb 51571 51572 :=
  OptReplay.advanceRup certDb 51571 [(840,141), (828,237), (47012,213), (46560,95), (43539,78), (5672,229), (5698,205), (1009,189), (5683,221), (43535,165), (43588,111), (49932,150), (1255,222), (1261,238), (49853,255), (39239,86), (50376,512)] (by decide +kernel)
private theorem r51572 : OptReplay.Span certDb 51572 51573 :=
  OptReplay.advanceRup certDb 51572 [(46560,95), (38397,79), (48146,127), (1216,39), (38968,111), (49400,7), (46556,71), (50255,86), (7300,62), (48852,238), (49642,246), (815,512)] (by decide +kernel)
private theorem r51573 : OptReplay.Span certDb 51573 51574 :=
  OptReplay.advanceRup certDb 51573 [(1264,118), (49642,63), (22384,102), (32667,30), (6505,512)] (by decide +kernel)
private theorem r51574 : OptReplay.Span certDb 51574 51575 :=
  OptReplay.advanceRup certDb 51574 [(48822,175), (51572,47), (1243,172), (45994,228), (43566,220), (49959,151), (48823,214), (51573,246), (49021,199), (40725,207), (815,239), (44228,190), (39442,23), (36454,230), (825,167), (48852,110), (41949,127), (49037,79), (1080,119), (34737,55), (45565,30), (49049,512)] (by decide +kernel)
private theorem r51575 : OptReplay.Span certDb 51575 51576 :=
  OptReplay.advanceRup certDb 51575 [(43539,157), (7308,54), (1237,30), (33951,512)] (by decide +kernel)
private theorem r51576 : OptReplay.Span certDb 51576 51577 :=
  OptReplay.advanceRup certDb 51576 [(45001,255), (44934,159), (7399,190), (51575,78), (43588,111), (1261,236), (49343,157), (5854,205), (51536,512)] (by decide +kernel)
private theorem r51577 : OptReplay.Span certDb 51577 51578 :=
  OptReplay.advanceRup certDb 51577 [(50480,23), (1090,39), (29161,103), (1080,111), (46560,95), (6553,71), (7272,6), (31849,127), (24178,55), (48782,512)] (by decide +kernel)
private theorem r51578 : OptReplay.Span certDb 51578 51579 :=
  OptReplay.advanceRup certDb 51578 [(46560,95), (48822,175), (48823,214), (49959,151), (51572,47), (51574,87), (1243,172), (40402,207), (45994,228), (43566,220), (51576,238), (815,247), (5797,223), (1264,118), (29161,103), (51577,79), (51575,158), (38549,190), (50238,512)] (by decide +kernel)
private theorem r51579 : OptReplay.Span certDb 51579 51580 :=
  OptReplay.advanceRup certDb 51579 [(23190,35), (49101,42), (32683,107), (41576,477), (38424,66), (39845,512)] (by decide +kernel)
private theorem r51580 : OptReplay.Span certDb 51580 51581 :=
  OptReplay.advanceRup certDb 51580 [(1251,466), (27415,427), (27317,451), (45711,389), (31661,508), (49975,397), (26549,404), (23190,35), (46969,429), (51579,115), (1263,498), (48865,443), (32721,90), (41766,452), (41767,512)] (by decide +kernel)
private theorem r51581 : OptReplay.Span certDb 51581 51582 :=
  OptReplay.advanceRup certDb 51581 [(1251,466), (27415,427), (27317,451), (1263,498), (48865,443), (25186,475), (99,483), (41766,452), (1257,98), (41767,91), (47574,512)] (by decide +kernel)
private theorem r51582 : OptReplay.Span certDb 51582 51583 :=
  OptReplay.advanceRup certDb 51582 [(840,245), (876,237), (45994,228), (43566,220), (8641,189), (43694,86), (8640,197), (37002,119), (1264,246), (43696,512)] (by decide +kernel)
private theorem r51583 : OptReplay.Span certDb 51583 51584 :=
  OptReplay.advanceRup certDb 51583 [(47012,213), (1169,47), (1145,95), (43547,191), (1243,174), (1255,222), (41280,158), (1246,62), (5805,239), (46224,512)] (by decide +kernel)
private theorem r51584 : OptReplay.Span certDb 51584 51585 :=
  OptReplay.advanceRup certDb 51584 [(1234,148), (47012,213), (7396,180), (838,245), (1019,157), (1007,189), (50228,229), (48832,133), (50209,207), (7355,252), (1249,78), (5453,221), (50217,165), (5427,237), (7366,140), (46601,196), (51583,87), (1252,214), (49928,175), (1243,46), (1109,111), (49647,95), (1261,238), (1255,222), (28600,103), (5776,231), (1258,512)] (by decide +kernel)
private theorem r51585 : OptReplay.Span certDb 51585 51586 :=
  OptReplay.advanceRup certDb 51585 [(40354,156), (45994,244), (5683,221), (48351,512)] (by decide +kernel)
private theorem r51586 : OptReplay.Span certDb 51586 51587 :=
  OptReplay.advanceRup certDb 51586 [(1234,148), (51584,172), (51585,228), (5667,197), (5703,165), (43566,220), (779,253), (5659,157), (5679,189), (838,181), (828,237), (51582,141), (47012,213), (1246,62), (51538,127), (44870,71), (47530,118), (35056,110), (36983,39), (43582,31), (37406,55), (33410,512)] (by decide +kernel)
private theorem r51587 : OptReplay.Span certDb 51587 51588 :=
  OptReplay.advanceRup certDb 51587 [(5794,239), (922,167), (37437,39), (1240,512)] (by decide +kernel)
private theorem r51588 : OptReplay.Span certDb 51588 51589 :=
  OptReplay.advanceRup certDb 51588 [(1234,148), (47012,213), (1252,214), (51584,172), (5703,165), (51585,228), (43566,220), (5679,189), (828,237), (818,247), (51587,191), (1246,62), (51586,94), (1152,39), (47530,118), (44138,512)] (by decide +kernel)
private theorem r51589 : OptReplay.Span certDb 51589 51590 :=
  OptReplay.advanceRup certDb 51589 [(51588,223), (1234,148), (51584,172), (51585,228), (5667,197), (5703,165), (43566,220), (779,253), (828,237), (47012,213), (46560,15), (49169,39), (1148,31), (40008,127), (1147,71), (48362,191), (34206,54), (8904,246), (33356,62), (42126,512)] (by decide +kernel)
private theorem r51590 : OptReplay.Span certDb 51590 51591 :=
  OptReplay.advanceRup certDb 51590 [(51589,95), (1234,148), (47012,213), (1252,214), (49928,175), (45001,255), (51584,172), (51585,228), (5667,197), (5703,165), (43566,220), (779,253), (5659,157), (5679,189), (828,237), (51582,141), (1246,62), (7399,238), (51586,246), (47530,118), (48945,30), (43582,512)] (by decide +kernel)
private theorem r51591 : OptReplay.Span certDb 51591 51592 :=
  OptReplay.advanceRup certDb 51591 [(49050,158), (5618,512)] (by decide +kernel)
private theorem r51592 : OptReplay.Span certDb 51592 51593 :=
  OptReplay.advanceRup certDb 51592 [(38842,185), (997,145), (7542,492), (7359,136), (24358,445), (23759,217), (7404,440), (14079,504), (49093,385), (41923,512)] (by decide +kernel)
private theorem r51593 : OptReplay.Span certDb 51593 51594 :=
  OptReplay.advanceRup certDb 51593 [(38537,153), (51592,396), (49975,421), (31434,413), (7380,416), (7376,408), (2144,512)] (by decide +kernel)
private theorem r51594 : OptReplay.Span certDb 51594 51595 :=
  OptReplay.advanceRup certDb 51594 [(27,477), (44827,461), (21,501), (47528,453), (41778,405), (7382,176), (51593,193), (7408,448), (2138,417), (49935,433), (7380,420), (49975,397), (24488,485), (35350,445), (7359,136), (47470,249), (39809,145), (38612,185), (23959,201), (14030,408), (7404,440), (36907,512)] (by decide +kernel)
private theorem r51595 : OptReplay.Span certDb 51595 51596 :=
  OptReplay.advanceRup certDb 51595 [(41778,405), (47528,453), (21,501), (27,477), (1497,437), (50227,505), (7408,448), (14079,464), (7400,432), (43646,512)] (by decide +kernel)
private theorem r51596 : OptReplay.Span certDb 51596 51597 :=
  OptReplay.advanceRup certDb 51596 [(33109,148), (5680,189), (1246,62), (34206,30), (44248,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 48717 51597 :=
  (OptReplay.join certDb 48717 50157 51597 (OptReplay.join certDb 48717 49437 50157 (OptReplay.join certDb 48717 49077 49437 (OptReplay.join certDb 48717 48897 49077 (OptReplay.join certDb 48717 48807 48897 (OptReplay.join certDb 48717 48762 48807 (OptReplay.join certDb 48717 48739 48762 (OptReplay.join certDb 48717 48728 48739 (OptReplay.join certDb 48717 48722 48728 (OptReplay.join certDb 48717 48719 48722 (OptReplay.join certDb 48717 48718 48719 r48717 r48718) (OptReplay.join certDb 48719 48720 48722 r48719 (OptReplay.join certDb 48720 48721 48722 r48720 r48721))) (OptReplay.join certDb 48722 48725 48728 (OptReplay.join certDb 48722 48723 48725 r48722 (OptReplay.join certDb 48723 48724 48725 r48723 r48724)) (OptReplay.join certDb 48725 48726 48728 r48725 (OptReplay.join certDb 48726 48727 48728 r48726 r48727)))) (OptReplay.join certDb 48728 48733 48739 (OptReplay.join certDb 48728 48730 48733 (OptReplay.join certDb 48728 48729 48730 r48728 r48729) (OptReplay.join certDb 48730 48731 48733 r48730 (OptReplay.join certDb 48731 48732 48733 r48731 r48732))) (OptReplay.join certDb 48733 48736 48739 (OptReplay.join certDb 48733 48734 48736 r48733 (OptReplay.join certDb 48734 48735 48736 r48734 r48735)) (OptReplay.join certDb 48736 48737 48739 r48736 (OptReplay.join certDb 48737 48738 48739 r48737 r48738))))) (OptReplay.join certDb 48739 48750 48762 (OptReplay.join certDb 48739 48744 48750 (OptReplay.join certDb 48739 48741 48744 (OptReplay.join certDb 48739 48740 48741 r48739 r48740) (OptReplay.join certDb 48741 48742 48744 r48741 (OptReplay.join certDb 48742 48743 48744 r48742 r48743))) (OptReplay.join certDb 48744 48747 48750 (OptReplay.join certDb 48744 48745 48747 r48744 (OptReplay.join certDb 48745 48746 48747 r48745 r48746)) (OptReplay.join certDb 48747 48748 48750 r48747 (OptReplay.join certDb 48748 48749 48750 r48748 r48749)))) (OptReplay.join certDb 48750 48756 48762 (OptReplay.join certDb 48750 48753 48756 (OptReplay.join certDb 48750 48751 48753 r48750 (OptReplay.join certDb 48751 48752 48753 r48751 r48752)) (OptReplay.join certDb 48753 48754 48756 r48753 (OptReplay.join certDb 48754 48755 48756 r48754 r48755))) (OptReplay.join certDb 48756 48759 48762 (OptReplay.join certDb 48756 48757 48759 r48756 (OptReplay.join certDb 48757 48758 48759 r48757 r48758)) (OptReplay.join certDb 48759 48760 48762 r48759 (OptReplay.join certDb 48760 48761 48762 r48760 r48761)))))) (OptReplay.join certDb 48762 48784 48807 (OptReplay.join certDb 48762 48773 48784 (OptReplay.join certDb 48762 48767 48773 (OptReplay.join certDb 48762 48764 48767 (OptReplay.join certDb 48762 48763 48764 r48762 r48763) (OptReplay.join certDb 48764 48765 48767 r48764 (OptReplay.join certDb 48765 48766 48767 r48765 r48766))) (OptReplay.join certDb 48767 48770 48773 (OptReplay.join certDb 48767 48768 48770 r48767 (OptReplay.join certDb 48768 48769 48770 r48768 r48769)) (OptReplay.join certDb 48770 48771 48773 r48770 (OptReplay.join certDb 48771 48772 48773 r48771 r48772)))) (OptReplay.join certDb 48773 48778 48784 (OptReplay.join certDb 48773 48775 48778 (OptReplay.join certDb 48773 48774 48775 r48773 r48774) (OptReplay.join certDb 48775 48776 48778 r48775 (OptReplay.join certDb 48776 48777 48778 r48776 r48777))) (OptReplay.join certDb 48778 48781 48784 (OptReplay.join certDb 48778 48779 48781 r48778 (OptReplay.join certDb 48779 48780 48781 r48779 r48780)) (OptReplay.join certDb 48781 48782 48784 r48781 (OptReplay.join certDb 48782 48783 48784 r48782 r48783))))) (OptReplay.join certDb 48784 48795 48807 (OptReplay.join certDb 48784 48789 48795 (OptReplay.join certDb 48784 48786 48789 (OptReplay.join certDb 48784 48785 48786 r48784 r48785) (OptReplay.join certDb 48786 48787 48789 r48786 (OptReplay.join certDb 48787 48788 48789 r48787 r48788))) (OptReplay.join certDb 48789 48792 48795 (OptReplay.join certDb 48789 48790 48792 r48789 (OptReplay.join certDb 48790 48791 48792 r48790 r48791)) (OptReplay.join certDb 48792 48793 48795 r48792 (OptReplay.join certDb 48793 48794 48795 r48793 r48794)))) (OptReplay.join certDb 48795 48801 48807 (OptReplay.join certDb 48795 48798 48801 (OptReplay.join certDb 48795 48796 48798 r48795 (OptReplay.join certDb 48796 48797 48798 r48796 r48797)) (OptReplay.join certDb 48798 48799 48801 r48798 (OptReplay.join certDb 48799 48800 48801 r48799 r48800))) (OptReplay.join certDb 48801 48804 48807 (OptReplay.join certDb 48801 48802 48804 r48801 (OptReplay.join certDb 48802 48803 48804 r48802 r48803)) (OptReplay.join certDb 48804 48805 48807 r48804 (OptReplay.join certDb 48805 48806 48807 r48805 r48806))))))) (OptReplay.join certDb 48807 48852 48897 (OptReplay.join certDb 48807 48829 48852 (OptReplay.join certDb 48807 48818 48829 (OptReplay.join certDb 48807 48812 48818 (OptReplay.join certDb 48807 48809 48812 (OptReplay.join certDb 48807 48808 48809 r48807 r48808) (OptReplay.join certDb 48809 48810 48812 r48809 (OptReplay.join certDb 48810 48811 48812 r48810 r48811))) (OptReplay.join certDb 48812 48815 48818 (OptReplay.join certDb 48812 48813 48815 r48812 (OptReplay.join certDb 48813 48814 48815 r48813 r48814)) (OptReplay.join certDb 48815 48816 48818 r48815 (OptReplay.join certDb 48816 48817 48818 r48816 r48817)))) (OptReplay.join certDb 48818 48823 48829 (OptReplay.join certDb 48818 48820 48823 (OptReplay.join certDb 48818 48819 48820 r48818 r48819) (OptReplay.join certDb 48820 48821 48823 r48820 (OptReplay.join certDb 48821 48822 48823 r48821 r48822))) (OptReplay.join certDb 48823 48826 48829 (OptReplay.join certDb 48823 48824 48826 r48823 (OptReplay.join certDb 48824 48825 48826 r48824 r48825)) (OptReplay.join certDb 48826 48827 48829 r48826 (OptReplay.join certDb 48827 48828 48829 r48827 r48828))))) (OptReplay.join certDb 48829 48840 48852 (OptReplay.join certDb 48829 48834 48840 (OptReplay.join certDb 48829 48831 48834 (OptReplay.join certDb 48829 48830 48831 r48829 r48830) (OptReplay.join certDb 48831 48832 48834 r48831 (OptReplay.join certDb 48832 48833 48834 r48832 r48833))) (OptReplay.join certDb 48834 48837 48840 (OptReplay.join certDb 48834 48835 48837 r48834 (OptReplay.join certDb 48835 48836 48837 r48835 r48836)) (OptReplay.join certDb 48837 48838 48840 r48837 (OptReplay.join certDb 48838 48839 48840 r48838 r48839)))) (OptReplay.join certDb 48840 48846 48852 (OptReplay.join certDb 48840 48843 48846 (OptReplay.join certDb 48840 48841 48843 r48840 (OptReplay.join certDb 48841 48842 48843 r48841 r48842)) (OptReplay.join certDb 48843 48844 48846 r48843 (OptReplay.join certDb 48844 48845 48846 r48844 r48845))) (OptReplay.join certDb 48846 48849 48852 (OptReplay.join certDb 48846 48847 48849 r48846 (OptReplay.join certDb 48847 48848 48849 r48847 r48848)) (OptReplay.join certDb 48849 48850 48852 r48849 (OptReplay.join certDb 48850 48851 48852 r48850 r48851)))))) (OptReplay.join certDb 48852 48874 48897 (OptReplay.join certDb 48852 48863 48874 (OptReplay.join certDb 48852 48857 48863 (OptReplay.join certDb 48852 48854 48857 (OptReplay.join certDb 48852 48853 48854 r48852 r48853) (OptReplay.join certDb 48854 48855 48857 r48854 (OptReplay.join certDb 48855 48856 48857 r48855 r48856))) (OptReplay.join certDb 48857 48860 48863 (OptReplay.join certDb 48857 48858 48860 r48857 (OptReplay.join certDb 48858 48859 48860 r48858 r48859)) (OptReplay.join certDb 48860 48861 48863 r48860 (OptReplay.join certDb 48861 48862 48863 r48861 r48862)))) (OptReplay.join certDb 48863 48868 48874 (OptReplay.join certDb 48863 48865 48868 (OptReplay.join certDb 48863 48864 48865 r48863 r48864) (OptReplay.join certDb 48865 48866 48868 r48865 (OptReplay.join certDb 48866 48867 48868 r48866 r48867))) (OptReplay.join certDb 48868 48871 48874 (OptReplay.join certDb 48868 48869 48871 r48868 (OptReplay.join certDb 48869 48870 48871 r48869 r48870)) (OptReplay.join certDb 48871 48872 48874 r48871 (OptReplay.join certDb 48872 48873 48874 r48872 r48873))))) (OptReplay.join certDb 48874 48885 48897 (OptReplay.join certDb 48874 48879 48885 (OptReplay.join certDb 48874 48876 48879 (OptReplay.join certDb 48874 48875 48876 r48874 r48875) (OptReplay.join certDb 48876 48877 48879 r48876 (OptReplay.join certDb 48877 48878 48879 r48877 r48878))) (OptReplay.join certDb 48879 48882 48885 (OptReplay.join certDb 48879 48880 48882 r48879 (OptReplay.join certDb 48880 48881 48882 r48880 r48881)) (OptReplay.join certDb 48882 48883 48885 r48882 (OptReplay.join certDb 48883 48884 48885 r48883 r48884)))) (OptReplay.join certDb 48885 48891 48897 (OptReplay.join certDb 48885 48888 48891 (OptReplay.join certDb 48885 48886 48888 r48885 (OptReplay.join certDb 48886 48887 48888 r48886 r48887)) (OptReplay.join certDb 48888 48889 48891 r48888 (OptReplay.join certDb 48889 48890 48891 r48889 r48890))) (OptReplay.join certDb 48891 48894 48897 (OptReplay.join certDb 48891 48892 48894 r48891 (OptReplay.join certDb 48892 48893 48894 r48892 r48893)) (OptReplay.join certDb 48894 48895 48897 r48894 (OptReplay.join certDb 48895 48896 48897 r48895 r48896)))))))) (OptReplay.join certDb 48897 48987 49077 (OptReplay.join certDb 48897 48942 48987 (OptReplay.join certDb 48897 48919 48942 (OptReplay.join certDb 48897 48908 48919 (OptReplay.join certDb 48897 48902 48908 (OptReplay.join certDb 48897 48899 48902 (OptReplay.join certDb 48897 48898 48899 r48897 r48898) (OptReplay.join certDb 48899 48900 48902 r48899 (OptReplay.join certDb 48900 48901 48902 r48900 r48901))) (OptReplay.join certDb 48902 48905 48908 (OptReplay.join certDb 48902 48903 48905 r48902 (OptReplay.join certDb 48903 48904 48905 r48903 r48904)) (OptReplay.join certDb 48905 48906 48908 r48905 (OptReplay.join certDb 48906 48907 48908 r48906 r48907)))) (OptReplay.join certDb 48908 48913 48919 (OptReplay.join certDb 48908 48910 48913 (OptReplay.join certDb 48908 48909 48910 r48908 r48909) (OptReplay.join certDb 48910 48911 48913 r48910 (OptReplay.join certDb 48911 48912 48913 r48911 r48912))) (OptReplay.join certDb 48913 48916 48919 (OptReplay.join certDb 48913 48914 48916 r48913 (OptReplay.join certDb 48914 48915 48916 r48914 r48915)) (OptReplay.join certDb 48916 48917 48919 r48916 (OptReplay.join certDb 48917 48918 48919 r48917 r48918))))) (OptReplay.join certDb 48919 48930 48942 (OptReplay.join certDb 48919 48924 48930 (OptReplay.join certDb 48919 48921 48924 (OptReplay.join certDb 48919 48920 48921 r48919 r48920) (OptReplay.join certDb 48921 48922 48924 r48921 (OptReplay.join certDb 48922 48923 48924 r48922 r48923))) (OptReplay.join certDb 48924 48927 48930 (OptReplay.join certDb 48924 48925 48927 r48924 (OptReplay.join certDb 48925 48926 48927 r48925 r48926)) (OptReplay.join certDb 48927 48928 48930 r48927 (OptReplay.join certDb 48928 48929 48930 r48928 r48929)))) (OptReplay.join certDb 48930 48936 48942 (OptReplay.join certDb 48930 48933 48936 (OptReplay.join certDb 48930 48931 48933 r48930 (OptReplay.join certDb 48931 48932 48933 r48931 r48932)) (OptReplay.join certDb 48933 48934 48936 r48933 (OptReplay.join certDb 48934 48935 48936 r48934 r48935))) (OptReplay.join certDb 48936 48939 48942 (OptReplay.join certDb 48936 48937 48939 r48936 (OptReplay.join certDb 48937 48938 48939 r48937 r48938)) (OptReplay.join certDb 48939 48940 48942 r48939 (OptReplay.join certDb 48940 48941 48942 r48940 r48941)))))) (OptReplay.join certDb 48942 48964 48987 (OptReplay.join certDb 48942 48953 48964 (OptReplay.join certDb 48942 48947 48953 (OptReplay.join certDb 48942 48944 48947 (OptReplay.join certDb 48942 48943 48944 r48942 r48943) (OptReplay.join certDb 48944 48945 48947 r48944 (OptReplay.join certDb 48945 48946 48947 r48945 r48946))) (OptReplay.join certDb 48947 48950 48953 (OptReplay.join certDb 48947 48948 48950 r48947 (OptReplay.join certDb 48948 48949 48950 r48948 r48949)) (OptReplay.join certDb 48950 48951 48953 r48950 (OptReplay.join certDb 48951 48952 48953 r48951 r48952)))) (OptReplay.join certDb 48953 48958 48964 (OptReplay.join certDb 48953 48955 48958 (OptReplay.join certDb 48953 48954 48955 r48953 r48954) (OptReplay.join certDb 48955 48956 48958 r48955 (OptReplay.join certDb 48956 48957 48958 r48956 r48957))) (OptReplay.join certDb 48958 48961 48964 (OptReplay.join certDb 48958 48959 48961 r48958 (OptReplay.join certDb 48959 48960 48961 r48959 r48960)) (OptReplay.join certDb 48961 48962 48964 r48961 (OptReplay.join certDb 48962 48963 48964 r48962 r48963))))) (OptReplay.join certDb 48964 48975 48987 (OptReplay.join certDb 48964 48969 48975 (OptReplay.join certDb 48964 48966 48969 (OptReplay.join certDb 48964 48965 48966 r48964 r48965) (OptReplay.join certDb 48966 48967 48969 r48966 (OptReplay.join certDb 48967 48968 48969 r48967 r48968))) (OptReplay.join certDb 48969 48972 48975 (OptReplay.join certDb 48969 48970 48972 r48969 (OptReplay.join certDb 48970 48971 48972 r48970 r48971)) (OptReplay.join certDb 48972 48973 48975 r48972 (OptReplay.join certDb 48973 48974 48975 r48973 r48974)))) (OptReplay.join certDb 48975 48981 48987 (OptReplay.join certDb 48975 48978 48981 (OptReplay.join certDb 48975 48976 48978 r48975 (OptReplay.join certDb 48976 48977 48978 r48976 r48977)) (OptReplay.join certDb 48978 48979 48981 r48978 (OptReplay.join certDb 48979 48980 48981 r48979 r48980))) (OptReplay.join certDb 48981 48984 48987 (OptReplay.join certDb 48981 48982 48984 r48981 (OptReplay.join certDb 48982 48983 48984 r48982 r48983)) (OptReplay.join certDb 48984 48985 48987 r48984 (OptReplay.join certDb 48985 48986 48987 r48985 r48986))))))) (OptReplay.join certDb 48987 49032 49077 (OptReplay.join certDb 48987 49009 49032 (OptReplay.join certDb 48987 48998 49009 (OptReplay.join certDb 48987 48992 48998 (OptReplay.join certDb 48987 48989 48992 (OptReplay.join certDb 48987 48988 48989 r48987 r48988) (OptReplay.join certDb 48989 48990 48992 r48989 (OptReplay.join certDb 48990 48991 48992 r48990 r48991))) (OptReplay.join certDb 48992 48995 48998 (OptReplay.join certDb 48992 48993 48995 r48992 (OptReplay.join certDb 48993 48994 48995 r48993 r48994)) (OptReplay.join certDb 48995 48996 48998 r48995 (OptReplay.join certDb 48996 48997 48998 r48996 r48997)))) (OptReplay.join certDb 48998 49003 49009 (OptReplay.join certDb 48998 49000 49003 (OptReplay.join certDb 48998 48999 49000 r48998 r48999) (OptReplay.join certDb 49000 49001 49003 r49000 (OptReplay.join certDb 49001 49002 49003 r49001 r49002))) (OptReplay.join certDb 49003 49006 49009 (OptReplay.join certDb 49003 49004 49006 r49003 (OptReplay.join certDb 49004 49005 49006 r49004 r49005)) (OptReplay.join certDb 49006 49007 49009 r49006 (OptReplay.join certDb 49007 49008 49009 r49007 r49008))))) (OptReplay.join certDb 49009 49020 49032 (OptReplay.join certDb 49009 49014 49020 (OptReplay.join certDb 49009 49011 49014 (OptReplay.join certDb 49009 49010 49011 r49009 r49010) (OptReplay.join certDb 49011 49012 49014 r49011 (OptReplay.join certDb 49012 49013 49014 r49012 r49013))) (OptReplay.join certDb 49014 49017 49020 (OptReplay.join certDb 49014 49015 49017 r49014 (OptReplay.join certDb 49015 49016 49017 r49015 r49016)) (OptReplay.join certDb 49017 49018 49020 r49017 (OptReplay.join certDb 49018 49019 49020 r49018 r49019)))) (OptReplay.join certDb 49020 49026 49032 (OptReplay.join certDb 49020 49023 49026 (OptReplay.join certDb 49020 49021 49023 r49020 (OptReplay.join certDb 49021 49022 49023 r49021 r49022)) (OptReplay.join certDb 49023 49024 49026 r49023 (OptReplay.join certDb 49024 49025 49026 r49024 r49025))) (OptReplay.join certDb 49026 49029 49032 (OptReplay.join certDb 49026 49027 49029 r49026 (OptReplay.join certDb 49027 49028 49029 r49027 r49028)) (OptReplay.join certDb 49029 49030 49032 r49029 (OptReplay.join certDb 49030 49031 49032 r49030 r49031)))))) (OptReplay.join certDb 49032 49054 49077 (OptReplay.join certDb 49032 49043 49054 (OptReplay.join certDb 49032 49037 49043 (OptReplay.join certDb 49032 49034 49037 (OptReplay.join certDb 49032 49033 49034 r49032 r49033) (OptReplay.join certDb 49034 49035 49037 r49034 (OptReplay.join certDb 49035 49036 49037 r49035 r49036))) (OptReplay.join certDb 49037 49040 49043 (OptReplay.join certDb 49037 49038 49040 r49037 (OptReplay.join certDb 49038 49039 49040 r49038 r49039)) (OptReplay.join certDb 49040 49041 49043 r49040 (OptReplay.join certDb 49041 49042 49043 r49041 r49042)))) (OptReplay.join certDb 49043 49048 49054 (OptReplay.join certDb 49043 49045 49048 (OptReplay.join certDb 49043 49044 49045 r49043 r49044) (OptReplay.join certDb 49045 49046 49048 r49045 (OptReplay.join certDb 49046 49047 49048 r49046 r49047))) (OptReplay.join certDb 49048 49051 49054 (OptReplay.join certDb 49048 49049 49051 r49048 (OptReplay.join certDb 49049 49050 49051 r49049 r49050)) (OptReplay.join certDb 49051 49052 49054 r49051 (OptReplay.join certDb 49052 49053 49054 r49052 r49053))))) (OptReplay.join certDb 49054 49065 49077 (OptReplay.join certDb 49054 49059 49065 (OptReplay.join certDb 49054 49056 49059 (OptReplay.join certDb 49054 49055 49056 r49054 r49055) (OptReplay.join certDb 49056 49057 49059 r49056 (OptReplay.join certDb 49057 49058 49059 r49057 r49058))) (OptReplay.join certDb 49059 49062 49065 (OptReplay.join certDb 49059 49060 49062 r49059 (OptReplay.join certDb 49060 49061 49062 r49060 r49061)) (OptReplay.join certDb 49062 49063 49065 r49062 (OptReplay.join certDb 49063 49064 49065 r49063 r49064)))) (OptReplay.join certDb 49065 49071 49077 (OptReplay.join certDb 49065 49068 49071 (OptReplay.join certDb 49065 49066 49068 r49065 (OptReplay.join certDb 49066 49067 49068 r49066 r49067)) (OptReplay.join certDb 49068 49069 49071 r49068 (OptReplay.join certDb 49069 49070 49071 r49069 r49070))) (OptReplay.join certDb 49071 49074 49077 (OptReplay.join certDb 49071 49072 49074 r49071 (OptReplay.join certDb 49072 49073 49074 r49072 r49073)) (OptReplay.join certDb 49074 49075 49077 r49074 (OptReplay.join certDb 49075 49076 49077 r49075 r49076))))))))) (OptReplay.join certDb 49077 49257 49437 (OptReplay.join certDb 49077 49167 49257 (OptReplay.join certDb 49077 49122 49167 (OptReplay.join certDb 49077 49099 49122 (OptReplay.join certDb 49077 49088 49099 (OptReplay.join certDb 49077 49082 49088 (OptReplay.join certDb 49077 49079 49082 (OptReplay.join certDb 49077 49078 49079 r49077 r49078) (OptReplay.join certDb 49079 49080 49082 r49079 (OptReplay.join certDb 49080 49081 49082 r49080 r49081))) (OptReplay.join certDb 49082 49085 49088 (OptReplay.join certDb 49082 49083 49085 r49082 (OptReplay.join certDb 49083 49084 49085 r49083 r49084)) (OptReplay.join certDb 49085 49086 49088 r49085 (OptReplay.join certDb 49086 49087 49088 r49086 r49087)))) (OptReplay.join certDb 49088 49093 49099 (OptReplay.join certDb 49088 49090 49093 (OptReplay.join certDb 49088 49089 49090 r49088 r49089) (OptReplay.join certDb 49090 49091 49093 r49090 (OptReplay.join certDb 49091 49092 49093 r49091 r49092))) (OptReplay.join certDb 49093 49096 49099 (OptReplay.join certDb 49093 49094 49096 r49093 (OptReplay.join certDb 49094 49095 49096 r49094 r49095)) (OptReplay.join certDb 49096 49097 49099 r49096 (OptReplay.join certDb 49097 49098 49099 r49097 r49098))))) (OptReplay.join certDb 49099 49110 49122 (OptReplay.join certDb 49099 49104 49110 (OptReplay.join certDb 49099 49101 49104 (OptReplay.join certDb 49099 49100 49101 r49099 r49100) (OptReplay.join certDb 49101 49102 49104 r49101 (OptReplay.join certDb 49102 49103 49104 r49102 r49103))) (OptReplay.join certDb 49104 49107 49110 (OptReplay.join certDb 49104 49105 49107 r49104 (OptReplay.join certDb 49105 49106 49107 r49105 r49106)) (OptReplay.join certDb 49107 49108 49110 r49107 (OptReplay.join certDb 49108 49109 49110 r49108 r49109)))) (OptReplay.join certDb 49110 49116 49122 (OptReplay.join certDb 49110 49113 49116 (OptReplay.join certDb 49110 49111 49113 r49110 (OptReplay.join certDb 49111 49112 49113 r49111 r49112)) (OptReplay.join certDb 49113 49114 49116 r49113 (OptReplay.join certDb 49114 49115 49116 r49114 r49115))) (OptReplay.join certDb 49116 49119 49122 (OptReplay.join certDb 49116 49117 49119 r49116 (OptReplay.join certDb 49117 49118 49119 r49117 r49118)) (OptReplay.join certDb 49119 49120 49122 r49119 (OptReplay.join certDb 49120 49121 49122 r49120 r49121)))))) (OptReplay.join certDb 49122 49144 49167 (OptReplay.join certDb 49122 49133 49144 (OptReplay.join certDb 49122 49127 49133 (OptReplay.join certDb 49122 49124 49127 (OptReplay.join certDb 49122 49123 49124 r49122 r49123) (OptReplay.join certDb 49124 49125 49127 r49124 (OptReplay.join certDb 49125 49126 49127 r49125 r49126))) (OptReplay.join certDb 49127 49130 49133 (OptReplay.join certDb 49127 49128 49130 r49127 (OptReplay.join certDb 49128 49129 49130 r49128 r49129)) (OptReplay.join certDb 49130 49131 49133 r49130 (OptReplay.join certDb 49131 49132 49133 r49131 r49132)))) (OptReplay.join certDb 49133 49138 49144 (OptReplay.join certDb 49133 49135 49138 (OptReplay.join certDb 49133 49134 49135 r49133 r49134) (OptReplay.join certDb 49135 49136 49138 r49135 (OptReplay.join certDb 49136 49137 49138 r49136 r49137))) (OptReplay.join certDb 49138 49141 49144 (OptReplay.join certDb 49138 49139 49141 r49138 (OptReplay.join certDb 49139 49140 49141 r49139 r49140)) (OptReplay.join certDb 49141 49142 49144 r49141 (OptReplay.join certDb 49142 49143 49144 r49142 r49143))))) (OptReplay.join certDb 49144 49155 49167 (OptReplay.join certDb 49144 49149 49155 (OptReplay.join certDb 49144 49146 49149 (OptReplay.join certDb 49144 49145 49146 r49144 r49145) (OptReplay.join certDb 49146 49147 49149 r49146 (OptReplay.join certDb 49147 49148 49149 r49147 r49148))) (OptReplay.join certDb 49149 49152 49155 (OptReplay.join certDb 49149 49150 49152 r49149 (OptReplay.join certDb 49150 49151 49152 r49150 r49151)) (OptReplay.join certDb 49152 49153 49155 r49152 (OptReplay.join certDb 49153 49154 49155 r49153 r49154)))) (OptReplay.join certDb 49155 49161 49167 (OptReplay.join certDb 49155 49158 49161 (OptReplay.join certDb 49155 49156 49158 r49155 (OptReplay.join certDb 49156 49157 49158 r49156 r49157)) (OptReplay.join certDb 49158 49159 49161 r49158 (OptReplay.join certDb 49159 49160 49161 r49159 r49160))) (OptReplay.join certDb 49161 49164 49167 (OptReplay.join certDb 49161 49162 49164 r49161 (OptReplay.join certDb 49162 49163 49164 r49162 r49163)) (OptReplay.join certDb 49164 49165 49167 r49164 (OptReplay.join certDb 49165 49166 49167 r49165 r49166))))))) (OptReplay.join certDb 49167 49212 49257 (OptReplay.join certDb 49167 49189 49212 (OptReplay.join certDb 49167 49178 49189 (OptReplay.join certDb 49167 49172 49178 (OptReplay.join certDb 49167 49169 49172 (OptReplay.join certDb 49167 49168 49169 r49167 r49168) (OptReplay.join certDb 49169 49170 49172 r49169 (OptReplay.join certDb 49170 49171 49172 r49170 r49171))) (OptReplay.join certDb 49172 49175 49178 (OptReplay.join certDb 49172 49173 49175 r49172 (OptReplay.join certDb 49173 49174 49175 r49173 r49174)) (OptReplay.join certDb 49175 49176 49178 r49175 (OptReplay.join certDb 49176 49177 49178 r49176 r49177)))) (OptReplay.join certDb 49178 49183 49189 (OptReplay.join certDb 49178 49180 49183 (OptReplay.join certDb 49178 49179 49180 r49178 r49179) (OptReplay.join certDb 49180 49181 49183 r49180 (OptReplay.join certDb 49181 49182 49183 r49181 r49182))) (OptReplay.join certDb 49183 49186 49189 (OptReplay.join certDb 49183 49184 49186 r49183 (OptReplay.join certDb 49184 49185 49186 r49184 r49185)) (OptReplay.join certDb 49186 49187 49189 r49186 (OptReplay.join certDb 49187 49188 49189 r49187 r49188))))) (OptReplay.join certDb 49189 49200 49212 (OptReplay.join certDb 49189 49194 49200 (OptReplay.join certDb 49189 49191 49194 (OptReplay.join certDb 49189 49190 49191 r49189 r49190) (OptReplay.join certDb 49191 49192 49194 r49191 (OptReplay.join certDb 49192 49193 49194 r49192 r49193))) (OptReplay.join certDb 49194 49197 49200 (OptReplay.join certDb 49194 49195 49197 r49194 (OptReplay.join certDb 49195 49196 49197 r49195 r49196)) (OptReplay.join certDb 49197 49198 49200 r49197 (OptReplay.join certDb 49198 49199 49200 r49198 r49199)))) (OptReplay.join certDb 49200 49206 49212 (OptReplay.join certDb 49200 49203 49206 (OptReplay.join certDb 49200 49201 49203 r49200 (OptReplay.join certDb 49201 49202 49203 r49201 r49202)) (OptReplay.join certDb 49203 49204 49206 r49203 (OptReplay.join certDb 49204 49205 49206 r49204 r49205))) (OptReplay.join certDb 49206 49209 49212 (OptReplay.join certDb 49206 49207 49209 r49206 (OptReplay.join certDb 49207 49208 49209 r49207 r49208)) (OptReplay.join certDb 49209 49210 49212 r49209 (OptReplay.join certDb 49210 49211 49212 r49210 r49211)))))) (OptReplay.join certDb 49212 49234 49257 (OptReplay.join certDb 49212 49223 49234 (OptReplay.join certDb 49212 49217 49223 (OptReplay.join certDb 49212 49214 49217 (OptReplay.join certDb 49212 49213 49214 r49212 r49213) (OptReplay.join certDb 49214 49215 49217 r49214 (OptReplay.join certDb 49215 49216 49217 r49215 r49216))) (OptReplay.join certDb 49217 49220 49223 (OptReplay.join certDb 49217 49218 49220 r49217 (OptReplay.join certDb 49218 49219 49220 r49218 r49219)) (OptReplay.join certDb 49220 49221 49223 r49220 (OptReplay.join certDb 49221 49222 49223 r49221 r49222)))) (OptReplay.join certDb 49223 49228 49234 (OptReplay.join certDb 49223 49225 49228 (OptReplay.join certDb 49223 49224 49225 r49223 r49224) (OptReplay.join certDb 49225 49226 49228 r49225 (OptReplay.join certDb 49226 49227 49228 r49226 r49227))) (OptReplay.join certDb 49228 49231 49234 (OptReplay.join certDb 49228 49229 49231 r49228 (OptReplay.join certDb 49229 49230 49231 r49229 r49230)) (OptReplay.join certDb 49231 49232 49234 r49231 (OptReplay.join certDb 49232 49233 49234 r49232 r49233))))) (OptReplay.join certDb 49234 49245 49257 (OptReplay.join certDb 49234 49239 49245 (OptReplay.join certDb 49234 49236 49239 (OptReplay.join certDb 49234 49235 49236 r49234 r49235) (OptReplay.join certDb 49236 49237 49239 r49236 (OptReplay.join certDb 49237 49238 49239 r49237 r49238))) (OptReplay.join certDb 49239 49242 49245 (OptReplay.join certDb 49239 49240 49242 r49239 (OptReplay.join certDb 49240 49241 49242 r49240 r49241)) (OptReplay.join certDb 49242 49243 49245 r49242 (OptReplay.join certDb 49243 49244 49245 r49243 r49244)))) (OptReplay.join certDb 49245 49251 49257 (OptReplay.join certDb 49245 49248 49251 (OptReplay.join certDb 49245 49246 49248 r49245 (OptReplay.join certDb 49246 49247 49248 r49246 r49247)) (OptReplay.join certDb 49248 49249 49251 r49248 (OptReplay.join certDb 49249 49250 49251 r49249 r49250))) (OptReplay.join certDb 49251 49254 49257 (OptReplay.join certDb 49251 49252 49254 r49251 (OptReplay.join certDb 49252 49253 49254 r49252 r49253)) (OptReplay.join certDb 49254 49255 49257 r49254 (OptReplay.join certDb 49255 49256 49257 r49255 r49256)))))))) (OptReplay.join certDb 49257 49347 49437 (OptReplay.join certDb 49257 49302 49347 (OptReplay.join certDb 49257 49279 49302 (OptReplay.join certDb 49257 49268 49279 (OptReplay.join certDb 49257 49262 49268 (OptReplay.join certDb 49257 49259 49262 (OptReplay.join certDb 49257 49258 49259 r49257 r49258) (OptReplay.join certDb 49259 49260 49262 r49259 (OptReplay.join certDb 49260 49261 49262 r49260 r49261))) (OptReplay.join certDb 49262 49265 49268 (OptReplay.join certDb 49262 49263 49265 r49262 (OptReplay.join certDb 49263 49264 49265 r49263 r49264)) (OptReplay.join certDb 49265 49266 49268 r49265 (OptReplay.join certDb 49266 49267 49268 r49266 r49267)))) (OptReplay.join certDb 49268 49273 49279 (OptReplay.join certDb 49268 49270 49273 (OptReplay.join certDb 49268 49269 49270 r49268 r49269) (OptReplay.join certDb 49270 49271 49273 r49270 (OptReplay.join certDb 49271 49272 49273 r49271 r49272))) (OptReplay.join certDb 49273 49276 49279 (OptReplay.join certDb 49273 49274 49276 r49273 (OptReplay.join certDb 49274 49275 49276 r49274 r49275)) (OptReplay.join certDb 49276 49277 49279 r49276 (OptReplay.join certDb 49277 49278 49279 r49277 r49278))))) (OptReplay.join certDb 49279 49290 49302 (OptReplay.join certDb 49279 49284 49290 (OptReplay.join certDb 49279 49281 49284 (OptReplay.join certDb 49279 49280 49281 r49279 r49280) (OptReplay.join certDb 49281 49282 49284 r49281 (OptReplay.join certDb 49282 49283 49284 r49282 r49283))) (OptReplay.join certDb 49284 49287 49290 (OptReplay.join certDb 49284 49285 49287 r49284 (OptReplay.join certDb 49285 49286 49287 r49285 r49286)) (OptReplay.join certDb 49287 49288 49290 r49287 (OptReplay.join certDb 49288 49289 49290 r49288 r49289)))) (OptReplay.join certDb 49290 49296 49302 (OptReplay.join certDb 49290 49293 49296 (OptReplay.join certDb 49290 49291 49293 r49290 (OptReplay.join certDb 49291 49292 49293 r49291 r49292)) (OptReplay.join certDb 49293 49294 49296 r49293 (OptReplay.join certDb 49294 49295 49296 r49294 r49295))) (OptReplay.join certDb 49296 49299 49302 (OptReplay.join certDb 49296 49297 49299 r49296 (OptReplay.join certDb 49297 49298 49299 r49297 r49298)) (OptReplay.join certDb 49299 49300 49302 r49299 (OptReplay.join certDb 49300 49301 49302 r49300 r49301)))))) (OptReplay.join certDb 49302 49324 49347 (OptReplay.join certDb 49302 49313 49324 (OptReplay.join certDb 49302 49307 49313 (OptReplay.join certDb 49302 49304 49307 (OptReplay.join certDb 49302 49303 49304 r49302 r49303) (OptReplay.join certDb 49304 49305 49307 r49304 (OptReplay.join certDb 49305 49306 49307 r49305 r49306))) (OptReplay.join certDb 49307 49310 49313 (OptReplay.join certDb 49307 49308 49310 r49307 (OptReplay.join certDb 49308 49309 49310 r49308 r49309)) (OptReplay.join certDb 49310 49311 49313 r49310 (OptReplay.join certDb 49311 49312 49313 r49311 r49312)))) (OptReplay.join certDb 49313 49318 49324 (OptReplay.join certDb 49313 49315 49318 (OptReplay.join certDb 49313 49314 49315 r49313 r49314) (OptReplay.join certDb 49315 49316 49318 r49315 (OptReplay.join certDb 49316 49317 49318 r49316 r49317))) (OptReplay.join certDb 49318 49321 49324 (OptReplay.join certDb 49318 49319 49321 r49318 (OptReplay.join certDb 49319 49320 49321 r49319 r49320)) (OptReplay.join certDb 49321 49322 49324 r49321 (OptReplay.join certDb 49322 49323 49324 r49322 r49323))))) (OptReplay.join certDb 49324 49335 49347 (OptReplay.join certDb 49324 49329 49335 (OptReplay.join certDb 49324 49326 49329 (OptReplay.join certDb 49324 49325 49326 r49324 r49325) (OptReplay.join certDb 49326 49327 49329 r49326 (OptReplay.join certDb 49327 49328 49329 r49327 r49328))) (OptReplay.join certDb 49329 49332 49335 (OptReplay.join certDb 49329 49330 49332 r49329 (OptReplay.join certDb 49330 49331 49332 r49330 r49331)) (OptReplay.join certDb 49332 49333 49335 r49332 (OptReplay.join certDb 49333 49334 49335 r49333 r49334)))) (OptReplay.join certDb 49335 49341 49347 (OptReplay.join certDb 49335 49338 49341 (OptReplay.join certDb 49335 49336 49338 r49335 (OptReplay.join certDb 49336 49337 49338 r49336 r49337)) (OptReplay.join certDb 49338 49339 49341 r49338 (OptReplay.join certDb 49339 49340 49341 r49339 r49340))) (OptReplay.join certDb 49341 49344 49347 (OptReplay.join certDb 49341 49342 49344 r49341 (OptReplay.join certDb 49342 49343 49344 r49342 r49343)) (OptReplay.join certDb 49344 49345 49347 r49344 (OptReplay.join certDb 49345 49346 49347 r49345 r49346))))))) (OptReplay.join certDb 49347 49392 49437 (OptReplay.join certDb 49347 49369 49392 (OptReplay.join certDb 49347 49358 49369 (OptReplay.join certDb 49347 49352 49358 (OptReplay.join certDb 49347 49349 49352 (OptReplay.join certDb 49347 49348 49349 r49347 r49348) (OptReplay.join certDb 49349 49350 49352 r49349 (OptReplay.join certDb 49350 49351 49352 r49350 r49351))) (OptReplay.join certDb 49352 49355 49358 (OptReplay.join certDb 49352 49353 49355 r49352 (OptReplay.join certDb 49353 49354 49355 r49353 r49354)) (OptReplay.join certDb 49355 49356 49358 r49355 (OptReplay.join certDb 49356 49357 49358 r49356 r49357)))) (OptReplay.join certDb 49358 49363 49369 (OptReplay.join certDb 49358 49360 49363 (OptReplay.join certDb 49358 49359 49360 r49358 r49359) (OptReplay.join certDb 49360 49361 49363 r49360 (OptReplay.join certDb 49361 49362 49363 r49361 r49362))) (OptReplay.join certDb 49363 49366 49369 (OptReplay.join certDb 49363 49364 49366 r49363 (OptReplay.join certDb 49364 49365 49366 r49364 r49365)) (OptReplay.join certDb 49366 49367 49369 r49366 (OptReplay.join certDb 49367 49368 49369 r49367 r49368))))) (OptReplay.join certDb 49369 49380 49392 (OptReplay.join certDb 49369 49374 49380 (OptReplay.join certDb 49369 49371 49374 (OptReplay.join certDb 49369 49370 49371 r49369 r49370) (OptReplay.join certDb 49371 49372 49374 r49371 (OptReplay.join certDb 49372 49373 49374 r49372 r49373))) (OptReplay.join certDb 49374 49377 49380 (OptReplay.join certDb 49374 49375 49377 r49374 (OptReplay.join certDb 49375 49376 49377 r49375 r49376)) (OptReplay.join certDb 49377 49378 49380 r49377 (OptReplay.join certDb 49378 49379 49380 r49378 r49379)))) (OptReplay.join certDb 49380 49386 49392 (OptReplay.join certDb 49380 49383 49386 (OptReplay.join certDb 49380 49381 49383 r49380 (OptReplay.join certDb 49381 49382 49383 r49381 r49382)) (OptReplay.join certDb 49383 49384 49386 r49383 (OptReplay.join certDb 49384 49385 49386 r49384 r49385))) (OptReplay.join certDb 49386 49389 49392 (OptReplay.join certDb 49386 49387 49389 r49386 (OptReplay.join certDb 49387 49388 49389 r49387 r49388)) (OptReplay.join certDb 49389 49390 49392 r49389 (OptReplay.join certDb 49390 49391 49392 r49390 r49391)))))) (OptReplay.join certDb 49392 49414 49437 (OptReplay.join certDb 49392 49403 49414 (OptReplay.join certDb 49392 49397 49403 (OptReplay.join certDb 49392 49394 49397 (OptReplay.join certDb 49392 49393 49394 r49392 r49393) (OptReplay.join certDb 49394 49395 49397 r49394 (OptReplay.join certDb 49395 49396 49397 r49395 r49396))) (OptReplay.join certDb 49397 49400 49403 (OptReplay.join certDb 49397 49398 49400 r49397 (OptReplay.join certDb 49398 49399 49400 r49398 r49399)) (OptReplay.join certDb 49400 49401 49403 r49400 (OptReplay.join certDb 49401 49402 49403 r49401 r49402)))) (OptReplay.join certDb 49403 49408 49414 (OptReplay.join certDb 49403 49405 49408 (OptReplay.join certDb 49403 49404 49405 r49403 r49404) (OptReplay.join certDb 49405 49406 49408 r49405 (OptReplay.join certDb 49406 49407 49408 r49406 r49407))) (OptReplay.join certDb 49408 49411 49414 (OptReplay.join certDb 49408 49409 49411 r49408 (OptReplay.join certDb 49409 49410 49411 r49409 r49410)) (OptReplay.join certDb 49411 49412 49414 r49411 (OptReplay.join certDb 49412 49413 49414 r49412 r49413))))) (OptReplay.join certDb 49414 49425 49437 (OptReplay.join certDb 49414 49419 49425 (OptReplay.join certDb 49414 49416 49419 (OptReplay.join certDb 49414 49415 49416 r49414 r49415) (OptReplay.join certDb 49416 49417 49419 r49416 (OptReplay.join certDb 49417 49418 49419 r49417 r49418))) (OptReplay.join certDb 49419 49422 49425 (OptReplay.join certDb 49419 49420 49422 r49419 (OptReplay.join certDb 49420 49421 49422 r49420 r49421)) (OptReplay.join certDb 49422 49423 49425 r49422 (OptReplay.join certDb 49423 49424 49425 r49423 r49424)))) (OptReplay.join certDb 49425 49431 49437 (OptReplay.join certDb 49425 49428 49431 (OptReplay.join certDb 49425 49426 49428 r49425 (OptReplay.join certDb 49426 49427 49428 r49426 r49427)) (OptReplay.join certDb 49428 49429 49431 r49428 (OptReplay.join certDb 49429 49430 49431 r49429 r49430))) (OptReplay.join certDb 49431 49434 49437 (OptReplay.join certDb 49431 49432 49434 r49431 (OptReplay.join certDb 49432 49433 49434 r49432 r49433)) (OptReplay.join certDb 49434 49435 49437 r49434 (OptReplay.join certDb 49435 49436 49437 r49435 r49436)))))))))) (OptReplay.join certDb 49437 49797 50157 (OptReplay.join certDb 49437 49617 49797 (OptReplay.join certDb 49437 49527 49617 (OptReplay.join certDb 49437 49482 49527 (OptReplay.join certDb 49437 49459 49482 (OptReplay.join certDb 49437 49448 49459 (OptReplay.join certDb 49437 49442 49448 (OptReplay.join certDb 49437 49439 49442 (OptReplay.join certDb 49437 49438 49439 r49437 r49438) (OptReplay.join certDb 49439 49440 49442 r49439 (OptReplay.join certDb 49440 49441 49442 r49440 r49441))) (OptReplay.join certDb 49442 49445 49448 (OptReplay.join certDb 49442 49443 49445 r49442 (OptReplay.join certDb 49443 49444 49445 r49443 r49444)) (OptReplay.join certDb 49445 49446 49448 r49445 (OptReplay.join certDb 49446 49447 49448 r49446 r49447)))) (OptReplay.join certDb 49448 49453 49459 (OptReplay.join certDb 49448 49450 49453 (OptReplay.join certDb 49448 49449 49450 r49448 r49449) (OptReplay.join certDb 49450 49451 49453 r49450 (OptReplay.join certDb 49451 49452 49453 r49451 r49452))) (OptReplay.join certDb 49453 49456 49459 (OptReplay.join certDb 49453 49454 49456 r49453 (OptReplay.join certDb 49454 49455 49456 r49454 r49455)) (OptReplay.join certDb 49456 49457 49459 r49456 (OptReplay.join certDb 49457 49458 49459 r49457 r49458))))) (OptReplay.join certDb 49459 49470 49482 (OptReplay.join certDb 49459 49464 49470 (OptReplay.join certDb 49459 49461 49464 (OptReplay.join certDb 49459 49460 49461 r49459 r49460) (OptReplay.join certDb 49461 49462 49464 r49461 (OptReplay.join certDb 49462 49463 49464 r49462 r49463))) (OptReplay.join certDb 49464 49467 49470 (OptReplay.join certDb 49464 49465 49467 r49464 (OptReplay.join certDb 49465 49466 49467 r49465 r49466)) (OptReplay.join certDb 49467 49468 49470 r49467 (OptReplay.join certDb 49468 49469 49470 r49468 r49469)))) (OptReplay.join certDb 49470 49476 49482 (OptReplay.join certDb 49470 49473 49476 (OptReplay.join certDb 49470 49471 49473 r49470 (OptReplay.join certDb 49471 49472 49473 r49471 r49472)) (OptReplay.join certDb 49473 49474 49476 r49473 (OptReplay.join certDb 49474 49475 49476 r49474 r49475))) (OptReplay.join certDb 49476 49479 49482 (OptReplay.join certDb 49476 49477 49479 r49476 (OptReplay.join certDb 49477 49478 49479 r49477 r49478)) (OptReplay.join certDb 49479 49480 49482 r49479 (OptReplay.join certDb 49480 49481 49482 r49480 r49481)))))) (OptReplay.join certDb 49482 49504 49527 (OptReplay.join certDb 49482 49493 49504 (OptReplay.join certDb 49482 49487 49493 (OptReplay.join certDb 49482 49484 49487 (OptReplay.join certDb 49482 49483 49484 r49482 r49483) (OptReplay.join certDb 49484 49485 49487 r49484 (OptReplay.join certDb 49485 49486 49487 r49485 r49486))) (OptReplay.join certDb 49487 49490 49493 (OptReplay.join certDb 49487 49488 49490 r49487 (OptReplay.join certDb 49488 49489 49490 r49488 r49489)) (OptReplay.join certDb 49490 49491 49493 r49490 (OptReplay.join certDb 49491 49492 49493 r49491 r49492)))) (OptReplay.join certDb 49493 49498 49504 (OptReplay.join certDb 49493 49495 49498 (OptReplay.join certDb 49493 49494 49495 r49493 r49494) (OptReplay.join certDb 49495 49496 49498 r49495 (OptReplay.join certDb 49496 49497 49498 r49496 r49497))) (OptReplay.join certDb 49498 49501 49504 (OptReplay.join certDb 49498 49499 49501 r49498 (OptReplay.join certDb 49499 49500 49501 r49499 r49500)) (OptReplay.join certDb 49501 49502 49504 r49501 (OptReplay.join certDb 49502 49503 49504 r49502 r49503))))) (OptReplay.join certDb 49504 49515 49527 (OptReplay.join certDb 49504 49509 49515 (OptReplay.join certDb 49504 49506 49509 (OptReplay.join certDb 49504 49505 49506 r49504 r49505) (OptReplay.join certDb 49506 49507 49509 r49506 (OptReplay.join certDb 49507 49508 49509 r49507 r49508))) (OptReplay.join certDb 49509 49512 49515 (OptReplay.join certDb 49509 49510 49512 r49509 (OptReplay.join certDb 49510 49511 49512 r49510 r49511)) (OptReplay.join certDb 49512 49513 49515 r49512 (OptReplay.join certDb 49513 49514 49515 r49513 r49514)))) (OptReplay.join certDb 49515 49521 49527 (OptReplay.join certDb 49515 49518 49521 (OptReplay.join certDb 49515 49516 49518 r49515 (OptReplay.join certDb 49516 49517 49518 r49516 r49517)) (OptReplay.join certDb 49518 49519 49521 r49518 (OptReplay.join certDb 49519 49520 49521 r49519 r49520))) (OptReplay.join certDb 49521 49524 49527 (OptReplay.join certDb 49521 49522 49524 r49521 (OptReplay.join certDb 49522 49523 49524 r49522 r49523)) (OptReplay.join certDb 49524 49525 49527 r49524 (OptReplay.join certDb 49525 49526 49527 r49525 r49526))))))) (OptReplay.join certDb 49527 49572 49617 (OptReplay.join certDb 49527 49549 49572 (OptReplay.join certDb 49527 49538 49549 (OptReplay.join certDb 49527 49532 49538 (OptReplay.join certDb 49527 49529 49532 (OptReplay.join certDb 49527 49528 49529 r49527 r49528) (OptReplay.join certDb 49529 49530 49532 r49529 (OptReplay.join certDb 49530 49531 49532 r49530 r49531))) (OptReplay.join certDb 49532 49535 49538 (OptReplay.join certDb 49532 49533 49535 r49532 (OptReplay.join certDb 49533 49534 49535 r49533 r49534)) (OptReplay.join certDb 49535 49536 49538 r49535 (OptReplay.join certDb 49536 49537 49538 r49536 r49537)))) (OptReplay.join certDb 49538 49543 49549 (OptReplay.join certDb 49538 49540 49543 (OptReplay.join certDb 49538 49539 49540 r49538 r49539) (OptReplay.join certDb 49540 49541 49543 r49540 (OptReplay.join certDb 49541 49542 49543 r49541 r49542))) (OptReplay.join certDb 49543 49546 49549 (OptReplay.join certDb 49543 49544 49546 r49543 (OptReplay.join certDb 49544 49545 49546 r49544 r49545)) (OptReplay.join certDb 49546 49547 49549 r49546 (OptReplay.join certDb 49547 49548 49549 r49547 r49548))))) (OptReplay.join certDb 49549 49560 49572 (OptReplay.join certDb 49549 49554 49560 (OptReplay.join certDb 49549 49551 49554 (OptReplay.join certDb 49549 49550 49551 r49549 r49550) (OptReplay.join certDb 49551 49552 49554 r49551 (OptReplay.join certDb 49552 49553 49554 r49552 r49553))) (OptReplay.join certDb 49554 49557 49560 (OptReplay.join certDb 49554 49555 49557 r49554 (OptReplay.join certDb 49555 49556 49557 r49555 r49556)) (OptReplay.join certDb 49557 49558 49560 r49557 (OptReplay.join certDb 49558 49559 49560 r49558 r49559)))) (OptReplay.join certDb 49560 49566 49572 (OptReplay.join certDb 49560 49563 49566 (OptReplay.join certDb 49560 49561 49563 r49560 (OptReplay.join certDb 49561 49562 49563 r49561 r49562)) (OptReplay.join certDb 49563 49564 49566 r49563 (OptReplay.join certDb 49564 49565 49566 r49564 r49565))) (OptReplay.join certDb 49566 49569 49572 (OptReplay.join certDb 49566 49567 49569 r49566 (OptReplay.join certDb 49567 49568 49569 r49567 r49568)) (OptReplay.join certDb 49569 49570 49572 r49569 (OptReplay.join certDb 49570 49571 49572 r49570 r49571)))))) (OptReplay.join certDb 49572 49594 49617 (OptReplay.join certDb 49572 49583 49594 (OptReplay.join certDb 49572 49577 49583 (OptReplay.join certDb 49572 49574 49577 (OptReplay.join certDb 49572 49573 49574 r49572 r49573) (OptReplay.join certDb 49574 49575 49577 r49574 (OptReplay.join certDb 49575 49576 49577 r49575 r49576))) (OptReplay.join certDb 49577 49580 49583 (OptReplay.join certDb 49577 49578 49580 r49577 (OptReplay.join certDb 49578 49579 49580 r49578 r49579)) (OptReplay.join certDb 49580 49581 49583 r49580 (OptReplay.join certDb 49581 49582 49583 r49581 r49582)))) (OptReplay.join certDb 49583 49588 49594 (OptReplay.join certDb 49583 49585 49588 (OptReplay.join certDb 49583 49584 49585 r49583 r49584) (OptReplay.join certDb 49585 49586 49588 r49585 (OptReplay.join certDb 49586 49587 49588 r49586 r49587))) (OptReplay.join certDb 49588 49591 49594 (OptReplay.join certDb 49588 49589 49591 r49588 (OptReplay.join certDb 49589 49590 49591 r49589 r49590)) (OptReplay.join certDb 49591 49592 49594 r49591 (OptReplay.join certDb 49592 49593 49594 r49592 r49593))))) (OptReplay.join certDb 49594 49605 49617 (OptReplay.join certDb 49594 49599 49605 (OptReplay.join certDb 49594 49596 49599 (OptReplay.join certDb 49594 49595 49596 r49594 r49595) (OptReplay.join certDb 49596 49597 49599 r49596 (OptReplay.join certDb 49597 49598 49599 r49597 r49598))) (OptReplay.join certDb 49599 49602 49605 (OptReplay.join certDb 49599 49600 49602 r49599 (OptReplay.join certDb 49600 49601 49602 r49600 r49601)) (OptReplay.join certDb 49602 49603 49605 r49602 (OptReplay.join certDb 49603 49604 49605 r49603 r49604)))) (OptReplay.join certDb 49605 49611 49617 (OptReplay.join certDb 49605 49608 49611 (OptReplay.join certDb 49605 49606 49608 r49605 (OptReplay.join certDb 49606 49607 49608 r49606 r49607)) (OptReplay.join certDb 49608 49609 49611 r49608 (OptReplay.join certDb 49609 49610 49611 r49609 r49610))) (OptReplay.join certDb 49611 49614 49617 (OptReplay.join certDb 49611 49612 49614 r49611 (OptReplay.join certDb 49612 49613 49614 r49612 r49613)) (OptReplay.join certDb 49614 49615 49617 r49614 (OptReplay.join certDb 49615 49616 49617 r49615 r49616)))))))) (OptReplay.join certDb 49617 49707 49797 (OptReplay.join certDb 49617 49662 49707 (OptReplay.join certDb 49617 49639 49662 (OptReplay.join certDb 49617 49628 49639 (OptReplay.join certDb 49617 49622 49628 (OptReplay.join certDb 49617 49619 49622 (OptReplay.join certDb 49617 49618 49619 r49617 r49618) (OptReplay.join certDb 49619 49620 49622 r49619 (OptReplay.join certDb 49620 49621 49622 r49620 r49621))) (OptReplay.join certDb 49622 49625 49628 (OptReplay.join certDb 49622 49623 49625 r49622 (OptReplay.join certDb 49623 49624 49625 r49623 r49624)) (OptReplay.join certDb 49625 49626 49628 r49625 (OptReplay.join certDb 49626 49627 49628 r49626 r49627)))) (OptReplay.join certDb 49628 49633 49639 (OptReplay.join certDb 49628 49630 49633 (OptReplay.join certDb 49628 49629 49630 r49628 r49629) (OptReplay.join certDb 49630 49631 49633 r49630 (OptReplay.join certDb 49631 49632 49633 r49631 r49632))) (OptReplay.join certDb 49633 49636 49639 (OptReplay.join certDb 49633 49634 49636 r49633 (OptReplay.join certDb 49634 49635 49636 r49634 r49635)) (OptReplay.join certDb 49636 49637 49639 r49636 (OptReplay.join certDb 49637 49638 49639 r49637 r49638))))) (OptReplay.join certDb 49639 49650 49662 (OptReplay.join certDb 49639 49644 49650 (OptReplay.join certDb 49639 49641 49644 (OptReplay.join certDb 49639 49640 49641 r49639 r49640) (OptReplay.join certDb 49641 49642 49644 r49641 (OptReplay.join certDb 49642 49643 49644 r49642 r49643))) (OptReplay.join certDb 49644 49647 49650 (OptReplay.join certDb 49644 49645 49647 r49644 (OptReplay.join certDb 49645 49646 49647 r49645 r49646)) (OptReplay.join certDb 49647 49648 49650 r49647 (OptReplay.join certDb 49648 49649 49650 r49648 r49649)))) (OptReplay.join certDb 49650 49656 49662 (OptReplay.join certDb 49650 49653 49656 (OptReplay.join certDb 49650 49651 49653 r49650 (OptReplay.join certDb 49651 49652 49653 r49651 r49652)) (OptReplay.join certDb 49653 49654 49656 r49653 (OptReplay.join certDb 49654 49655 49656 r49654 r49655))) (OptReplay.join certDb 49656 49659 49662 (OptReplay.join certDb 49656 49657 49659 r49656 (OptReplay.join certDb 49657 49658 49659 r49657 r49658)) (OptReplay.join certDb 49659 49660 49662 r49659 (OptReplay.join certDb 49660 49661 49662 r49660 r49661)))))) (OptReplay.join certDb 49662 49684 49707 (OptReplay.join certDb 49662 49673 49684 (OptReplay.join certDb 49662 49667 49673 (OptReplay.join certDb 49662 49664 49667 (OptReplay.join certDb 49662 49663 49664 r49662 r49663) (OptReplay.join certDb 49664 49665 49667 r49664 (OptReplay.join certDb 49665 49666 49667 r49665 r49666))) (OptReplay.join certDb 49667 49670 49673 (OptReplay.join certDb 49667 49668 49670 r49667 (OptReplay.join certDb 49668 49669 49670 r49668 r49669)) (OptReplay.join certDb 49670 49671 49673 r49670 (OptReplay.join certDb 49671 49672 49673 r49671 r49672)))) (OptReplay.join certDb 49673 49678 49684 (OptReplay.join certDb 49673 49675 49678 (OptReplay.join certDb 49673 49674 49675 r49673 r49674) (OptReplay.join certDb 49675 49676 49678 r49675 (OptReplay.join certDb 49676 49677 49678 r49676 r49677))) (OptReplay.join certDb 49678 49681 49684 (OptReplay.join certDb 49678 49679 49681 r49678 (OptReplay.join certDb 49679 49680 49681 r49679 r49680)) (OptReplay.join certDb 49681 49682 49684 r49681 (OptReplay.join certDb 49682 49683 49684 r49682 r49683))))) (OptReplay.join certDb 49684 49695 49707 (OptReplay.join certDb 49684 49689 49695 (OptReplay.join certDb 49684 49686 49689 (OptReplay.join certDb 49684 49685 49686 r49684 r49685) (OptReplay.join certDb 49686 49687 49689 r49686 (OptReplay.join certDb 49687 49688 49689 r49687 r49688))) (OptReplay.join certDb 49689 49692 49695 (OptReplay.join certDb 49689 49690 49692 r49689 (OptReplay.join certDb 49690 49691 49692 r49690 r49691)) (OptReplay.join certDb 49692 49693 49695 r49692 (OptReplay.join certDb 49693 49694 49695 r49693 r49694)))) (OptReplay.join certDb 49695 49701 49707 (OptReplay.join certDb 49695 49698 49701 (OptReplay.join certDb 49695 49696 49698 r49695 (OptReplay.join certDb 49696 49697 49698 r49696 r49697)) (OptReplay.join certDb 49698 49699 49701 r49698 (OptReplay.join certDb 49699 49700 49701 r49699 r49700))) (OptReplay.join certDb 49701 49704 49707 (OptReplay.join certDb 49701 49702 49704 r49701 (OptReplay.join certDb 49702 49703 49704 r49702 r49703)) (OptReplay.join certDb 49704 49705 49707 r49704 (OptReplay.join certDb 49705 49706 49707 r49705 r49706))))))) (OptReplay.join certDb 49707 49752 49797 (OptReplay.join certDb 49707 49729 49752 (OptReplay.join certDb 49707 49718 49729 (OptReplay.join certDb 49707 49712 49718 (OptReplay.join certDb 49707 49709 49712 (OptReplay.join certDb 49707 49708 49709 r49707 r49708) (OptReplay.join certDb 49709 49710 49712 r49709 (OptReplay.join certDb 49710 49711 49712 r49710 r49711))) (OptReplay.join certDb 49712 49715 49718 (OptReplay.join certDb 49712 49713 49715 r49712 (OptReplay.join certDb 49713 49714 49715 r49713 r49714)) (OptReplay.join certDb 49715 49716 49718 r49715 (OptReplay.join certDb 49716 49717 49718 r49716 r49717)))) (OptReplay.join certDb 49718 49723 49729 (OptReplay.join certDb 49718 49720 49723 (OptReplay.join certDb 49718 49719 49720 r49718 r49719) (OptReplay.join certDb 49720 49721 49723 r49720 (OptReplay.join certDb 49721 49722 49723 r49721 r49722))) (OptReplay.join certDb 49723 49726 49729 (OptReplay.join certDb 49723 49724 49726 r49723 (OptReplay.join certDb 49724 49725 49726 r49724 r49725)) (OptReplay.join certDb 49726 49727 49729 r49726 (OptReplay.join certDb 49727 49728 49729 r49727 r49728))))) (OptReplay.join certDb 49729 49740 49752 (OptReplay.join certDb 49729 49734 49740 (OptReplay.join certDb 49729 49731 49734 (OptReplay.join certDb 49729 49730 49731 r49729 r49730) (OptReplay.join certDb 49731 49732 49734 r49731 (OptReplay.join certDb 49732 49733 49734 r49732 r49733))) (OptReplay.join certDb 49734 49737 49740 (OptReplay.join certDb 49734 49735 49737 r49734 (OptReplay.join certDb 49735 49736 49737 r49735 r49736)) (OptReplay.join certDb 49737 49738 49740 r49737 (OptReplay.join certDb 49738 49739 49740 r49738 r49739)))) (OptReplay.join certDb 49740 49746 49752 (OptReplay.join certDb 49740 49743 49746 (OptReplay.join certDb 49740 49741 49743 r49740 (OptReplay.join certDb 49741 49742 49743 r49741 r49742)) (OptReplay.join certDb 49743 49744 49746 r49743 (OptReplay.join certDb 49744 49745 49746 r49744 r49745))) (OptReplay.join certDb 49746 49749 49752 (OptReplay.join certDb 49746 49747 49749 r49746 (OptReplay.join certDb 49747 49748 49749 r49747 r49748)) (OptReplay.join certDb 49749 49750 49752 r49749 (OptReplay.join certDb 49750 49751 49752 r49750 r49751)))))) (OptReplay.join certDb 49752 49774 49797 (OptReplay.join certDb 49752 49763 49774 (OptReplay.join certDb 49752 49757 49763 (OptReplay.join certDb 49752 49754 49757 (OptReplay.join certDb 49752 49753 49754 r49752 r49753) (OptReplay.join certDb 49754 49755 49757 r49754 (OptReplay.join certDb 49755 49756 49757 r49755 r49756))) (OptReplay.join certDb 49757 49760 49763 (OptReplay.join certDb 49757 49758 49760 r49757 (OptReplay.join certDb 49758 49759 49760 r49758 r49759)) (OptReplay.join certDb 49760 49761 49763 r49760 (OptReplay.join certDb 49761 49762 49763 r49761 r49762)))) (OptReplay.join certDb 49763 49768 49774 (OptReplay.join certDb 49763 49765 49768 (OptReplay.join certDb 49763 49764 49765 r49763 r49764) (OptReplay.join certDb 49765 49766 49768 r49765 (OptReplay.join certDb 49766 49767 49768 r49766 r49767))) (OptReplay.join certDb 49768 49771 49774 (OptReplay.join certDb 49768 49769 49771 r49768 (OptReplay.join certDb 49769 49770 49771 r49769 r49770)) (OptReplay.join certDb 49771 49772 49774 r49771 (OptReplay.join certDb 49772 49773 49774 r49772 r49773))))) (OptReplay.join certDb 49774 49785 49797 (OptReplay.join certDb 49774 49779 49785 (OptReplay.join certDb 49774 49776 49779 (OptReplay.join certDb 49774 49775 49776 r49774 r49775) (OptReplay.join certDb 49776 49777 49779 r49776 (OptReplay.join certDb 49777 49778 49779 r49777 r49778))) (OptReplay.join certDb 49779 49782 49785 (OptReplay.join certDb 49779 49780 49782 r49779 (OptReplay.join certDb 49780 49781 49782 r49780 r49781)) (OptReplay.join certDb 49782 49783 49785 r49782 (OptReplay.join certDb 49783 49784 49785 r49783 r49784)))) (OptReplay.join certDb 49785 49791 49797 (OptReplay.join certDb 49785 49788 49791 (OptReplay.join certDb 49785 49786 49788 r49785 (OptReplay.join certDb 49786 49787 49788 r49786 r49787)) (OptReplay.join certDb 49788 49789 49791 r49788 (OptReplay.join certDb 49789 49790 49791 r49789 r49790))) (OptReplay.join certDb 49791 49794 49797 (OptReplay.join certDb 49791 49792 49794 r49791 (OptReplay.join certDb 49792 49793 49794 r49792 r49793)) (OptReplay.join certDb 49794 49795 49797 r49794 (OptReplay.join certDb 49795 49796 49797 r49795 r49796))))))))) (OptReplay.join certDb 49797 49977 50157 (OptReplay.join certDb 49797 49887 49977 (OptReplay.join certDb 49797 49842 49887 (OptReplay.join certDb 49797 49819 49842 (OptReplay.join certDb 49797 49808 49819 (OptReplay.join certDb 49797 49802 49808 (OptReplay.join certDb 49797 49799 49802 (OptReplay.join certDb 49797 49798 49799 r49797 r49798) (OptReplay.join certDb 49799 49800 49802 r49799 (OptReplay.join certDb 49800 49801 49802 r49800 r49801))) (OptReplay.join certDb 49802 49805 49808 (OptReplay.join certDb 49802 49803 49805 r49802 (OptReplay.join certDb 49803 49804 49805 r49803 r49804)) (OptReplay.join certDb 49805 49806 49808 r49805 (OptReplay.join certDb 49806 49807 49808 r49806 r49807)))) (OptReplay.join certDb 49808 49813 49819 (OptReplay.join certDb 49808 49810 49813 (OptReplay.join certDb 49808 49809 49810 r49808 r49809) (OptReplay.join certDb 49810 49811 49813 r49810 (OptReplay.join certDb 49811 49812 49813 r49811 r49812))) (OptReplay.join certDb 49813 49816 49819 (OptReplay.join certDb 49813 49814 49816 r49813 (OptReplay.join certDb 49814 49815 49816 r49814 r49815)) (OptReplay.join certDb 49816 49817 49819 r49816 (OptReplay.join certDb 49817 49818 49819 r49817 r49818))))) (OptReplay.join certDb 49819 49830 49842 (OptReplay.join certDb 49819 49824 49830 (OptReplay.join certDb 49819 49821 49824 (OptReplay.join certDb 49819 49820 49821 r49819 r49820) (OptReplay.join certDb 49821 49822 49824 r49821 (OptReplay.join certDb 49822 49823 49824 r49822 r49823))) (OptReplay.join certDb 49824 49827 49830 (OptReplay.join certDb 49824 49825 49827 r49824 (OptReplay.join certDb 49825 49826 49827 r49825 r49826)) (OptReplay.join certDb 49827 49828 49830 r49827 (OptReplay.join certDb 49828 49829 49830 r49828 r49829)))) (OptReplay.join certDb 49830 49836 49842 (OptReplay.join certDb 49830 49833 49836 (OptReplay.join certDb 49830 49831 49833 r49830 (OptReplay.join certDb 49831 49832 49833 r49831 r49832)) (OptReplay.join certDb 49833 49834 49836 r49833 (OptReplay.join certDb 49834 49835 49836 r49834 r49835))) (OptReplay.join certDb 49836 49839 49842 (OptReplay.join certDb 49836 49837 49839 r49836 (OptReplay.join certDb 49837 49838 49839 r49837 r49838)) (OptReplay.join certDb 49839 49840 49842 r49839 (OptReplay.join certDb 49840 49841 49842 r49840 r49841)))))) (OptReplay.join certDb 49842 49864 49887 (OptReplay.join certDb 49842 49853 49864 (OptReplay.join certDb 49842 49847 49853 (OptReplay.join certDb 49842 49844 49847 (OptReplay.join certDb 49842 49843 49844 r49842 r49843) (OptReplay.join certDb 49844 49845 49847 r49844 (OptReplay.join certDb 49845 49846 49847 r49845 r49846))) (OptReplay.join certDb 49847 49850 49853 (OptReplay.join certDb 49847 49848 49850 r49847 (OptReplay.join certDb 49848 49849 49850 r49848 r49849)) (OptReplay.join certDb 49850 49851 49853 r49850 (OptReplay.join certDb 49851 49852 49853 r49851 r49852)))) (OptReplay.join certDb 49853 49858 49864 (OptReplay.join certDb 49853 49855 49858 (OptReplay.join certDb 49853 49854 49855 r49853 r49854) (OptReplay.join certDb 49855 49856 49858 r49855 (OptReplay.join certDb 49856 49857 49858 r49856 r49857))) (OptReplay.join certDb 49858 49861 49864 (OptReplay.join certDb 49858 49859 49861 r49858 (OptReplay.join certDb 49859 49860 49861 r49859 r49860)) (OptReplay.join certDb 49861 49862 49864 r49861 (OptReplay.join certDb 49862 49863 49864 r49862 r49863))))) (OptReplay.join certDb 49864 49875 49887 (OptReplay.join certDb 49864 49869 49875 (OptReplay.join certDb 49864 49866 49869 (OptReplay.join certDb 49864 49865 49866 r49864 r49865) (OptReplay.join certDb 49866 49867 49869 r49866 (OptReplay.join certDb 49867 49868 49869 r49867 r49868))) (OptReplay.join certDb 49869 49872 49875 (OptReplay.join certDb 49869 49870 49872 r49869 (OptReplay.join certDb 49870 49871 49872 r49870 r49871)) (OptReplay.join certDb 49872 49873 49875 r49872 (OptReplay.join certDb 49873 49874 49875 r49873 r49874)))) (OptReplay.join certDb 49875 49881 49887 (OptReplay.join certDb 49875 49878 49881 (OptReplay.join certDb 49875 49876 49878 r49875 (OptReplay.join certDb 49876 49877 49878 r49876 r49877)) (OptReplay.join certDb 49878 49879 49881 r49878 (OptReplay.join certDb 49879 49880 49881 r49879 r49880))) (OptReplay.join certDb 49881 49884 49887 (OptReplay.join certDb 49881 49882 49884 r49881 (OptReplay.join certDb 49882 49883 49884 r49882 r49883)) (OptReplay.join certDb 49884 49885 49887 r49884 (OptReplay.join certDb 49885 49886 49887 r49885 r49886))))))) (OptReplay.join certDb 49887 49932 49977 (OptReplay.join certDb 49887 49909 49932 (OptReplay.join certDb 49887 49898 49909 (OptReplay.join certDb 49887 49892 49898 (OptReplay.join certDb 49887 49889 49892 (OptReplay.join certDb 49887 49888 49889 r49887 r49888) (OptReplay.join certDb 49889 49890 49892 r49889 (OptReplay.join certDb 49890 49891 49892 r49890 r49891))) (OptReplay.join certDb 49892 49895 49898 (OptReplay.join certDb 49892 49893 49895 r49892 (OptReplay.join certDb 49893 49894 49895 r49893 r49894)) (OptReplay.join certDb 49895 49896 49898 r49895 (OptReplay.join certDb 49896 49897 49898 r49896 r49897)))) (OptReplay.join certDb 49898 49903 49909 (OptReplay.join certDb 49898 49900 49903 (OptReplay.join certDb 49898 49899 49900 r49898 r49899) (OptReplay.join certDb 49900 49901 49903 r49900 (OptReplay.join certDb 49901 49902 49903 r49901 r49902))) (OptReplay.join certDb 49903 49906 49909 (OptReplay.join certDb 49903 49904 49906 r49903 (OptReplay.join certDb 49904 49905 49906 r49904 r49905)) (OptReplay.join certDb 49906 49907 49909 r49906 (OptReplay.join certDb 49907 49908 49909 r49907 r49908))))) (OptReplay.join certDb 49909 49920 49932 (OptReplay.join certDb 49909 49914 49920 (OptReplay.join certDb 49909 49911 49914 (OptReplay.join certDb 49909 49910 49911 r49909 r49910) (OptReplay.join certDb 49911 49912 49914 r49911 (OptReplay.join certDb 49912 49913 49914 r49912 r49913))) (OptReplay.join certDb 49914 49917 49920 (OptReplay.join certDb 49914 49915 49917 r49914 (OptReplay.join certDb 49915 49916 49917 r49915 r49916)) (OptReplay.join certDb 49917 49918 49920 r49917 (OptReplay.join certDb 49918 49919 49920 r49918 r49919)))) (OptReplay.join certDb 49920 49926 49932 (OptReplay.join certDb 49920 49923 49926 (OptReplay.join certDb 49920 49921 49923 r49920 (OptReplay.join certDb 49921 49922 49923 r49921 r49922)) (OptReplay.join certDb 49923 49924 49926 r49923 (OptReplay.join certDb 49924 49925 49926 r49924 r49925))) (OptReplay.join certDb 49926 49929 49932 (OptReplay.join certDb 49926 49927 49929 r49926 (OptReplay.join certDb 49927 49928 49929 r49927 r49928)) (OptReplay.join certDb 49929 49930 49932 r49929 (OptReplay.join certDb 49930 49931 49932 r49930 r49931)))))) (OptReplay.join certDb 49932 49954 49977 (OptReplay.join certDb 49932 49943 49954 (OptReplay.join certDb 49932 49937 49943 (OptReplay.join certDb 49932 49934 49937 (OptReplay.join certDb 49932 49933 49934 r49932 r49933) (OptReplay.join certDb 49934 49935 49937 r49934 (OptReplay.join certDb 49935 49936 49937 r49935 r49936))) (OptReplay.join certDb 49937 49940 49943 (OptReplay.join certDb 49937 49938 49940 r49937 (OptReplay.join certDb 49938 49939 49940 r49938 r49939)) (OptReplay.join certDb 49940 49941 49943 r49940 (OptReplay.join certDb 49941 49942 49943 r49941 r49942)))) (OptReplay.join certDb 49943 49948 49954 (OptReplay.join certDb 49943 49945 49948 (OptReplay.join certDb 49943 49944 49945 r49943 r49944) (OptReplay.join certDb 49945 49946 49948 r49945 (OptReplay.join certDb 49946 49947 49948 r49946 r49947))) (OptReplay.join certDb 49948 49951 49954 (OptReplay.join certDb 49948 49949 49951 r49948 (OptReplay.join certDb 49949 49950 49951 r49949 r49950)) (OptReplay.join certDb 49951 49952 49954 r49951 (OptReplay.join certDb 49952 49953 49954 r49952 r49953))))) (OptReplay.join certDb 49954 49965 49977 (OptReplay.join certDb 49954 49959 49965 (OptReplay.join certDb 49954 49956 49959 (OptReplay.join certDb 49954 49955 49956 r49954 r49955) (OptReplay.join certDb 49956 49957 49959 r49956 (OptReplay.join certDb 49957 49958 49959 r49957 r49958))) (OptReplay.join certDb 49959 49962 49965 (OptReplay.join certDb 49959 49960 49962 r49959 (OptReplay.join certDb 49960 49961 49962 r49960 r49961)) (OptReplay.join certDb 49962 49963 49965 r49962 (OptReplay.join certDb 49963 49964 49965 r49963 r49964)))) (OptReplay.join certDb 49965 49971 49977 (OptReplay.join certDb 49965 49968 49971 (OptReplay.join certDb 49965 49966 49968 r49965 (OptReplay.join certDb 49966 49967 49968 r49966 r49967)) (OptReplay.join certDb 49968 49969 49971 r49968 (OptReplay.join certDb 49969 49970 49971 r49969 r49970))) (OptReplay.join certDb 49971 49974 49977 (OptReplay.join certDb 49971 49972 49974 r49971 (OptReplay.join certDb 49972 49973 49974 r49972 r49973)) (OptReplay.join certDb 49974 49975 49977 r49974 (OptReplay.join certDb 49975 49976 49977 r49975 r49976)))))))) (OptReplay.join certDb 49977 50067 50157 (OptReplay.join certDb 49977 50022 50067 (OptReplay.join certDb 49977 49999 50022 (OptReplay.join certDb 49977 49988 49999 (OptReplay.join certDb 49977 49982 49988 (OptReplay.join certDb 49977 49979 49982 (OptReplay.join certDb 49977 49978 49979 r49977 r49978) (OptReplay.join certDb 49979 49980 49982 r49979 (OptReplay.join certDb 49980 49981 49982 r49980 r49981))) (OptReplay.join certDb 49982 49985 49988 (OptReplay.join certDb 49982 49983 49985 r49982 (OptReplay.join certDb 49983 49984 49985 r49983 r49984)) (OptReplay.join certDb 49985 49986 49988 r49985 (OptReplay.join certDb 49986 49987 49988 r49986 r49987)))) (OptReplay.join certDb 49988 49993 49999 (OptReplay.join certDb 49988 49990 49993 (OptReplay.join certDb 49988 49989 49990 r49988 r49989) (OptReplay.join certDb 49990 49991 49993 r49990 (OptReplay.join certDb 49991 49992 49993 r49991 r49992))) (OptReplay.join certDb 49993 49996 49999 (OptReplay.join certDb 49993 49994 49996 r49993 (OptReplay.join certDb 49994 49995 49996 r49994 r49995)) (OptReplay.join certDb 49996 49997 49999 r49996 (OptReplay.join certDb 49997 49998 49999 r49997 r49998))))) (OptReplay.join certDb 49999 50010 50022 (OptReplay.join certDb 49999 50004 50010 (OptReplay.join certDb 49999 50001 50004 (OptReplay.join certDb 49999 50000 50001 r49999 r50000) (OptReplay.join certDb 50001 50002 50004 r50001 (OptReplay.join certDb 50002 50003 50004 r50002 r50003))) (OptReplay.join certDb 50004 50007 50010 (OptReplay.join certDb 50004 50005 50007 r50004 (OptReplay.join certDb 50005 50006 50007 r50005 r50006)) (OptReplay.join certDb 50007 50008 50010 r50007 (OptReplay.join certDb 50008 50009 50010 r50008 r50009)))) (OptReplay.join certDb 50010 50016 50022 (OptReplay.join certDb 50010 50013 50016 (OptReplay.join certDb 50010 50011 50013 r50010 (OptReplay.join certDb 50011 50012 50013 r50011 r50012)) (OptReplay.join certDb 50013 50014 50016 r50013 (OptReplay.join certDb 50014 50015 50016 r50014 r50015))) (OptReplay.join certDb 50016 50019 50022 (OptReplay.join certDb 50016 50017 50019 r50016 (OptReplay.join certDb 50017 50018 50019 r50017 r50018)) (OptReplay.join certDb 50019 50020 50022 r50019 (OptReplay.join certDb 50020 50021 50022 r50020 r50021)))))) (OptReplay.join certDb 50022 50044 50067 (OptReplay.join certDb 50022 50033 50044 (OptReplay.join certDb 50022 50027 50033 (OptReplay.join certDb 50022 50024 50027 (OptReplay.join certDb 50022 50023 50024 r50022 r50023) (OptReplay.join certDb 50024 50025 50027 r50024 (OptReplay.join certDb 50025 50026 50027 r50025 r50026))) (OptReplay.join certDb 50027 50030 50033 (OptReplay.join certDb 50027 50028 50030 r50027 (OptReplay.join certDb 50028 50029 50030 r50028 r50029)) (OptReplay.join certDb 50030 50031 50033 r50030 (OptReplay.join certDb 50031 50032 50033 r50031 r50032)))) (OptReplay.join certDb 50033 50038 50044 (OptReplay.join certDb 50033 50035 50038 (OptReplay.join certDb 50033 50034 50035 r50033 r50034) (OptReplay.join certDb 50035 50036 50038 r50035 (OptReplay.join certDb 50036 50037 50038 r50036 r50037))) (OptReplay.join certDb 50038 50041 50044 (OptReplay.join certDb 50038 50039 50041 r50038 (OptReplay.join certDb 50039 50040 50041 r50039 r50040)) (OptReplay.join certDb 50041 50042 50044 r50041 (OptReplay.join certDb 50042 50043 50044 r50042 r50043))))) (OptReplay.join certDb 50044 50055 50067 (OptReplay.join certDb 50044 50049 50055 (OptReplay.join certDb 50044 50046 50049 (OptReplay.join certDb 50044 50045 50046 r50044 r50045) (OptReplay.join certDb 50046 50047 50049 r50046 (OptReplay.join certDb 50047 50048 50049 r50047 r50048))) (OptReplay.join certDb 50049 50052 50055 (OptReplay.join certDb 50049 50050 50052 r50049 (OptReplay.join certDb 50050 50051 50052 r50050 r50051)) (OptReplay.join certDb 50052 50053 50055 r50052 (OptReplay.join certDb 50053 50054 50055 r50053 r50054)))) (OptReplay.join certDb 50055 50061 50067 (OptReplay.join certDb 50055 50058 50061 (OptReplay.join certDb 50055 50056 50058 r50055 (OptReplay.join certDb 50056 50057 50058 r50056 r50057)) (OptReplay.join certDb 50058 50059 50061 r50058 (OptReplay.join certDb 50059 50060 50061 r50059 r50060))) (OptReplay.join certDb 50061 50064 50067 (OptReplay.join certDb 50061 50062 50064 r50061 (OptReplay.join certDb 50062 50063 50064 r50062 r50063)) (OptReplay.join certDb 50064 50065 50067 r50064 (OptReplay.join certDb 50065 50066 50067 r50065 r50066))))))) (OptReplay.join certDb 50067 50112 50157 (OptReplay.join certDb 50067 50089 50112 (OptReplay.join certDb 50067 50078 50089 (OptReplay.join certDb 50067 50072 50078 (OptReplay.join certDb 50067 50069 50072 (OptReplay.join certDb 50067 50068 50069 r50067 r50068) (OptReplay.join certDb 50069 50070 50072 r50069 (OptReplay.join certDb 50070 50071 50072 r50070 r50071))) (OptReplay.join certDb 50072 50075 50078 (OptReplay.join certDb 50072 50073 50075 r50072 (OptReplay.join certDb 50073 50074 50075 r50073 r50074)) (OptReplay.join certDb 50075 50076 50078 r50075 (OptReplay.join certDb 50076 50077 50078 r50076 r50077)))) (OptReplay.join certDb 50078 50083 50089 (OptReplay.join certDb 50078 50080 50083 (OptReplay.join certDb 50078 50079 50080 r50078 r50079) (OptReplay.join certDb 50080 50081 50083 r50080 (OptReplay.join certDb 50081 50082 50083 r50081 r50082))) (OptReplay.join certDb 50083 50086 50089 (OptReplay.join certDb 50083 50084 50086 r50083 (OptReplay.join certDb 50084 50085 50086 r50084 r50085)) (OptReplay.join certDb 50086 50087 50089 r50086 (OptReplay.join certDb 50087 50088 50089 r50087 r50088))))) (OptReplay.join certDb 50089 50100 50112 (OptReplay.join certDb 50089 50094 50100 (OptReplay.join certDb 50089 50091 50094 (OptReplay.join certDb 50089 50090 50091 r50089 r50090) (OptReplay.join certDb 50091 50092 50094 r50091 (OptReplay.join certDb 50092 50093 50094 r50092 r50093))) (OptReplay.join certDb 50094 50097 50100 (OptReplay.join certDb 50094 50095 50097 r50094 (OptReplay.join certDb 50095 50096 50097 r50095 r50096)) (OptReplay.join certDb 50097 50098 50100 r50097 (OptReplay.join certDb 50098 50099 50100 r50098 r50099)))) (OptReplay.join certDb 50100 50106 50112 (OptReplay.join certDb 50100 50103 50106 (OptReplay.join certDb 50100 50101 50103 r50100 (OptReplay.join certDb 50101 50102 50103 r50101 r50102)) (OptReplay.join certDb 50103 50104 50106 r50103 (OptReplay.join certDb 50104 50105 50106 r50104 r50105))) (OptReplay.join certDb 50106 50109 50112 (OptReplay.join certDb 50106 50107 50109 r50106 (OptReplay.join certDb 50107 50108 50109 r50107 r50108)) (OptReplay.join certDb 50109 50110 50112 r50109 (OptReplay.join certDb 50110 50111 50112 r50110 r50111)))))) (OptReplay.join certDb 50112 50134 50157 (OptReplay.join certDb 50112 50123 50134 (OptReplay.join certDb 50112 50117 50123 (OptReplay.join certDb 50112 50114 50117 (OptReplay.join certDb 50112 50113 50114 r50112 r50113) (OptReplay.join certDb 50114 50115 50117 r50114 (OptReplay.join certDb 50115 50116 50117 r50115 r50116))) (OptReplay.join certDb 50117 50120 50123 (OptReplay.join certDb 50117 50118 50120 r50117 (OptReplay.join certDb 50118 50119 50120 r50118 r50119)) (OptReplay.join certDb 50120 50121 50123 r50120 (OptReplay.join certDb 50121 50122 50123 r50121 r50122)))) (OptReplay.join certDb 50123 50128 50134 (OptReplay.join certDb 50123 50125 50128 (OptReplay.join certDb 50123 50124 50125 r50123 r50124) (OptReplay.join certDb 50125 50126 50128 r50125 (OptReplay.join certDb 50126 50127 50128 r50126 r50127))) (OptReplay.join certDb 50128 50131 50134 (OptReplay.join certDb 50128 50129 50131 r50128 (OptReplay.join certDb 50129 50130 50131 r50129 r50130)) (OptReplay.join certDb 50131 50132 50134 r50131 (OptReplay.join certDb 50132 50133 50134 r50132 r50133))))) (OptReplay.join certDb 50134 50145 50157 (OptReplay.join certDb 50134 50139 50145 (OptReplay.join certDb 50134 50136 50139 (OptReplay.join certDb 50134 50135 50136 r50134 r50135) (OptReplay.join certDb 50136 50137 50139 r50136 (OptReplay.join certDb 50137 50138 50139 r50137 r50138))) (OptReplay.join certDb 50139 50142 50145 (OptReplay.join certDb 50139 50140 50142 r50139 (OptReplay.join certDb 50140 50141 50142 r50140 r50141)) (OptReplay.join certDb 50142 50143 50145 r50142 (OptReplay.join certDb 50143 50144 50145 r50143 r50144)))) (OptReplay.join certDb 50145 50151 50157 (OptReplay.join certDb 50145 50148 50151 (OptReplay.join certDb 50145 50146 50148 r50145 (OptReplay.join certDb 50146 50147 50148 r50146 r50147)) (OptReplay.join certDb 50148 50149 50151 r50148 (OptReplay.join certDb 50149 50150 50151 r50149 r50150))) (OptReplay.join certDb 50151 50154 50157 (OptReplay.join certDb 50151 50152 50154 r50151 (OptReplay.join certDb 50152 50153 50154 r50152 r50153)) (OptReplay.join certDb 50154 50155 50157 r50154 (OptReplay.join certDb 50155 50156 50157 r50155 r50156))))))))))) (OptReplay.join certDb 50157 50877 51597 (OptReplay.join certDb 50157 50517 50877 (OptReplay.join certDb 50157 50337 50517 (OptReplay.join certDb 50157 50247 50337 (OptReplay.join certDb 50157 50202 50247 (OptReplay.join certDb 50157 50179 50202 (OptReplay.join certDb 50157 50168 50179 (OptReplay.join certDb 50157 50162 50168 (OptReplay.join certDb 50157 50159 50162 (OptReplay.join certDb 50157 50158 50159 r50157 r50158) (OptReplay.join certDb 50159 50160 50162 r50159 (OptReplay.join certDb 50160 50161 50162 r50160 r50161))) (OptReplay.join certDb 50162 50165 50168 (OptReplay.join certDb 50162 50163 50165 r50162 (OptReplay.join certDb 50163 50164 50165 r50163 r50164)) (OptReplay.join certDb 50165 50166 50168 r50165 (OptReplay.join certDb 50166 50167 50168 r50166 r50167)))) (OptReplay.join certDb 50168 50173 50179 (OptReplay.join certDb 50168 50170 50173 (OptReplay.join certDb 50168 50169 50170 r50168 r50169) (OptReplay.join certDb 50170 50171 50173 r50170 (OptReplay.join certDb 50171 50172 50173 r50171 r50172))) (OptReplay.join certDb 50173 50176 50179 (OptReplay.join certDb 50173 50174 50176 r50173 (OptReplay.join certDb 50174 50175 50176 r50174 r50175)) (OptReplay.join certDb 50176 50177 50179 r50176 (OptReplay.join certDb 50177 50178 50179 r50177 r50178))))) (OptReplay.join certDb 50179 50190 50202 (OptReplay.join certDb 50179 50184 50190 (OptReplay.join certDb 50179 50181 50184 (OptReplay.join certDb 50179 50180 50181 r50179 r50180) (OptReplay.join certDb 50181 50182 50184 r50181 (OptReplay.join certDb 50182 50183 50184 r50182 r50183))) (OptReplay.join certDb 50184 50187 50190 (OptReplay.join certDb 50184 50185 50187 r50184 (OptReplay.join certDb 50185 50186 50187 r50185 r50186)) (OptReplay.join certDb 50187 50188 50190 r50187 (OptReplay.join certDb 50188 50189 50190 r50188 r50189)))) (OptReplay.join certDb 50190 50196 50202 (OptReplay.join certDb 50190 50193 50196 (OptReplay.join certDb 50190 50191 50193 r50190 (OptReplay.join certDb 50191 50192 50193 r50191 r50192)) (OptReplay.join certDb 50193 50194 50196 r50193 (OptReplay.join certDb 50194 50195 50196 r50194 r50195))) (OptReplay.join certDb 50196 50199 50202 (OptReplay.join certDb 50196 50197 50199 r50196 (OptReplay.join certDb 50197 50198 50199 r50197 r50198)) (OptReplay.join certDb 50199 50200 50202 r50199 (OptReplay.join certDb 50200 50201 50202 r50200 r50201)))))) (OptReplay.join certDb 50202 50224 50247 (OptReplay.join certDb 50202 50213 50224 (OptReplay.join certDb 50202 50207 50213 (OptReplay.join certDb 50202 50204 50207 (OptReplay.join certDb 50202 50203 50204 r50202 r50203) (OptReplay.join certDb 50204 50205 50207 r50204 (OptReplay.join certDb 50205 50206 50207 r50205 r50206))) (OptReplay.join certDb 50207 50210 50213 (OptReplay.join certDb 50207 50208 50210 r50207 (OptReplay.join certDb 50208 50209 50210 r50208 r50209)) (OptReplay.join certDb 50210 50211 50213 r50210 (OptReplay.join certDb 50211 50212 50213 r50211 r50212)))) (OptReplay.join certDb 50213 50218 50224 (OptReplay.join certDb 50213 50215 50218 (OptReplay.join certDb 50213 50214 50215 r50213 r50214) (OptReplay.join certDb 50215 50216 50218 r50215 (OptReplay.join certDb 50216 50217 50218 r50216 r50217))) (OptReplay.join certDb 50218 50221 50224 (OptReplay.join certDb 50218 50219 50221 r50218 (OptReplay.join certDb 50219 50220 50221 r50219 r50220)) (OptReplay.join certDb 50221 50222 50224 r50221 (OptReplay.join certDb 50222 50223 50224 r50222 r50223))))) (OptReplay.join certDb 50224 50235 50247 (OptReplay.join certDb 50224 50229 50235 (OptReplay.join certDb 50224 50226 50229 (OptReplay.join certDb 50224 50225 50226 r50224 r50225) (OptReplay.join certDb 50226 50227 50229 r50226 (OptReplay.join certDb 50227 50228 50229 r50227 r50228))) (OptReplay.join certDb 50229 50232 50235 (OptReplay.join certDb 50229 50230 50232 r50229 (OptReplay.join certDb 50230 50231 50232 r50230 r50231)) (OptReplay.join certDb 50232 50233 50235 r50232 (OptReplay.join certDb 50233 50234 50235 r50233 r50234)))) (OptReplay.join certDb 50235 50241 50247 (OptReplay.join certDb 50235 50238 50241 (OptReplay.join certDb 50235 50236 50238 r50235 (OptReplay.join certDb 50236 50237 50238 r50236 r50237)) (OptReplay.join certDb 50238 50239 50241 r50238 (OptReplay.join certDb 50239 50240 50241 r50239 r50240))) (OptReplay.join certDb 50241 50244 50247 (OptReplay.join certDb 50241 50242 50244 r50241 (OptReplay.join certDb 50242 50243 50244 r50242 r50243)) (OptReplay.join certDb 50244 50245 50247 r50244 (OptReplay.join certDb 50245 50246 50247 r50245 r50246))))))) (OptReplay.join certDb 50247 50292 50337 (OptReplay.join certDb 50247 50269 50292 (OptReplay.join certDb 50247 50258 50269 (OptReplay.join certDb 50247 50252 50258 (OptReplay.join certDb 50247 50249 50252 (OptReplay.join certDb 50247 50248 50249 r50247 r50248) (OptReplay.join certDb 50249 50250 50252 r50249 (OptReplay.join certDb 50250 50251 50252 r50250 r50251))) (OptReplay.join certDb 50252 50255 50258 (OptReplay.join certDb 50252 50253 50255 r50252 (OptReplay.join certDb 50253 50254 50255 r50253 r50254)) (OptReplay.join certDb 50255 50256 50258 r50255 (OptReplay.join certDb 50256 50257 50258 r50256 r50257)))) (OptReplay.join certDb 50258 50263 50269 (OptReplay.join certDb 50258 50260 50263 (OptReplay.join certDb 50258 50259 50260 r50258 r50259) (OptReplay.join certDb 50260 50261 50263 r50260 (OptReplay.join certDb 50261 50262 50263 r50261 r50262))) (OptReplay.join certDb 50263 50266 50269 (OptReplay.join certDb 50263 50264 50266 r50263 (OptReplay.join certDb 50264 50265 50266 r50264 r50265)) (OptReplay.join certDb 50266 50267 50269 r50266 (OptReplay.join certDb 50267 50268 50269 r50267 r50268))))) (OptReplay.join certDb 50269 50280 50292 (OptReplay.join certDb 50269 50274 50280 (OptReplay.join certDb 50269 50271 50274 (OptReplay.join certDb 50269 50270 50271 r50269 r50270) (OptReplay.join certDb 50271 50272 50274 r50271 (OptReplay.join certDb 50272 50273 50274 r50272 r50273))) (OptReplay.join certDb 50274 50277 50280 (OptReplay.join certDb 50274 50275 50277 r50274 (OptReplay.join certDb 50275 50276 50277 r50275 r50276)) (OptReplay.join certDb 50277 50278 50280 r50277 (OptReplay.join certDb 50278 50279 50280 r50278 r50279)))) (OptReplay.join certDb 50280 50286 50292 (OptReplay.join certDb 50280 50283 50286 (OptReplay.join certDb 50280 50281 50283 r50280 (OptReplay.join certDb 50281 50282 50283 r50281 r50282)) (OptReplay.join certDb 50283 50284 50286 r50283 (OptReplay.join certDb 50284 50285 50286 r50284 r50285))) (OptReplay.join certDb 50286 50289 50292 (OptReplay.join certDb 50286 50287 50289 r50286 (OptReplay.join certDb 50287 50288 50289 r50287 r50288)) (OptReplay.join certDb 50289 50290 50292 r50289 (OptReplay.join certDb 50290 50291 50292 r50290 r50291)))))) (OptReplay.join certDb 50292 50314 50337 (OptReplay.join certDb 50292 50303 50314 (OptReplay.join certDb 50292 50297 50303 (OptReplay.join certDb 50292 50294 50297 (OptReplay.join certDb 50292 50293 50294 r50292 r50293) (OptReplay.join certDb 50294 50295 50297 r50294 (OptReplay.join certDb 50295 50296 50297 r50295 r50296))) (OptReplay.join certDb 50297 50300 50303 (OptReplay.join certDb 50297 50298 50300 r50297 (OptReplay.join certDb 50298 50299 50300 r50298 r50299)) (OptReplay.join certDb 50300 50301 50303 r50300 (OptReplay.join certDb 50301 50302 50303 r50301 r50302)))) (OptReplay.join certDb 50303 50308 50314 (OptReplay.join certDb 50303 50305 50308 (OptReplay.join certDb 50303 50304 50305 r50303 r50304) (OptReplay.join certDb 50305 50306 50308 r50305 (OptReplay.join certDb 50306 50307 50308 r50306 r50307))) (OptReplay.join certDb 50308 50311 50314 (OptReplay.join certDb 50308 50309 50311 r50308 (OptReplay.join certDb 50309 50310 50311 r50309 r50310)) (OptReplay.join certDb 50311 50312 50314 r50311 (OptReplay.join certDb 50312 50313 50314 r50312 r50313))))) (OptReplay.join certDb 50314 50325 50337 (OptReplay.join certDb 50314 50319 50325 (OptReplay.join certDb 50314 50316 50319 (OptReplay.join certDb 50314 50315 50316 r50314 r50315) (OptReplay.join certDb 50316 50317 50319 r50316 (OptReplay.join certDb 50317 50318 50319 r50317 r50318))) (OptReplay.join certDb 50319 50322 50325 (OptReplay.join certDb 50319 50320 50322 r50319 (OptReplay.join certDb 50320 50321 50322 r50320 r50321)) (OptReplay.join certDb 50322 50323 50325 r50322 (OptReplay.join certDb 50323 50324 50325 r50323 r50324)))) (OptReplay.join certDb 50325 50331 50337 (OptReplay.join certDb 50325 50328 50331 (OptReplay.join certDb 50325 50326 50328 r50325 (OptReplay.join certDb 50326 50327 50328 r50326 r50327)) (OptReplay.join certDb 50328 50329 50331 r50328 (OptReplay.join certDb 50329 50330 50331 r50329 r50330))) (OptReplay.join certDb 50331 50334 50337 (OptReplay.join certDb 50331 50332 50334 r50331 (OptReplay.join certDb 50332 50333 50334 r50332 r50333)) (OptReplay.join certDb 50334 50335 50337 r50334 (OptReplay.join certDb 50335 50336 50337 r50335 r50336)))))))) (OptReplay.join certDb 50337 50427 50517 (OptReplay.join certDb 50337 50382 50427 (OptReplay.join certDb 50337 50359 50382 (OptReplay.join certDb 50337 50348 50359 (OptReplay.join certDb 50337 50342 50348 (OptReplay.join certDb 50337 50339 50342 (OptReplay.join certDb 50337 50338 50339 r50337 r50338) (OptReplay.join certDb 50339 50340 50342 r50339 (OptReplay.join certDb 50340 50341 50342 r50340 r50341))) (OptReplay.join certDb 50342 50345 50348 (OptReplay.join certDb 50342 50343 50345 r50342 (OptReplay.join certDb 50343 50344 50345 r50343 r50344)) (OptReplay.join certDb 50345 50346 50348 r50345 (OptReplay.join certDb 50346 50347 50348 r50346 r50347)))) (OptReplay.join certDb 50348 50353 50359 (OptReplay.join certDb 50348 50350 50353 (OptReplay.join certDb 50348 50349 50350 r50348 r50349) (OptReplay.join certDb 50350 50351 50353 r50350 (OptReplay.join certDb 50351 50352 50353 r50351 r50352))) (OptReplay.join certDb 50353 50356 50359 (OptReplay.join certDb 50353 50354 50356 r50353 (OptReplay.join certDb 50354 50355 50356 r50354 r50355)) (OptReplay.join certDb 50356 50357 50359 r50356 (OptReplay.join certDb 50357 50358 50359 r50357 r50358))))) (OptReplay.join certDb 50359 50370 50382 (OptReplay.join certDb 50359 50364 50370 (OptReplay.join certDb 50359 50361 50364 (OptReplay.join certDb 50359 50360 50361 r50359 r50360) (OptReplay.join certDb 50361 50362 50364 r50361 (OptReplay.join certDb 50362 50363 50364 r50362 r50363))) (OptReplay.join certDb 50364 50367 50370 (OptReplay.join certDb 50364 50365 50367 r50364 (OptReplay.join certDb 50365 50366 50367 r50365 r50366)) (OptReplay.join certDb 50367 50368 50370 r50367 (OptReplay.join certDb 50368 50369 50370 r50368 r50369)))) (OptReplay.join certDb 50370 50376 50382 (OptReplay.join certDb 50370 50373 50376 (OptReplay.join certDb 50370 50371 50373 r50370 (OptReplay.join certDb 50371 50372 50373 r50371 r50372)) (OptReplay.join certDb 50373 50374 50376 r50373 (OptReplay.join certDb 50374 50375 50376 r50374 r50375))) (OptReplay.join certDb 50376 50379 50382 (OptReplay.join certDb 50376 50377 50379 r50376 (OptReplay.join certDb 50377 50378 50379 r50377 r50378)) (OptReplay.join certDb 50379 50380 50382 r50379 (OptReplay.join certDb 50380 50381 50382 r50380 r50381)))))) (OptReplay.join certDb 50382 50404 50427 (OptReplay.join certDb 50382 50393 50404 (OptReplay.join certDb 50382 50387 50393 (OptReplay.join certDb 50382 50384 50387 (OptReplay.join certDb 50382 50383 50384 r50382 r50383) (OptReplay.join certDb 50384 50385 50387 r50384 (OptReplay.join certDb 50385 50386 50387 r50385 r50386))) (OptReplay.join certDb 50387 50390 50393 (OptReplay.join certDb 50387 50388 50390 r50387 (OptReplay.join certDb 50388 50389 50390 r50388 r50389)) (OptReplay.join certDb 50390 50391 50393 r50390 (OptReplay.join certDb 50391 50392 50393 r50391 r50392)))) (OptReplay.join certDb 50393 50398 50404 (OptReplay.join certDb 50393 50395 50398 (OptReplay.join certDb 50393 50394 50395 r50393 r50394) (OptReplay.join certDb 50395 50396 50398 r50395 (OptReplay.join certDb 50396 50397 50398 r50396 r50397))) (OptReplay.join certDb 50398 50401 50404 (OptReplay.join certDb 50398 50399 50401 r50398 (OptReplay.join certDb 50399 50400 50401 r50399 r50400)) (OptReplay.join certDb 50401 50402 50404 r50401 (OptReplay.join certDb 50402 50403 50404 r50402 r50403))))) (OptReplay.join certDb 50404 50415 50427 (OptReplay.join certDb 50404 50409 50415 (OptReplay.join certDb 50404 50406 50409 (OptReplay.join certDb 50404 50405 50406 r50404 r50405) (OptReplay.join certDb 50406 50407 50409 r50406 (OptReplay.join certDb 50407 50408 50409 r50407 r50408))) (OptReplay.join certDb 50409 50412 50415 (OptReplay.join certDb 50409 50410 50412 r50409 (OptReplay.join certDb 50410 50411 50412 r50410 r50411)) (OptReplay.join certDb 50412 50413 50415 r50412 (OptReplay.join certDb 50413 50414 50415 r50413 r50414)))) (OptReplay.join certDb 50415 50421 50427 (OptReplay.join certDb 50415 50418 50421 (OptReplay.join certDb 50415 50416 50418 r50415 (OptReplay.join certDb 50416 50417 50418 r50416 r50417)) (OptReplay.join certDb 50418 50419 50421 r50418 (OptReplay.join certDb 50419 50420 50421 r50419 r50420))) (OptReplay.join certDb 50421 50424 50427 (OptReplay.join certDb 50421 50422 50424 r50421 (OptReplay.join certDb 50422 50423 50424 r50422 r50423)) (OptReplay.join certDb 50424 50425 50427 r50424 (OptReplay.join certDb 50425 50426 50427 r50425 r50426))))))) (OptReplay.join certDb 50427 50472 50517 (OptReplay.join certDb 50427 50449 50472 (OptReplay.join certDb 50427 50438 50449 (OptReplay.join certDb 50427 50432 50438 (OptReplay.join certDb 50427 50429 50432 (OptReplay.join certDb 50427 50428 50429 r50427 r50428) (OptReplay.join certDb 50429 50430 50432 r50429 (OptReplay.join certDb 50430 50431 50432 r50430 r50431))) (OptReplay.join certDb 50432 50435 50438 (OptReplay.join certDb 50432 50433 50435 r50432 (OptReplay.join certDb 50433 50434 50435 r50433 r50434)) (OptReplay.join certDb 50435 50436 50438 r50435 (OptReplay.join certDb 50436 50437 50438 r50436 r50437)))) (OptReplay.join certDb 50438 50443 50449 (OptReplay.join certDb 50438 50440 50443 (OptReplay.join certDb 50438 50439 50440 r50438 r50439) (OptReplay.join certDb 50440 50441 50443 r50440 (OptReplay.join certDb 50441 50442 50443 r50441 r50442))) (OptReplay.join certDb 50443 50446 50449 (OptReplay.join certDb 50443 50444 50446 r50443 (OptReplay.join certDb 50444 50445 50446 r50444 r50445)) (OptReplay.join certDb 50446 50447 50449 r50446 (OptReplay.join certDb 50447 50448 50449 r50447 r50448))))) (OptReplay.join certDb 50449 50460 50472 (OptReplay.join certDb 50449 50454 50460 (OptReplay.join certDb 50449 50451 50454 (OptReplay.join certDb 50449 50450 50451 r50449 r50450) (OptReplay.join certDb 50451 50452 50454 r50451 (OptReplay.join certDb 50452 50453 50454 r50452 r50453))) (OptReplay.join certDb 50454 50457 50460 (OptReplay.join certDb 50454 50455 50457 r50454 (OptReplay.join certDb 50455 50456 50457 r50455 r50456)) (OptReplay.join certDb 50457 50458 50460 r50457 (OptReplay.join certDb 50458 50459 50460 r50458 r50459)))) (OptReplay.join certDb 50460 50466 50472 (OptReplay.join certDb 50460 50463 50466 (OptReplay.join certDb 50460 50461 50463 r50460 (OptReplay.join certDb 50461 50462 50463 r50461 r50462)) (OptReplay.join certDb 50463 50464 50466 r50463 (OptReplay.join certDb 50464 50465 50466 r50464 r50465))) (OptReplay.join certDb 50466 50469 50472 (OptReplay.join certDb 50466 50467 50469 r50466 (OptReplay.join certDb 50467 50468 50469 r50467 r50468)) (OptReplay.join certDb 50469 50470 50472 r50469 (OptReplay.join certDb 50470 50471 50472 r50470 r50471)))))) (OptReplay.join certDb 50472 50494 50517 (OptReplay.join certDb 50472 50483 50494 (OptReplay.join certDb 50472 50477 50483 (OptReplay.join certDb 50472 50474 50477 (OptReplay.join certDb 50472 50473 50474 r50472 r50473) (OptReplay.join certDb 50474 50475 50477 r50474 (OptReplay.join certDb 50475 50476 50477 r50475 r50476))) (OptReplay.join certDb 50477 50480 50483 (OptReplay.join certDb 50477 50478 50480 r50477 (OptReplay.join certDb 50478 50479 50480 r50478 r50479)) (OptReplay.join certDb 50480 50481 50483 r50480 (OptReplay.join certDb 50481 50482 50483 r50481 r50482)))) (OptReplay.join certDb 50483 50488 50494 (OptReplay.join certDb 50483 50485 50488 (OptReplay.join certDb 50483 50484 50485 r50483 r50484) (OptReplay.join certDb 50485 50486 50488 r50485 (OptReplay.join certDb 50486 50487 50488 r50486 r50487))) (OptReplay.join certDb 50488 50491 50494 (OptReplay.join certDb 50488 50489 50491 r50488 (OptReplay.join certDb 50489 50490 50491 r50489 r50490)) (OptReplay.join certDb 50491 50492 50494 r50491 (OptReplay.join certDb 50492 50493 50494 r50492 r50493))))) (OptReplay.join certDb 50494 50505 50517 (OptReplay.join certDb 50494 50499 50505 (OptReplay.join certDb 50494 50496 50499 (OptReplay.join certDb 50494 50495 50496 r50494 r50495) (OptReplay.join certDb 50496 50497 50499 r50496 (OptReplay.join certDb 50497 50498 50499 r50497 r50498))) (OptReplay.join certDb 50499 50502 50505 (OptReplay.join certDb 50499 50500 50502 r50499 (OptReplay.join certDb 50500 50501 50502 r50500 r50501)) (OptReplay.join certDb 50502 50503 50505 r50502 (OptReplay.join certDb 50503 50504 50505 r50503 r50504)))) (OptReplay.join certDb 50505 50511 50517 (OptReplay.join certDb 50505 50508 50511 (OptReplay.join certDb 50505 50506 50508 r50505 (OptReplay.join certDb 50506 50507 50508 r50506 r50507)) (OptReplay.join certDb 50508 50509 50511 r50508 (OptReplay.join certDb 50509 50510 50511 r50509 r50510))) (OptReplay.join certDb 50511 50514 50517 (OptReplay.join certDb 50511 50512 50514 r50511 (OptReplay.join certDb 50512 50513 50514 r50512 r50513)) (OptReplay.join certDb 50514 50515 50517 r50514 (OptReplay.join certDb 50515 50516 50517 r50515 r50516))))))))) (OptReplay.join certDb 50517 50697 50877 (OptReplay.join certDb 50517 50607 50697 (OptReplay.join certDb 50517 50562 50607 (OptReplay.join certDb 50517 50539 50562 (OptReplay.join certDb 50517 50528 50539 (OptReplay.join certDb 50517 50522 50528 (OptReplay.join certDb 50517 50519 50522 (OptReplay.join certDb 50517 50518 50519 r50517 r50518) (OptReplay.join certDb 50519 50520 50522 r50519 (OptReplay.join certDb 50520 50521 50522 r50520 r50521))) (OptReplay.join certDb 50522 50525 50528 (OptReplay.join certDb 50522 50523 50525 r50522 (OptReplay.join certDb 50523 50524 50525 r50523 r50524)) (OptReplay.join certDb 50525 50526 50528 r50525 (OptReplay.join certDb 50526 50527 50528 r50526 r50527)))) (OptReplay.join certDb 50528 50533 50539 (OptReplay.join certDb 50528 50530 50533 (OptReplay.join certDb 50528 50529 50530 r50528 r50529) (OptReplay.join certDb 50530 50531 50533 r50530 (OptReplay.join certDb 50531 50532 50533 r50531 r50532))) (OptReplay.join certDb 50533 50536 50539 (OptReplay.join certDb 50533 50534 50536 r50533 (OptReplay.join certDb 50534 50535 50536 r50534 r50535)) (OptReplay.join certDb 50536 50537 50539 r50536 (OptReplay.join certDb 50537 50538 50539 r50537 r50538))))) (OptReplay.join certDb 50539 50550 50562 (OptReplay.join certDb 50539 50544 50550 (OptReplay.join certDb 50539 50541 50544 (OptReplay.join certDb 50539 50540 50541 r50539 r50540) (OptReplay.join certDb 50541 50542 50544 r50541 (OptReplay.join certDb 50542 50543 50544 r50542 r50543))) (OptReplay.join certDb 50544 50547 50550 (OptReplay.join certDb 50544 50545 50547 r50544 (OptReplay.join certDb 50545 50546 50547 r50545 r50546)) (OptReplay.join certDb 50547 50548 50550 r50547 (OptReplay.join certDb 50548 50549 50550 r50548 r50549)))) (OptReplay.join certDb 50550 50556 50562 (OptReplay.join certDb 50550 50553 50556 (OptReplay.join certDb 50550 50551 50553 r50550 (OptReplay.join certDb 50551 50552 50553 r50551 r50552)) (OptReplay.join certDb 50553 50554 50556 r50553 (OptReplay.join certDb 50554 50555 50556 r50554 r50555))) (OptReplay.join certDb 50556 50559 50562 (OptReplay.join certDb 50556 50557 50559 r50556 (OptReplay.join certDb 50557 50558 50559 r50557 r50558)) (OptReplay.join certDb 50559 50560 50562 r50559 (OptReplay.join certDb 50560 50561 50562 r50560 r50561)))))) (OptReplay.join certDb 50562 50584 50607 (OptReplay.join certDb 50562 50573 50584 (OptReplay.join certDb 50562 50567 50573 (OptReplay.join certDb 50562 50564 50567 (OptReplay.join certDb 50562 50563 50564 r50562 r50563) (OptReplay.join certDb 50564 50565 50567 r50564 (OptReplay.join certDb 50565 50566 50567 r50565 r50566))) (OptReplay.join certDb 50567 50570 50573 (OptReplay.join certDb 50567 50568 50570 r50567 (OptReplay.join certDb 50568 50569 50570 r50568 r50569)) (OptReplay.join certDb 50570 50571 50573 r50570 (OptReplay.join certDb 50571 50572 50573 r50571 r50572)))) (OptReplay.join certDb 50573 50578 50584 (OptReplay.join certDb 50573 50575 50578 (OptReplay.join certDb 50573 50574 50575 r50573 r50574) (OptReplay.join certDb 50575 50576 50578 r50575 (OptReplay.join certDb 50576 50577 50578 r50576 r50577))) (OptReplay.join certDb 50578 50581 50584 (OptReplay.join certDb 50578 50579 50581 r50578 (OptReplay.join certDb 50579 50580 50581 r50579 r50580)) (OptReplay.join certDb 50581 50582 50584 r50581 (OptReplay.join certDb 50582 50583 50584 r50582 r50583))))) (OptReplay.join certDb 50584 50595 50607 (OptReplay.join certDb 50584 50589 50595 (OptReplay.join certDb 50584 50586 50589 (OptReplay.join certDb 50584 50585 50586 r50584 r50585) (OptReplay.join certDb 50586 50587 50589 r50586 (OptReplay.join certDb 50587 50588 50589 r50587 r50588))) (OptReplay.join certDb 50589 50592 50595 (OptReplay.join certDb 50589 50590 50592 r50589 (OptReplay.join certDb 50590 50591 50592 r50590 r50591)) (OptReplay.join certDb 50592 50593 50595 r50592 (OptReplay.join certDb 50593 50594 50595 r50593 r50594)))) (OptReplay.join certDb 50595 50601 50607 (OptReplay.join certDb 50595 50598 50601 (OptReplay.join certDb 50595 50596 50598 r50595 (OptReplay.join certDb 50596 50597 50598 r50596 r50597)) (OptReplay.join certDb 50598 50599 50601 r50598 (OptReplay.join certDb 50599 50600 50601 r50599 r50600))) (OptReplay.join certDb 50601 50604 50607 (OptReplay.join certDb 50601 50602 50604 r50601 (OptReplay.join certDb 50602 50603 50604 r50602 r50603)) (OptReplay.join certDb 50604 50605 50607 r50604 (OptReplay.join certDb 50605 50606 50607 r50605 r50606))))))) (OptReplay.join certDb 50607 50652 50697 (OptReplay.join certDb 50607 50629 50652 (OptReplay.join certDb 50607 50618 50629 (OptReplay.join certDb 50607 50612 50618 (OptReplay.join certDb 50607 50609 50612 (OptReplay.join certDb 50607 50608 50609 r50607 r50608) (OptReplay.join certDb 50609 50610 50612 r50609 (OptReplay.join certDb 50610 50611 50612 r50610 r50611))) (OptReplay.join certDb 50612 50615 50618 (OptReplay.join certDb 50612 50613 50615 r50612 (OptReplay.join certDb 50613 50614 50615 r50613 r50614)) (OptReplay.join certDb 50615 50616 50618 r50615 (OptReplay.join certDb 50616 50617 50618 r50616 r50617)))) (OptReplay.join certDb 50618 50623 50629 (OptReplay.join certDb 50618 50620 50623 (OptReplay.join certDb 50618 50619 50620 r50618 r50619) (OptReplay.join certDb 50620 50621 50623 r50620 (OptReplay.join certDb 50621 50622 50623 r50621 r50622))) (OptReplay.join certDb 50623 50626 50629 (OptReplay.join certDb 50623 50624 50626 r50623 (OptReplay.join certDb 50624 50625 50626 r50624 r50625)) (OptReplay.join certDb 50626 50627 50629 r50626 (OptReplay.join certDb 50627 50628 50629 r50627 r50628))))) (OptReplay.join certDb 50629 50640 50652 (OptReplay.join certDb 50629 50634 50640 (OptReplay.join certDb 50629 50631 50634 (OptReplay.join certDb 50629 50630 50631 r50629 r50630) (OptReplay.join certDb 50631 50632 50634 r50631 (OptReplay.join certDb 50632 50633 50634 r50632 r50633))) (OptReplay.join certDb 50634 50637 50640 (OptReplay.join certDb 50634 50635 50637 r50634 (OptReplay.join certDb 50635 50636 50637 r50635 r50636)) (OptReplay.join certDb 50637 50638 50640 r50637 (OptReplay.join certDb 50638 50639 50640 r50638 r50639)))) (OptReplay.join certDb 50640 50646 50652 (OptReplay.join certDb 50640 50643 50646 (OptReplay.join certDb 50640 50641 50643 r50640 (OptReplay.join certDb 50641 50642 50643 r50641 r50642)) (OptReplay.join certDb 50643 50644 50646 r50643 (OptReplay.join certDb 50644 50645 50646 r50644 r50645))) (OptReplay.join certDb 50646 50649 50652 (OptReplay.join certDb 50646 50647 50649 r50646 (OptReplay.join certDb 50647 50648 50649 r50647 r50648)) (OptReplay.join certDb 50649 50650 50652 r50649 (OptReplay.join certDb 50650 50651 50652 r50650 r50651)))))) (OptReplay.join certDb 50652 50674 50697 (OptReplay.join certDb 50652 50663 50674 (OptReplay.join certDb 50652 50657 50663 (OptReplay.join certDb 50652 50654 50657 (OptReplay.join certDb 50652 50653 50654 r50652 r50653) (OptReplay.join certDb 50654 50655 50657 r50654 (OptReplay.join certDb 50655 50656 50657 r50655 r50656))) (OptReplay.join certDb 50657 50660 50663 (OptReplay.join certDb 50657 50658 50660 r50657 (OptReplay.join certDb 50658 50659 50660 r50658 r50659)) (OptReplay.join certDb 50660 50661 50663 r50660 (OptReplay.join certDb 50661 50662 50663 r50661 r50662)))) (OptReplay.join certDb 50663 50668 50674 (OptReplay.join certDb 50663 50665 50668 (OptReplay.join certDb 50663 50664 50665 r50663 r50664) (OptReplay.join certDb 50665 50666 50668 r50665 (OptReplay.join certDb 50666 50667 50668 r50666 r50667))) (OptReplay.join certDb 50668 50671 50674 (OptReplay.join certDb 50668 50669 50671 r50668 (OptReplay.join certDb 50669 50670 50671 r50669 r50670)) (OptReplay.join certDb 50671 50672 50674 r50671 (OptReplay.join certDb 50672 50673 50674 r50672 r50673))))) (OptReplay.join certDb 50674 50685 50697 (OptReplay.join certDb 50674 50679 50685 (OptReplay.join certDb 50674 50676 50679 (OptReplay.join certDb 50674 50675 50676 r50674 r50675) (OptReplay.join certDb 50676 50677 50679 r50676 (OptReplay.join certDb 50677 50678 50679 r50677 r50678))) (OptReplay.join certDb 50679 50682 50685 (OptReplay.join certDb 50679 50680 50682 r50679 (OptReplay.join certDb 50680 50681 50682 r50680 r50681)) (OptReplay.join certDb 50682 50683 50685 r50682 (OptReplay.join certDb 50683 50684 50685 r50683 r50684)))) (OptReplay.join certDb 50685 50691 50697 (OptReplay.join certDb 50685 50688 50691 (OptReplay.join certDb 50685 50686 50688 r50685 (OptReplay.join certDb 50686 50687 50688 r50686 r50687)) (OptReplay.join certDb 50688 50689 50691 r50688 (OptReplay.join certDb 50689 50690 50691 r50689 r50690))) (OptReplay.join certDb 50691 50694 50697 (OptReplay.join certDb 50691 50692 50694 r50691 (OptReplay.join certDb 50692 50693 50694 r50692 r50693)) (OptReplay.join certDb 50694 50695 50697 r50694 (OptReplay.join certDb 50695 50696 50697 r50695 r50696)))))))) (OptReplay.join certDb 50697 50787 50877 (OptReplay.join certDb 50697 50742 50787 (OptReplay.join certDb 50697 50719 50742 (OptReplay.join certDb 50697 50708 50719 (OptReplay.join certDb 50697 50702 50708 (OptReplay.join certDb 50697 50699 50702 (OptReplay.join certDb 50697 50698 50699 r50697 r50698) (OptReplay.join certDb 50699 50700 50702 r50699 (OptReplay.join certDb 50700 50701 50702 r50700 r50701))) (OptReplay.join certDb 50702 50705 50708 (OptReplay.join certDb 50702 50703 50705 r50702 (OptReplay.join certDb 50703 50704 50705 r50703 r50704)) (OptReplay.join certDb 50705 50706 50708 r50705 (OptReplay.join certDb 50706 50707 50708 r50706 r50707)))) (OptReplay.join certDb 50708 50713 50719 (OptReplay.join certDb 50708 50710 50713 (OptReplay.join certDb 50708 50709 50710 r50708 r50709) (OptReplay.join certDb 50710 50711 50713 r50710 (OptReplay.join certDb 50711 50712 50713 r50711 r50712))) (OptReplay.join certDb 50713 50716 50719 (OptReplay.join certDb 50713 50714 50716 r50713 (OptReplay.join certDb 50714 50715 50716 r50714 r50715)) (OptReplay.join certDb 50716 50717 50719 r50716 (OptReplay.join certDb 50717 50718 50719 r50717 r50718))))) (OptReplay.join certDb 50719 50730 50742 (OptReplay.join certDb 50719 50724 50730 (OptReplay.join certDb 50719 50721 50724 (OptReplay.join certDb 50719 50720 50721 r50719 r50720) (OptReplay.join certDb 50721 50722 50724 r50721 (OptReplay.join certDb 50722 50723 50724 r50722 r50723))) (OptReplay.join certDb 50724 50727 50730 (OptReplay.join certDb 50724 50725 50727 r50724 (OptReplay.join certDb 50725 50726 50727 r50725 r50726)) (OptReplay.join certDb 50727 50728 50730 r50727 (OptReplay.join certDb 50728 50729 50730 r50728 r50729)))) (OptReplay.join certDb 50730 50736 50742 (OptReplay.join certDb 50730 50733 50736 (OptReplay.join certDb 50730 50731 50733 r50730 (OptReplay.join certDb 50731 50732 50733 r50731 r50732)) (OptReplay.join certDb 50733 50734 50736 r50733 (OptReplay.join certDb 50734 50735 50736 r50734 r50735))) (OptReplay.join certDb 50736 50739 50742 (OptReplay.join certDb 50736 50737 50739 r50736 (OptReplay.join certDb 50737 50738 50739 r50737 r50738)) (OptReplay.join certDb 50739 50740 50742 r50739 (OptReplay.join certDb 50740 50741 50742 r50740 r50741)))))) (OptReplay.join certDb 50742 50764 50787 (OptReplay.join certDb 50742 50753 50764 (OptReplay.join certDb 50742 50747 50753 (OptReplay.join certDb 50742 50744 50747 (OptReplay.join certDb 50742 50743 50744 r50742 r50743) (OptReplay.join certDb 50744 50745 50747 r50744 (OptReplay.join certDb 50745 50746 50747 r50745 r50746))) (OptReplay.join certDb 50747 50750 50753 (OptReplay.join certDb 50747 50748 50750 r50747 (OptReplay.join certDb 50748 50749 50750 r50748 r50749)) (OptReplay.join certDb 50750 50751 50753 r50750 (OptReplay.join certDb 50751 50752 50753 r50751 r50752)))) (OptReplay.join certDb 50753 50758 50764 (OptReplay.join certDb 50753 50755 50758 (OptReplay.join certDb 50753 50754 50755 r50753 r50754) (OptReplay.join certDb 50755 50756 50758 r50755 (OptReplay.join certDb 50756 50757 50758 r50756 r50757))) (OptReplay.join certDb 50758 50761 50764 (OptReplay.join certDb 50758 50759 50761 r50758 (OptReplay.join certDb 50759 50760 50761 r50759 r50760)) (OptReplay.join certDb 50761 50762 50764 r50761 (OptReplay.join certDb 50762 50763 50764 r50762 r50763))))) (OptReplay.join certDb 50764 50775 50787 (OptReplay.join certDb 50764 50769 50775 (OptReplay.join certDb 50764 50766 50769 (OptReplay.join certDb 50764 50765 50766 r50764 r50765) (OptReplay.join certDb 50766 50767 50769 r50766 (OptReplay.join certDb 50767 50768 50769 r50767 r50768))) (OptReplay.join certDb 50769 50772 50775 (OptReplay.join certDb 50769 50770 50772 r50769 (OptReplay.join certDb 50770 50771 50772 r50770 r50771)) (OptReplay.join certDb 50772 50773 50775 r50772 (OptReplay.join certDb 50773 50774 50775 r50773 r50774)))) (OptReplay.join certDb 50775 50781 50787 (OptReplay.join certDb 50775 50778 50781 (OptReplay.join certDb 50775 50776 50778 r50775 (OptReplay.join certDb 50776 50777 50778 r50776 r50777)) (OptReplay.join certDb 50778 50779 50781 r50778 (OptReplay.join certDb 50779 50780 50781 r50779 r50780))) (OptReplay.join certDb 50781 50784 50787 (OptReplay.join certDb 50781 50782 50784 r50781 (OptReplay.join certDb 50782 50783 50784 r50782 r50783)) (OptReplay.join certDb 50784 50785 50787 r50784 (OptReplay.join certDb 50785 50786 50787 r50785 r50786))))))) (OptReplay.join certDb 50787 50832 50877 (OptReplay.join certDb 50787 50809 50832 (OptReplay.join certDb 50787 50798 50809 (OptReplay.join certDb 50787 50792 50798 (OptReplay.join certDb 50787 50789 50792 (OptReplay.join certDb 50787 50788 50789 r50787 r50788) (OptReplay.join certDb 50789 50790 50792 r50789 (OptReplay.join certDb 50790 50791 50792 r50790 r50791))) (OptReplay.join certDb 50792 50795 50798 (OptReplay.join certDb 50792 50793 50795 r50792 (OptReplay.join certDb 50793 50794 50795 r50793 r50794)) (OptReplay.join certDb 50795 50796 50798 r50795 (OptReplay.join certDb 50796 50797 50798 r50796 r50797)))) (OptReplay.join certDb 50798 50803 50809 (OptReplay.join certDb 50798 50800 50803 (OptReplay.join certDb 50798 50799 50800 r50798 r50799) (OptReplay.join certDb 50800 50801 50803 r50800 (OptReplay.join certDb 50801 50802 50803 r50801 r50802))) (OptReplay.join certDb 50803 50806 50809 (OptReplay.join certDb 50803 50804 50806 r50803 (OptReplay.join certDb 50804 50805 50806 r50804 r50805)) (OptReplay.join certDb 50806 50807 50809 r50806 (OptReplay.join certDb 50807 50808 50809 r50807 r50808))))) (OptReplay.join certDb 50809 50820 50832 (OptReplay.join certDb 50809 50814 50820 (OptReplay.join certDb 50809 50811 50814 (OptReplay.join certDb 50809 50810 50811 r50809 r50810) (OptReplay.join certDb 50811 50812 50814 r50811 (OptReplay.join certDb 50812 50813 50814 r50812 r50813))) (OptReplay.join certDb 50814 50817 50820 (OptReplay.join certDb 50814 50815 50817 r50814 (OptReplay.join certDb 50815 50816 50817 r50815 r50816)) (OptReplay.join certDb 50817 50818 50820 r50817 (OptReplay.join certDb 50818 50819 50820 r50818 r50819)))) (OptReplay.join certDb 50820 50826 50832 (OptReplay.join certDb 50820 50823 50826 (OptReplay.join certDb 50820 50821 50823 r50820 (OptReplay.join certDb 50821 50822 50823 r50821 r50822)) (OptReplay.join certDb 50823 50824 50826 r50823 (OptReplay.join certDb 50824 50825 50826 r50824 r50825))) (OptReplay.join certDb 50826 50829 50832 (OptReplay.join certDb 50826 50827 50829 r50826 (OptReplay.join certDb 50827 50828 50829 r50827 r50828)) (OptReplay.join certDb 50829 50830 50832 r50829 (OptReplay.join certDb 50830 50831 50832 r50830 r50831)))))) (OptReplay.join certDb 50832 50854 50877 (OptReplay.join certDb 50832 50843 50854 (OptReplay.join certDb 50832 50837 50843 (OptReplay.join certDb 50832 50834 50837 (OptReplay.join certDb 50832 50833 50834 r50832 r50833) (OptReplay.join certDb 50834 50835 50837 r50834 (OptReplay.join certDb 50835 50836 50837 r50835 r50836))) (OptReplay.join certDb 50837 50840 50843 (OptReplay.join certDb 50837 50838 50840 r50837 (OptReplay.join certDb 50838 50839 50840 r50838 r50839)) (OptReplay.join certDb 50840 50841 50843 r50840 (OptReplay.join certDb 50841 50842 50843 r50841 r50842)))) (OptReplay.join certDb 50843 50848 50854 (OptReplay.join certDb 50843 50845 50848 (OptReplay.join certDb 50843 50844 50845 r50843 r50844) (OptReplay.join certDb 50845 50846 50848 r50845 (OptReplay.join certDb 50846 50847 50848 r50846 r50847))) (OptReplay.join certDb 50848 50851 50854 (OptReplay.join certDb 50848 50849 50851 r50848 (OptReplay.join certDb 50849 50850 50851 r50849 r50850)) (OptReplay.join certDb 50851 50852 50854 r50851 (OptReplay.join certDb 50852 50853 50854 r50852 r50853))))) (OptReplay.join certDb 50854 50865 50877 (OptReplay.join certDb 50854 50859 50865 (OptReplay.join certDb 50854 50856 50859 (OptReplay.join certDb 50854 50855 50856 r50854 r50855) (OptReplay.join certDb 50856 50857 50859 r50856 (OptReplay.join certDb 50857 50858 50859 r50857 r50858))) (OptReplay.join certDb 50859 50862 50865 (OptReplay.join certDb 50859 50860 50862 r50859 (OptReplay.join certDb 50860 50861 50862 r50860 r50861)) (OptReplay.join certDb 50862 50863 50865 r50862 (OptReplay.join certDb 50863 50864 50865 r50863 r50864)))) (OptReplay.join certDb 50865 50871 50877 (OptReplay.join certDb 50865 50868 50871 (OptReplay.join certDb 50865 50866 50868 r50865 (OptReplay.join certDb 50866 50867 50868 r50866 r50867)) (OptReplay.join certDb 50868 50869 50871 r50868 (OptReplay.join certDb 50869 50870 50871 r50869 r50870))) (OptReplay.join certDb 50871 50874 50877 (OptReplay.join certDb 50871 50872 50874 r50871 (OptReplay.join certDb 50872 50873 50874 r50872 r50873)) (OptReplay.join certDb 50874 50875 50877 r50874 (OptReplay.join certDb 50875 50876 50877 r50875 r50876)))))))))) (OptReplay.join certDb 50877 51237 51597 (OptReplay.join certDb 50877 51057 51237 (OptReplay.join certDb 50877 50967 51057 (OptReplay.join certDb 50877 50922 50967 (OptReplay.join certDb 50877 50899 50922 (OptReplay.join certDb 50877 50888 50899 (OptReplay.join certDb 50877 50882 50888 (OptReplay.join certDb 50877 50879 50882 (OptReplay.join certDb 50877 50878 50879 r50877 r50878) (OptReplay.join certDb 50879 50880 50882 r50879 (OptReplay.join certDb 50880 50881 50882 r50880 r50881))) (OptReplay.join certDb 50882 50885 50888 (OptReplay.join certDb 50882 50883 50885 r50882 (OptReplay.join certDb 50883 50884 50885 r50883 r50884)) (OptReplay.join certDb 50885 50886 50888 r50885 (OptReplay.join certDb 50886 50887 50888 r50886 r50887)))) (OptReplay.join certDb 50888 50893 50899 (OptReplay.join certDb 50888 50890 50893 (OptReplay.join certDb 50888 50889 50890 r50888 r50889) (OptReplay.join certDb 50890 50891 50893 r50890 (OptReplay.join certDb 50891 50892 50893 r50891 r50892))) (OptReplay.join certDb 50893 50896 50899 (OptReplay.join certDb 50893 50894 50896 r50893 (OptReplay.join certDb 50894 50895 50896 r50894 r50895)) (OptReplay.join certDb 50896 50897 50899 r50896 (OptReplay.join certDb 50897 50898 50899 r50897 r50898))))) (OptReplay.join certDb 50899 50910 50922 (OptReplay.join certDb 50899 50904 50910 (OptReplay.join certDb 50899 50901 50904 (OptReplay.join certDb 50899 50900 50901 r50899 r50900) (OptReplay.join certDb 50901 50902 50904 r50901 (OptReplay.join certDb 50902 50903 50904 r50902 r50903))) (OptReplay.join certDb 50904 50907 50910 (OptReplay.join certDb 50904 50905 50907 r50904 (OptReplay.join certDb 50905 50906 50907 r50905 r50906)) (OptReplay.join certDb 50907 50908 50910 r50907 (OptReplay.join certDb 50908 50909 50910 r50908 r50909)))) (OptReplay.join certDb 50910 50916 50922 (OptReplay.join certDb 50910 50913 50916 (OptReplay.join certDb 50910 50911 50913 r50910 (OptReplay.join certDb 50911 50912 50913 r50911 r50912)) (OptReplay.join certDb 50913 50914 50916 r50913 (OptReplay.join certDb 50914 50915 50916 r50914 r50915))) (OptReplay.join certDb 50916 50919 50922 (OptReplay.join certDb 50916 50917 50919 r50916 (OptReplay.join certDb 50917 50918 50919 r50917 r50918)) (OptReplay.join certDb 50919 50920 50922 r50919 (OptReplay.join certDb 50920 50921 50922 r50920 r50921)))))) (OptReplay.join certDb 50922 50944 50967 (OptReplay.join certDb 50922 50933 50944 (OptReplay.join certDb 50922 50927 50933 (OptReplay.join certDb 50922 50924 50927 (OptReplay.join certDb 50922 50923 50924 r50922 r50923) (OptReplay.join certDb 50924 50925 50927 r50924 (OptReplay.join certDb 50925 50926 50927 r50925 r50926))) (OptReplay.join certDb 50927 50930 50933 (OptReplay.join certDb 50927 50928 50930 r50927 (OptReplay.join certDb 50928 50929 50930 r50928 r50929)) (OptReplay.join certDb 50930 50931 50933 r50930 (OptReplay.join certDb 50931 50932 50933 r50931 r50932)))) (OptReplay.join certDb 50933 50938 50944 (OptReplay.join certDb 50933 50935 50938 (OptReplay.join certDb 50933 50934 50935 r50933 r50934) (OptReplay.join certDb 50935 50936 50938 r50935 (OptReplay.join certDb 50936 50937 50938 r50936 r50937))) (OptReplay.join certDb 50938 50941 50944 (OptReplay.join certDb 50938 50939 50941 r50938 (OptReplay.join certDb 50939 50940 50941 r50939 r50940)) (OptReplay.join certDb 50941 50942 50944 r50941 (OptReplay.join certDb 50942 50943 50944 r50942 r50943))))) (OptReplay.join certDb 50944 50955 50967 (OptReplay.join certDb 50944 50949 50955 (OptReplay.join certDb 50944 50946 50949 (OptReplay.join certDb 50944 50945 50946 r50944 r50945) (OptReplay.join certDb 50946 50947 50949 r50946 (OptReplay.join certDb 50947 50948 50949 r50947 r50948))) (OptReplay.join certDb 50949 50952 50955 (OptReplay.join certDb 50949 50950 50952 r50949 (OptReplay.join certDb 50950 50951 50952 r50950 r50951)) (OptReplay.join certDb 50952 50953 50955 r50952 (OptReplay.join certDb 50953 50954 50955 r50953 r50954)))) (OptReplay.join certDb 50955 50961 50967 (OptReplay.join certDb 50955 50958 50961 (OptReplay.join certDb 50955 50956 50958 r50955 (OptReplay.join certDb 50956 50957 50958 r50956 r50957)) (OptReplay.join certDb 50958 50959 50961 r50958 (OptReplay.join certDb 50959 50960 50961 r50959 r50960))) (OptReplay.join certDb 50961 50964 50967 (OptReplay.join certDb 50961 50962 50964 r50961 (OptReplay.join certDb 50962 50963 50964 r50962 r50963)) (OptReplay.join certDb 50964 50965 50967 r50964 (OptReplay.join certDb 50965 50966 50967 r50965 r50966))))))) (OptReplay.join certDb 50967 51012 51057 (OptReplay.join certDb 50967 50989 51012 (OptReplay.join certDb 50967 50978 50989 (OptReplay.join certDb 50967 50972 50978 (OptReplay.join certDb 50967 50969 50972 (OptReplay.join certDb 50967 50968 50969 r50967 r50968) (OptReplay.join certDb 50969 50970 50972 r50969 (OptReplay.join certDb 50970 50971 50972 r50970 r50971))) (OptReplay.join certDb 50972 50975 50978 (OptReplay.join certDb 50972 50973 50975 r50972 (OptReplay.join certDb 50973 50974 50975 r50973 r50974)) (OptReplay.join certDb 50975 50976 50978 r50975 (OptReplay.join certDb 50976 50977 50978 r50976 r50977)))) (OptReplay.join certDb 50978 50983 50989 (OptReplay.join certDb 50978 50980 50983 (OptReplay.join certDb 50978 50979 50980 r50978 r50979) (OptReplay.join certDb 50980 50981 50983 r50980 (OptReplay.join certDb 50981 50982 50983 r50981 r50982))) (OptReplay.join certDb 50983 50986 50989 (OptReplay.join certDb 50983 50984 50986 r50983 (OptReplay.join certDb 50984 50985 50986 r50984 r50985)) (OptReplay.join certDb 50986 50987 50989 r50986 (OptReplay.join certDb 50987 50988 50989 r50987 r50988))))) (OptReplay.join certDb 50989 51000 51012 (OptReplay.join certDb 50989 50994 51000 (OptReplay.join certDb 50989 50991 50994 (OptReplay.join certDb 50989 50990 50991 r50989 r50990) (OptReplay.join certDb 50991 50992 50994 r50991 (OptReplay.join certDb 50992 50993 50994 r50992 r50993))) (OptReplay.join certDb 50994 50997 51000 (OptReplay.join certDb 50994 50995 50997 r50994 (OptReplay.join certDb 50995 50996 50997 r50995 r50996)) (OptReplay.join certDb 50997 50998 51000 r50997 (OptReplay.join certDb 50998 50999 51000 r50998 r50999)))) (OptReplay.join certDb 51000 51006 51012 (OptReplay.join certDb 51000 51003 51006 (OptReplay.join certDb 51000 51001 51003 r51000 (OptReplay.join certDb 51001 51002 51003 r51001 r51002)) (OptReplay.join certDb 51003 51004 51006 r51003 (OptReplay.join certDb 51004 51005 51006 r51004 r51005))) (OptReplay.join certDb 51006 51009 51012 (OptReplay.join certDb 51006 51007 51009 r51006 (OptReplay.join certDb 51007 51008 51009 r51007 r51008)) (OptReplay.join certDb 51009 51010 51012 r51009 (OptReplay.join certDb 51010 51011 51012 r51010 r51011)))))) (OptReplay.join certDb 51012 51034 51057 (OptReplay.join certDb 51012 51023 51034 (OptReplay.join certDb 51012 51017 51023 (OptReplay.join certDb 51012 51014 51017 (OptReplay.join certDb 51012 51013 51014 r51012 r51013) (OptReplay.join certDb 51014 51015 51017 r51014 (OptReplay.join certDb 51015 51016 51017 r51015 r51016))) (OptReplay.join certDb 51017 51020 51023 (OptReplay.join certDb 51017 51018 51020 r51017 (OptReplay.join certDb 51018 51019 51020 r51018 r51019)) (OptReplay.join certDb 51020 51021 51023 r51020 (OptReplay.join certDb 51021 51022 51023 r51021 r51022)))) (OptReplay.join certDb 51023 51028 51034 (OptReplay.join certDb 51023 51025 51028 (OptReplay.join certDb 51023 51024 51025 r51023 r51024) (OptReplay.join certDb 51025 51026 51028 r51025 (OptReplay.join certDb 51026 51027 51028 r51026 r51027))) (OptReplay.join certDb 51028 51031 51034 (OptReplay.join certDb 51028 51029 51031 r51028 (OptReplay.join certDb 51029 51030 51031 r51029 r51030)) (OptReplay.join certDb 51031 51032 51034 r51031 (OptReplay.join certDb 51032 51033 51034 r51032 r51033))))) (OptReplay.join certDb 51034 51045 51057 (OptReplay.join certDb 51034 51039 51045 (OptReplay.join certDb 51034 51036 51039 (OptReplay.join certDb 51034 51035 51036 r51034 r51035) (OptReplay.join certDb 51036 51037 51039 r51036 (OptReplay.join certDb 51037 51038 51039 r51037 r51038))) (OptReplay.join certDb 51039 51042 51045 (OptReplay.join certDb 51039 51040 51042 r51039 (OptReplay.join certDb 51040 51041 51042 r51040 r51041)) (OptReplay.join certDb 51042 51043 51045 r51042 (OptReplay.join certDb 51043 51044 51045 r51043 r51044)))) (OptReplay.join certDb 51045 51051 51057 (OptReplay.join certDb 51045 51048 51051 (OptReplay.join certDb 51045 51046 51048 r51045 (OptReplay.join certDb 51046 51047 51048 r51046 r51047)) (OptReplay.join certDb 51048 51049 51051 r51048 (OptReplay.join certDb 51049 51050 51051 r51049 r51050))) (OptReplay.join certDb 51051 51054 51057 (OptReplay.join certDb 51051 51052 51054 r51051 (OptReplay.join certDb 51052 51053 51054 r51052 r51053)) (OptReplay.join certDb 51054 51055 51057 r51054 (OptReplay.join certDb 51055 51056 51057 r51055 r51056)))))))) (OptReplay.join certDb 51057 51147 51237 (OptReplay.join certDb 51057 51102 51147 (OptReplay.join certDb 51057 51079 51102 (OptReplay.join certDb 51057 51068 51079 (OptReplay.join certDb 51057 51062 51068 (OptReplay.join certDb 51057 51059 51062 (OptReplay.join certDb 51057 51058 51059 r51057 r51058) (OptReplay.join certDb 51059 51060 51062 r51059 (OptReplay.join certDb 51060 51061 51062 r51060 r51061))) (OptReplay.join certDb 51062 51065 51068 (OptReplay.join certDb 51062 51063 51065 r51062 (OptReplay.join certDb 51063 51064 51065 r51063 r51064)) (OptReplay.join certDb 51065 51066 51068 r51065 (OptReplay.join certDb 51066 51067 51068 r51066 r51067)))) (OptReplay.join certDb 51068 51073 51079 (OptReplay.join certDb 51068 51070 51073 (OptReplay.join certDb 51068 51069 51070 r51068 r51069) (OptReplay.join certDb 51070 51071 51073 r51070 (OptReplay.join certDb 51071 51072 51073 r51071 r51072))) (OptReplay.join certDb 51073 51076 51079 (OptReplay.join certDb 51073 51074 51076 r51073 (OptReplay.join certDb 51074 51075 51076 r51074 r51075)) (OptReplay.join certDb 51076 51077 51079 r51076 (OptReplay.join certDb 51077 51078 51079 r51077 r51078))))) (OptReplay.join certDb 51079 51090 51102 (OptReplay.join certDb 51079 51084 51090 (OptReplay.join certDb 51079 51081 51084 (OptReplay.join certDb 51079 51080 51081 r51079 r51080) (OptReplay.join certDb 51081 51082 51084 r51081 (OptReplay.join certDb 51082 51083 51084 r51082 r51083))) (OptReplay.join certDb 51084 51087 51090 (OptReplay.join certDb 51084 51085 51087 r51084 (OptReplay.join certDb 51085 51086 51087 r51085 r51086)) (OptReplay.join certDb 51087 51088 51090 r51087 (OptReplay.join certDb 51088 51089 51090 r51088 r51089)))) (OptReplay.join certDb 51090 51096 51102 (OptReplay.join certDb 51090 51093 51096 (OptReplay.join certDb 51090 51091 51093 r51090 (OptReplay.join certDb 51091 51092 51093 r51091 r51092)) (OptReplay.join certDb 51093 51094 51096 r51093 (OptReplay.join certDb 51094 51095 51096 r51094 r51095))) (OptReplay.join certDb 51096 51099 51102 (OptReplay.join certDb 51096 51097 51099 r51096 (OptReplay.join certDb 51097 51098 51099 r51097 r51098)) (OptReplay.join certDb 51099 51100 51102 r51099 (OptReplay.join certDb 51100 51101 51102 r51100 r51101)))))) (OptReplay.join certDb 51102 51124 51147 (OptReplay.join certDb 51102 51113 51124 (OptReplay.join certDb 51102 51107 51113 (OptReplay.join certDb 51102 51104 51107 (OptReplay.join certDb 51102 51103 51104 r51102 r51103) (OptReplay.join certDb 51104 51105 51107 r51104 (OptReplay.join certDb 51105 51106 51107 r51105 r51106))) (OptReplay.join certDb 51107 51110 51113 (OptReplay.join certDb 51107 51108 51110 r51107 (OptReplay.join certDb 51108 51109 51110 r51108 r51109)) (OptReplay.join certDb 51110 51111 51113 r51110 (OptReplay.join certDb 51111 51112 51113 r51111 r51112)))) (OptReplay.join certDb 51113 51118 51124 (OptReplay.join certDb 51113 51115 51118 (OptReplay.join certDb 51113 51114 51115 r51113 r51114) (OptReplay.join certDb 51115 51116 51118 r51115 (OptReplay.join certDb 51116 51117 51118 r51116 r51117))) (OptReplay.join certDb 51118 51121 51124 (OptReplay.join certDb 51118 51119 51121 r51118 (OptReplay.join certDb 51119 51120 51121 r51119 r51120)) (OptReplay.join certDb 51121 51122 51124 r51121 (OptReplay.join certDb 51122 51123 51124 r51122 r51123))))) (OptReplay.join certDb 51124 51135 51147 (OptReplay.join certDb 51124 51129 51135 (OptReplay.join certDb 51124 51126 51129 (OptReplay.join certDb 51124 51125 51126 r51124 r51125) (OptReplay.join certDb 51126 51127 51129 r51126 (OptReplay.join certDb 51127 51128 51129 r51127 r51128))) (OptReplay.join certDb 51129 51132 51135 (OptReplay.join certDb 51129 51130 51132 r51129 (OptReplay.join certDb 51130 51131 51132 r51130 r51131)) (OptReplay.join certDb 51132 51133 51135 r51132 (OptReplay.join certDb 51133 51134 51135 r51133 r51134)))) (OptReplay.join certDb 51135 51141 51147 (OptReplay.join certDb 51135 51138 51141 (OptReplay.join certDb 51135 51136 51138 r51135 (OptReplay.join certDb 51136 51137 51138 r51136 r51137)) (OptReplay.join certDb 51138 51139 51141 r51138 (OptReplay.join certDb 51139 51140 51141 r51139 r51140))) (OptReplay.join certDb 51141 51144 51147 (OptReplay.join certDb 51141 51142 51144 r51141 (OptReplay.join certDb 51142 51143 51144 r51142 r51143)) (OptReplay.join certDb 51144 51145 51147 r51144 (OptReplay.join certDb 51145 51146 51147 r51145 r51146))))))) (OptReplay.join certDb 51147 51192 51237 (OptReplay.join certDb 51147 51169 51192 (OptReplay.join certDb 51147 51158 51169 (OptReplay.join certDb 51147 51152 51158 (OptReplay.join certDb 51147 51149 51152 (OptReplay.join certDb 51147 51148 51149 r51147 r51148) (OptReplay.join certDb 51149 51150 51152 r51149 (OptReplay.join certDb 51150 51151 51152 r51150 r51151))) (OptReplay.join certDb 51152 51155 51158 (OptReplay.join certDb 51152 51153 51155 r51152 (OptReplay.join certDb 51153 51154 51155 r51153 r51154)) (OptReplay.join certDb 51155 51156 51158 r51155 (OptReplay.join certDb 51156 51157 51158 r51156 r51157)))) (OptReplay.join certDb 51158 51163 51169 (OptReplay.join certDb 51158 51160 51163 (OptReplay.join certDb 51158 51159 51160 r51158 r51159) (OptReplay.join certDb 51160 51161 51163 r51160 (OptReplay.join certDb 51161 51162 51163 r51161 r51162))) (OptReplay.join certDb 51163 51166 51169 (OptReplay.join certDb 51163 51164 51166 r51163 (OptReplay.join certDb 51164 51165 51166 r51164 r51165)) (OptReplay.join certDb 51166 51167 51169 r51166 (OptReplay.join certDb 51167 51168 51169 r51167 r51168))))) (OptReplay.join certDb 51169 51180 51192 (OptReplay.join certDb 51169 51174 51180 (OptReplay.join certDb 51169 51171 51174 (OptReplay.join certDb 51169 51170 51171 r51169 r51170) (OptReplay.join certDb 51171 51172 51174 r51171 (OptReplay.join certDb 51172 51173 51174 r51172 r51173))) (OptReplay.join certDb 51174 51177 51180 (OptReplay.join certDb 51174 51175 51177 r51174 (OptReplay.join certDb 51175 51176 51177 r51175 r51176)) (OptReplay.join certDb 51177 51178 51180 r51177 (OptReplay.join certDb 51178 51179 51180 r51178 r51179)))) (OptReplay.join certDb 51180 51186 51192 (OptReplay.join certDb 51180 51183 51186 (OptReplay.join certDb 51180 51181 51183 r51180 (OptReplay.join certDb 51181 51182 51183 r51181 r51182)) (OptReplay.join certDb 51183 51184 51186 r51183 (OptReplay.join certDb 51184 51185 51186 r51184 r51185))) (OptReplay.join certDb 51186 51189 51192 (OptReplay.join certDb 51186 51187 51189 r51186 (OptReplay.join certDb 51187 51188 51189 r51187 r51188)) (OptReplay.join certDb 51189 51190 51192 r51189 (OptReplay.join certDb 51190 51191 51192 r51190 r51191)))))) (OptReplay.join certDb 51192 51214 51237 (OptReplay.join certDb 51192 51203 51214 (OptReplay.join certDb 51192 51197 51203 (OptReplay.join certDb 51192 51194 51197 (OptReplay.join certDb 51192 51193 51194 r51192 r51193) (OptReplay.join certDb 51194 51195 51197 r51194 (OptReplay.join certDb 51195 51196 51197 r51195 r51196))) (OptReplay.join certDb 51197 51200 51203 (OptReplay.join certDb 51197 51198 51200 r51197 (OptReplay.join certDb 51198 51199 51200 r51198 r51199)) (OptReplay.join certDb 51200 51201 51203 r51200 (OptReplay.join certDb 51201 51202 51203 r51201 r51202)))) (OptReplay.join certDb 51203 51208 51214 (OptReplay.join certDb 51203 51205 51208 (OptReplay.join certDb 51203 51204 51205 r51203 r51204) (OptReplay.join certDb 51205 51206 51208 r51205 (OptReplay.join certDb 51206 51207 51208 r51206 r51207))) (OptReplay.join certDb 51208 51211 51214 (OptReplay.join certDb 51208 51209 51211 r51208 (OptReplay.join certDb 51209 51210 51211 r51209 r51210)) (OptReplay.join certDb 51211 51212 51214 r51211 (OptReplay.join certDb 51212 51213 51214 r51212 r51213))))) (OptReplay.join certDb 51214 51225 51237 (OptReplay.join certDb 51214 51219 51225 (OptReplay.join certDb 51214 51216 51219 (OptReplay.join certDb 51214 51215 51216 r51214 r51215) (OptReplay.join certDb 51216 51217 51219 r51216 (OptReplay.join certDb 51217 51218 51219 r51217 r51218))) (OptReplay.join certDb 51219 51222 51225 (OptReplay.join certDb 51219 51220 51222 r51219 (OptReplay.join certDb 51220 51221 51222 r51220 r51221)) (OptReplay.join certDb 51222 51223 51225 r51222 (OptReplay.join certDb 51223 51224 51225 r51223 r51224)))) (OptReplay.join certDb 51225 51231 51237 (OptReplay.join certDb 51225 51228 51231 (OptReplay.join certDb 51225 51226 51228 r51225 (OptReplay.join certDb 51226 51227 51228 r51226 r51227)) (OptReplay.join certDb 51228 51229 51231 r51228 (OptReplay.join certDb 51229 51230 51231 r51229 r51230))) (OptReplay.join certDb 51231 51234 51237 (OptReplay.join certDb 51231 51232 51234 r51231 (OptReplay.join certDb 51232 51233 51234 r51232 r51233)) (OptReplay.join certDb 51234 51235 51237 r51234 (OptReplay.join certDb 51235 51236 51237 r51235 r51236))))))))) (OptReplay.join certDb 51237 51417 51597 (OptReplay.join certDb 51237 51327 51417 (OptReplay.join certDb 51237 51282 51327 (OptReplay.join certDb 51237 51259 51282 (OptReplay.join certDb 51237 51248 51259 (OptReplay.join certDb 51237 51242 51248 (OptReplay.join certDb 51237 51239 51242 (OptReplay.join certDb 51237 51238 51239 r51237 r51238) (OptReplay.join certDb 51239 51240 51242 r51239 (OptReplay.join certDb 51240 51241 51242 r51240 r51241))) (OptReplay.join certDb 51242 51245 51248 (OptReplay.join certDb 51242 51243 51245 r51242 (OptReplay.join certDb 51243 51244 51245 r51243 r51244)) (OptReplay.join certDb 51245 51246 51248 r51245 (OptReplay.join certDb 51246 51247 51248 r51246 r51247)))) (OptReplay.join certDb 51248 51253 51259 (OptReplay.join certDb 51248 51250 51253 (OptReplay.join certDb 51248 51249 51250 r51248 r51249) (OptReplay.join certDb 51250 51251 51253 r51250 (OptReplay.join certDb 51251 51252 51253 r51251 r51252))) (OptReplay.join certDb 51253 51256 51259 (OptReplay.join certDb 51253 51254 51256 r51253 (OptReplay.join certDb 51254 51255 51256 r51254 r51255)) (OptReplay.join certDb 51256 51257 51259 r51256 (OptReplay.join certDb 51257 51258 51259 r51257 r51258))))) (OptReplay.join certDb 51259 51270 51282 (OptReplay.join certDb 51259 51264 51270 (OptReplay.join certDb 51259 51261 51264 (OptReplay.join certDb 51259 51260 51261 r51259 r51260) (OptReplay.join certDb 51261 51262 51264 r51261 (OptReplay.join certDb 51262 51263 51264 r51262 r51263))) (OptReplay.join certDb 51264 51267 51270 (OptReplay.join certDb 51264 51265 51267 r51264 (OptReplay.join certDb 51265 51266 51267 r51265 r51266)) (OptReplay.join certDb 51267 51268 51270 r51267 (OptReplay.join certDb 51268 51269 51270 r51268 r51269)))) (OptReplay.join certDb 51270 51276 51282 (OptReplay.join certDb 51270 51273 51276 (OptReplay.join certDb 51270 51271 51273 r51270 (OptReplay.join certDb 51271 51272 51273 r51271 r51272)) (OptReplay.join certDb 51273 51274 51276 r51273 (OptReplay.join certDb 51274 51275 51276 r51274 r51275))) (OptReplay.join certDb 51276 51279 51282 (OptReplay.join certDb 51276 51277 51279 r51276 (OptReplay.join certDb 51277 51278 51279 r51277 r51278)) (OptReplay.join certDb 51279 51280 51282 r51279 (OptReplay.join certDb 51280 51281 51282 r51280 r51281)))))) (OptReplay.join certDb 51282 51304 51327 (OptReplay.join certDb 51282 51293 51304 (OptReplay.join certDb 51282 51287 51293 (OptReplay.join certDb 51282 51284 51287 (OptReplay.join certDb 51282 51283 51284 r51282 r51283) (OptReplay.join certDb 51284 51285 51287 r51284 (OptReplay.join certDb 51285 51286 51287 r51285 r51286))) (OptReplay.join certDb 51287 51290 51293 (OptReplay.join certDb 51287 51288 51290 r51287 (OptReplay.join certDb 51288 51289 51290 r51288 r51289)) (OptReplay.join certDb 51290 51291 51293 r51290 (OptReplay.join certDb 51291 51292 51293 r51291 r51292)))) (OptReplay.join certDb 51293 51298 51304 (OptReplay.join certDb 51293 51295 51298 (OptReplay.join certDb 51293 51294 51295 r51293 r51294) (OptReplay.join certDb 51295 51296 51298 r51295 (OptReplay.join certDb 51296 51297 51298 r51296 r51297))) (OptReplay.join certDb 51298 51301 51304 (OptReplay.join certDb 51298 51299 51301 r51298 (OptReplay.join certDb 51299 51300 51301 r51299 r51300)) (OptReplay.join certDb 51301 51302 51304 r51301 (OptReplay.join certDb 51302 51303 51304 r51302 r51303))))) (OptReplay.join certDb 51304 51315 51327 (OptReplay.join certDb 51304 51309 51315 (OptReplay.join certDb 51304 51306 51309 (OptReplay.join certDb 51304 51305 51306 r51304 r51305) (OptReplay.join certDb 51306 51307 51309 r51306 (OptReplay.join certDb 51307 51308 51309 r51307 r51308))) (OptReplay.join certDb 51309 51312 51315 (OptReplay.join certDb 51309 51310 51312 r51309 (OptReplay.join certDb 51310 51311 51312 r51310 r51311)) (OptReplay.join certDb 51312 51313 51315 r51312 (OptReplay.join certDb 51313 51314 51315 r51313 r51314)))) (OptReplay.join certDb 51315 51321 51327 (OptReplay.join certDb 51315 51318 51321 (OptReplay.join certDb 51315 51316 51318 r51315 (OptReplay.join certDb 51316 51317 51318 r51316 r51317)) (OptReplay.join certDb 51318 51319 51321 r51318 (OptReplay.join certDb 51319 51320 51321 r51319 r51320))) (OptReplay.join certDb 51321 51324 51327 (OptReplay.join certDb 51321 51322 51324 r51321 (OptReplay.join certDb 51322 51323 51324 r51322 r51323)) (OptReplay.join certDb 51324 51325 51327 r51324 (OptReplay.join certDb 51325 51326 51327 r51325 r51326))))))) (OptReplay.join certDb 51327 51372 51417 (OptReplay.join certDb 51327 51349 51372 (OptReplay.join certDb 51327 51338 51349 (OptReplay.join certDb 51327 51332 51338 (OptReplay.join certDb 51327 51329 51332 (OptReplay.join certDb 51327 51328 51329 r51327 r51328) (OptReplay.join certDb 51329 51330 51332 r51329 (OptReplay.join certDb 51330 51331 51332 r51330 r51331))) (OptReplay.join certDb 51332 51335 51338 (OptReplay.join certDb 51332 51333 51335 r51332 (OptReplay.join certDb 51333 51334 51335 r51333 r51334)) (OptReplay.join certDb 51335 51336 51338 r51335 (OptReplay.join certDb 51336 51337 51338 r51336 r51337)))) (OptReplay.join certDb 51338 51343 51349 (OptReplay.join certDb 51338 51340 51343 (OptReplay.join certDb 51338 51339 51340 r51338 r51339) (OptReplay.join certDb 51340 51341 51343 r51340 (OptReplay.join certDb 51341 51342 51343 r51341 r51342))) (OptReplay.join certDb 51343 51346 51349 (OptReplay.join certDb 51343 51344 51346 r51343 (OptReplay.join certDb 51344 51345 51346 r51344 r51345)) (OptReplay.join certDb 51346 51347 51349 r51346 (OptReplay.join certDb 51347 51348 51349 r51347 r51348))))) (OptReplay.join certDb 51349 51360 51372 (OptReplay.join certDb 51349 51354 51360 (OptReplay.join certDb 51349 51351 51354 (OptReplay.join certDb 51349 51350 51351 r51349 r51350) (OptReplay.join certDb 51351 51352 51354 r51351 (OptReplay.join certDb 51352 51353 51354 r51352 r51353))) (OptReplay.join certDb 51354 51357 51360 (OptReplay.join certDb 51354 51355 51357 r51354 (OptReplay.join certDb 51355 51356 51357 r51355 r51356)) (OptReplay.join certDb 51357 51358 51360 r51357 (OptReplay.join certDb 51358 51359 51360 r51358 r51359)))) (OptReplay.join certDb 51360 51366 51372 (OptReplay.join certDb 51360 51363 51366 (OptReplay.join certDb 51360 51361 51363 r51360 (OptReplay.join certDb 51361 51362 51363 r51361 r51362)) (OptReplay.join certDb 51363 51364 51366 r51363 (OptReplay.join certDb 51364 51365 51366 r51364 r51365))) (OptReplay.join certDb 51366 51369 51372 (OptReplay.join certDb 51366 51367 51369 r51366 (OptReplay.join certDb 51367 51368 51369 r51367 r51368)) (OptReplay.join certDb 51369 51370 51372 r51369 (OptReplay.join certDb 51370 51371 51372 r51370 r51371)))))) (OptReplay.join certDb 51372 51394 51417 (OptReplay.join certDb 51372 51383 51394 (OptReplay.join certDb 51372 51377 51383 (OptReplay.join certDb 51372 51374 51377 (OptReplay.join certDb 51372 51373 51374 r51372 r51373) (OptReplay.join certDb 51374 51375 51377 r51374 (OptReplay.join certDb 51375 51376 51377 r51375 r51376))) (OptReplay.join certDb 51377 51380 51383 (OptReplay.join certDb 51377 51378 51380 r51377 (OptReplay.join certDb 51378 51379 51380 r51378 r51379)) (OptReplay.join certDb 51380 51381 51383 r51380 (OptReplay.join certDb 51381 51382 51383 r51381 r51382)))) (OptReplay.join certDb 51383 51388 51394 (OptReplay.join certDb 51383 51385 51388 (OptReplay.join certDb 51383 51384 51385 r51383 r51384) (OptReplay.join certDb 51385 51386 51388 r51385 (OptReplay.join certDb 51386 51387 51388 r51386 r51387))) (OptReplay.join certDb 51388 51391 51394 (OptReplay.join certDb 51388 51389 51391 r51388 (OptReplay.join certDb 51389 51390 51391 r51389 r51390)) (OptReplay.join certDb 51391 51392 51394 r51391 (OptReplay.join certDb 51392 51393 51394 r51392 r51393))))) (OptReplay.join certDb 51394 51405 51417 (OptReplay.join certDb 51394 51399 51405 (OptReplay.join certDb 51394 51396 51399 (OptReplay.join certDb 51394 51395 51396 r51394 r51395) (OptReplay.join certDb 51396 51397 51399 r51396 (OptReplay.join certDb 51397 51398 51399 r51397 r51398))) (OptReplay.join certDb 51399 51402 51405 (OptReplay.join certDb 51399 51400 51402 r51399 (OptReplay.join certDb 51400 51401 51402 r51400 r51401)) (OptReplay.join certDb 51402 51403 51405 r51402 (OptReplay.join certDb 51403 51404 51405 r51403 r51404)))) (OptReplay.join certDb 51405 51411 51417 (OptReplay.join certDb 51405 51408 51411 (OptReplay.join certDb 51405 51406 51408 r51405 (OptReplay.join certDb 51406 51407 51408 r51406 r51407)) (OptReplay.join certDb 51408 51409 51411 r51408 (OptReplay.join certDb 51409 51410 51411 r51409 r51410))) (OptReplay.join certDb 51411 51414 51417 (OptReplay.join certDb 51411 51412 51414 r51411 (OptReplay.join certDb 51412 51413 51414 r51412 r51413)) (OptReplay.join certDb 51414 51415 51417 r51414 (OptReplay.join certDb 51415 51416 51417 r51415 r51416)))))))) (OptReplay.join certDb 51417 51507 51597 (OptReplay.join certDb 51417 51462 51507 (OptReplay.join certDb 51417 51439 51462 (OptReplay.join certDb 51417 51428 51439 (OptReplay.join certDb 51417 51422 51428 (OptReplay.join certDb 51417 51419 51422 (OptReplay.join certDb 51417 51418 51419 r51417 r51418) (OptReplay.join certDb 51419 51420 51422 r51419 (OptReplay.join certDb 51420 51421 51422 r51420 r51421))) (OptReplay.join certDb 51422 51425 51428 (OptReplay.join certDb 51422 51423 51425 r51422 (OptReplay.join certDb 51423 51424 51425 r51423 r51424)) (OptReplay.join certDb 51425 51426 51428 r51425 (OptReplay.join certDb 51426 51427 51428 r51426 r51427)))) (OptReplay.join certDb 51428 51433 51439 (OptReplay.join certDb 51428 51430 51433 (OptReplay.join certDb 51428 51429 51430 r51428 r51429) (OptReplay.join certDb 51430 51431 51433 r51430 (OptReplay.join certDb 51431 51432 51433 r51431 r51432))) (OptReplay.join certDb 51433 51436 51439 (OptReplay.join certDb 51433 51434 51436 r51433 (OptReplay.join certDb 51434 51435 51436 r51434 r51435)) (OptReplay.join certDb 51436 51437 51439 r51436 (OptReplay.join certDb 51437 51438 51439 r51437 r51438))))) (OptReplay.join certDb 51439 51450 51462 (OptReplay.join certDb 51439 51444 51450 (OptReplay.join certDb 51439 51441 51444 (OptReplay.join certDb 51439 51440 51441 r51439 r51440) (OptReplay.join certDb 51441 51442 51444 r51441 (OptReplay.join certDb 51442 51443 51444 r51442 r51443))) (OptReplay.join certDb 51444 51447 51450 (OptReplay.join certDb 51444 51445 51447 r51444 (OptReplay.join certDb 51445 51446 51447 r51445 r51446)) (OptReplay.join certDb 51447 51448 51450 r51447 (OptReplay.join certDb 51448 51449 51450 r51448 r51449)))) (OptReplay.join certDb 51450 51456 51462 (OptReplay.join certDb 51450 51453 51456 (OptReplay.join certDb 51450 51451 51453 r51450 (OptReplay.join certDb 51451 51452 51453 r51451 r51452)) (OptReplay.join certDb 51453 51454 51456 r51453 (OptReplay.join certDb 51454 51455 51456 r51454 r51455))) (OptReplay.join certDb 51456 51459 51462 (OptReplay.join certDb 51456 51457 51459 r51456 (OptReplay.join certDb 51457 51458 51459 r51457 r51458)) (OptReplay.join certDb 51459 51460 51462 r51459 (OptReplay.join certDb 51460 51461 51462 r51460 r51461)))))) (OptReplay.join certDb 51462 51484 51507 (OptReplay.join certDb 51462 51473 51484 (OptReplay.join certDb 51462 51467 51473 (OptReplay.join certDb 51462 51464 51467 (OptReplay.join certDb 51462 51463 51464 r51462 r51463) (OptReplay.join certDb 51464 51465 51467 r51464 (OptReplay.join certDb 51465 51466 51467 r51465 r51466))) (OptReplay.join certDb 51467 51470 51473 (OptReplay.join certDb 51467 51468 51470 r51467 (OptReplay.join certDb 51468 51469 51470 r51468 r51469)) (OptReplay.join certDb 51470 51471 51473 r51470 (OptReplay.join certDb 51471 51472 51473 r51471 r51472)))) (OptReplay.join certDb 51473 51478 51484 (OptReplay.join certDb 51473 51475 51478 (OptReplay.join certDb 51473 51474 51475 r51473 r51474) (OptReplay.join certDb 51475 51476 51478 r51475 (OptReplay.join certDb 51476 51477 51478 r51476 r51477))) (OptReplay.join certDb 51478 51481 51484 (OptReplay.join certDb 51478 51479 51481 r51478 (OptReplay.join certDb 51479 51480 51481 r51479 r51480)) (OptReplay.join certDb 51481 51482 51484 r51481 (OptReplay.join certDb 51482 51483 51484 r51482 r51483))))) (OptReplay.join certDb 51484 51495 51507 (OptReplay.join certDb 51484 51489 51495 (OptReplay.join certDb 51484 51486 51489 (OptReplay.join certDb 51484 51485 51486 r51484 r51485) (OptReplay.join certDb 51486 51487 51489 r51486 (OptReplay.join certDb 51487 51488 51489 r51487 r51488))) (OptReplay.join certDb 51489 51492 51495 (OptReplay.join certDb 51489 51490 51492 r51489 (OptReplay.join certDb 51490 51491 51492 r51490 r51491)) (OptReplay.join certDb 51492 51493 51495 r51492 (OptReplay.join certDb 51493 51494 51495 r51493 r51494)))) (OptReplay.join certDb 51495 51501 51507 (OptReplay.join certDb 51495 51498 51501 (OptReplay.join certDb 51495 51496 51498 r51495 (OptReplay.join certDb 51496 51497 51498 r51496 r51497)) (OptReplay.join certDb 51498 51499 51501 r51498 (OptReplay.join certDb 51499 51500 51501 r51499 r51500))) (OptReplay.join certDb 51501 51504 51507 (OptReplay.join certDb 51501 51502 51504 r51501 (OptReplay.join certDb 51502 51503 51504 r51502 r51503)) (OptReplay.join certDb 51504 51505 51507 r51504 (OptReplay.join certDb 51505 51506 51507 r51505 r51506))))))) (OptReplay.join certDb 51507 51552 51597 (OptReplay.join certDb 51507 51529 51552 (OptReplay.join certDb 51507 51518 51529 (OptReplay.join certDb 51507 51512 51518 (OptReplay.join certDb 51507 51509 51512 (OptReplay.join certDb 51507 51508 51509 r51507 r51508) (OptReplay.join certDb 51509 51510 51512 r51509 (OptReplay.join certDb 51510 51511 51512 r51510 r51511))) (OptReplay.join certDb 51512 51515 51518 (OptReplay.join certDb 51512 51513 51515 r51512 (OptReplay.join certDb 51513 51514 51515 r51513 r51514)) (OptReplay.join certDb 51515 51516 51518 r51515 (OptReplay.join certDb 51516 51517 51518 r51516 r51517)))) (OptReplay.join certDb 51518 51523 51529 (OptReplay.join certDb 51518 51520 51523 (OptReplay.join certDb 51518 51519 51520 r51518 r51519) (OptReplay.join certDb 51520 51521 51523 r51520 (OptReplay.join certDb 51521 51522 51523 r51521 r51522))) (OptReplay.join certDb 51523 51526 51529 (OptReplay.join certDb 51523 51524 51526 r51523 (OptReplay.join certDb 51524 51525 51526 r51524 r51525)) (OptReplay.join certDb 51526 51527 51529 r51526 (OptReplay.join certDb 51527 51528 51529 r51527 r51528))))) (OptReplay.join certDb 51529 51540 51552 (OptReplay.join certDb 51529 51534 51540 (OptReplay.join certDb 51529 51531 51534 (OptReplay.join certDb 51529 51530 51531 r51529 r51530) (OptReplay.join certDb 51531 51532 51534 r51531 (OptReplay.join certDb 51532 51533 51534 r51532 r51533))) (OptReplay.join certDb 51534 51537 51540 (OptReplay.join certDb 51534 51535 51537 r51534 (OptReplay.join certDb 51535 51536 51537 r51535 r51536)) (OptReplay.join certDb 51537 51538 51540 r51537 (OptReplay.join certDb 51538 51539 51540 r51538 r51539)))) (OptReplay.join certDb 51540 51546 51552 (OptReplay.join certDb 51540 51543 51546 (OptReplay.join certDb 51540 51541 51543 r51540 (OptReplay.join certDb 51541 51542 51543 r51541 r51542)) (OptReplay.join certDb 51543 51544 51546 r51543 (OptReplay.join certDb 51544 51545 51546 r51544 r51545))) (OptReplay.join certDb 51546 51549 51552 (OptReplay.join certDb 51546 51547 51549 r51546 (OptReplay.join certDb 51547 51548 51549 r51547 r51548)) (OptReplay.join certDb 51549 51550 51552 r51549 (OptReplay.join certDb 51550 51551 51552 r51550 r51551)))))) (OptReplay.join certDb 51552 51574 51597 (OptReplay.join certDb 51552 51563 51574 (OptReplay.join certDb 51552 51557 51563 (OptReplay.join certDb 51552 51554 51557 (OptReplay.join certDb 51552 51553 51554 r51552 r51553) (OptReplay.join certDb 51554 51555 51557 r51554 (OptReplay.join certDb 51555 51556 51557 r51555 r51556))) (OptReplay.join certDb 51557 51560 51563 (OptReplay.join certDb 51557 51558 51560 r51557 (OptReplay.join certDb 51558 51559 51560 r51558 r51559)) (OptReplay.join certDb 51560 51561 51563 r51560 (OptReplay.join certDb 51561 51562 51563 r51561 r51562)))) (OptReplay.join certDb 51563 51568 51574 (OptReplay.join certDb 51563 51565 51568 (OptReplay.join certDb 51563 51564 51565 r51563 r51564) (OptReplay.join certDb 51565 51566 51568 r51565 (OptReplay.join certDb 51566 51567 51568 r51566 r51567))) (OptReplay.join certDb 51568 51571 51574 (OptReplay.join certDb 51568 51569 51571 r51568 (OptReplay.join certDb 51569 51570 51571 r51569 r51570)) (OptReplay.join certDb 51571 51572 51574 r51571 (OptReplay.join certDb 51572 51573 51574 r51572 r51573))))) (OptReplay.join certDb 51574 51585 51597 (OptReplay.join certDb 51574 51579 51585 (OptReplay.join certDb 51574 51576 51579 (OptReplay.join certDb 51574 51575 51576 r51574 r51575) (OptReplay.join certDb 51576 51577 51579 r51576 (OptReplay.join certDb 51577 51578 51579 r51577 r51578))) (OptReplay.join certDb 51579 51582 51585 (OptReplay.join certDb 51579 51580 51582 r51579 (OptReplay.join certDb 51580 51581 51582 r51580 r51581)) (OptReplay.join certDb 51582 51583 51585 r51582 (OptReplay.join certDb 51583 51584 51585 r51583 r51584)))) (OptReplay.join certDb 51585 51591 51597 (OptReplay.join certDb 51585 51588 51591 (OptReplay.join certDb 51585 51586 51588 r51585 (OptReplay.join certDb 51586 51587 51588 r51586 r51587)) (OptReplay.join certDb 51588 51589 51591 r51588 (OptReplay.join certDb 51589 51590 51591 r51589 r51590))) (OptReplay.join certDb 51591 51594 51597 (OptReplay.join certDb 51591 51592 51594 r51591 (OptReplay.join certDb 51592 51593 51594 r51592 r51593)) (OptReplay.join certDb 51594 51595 51597 r51594 (OptReplay.join certDb 51595 51596 51597 r51595 r51596))))))))))))

example : OptReplay.Span certDb 48717 51597 := @solution

#print axioms solution
