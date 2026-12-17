-- Prove2me | solution 1 for ResidualReplay.chunk004
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:57:52.873975+00:00
-- url     : https://prove2.me/submissions/16ebd19b-c873-4656-9388-0ad4df840997

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r33677 : OptReplay.Span certDb 33677 33678 :=
  OptReplay.advanceRup certDb 33677 [(1255,222), (21624,215), (1252,212), (21722,159), (8882,140), (876,149), (875,173), (829,245), (33623,157), (33676,253), (21632,167), (7355,132), (1240,164), (21589,512)] (by decide +kernel)
private theorem r33678 : OptReplay.Span certDb 33678 33679 :=
  OptReplay.advanceRup certDb 33678 [(1255,222), (1261,236), (33601,150), (33677,206), (6038,191), (5932,167), (17595,512)] (by decide +kernel)
private theorem r33679 : OptReplay.Span certDb 33679 33680 :=
  OptReplay.advanceRup certDb 33679 [(1261,236), (1255,222), (33678,246), (33573,245), (817,167), (5580,207), (818,215), (5582,191), (5583,159), (1240,164), (8882,140), (1252,212), (33622,157), (1032,133), (876,149), (33676,253), (7355,512)] (by decide +kernel)
private theorem r33680 : OptReplay.Span certDb 33680 33681 :=
  OptReplay.advanceRup certDb 33680 [(21624,215), (1252,212), (5850,173), (786,253), (21632,167), (7355,132), (1240,164), (21589,512)] (by decide +kernel)
private theorem r33681 : OptReplay.Span certDb 33681 33682 :=
  OptReplay.advanceRup certDb 33681 [(17538,173), (7368,158), (1243,174), (5959,167), (21692,512)] (by decide +kernel)
private theorem r33682 : OptReplay.Span certDb 33682 33683 :=
  OptReplay.advanceRup certDb 33682 [(33681,222), (33680,156), (33628,245), (33623,512)] (by decide +kernel)
private theorem r33683 : OptReplay.Span certDb 33683 33684 :=
  OptReplay.advanceRup certDb 33683 [(1261,236), (33601,150), (17599,143), (33682,206), (5940,215), (5949,191), (32476,173), (1252,212), (8889,252), (786,512)] (by decide +kernel)
private theorem r33684 : OptReplay.Span certDb 33684 33685 :=
  OptReplay.advanceRup certDb 33684 [(1261,236), (33679,220), (33683,246), (817,167), (17523,165), (1240,512)] (by decide +kernel)
private theorem r33685 : OptReplay.Span certDb 33685 33686 :=
  OptReplay.advanceRup certDb 33685 [(781,253), (33008,212), (5835,173), (8889,190), (17517,167), (22850,140), (1240,164), (5846,512)] (by decide +kernel)
private theorem r33686 : OptReplay.Span certDb 33686 33687 :=
  OptReplay.advanceRup certDb 33686 [(1252,214), (1261,236), (33601,150), (8904,222), (21624,512)] (by decide +kernel)
private theorem r33687 : OptReplay.Span certDb 33687 33688 :=
  OptReplay.advanceRup certDb 33687 [(1261,236), (33684,228), (781,253), (33685,220), (5829,213), (5831,165), (1240,166), (33686,246), (817,512)] (by decide +kernel)
private theorem r33688 : OptReplay.Span certDb 33688 33689 :=
  OptReplay.advanceRup certDb 33688 [(781,253), (1255,222), (33008,212), (5836,149), (5835,173), (1234,150), (1243,174), (8889,190), (17517,167), (1001,183), (6159,207), (33310,247), (7388,512)] (by decide +kernel)
private theorem r33689 : OptReplay.Span certDb 33689 33690 :=
  OptReplay.advanceRup certDb 33689 [(1261,236), (33687,231), (1258,228), (781,253), (33688,220), (5829,213), (5831,165), (5833,141), (1252,214), (33686,246), (1240,166), (32402,207), (5615,199), (7414,512)] (by decide +kernel)
private theorem r33690 : OptReplay.Span certDb 33690 33691 :=
  OptReplay.advanceRup certDb 33690 [(1255,222), (5778,167), (5776,215), (1240,164), (1252,212), (19028,247), (17521,173), (8895,180), (1243,174), (963,149), (858,207), (1234,150), (33677,512)] (by decide +kernel)
private theorem r33691 : OptReplay.Span certDb 33691 33692 :=
  OptReplay.advanceRup certDb 33691 [(23973,143), (33682,512)] (by decide +kernel)
private theorem r33692 : OptReplay.Span certDb 33692 33693 :=
  OptReplay.advanceRup certDb 33692 [(5859,165), (5851,213), (5416,253), (1240,166), (1252,214), (8904,222), (5929,512)] (by decide +kernel)
private theorem r33693 : OptReplay.Span certDb 33693 33694 :=
  OptReplay.advanceRup certDb 33693 [(33690,220), (763,255), (33692,149), (1234,150), (5783,215), (33691,206), (7425,222), (5800,512)] (by decide +kernel)
private theorem r33694 : OptReplay.Span certDb 33694 33695 :=
  OptReplay.advanceRup certDb 33694 [(33693,246), (817,167), (19028,165), (1240,512)] (by decide +kernel)
private theorem r33695 : OptReplay.Span certDb 33695 33696 :=
  OptReplay.advanceRup certDb 33695 [(5778,167), (5776,215), (1240,164), (8895,180), (1252,212), (21633,252), (5463,512)] (by decide +kernel)
private theorem r33696 : OptReplay.Span certDb 33696 33697 :=
  OptReplay.advanceRup certDb 33696 [(763,255), (33695,223), (1255,220), (7425,214), (5783,151), (5782,175), (1234,148), (1243,172), (32833,204), (17266,165), (5675,245), (979,181), (7386,512)] (by decide +kernel)
private theorem r33697 : OptReplay.Span certDb 33697 33698 :=
  OptReplay.advanceRup certDb 33697 [(856,199), (814,151), (817,167), (1234,148), (33603,223), (33602,207), (7389,190), (33357,512)] (by decide +kernel)
private theorem r33698 : OptReplay.Span certDb 33698 33699 :=
  OptReplay.advanceRup certDb 33698 [(33697,247), (33694,237), (33696,512)] (by decide +kernel)
private theorem r33699 : OptReplay.Span certDb 33699 33700 :=
  OptReplay.advanceRup certDb 33699 [(1255,222), (33008,212), (5778,167), (5779,159), (5836,149), (1240,164), (1234,150), (5846,141), (5800,207), (8882,512)] (by decide +kernel)
private theorem r33700 : OptReplay.Span certDb 33700 33701 :=
  OptReplay.advanceRup certDb 33700 [(33699,220), (5829,213), (33692,149), (1252,214), (1234,150), (5783,512)] (by decide +kernel)
private theorem r33701 : OptReplay.Span certDb 33701 33702 :=
  OptReplay.advanceRup certDb 33701 [(1243,172), (763,255), (786,253), (6052,189), (5961,165), (16477,190), (1240,166), (5785,512)] (by decide +kernel)
private theorem r33702 : OptReplay.Span certDb 33702 33703 :=
  OptReplay.advanceRup certDb 33702 [(7271,6), (1225,23), (1059,127), (1135,103), (20410,55), (7330,118), (7308,78), (6485,111), (7145,71), (33689,512)] (by decide +kernel)
private theorem r33703 : OptReplay.Span certDb 33703 33704 :=
  OptReplay.advanceRup certDb 33703 [(5795,215), (5804,167), (1252,212), (1240,164), (7388,182), (5976,149), (5824,151), (1234,512)] (by decide +kernel)
private theorem r33704 : OptReplay.Span certDb 33704 33705 :=
  OptReplay.advanceRup certDb 33704 [(5835,237), (5972,197), (8901,512)] (by decide +kernel)
private theorem r33705 : OptReplay.Span certDb 33705 33706 :=
  OptReplay.advanceRup certDb 33705 [(1243,172), (33704,213), (1252,214), (33008,237), (768,255), (5794,191), (17540,512)] (by decide +kernel)
private theorem r33706 : OptReplay.Span certDb 33706 33707 :=
  OptReplay.advanceRup certDb 33706 [(5564,247), (33703,512)] (by decide +kernel)
private theorem r33707 : OptReplay.Span certDb 33707 33708 :=
  OptReplay.advanceRup certDb 33707 [(1255,222), (33706,175), (1243,172), (33705,206), (5799,167), (915,215), (1240,164), (1252,212), (5974,512)] (by decide +kernel)
private theorem r33708 : OptReplay.Span certDb 33708 33709 :=
  OptReplay.advanceRup certDb 33708 [(1258,228), (33706,175), (1243,172), (33704,213), (1252,214), (5796,151), (768,255), (818,247), (5794,191), (1234,148), (17537,165), (17540,236), (19344,182), (1240,166), (6030,512)] (by decide +kernel)
private theorem r33709 : OptReplay.Span certDb 33709 33710 :=
  OptReplay.advanceRup certDb 33709 [(1258,228), (832,245), (5961,165), (16471,512)] (by decide +kernel)
private theorem r33710 : OptReplay.Span certDb 33710 33711 :=
  OptReplay.advanceRup certDb 33710 [(1258,228), (19345,181), (1243,174), (765,255), (7425,214), (953,183), (33709,213), (8904,252), (7396,204), (5429,512)] (by decide +kernel)
private theorem r33711 : OptReplay.Span certDb 33711 33712 :=
  OptReplay.advanceRup certDb 33711 [(1258,228), (33710,172), (33704,213), (17538,237), (8904,252), (8901,196), (5449,512)] (by decide +kernel)
private theorem r33712 : OptReplay.Span certDb 33712 33713 :=
  OptReplay.advanceRup certDb 33712 [(33538,127), (20410,7), (13946,512)] (by decide +kernel)
private theorem r33713 : OptReplay.Span certDb 33713 33714 :=
  OptReplay.advanceRup certDb 33713 [(33538,127), (33503,95), (6571,119), (7330,512)] (by decide +kernel)
private theorem r33714 : OptReplay.Span certDb 33714 33715 :=
  OptReplay.advanceRup certDb 33714 [(23772,343), (743,279), (24362,512)] (by decide +kernel)
private theorem r33715 : OptReplay.Span certDb 33715 33716 :=
  OptReplay.advanceRup certDb 33715 [(5778,167), (5776,215), (5777,191), (1240,164), (1252,212), (1246,188), (6117,512)] (by decide +kernel)
private theorem r33716 : OptReplay.Span certDb 33716 33717 :=
  OptReplay.advanceRup certDb 33716 [(763,255), (33715,223), (1255,220), (7425,214), (929,157), (5783,151), (1237,158), (1234,148), (5786,191), (6062,189), (1246,512)] (by decide +kernel)
private theorem r33717 : OptReplay.Span certDb 33717 33718 :=
  OptReplay.advanceRup certDb 33717 [(17535,183), (23535,135), (33716,205), (1249,206), (890,159), (858,175), (859,143), (7356,166), (5792,151), (5816,191), (7375,512)] (by decide +kernel)
private theorem r33718 : OptReplay.Span certDb 33718 33719 :=
  OptReplay.advanceRup certDb 33718 [(1252,212), (5975,157), (5974,165), (1237,158), (1240,166), (5820,151), (5819,135), (7357,512)] (by decide +kernel)
private theorem r33719 : OptReplay.Span certDb 33719 33720 :=
  OptReplay.advanceRup certDb 33719 [(19043,229), (19188,231), (1258,512)] (by decide +kernel)
private theorem r33720 : OptReplay.Span certDb 33720 33721 :=
  OptReplay.advanceRup certDb 33720 [(7425,222), (7357,150), (21799,512)] (by decide +kernel)
private theorem r33721 : OptReplay.Span certDb 33721 33722 :=
  OptReplay.advanceRup certDb 33721 [(856,199), (763,255), (33697,247), (17535,183), (1264,244), (23535,135), (33720,214), (5783,151), (5782,175), (1234,148), (1243,172), (5703,165), (17234,167), (1240,512)] (by decide +kernel)
private theorem r33722 : OptReplay.Span certDb 33722 33723 :=
  OptReplay.advanceRup certDb 33722 [(33719,237), (1261,238), (33721,231), (1258,228), (17245,173), (1243,174), (858,207), (862,191), (33706,223), (1249,204), (1246,188), (21804,151), (5980,149), (1234,512)] (by decide +kernel)
private theorem r33723 : OptReplay.Span certDb 33723 33724 :=
  OptReplay.advanceRup certDb 33723 [(33506,310), (3338,295), (3336,303), (33522,512)] (by decide +kernel)
private theorem r33724 : OptReplay.Span certDb 33724 33725 :=
  OptReplay.advanceRup certDb 33724 [(30111,7), (1131,103), (7273,512)] (by decide +kernel)
private theorem r33725 : OptReplay.Span certDb 33725 33726 :=
  OptReplay.advanceRup certDb 33725 [(1264,244), (827,229), (828,149), (777,253), (1234,150), (33566,206), (5949,191), (29589,221), (8889,172), (1255,222), (5653,181), (33178,512)] (by decide +kernel)
private theorem r33726 : OptReplay.Span certDb 33726 33727 :=
  OptReplay.advanceRup certDb 33726 [(1249,204), (33545,245), (870,141), (869,173), (8883,150), (1243,174), (33360,191), (22842,220), (8889,252), (5413,512)] (by decide +kernel)
private theorem r33727 : OptReplay.Span certDb 33727 33728 :=
  OptReplay.advanceRup certDb 33727 [(33725,246), (33726,206), (5589,151), (1234,148), (876,141), (828,245), (8883,512)] (by decide +kernel)
private theorem r33728 : OptReplay.Span certDb 33728 33729 :=
  OptReplay.advanceRup certDb 33728 [(1264,244), (33566,151), (33322,221), (1234,148), (33344,512)] (by decide +kernel)
private theorem r33729 : OptReplay.Span certDb 33729 33730 :=
  OptReplay.advanceRup certDb 33729 [(970,193), (846,217), (5711,201), (843,137), (5713,185), (7362,152), (7383,160), (8577,512)] (by decide +kernel)
private theorem r33730 : OptReplay.Span certDb 33730 33731 :=
  OptReplay.advanceRup certDb 33730 [(28492,265), (29419,329), (5245,281), (7462,512)] (by decide +kernel)
private theorem r33731 : OptReplay.Span certDb 33731 33732 :=
  OptReplay.advanceRup certDb 33731 [(1620,497), (196,481), (19060,392), (26698,512)] (by decide +kernel)
private theorem r33732 : OptReplay.Span certDb 33732 33733 :=
  OptReplay.advanceRup certDb 33732 [(938,193), (804,249), (937,201), (7408,448), (7442,504), (7415,456), (33731,385), (7346,128), (19274,441), (6078,185), (7404,512)] (by decide +kernel)
private theorem r33733 : OptReplay.Span certDb 33733 33734 :=
  OptReplay.advanceRup certDb 33733 [(890,159), (5589,151), (5580,223), (1234,148), (8883,140), (1255,220), (930,205), (32843,189), (33192,180), (32833,228), (33185,512)] (by decide +kernel)
private theorem r33734 : OptReplay.Span certDb 33734 33735 :=
  OptReplay.advanceRup certDb 33734 [(33729,233), (32828,161), (7435,360), (7381,288), (4092,512)] (by decide +kernel)
private theorem r33735 : OptReplay.Span certDb 33735 33736 :=
  OptReplay.advanceRup certDb 33735 [(8526,197), (1032,165), (7387,512)] (by decide +kernel)
private theorem r33736 : OptReplay.Span certDb 33736 33737 :=
  OptReplay.advanceRup certDb 33736 [(8530,165), (6167,197), (7387,512)] (by decide +kernel)
private theorem r33737 : OptReplay.Span certDb 33737 33738 :=
  OptReplay.advanceRup certDb 33737 [(778,253), (830,181), (5664,205), (5671,133), (8877,158), (6162,175), (6104,215), (8894,512)] (by decide +kernel)
private theorem r33738 : OptReplay.Span certDb 33738 33739 :=
  OptReplay.advanceRup certDb 33738 [(778,253), (33737,173), (1243,174), (8889,190), (6159,512)] (by decide +kernel)
private theorem r33739 : OptReplay.Span certDb 33739 33740 :=
  OptReplay.advanceRup certDb 33739 [(32792,149), (5444,253), (7365,140), (8877,132), (1027,512)] (by decide +kernel)
private theorem r33740 : OptReplay.Span certDb 33740 33741 :=
  OptReplay.advanceRup certDb 33740 [(1258,228), (5602,223), (33546,245), (5624,175), (5626,159), (1255,220), (1243,172), (32805,237), (33739,181), (33195,204), (33565,141), (5429,253), (7365,148), (8877,132), (8639,512)] (by decide +kernel)
private theorem r33741 : OptReplay.Span certDb 33741 33742 :=
  OptReplay.advanceRup certDb 33741 [(8889,252), (7396,212), (786,512)] (by decide +kernel)
private theorem r33742 : OptReplay.Span certDb 33742 33743 :=
  OptReplay.advanceRup certDb 33742 [(859,143), (858,175), (890,159), (889,183), (23535,135), (7356,166), (5792,151), (5816,191), (7375,512)] (by decide +kernel)
private theorem r33743 : OptReplay.Span certDb 33743 33744 :=
  OptReplay.advanceRup certDb 33743 [(814,151), (856,199), (816,183), (817,167), (7375,158), (7389,222), (5779,512)] (by decide +kernel)
private theorem r33744 : OptReplay.Span certDb 33744 33745 :=
  OptReplay.advanceRup certDb 33744 [(1255,222), (32912,512)] (by decide +kernel)
private theorem r33745 : OptReplay.Span certDb 33745 33746 :=
  OptReplay.advanceRup certDb 33745 [(7502,320), (7408,192), (29419,329), (939,201), (7416,512)] (by decide +kernel)
private theorem r33746 : OptReplay.Span certDb 33746 33747 :=
  OptReplay.advanceRup certDb 33746 [(22850,140), (33176,181), (982,157), (7374,512)] (by decide +kernel)
private theorem r33747 : OptReplay.Span certDb 33747 33748 :=
  OptReplay.advanceRup certDb 33747 [(33746,220), (5673,181), (929,157), (7374,512)] (by decide +kernel)
private theorem r33748 : OptReplay.Span certDb 33748 33749 :=
  OptReplay.advanceRup certDb 33748 [(1246,190), (33747,512)] (by decide +kernel)
private theorem r33749 : OptReplay.Span certDb 33749 33750 :=
  OptReplay.advanceRup certDb 33749 [(780,213), (5397,197), (8513,133), (7354,512)] (by decide +kernel)
private theorem r33750 : OptReplay.Span certDb 33750 33751 :=
  OptReplay.advanceRup certDb 33750 [(798,241), (804,217), (14081,512)] (by decide +kernel)
private theorem r33751 : OptReplay.Span certDb 33751 33752 :=
  OptReplay.advanceRup certDb 33751 [(7460,264), (28488,512)] (by decide +kernel)
private theorem r33752 : OptReplay.Span certDb 33752 33753 :=
  OptReplay.advanceRup certDb 33752 [(7502,320), (7408,192), (28468,257), (970,129), (7347,512)] (by decide +kernel)
private theorem r33753 : OptReplay.Span certDb 33753 33754 :=
  OptReplay.advanceRup certDb 33753 [(32896,220), (5656,512)] (by decide +kernel)
private theorem r33754 : OptReplay.Span certDb 33754 33755 :=
  OptReplay.advanceRup certDb 33754 [(779,221), (33749,141), (8882,512)] (by decide +kernel)
private theorem r33755 : OptReplay.Span certDb 33755 33756 :=
  OptReplay.advanceRup certDb 33755 [(834,221), (839,165), (982,157), (16480,196), (7355,132), (8570,512)] (by decide +kernel)
private theorem r33756 : OptReplay.Span certDb 33756 33757 :=
  OptReplay.advanceRup certDb 33756 [(1255,222), (30903,512)] (by decide +kernel)
private theorem r33757 : OptReplay.Span certDb 33757 33758 :=
  OptReplay.advanceRup certDb 33757 [(1249,206), (33569,239), (1261,236), (33756,220), (33334,191), (29589,512)] (by decide +kernel)
private theorem r33758 : OptReplay.Span certDb 33758 33759 :=
  OptReplay.advanceRup certDb 33758 [(1249,206), (33757,151), (1234,148), (828,237), (836,213), (838,181), (1261,238), (7396,172), (858,175), (5700,189), (5410,253), (8894,214), (5342,255), (5808,191), (16477,512)] (by decide +kernel)
private theorem r33759 : OptReplay.Span certDb 33759 33760 :=
  OptReplay.advanceRup certDb 33759 [(1249,206), (814,239), (5589,231), (5602,223), (33195,180), (5621,199), (1261,236), (1255,220), (6066,197), (5841,229), (16483,512)] (by decide +kernel)
private theorem r33760 : OptReplay.Span certDb 33760 33761 :=
  OptReplay.advanceRup certDb 33760 [(1249,206), (5859,165), (5879,181), (1240,166), (5623,175), (5611,215), (8894,512)] (by decide +kernel)
private theorem r33761 : OptReplay.Span certDb 33761 33762 :=
  OptReplay.advanceRup certDb 33761 [(1249,206), (33758,245), (1264,246), (17277,172), (33759,151), (1234,148), (33132,220), (33760,237), (1261,238), (32833,228), (33742,231), (5572,159), (33194,180), (32898,512)] (by decide +kernel)
private theorem r33762 : OptReplay.Span certDb 33762 33763 :=
  OptReplay.advanceRup certDb 33762 [(1261,236), (30690,512)] (by decide +kernel)
private theorem r33763 : OptReplay.Span certDb 33763 33764 :=
  OptReplay.advanceRup certDb 33763 [(5800,223), (858,175), (1255,220), (1243,172), (5674,512)] (by decide +kernel)
private theorem r33764 : OptReplay.Span certDb 33764 33765 :=
  OptReplay.advanceRup certDb 33764 [(5796,215), (5806,167), (1240,164), (5646,237), (5684,213), (5693,197), (5695,173), (837,181), (8901,230), (16476,182), (5788,512)] (by decide +kernel)
private theorem r33765 : OptReplay.Span certDb 33765 33766 :=
  OptReplay.advanceRup certDb 33765 [(33763,207), (33764,223), (1255,220), (21804,175), (5674,173), (1243,512)] (by decide +kernel)
private theorem r33766 : OptReplay.Span certDb 33766 33767 :=
  OptReplay.advanceRup certDb 33766 [(33762,238), (33765,151), (1234,148), (5694,197), (5675,221), (5696,173), (828,237), (1255,222), (1243,174), (5805,159), (858,207), (862,191), (7375,182), (8901,230), (5787,512)] (by decide +kernel)
private theorem r33767 : OptReplay.Span certDb 33767 33768 :=
  OptReplay.advanceRup certDb 33767 [(33761,204), (33766,245), (1264,246), (17277,172), (869,237), (1261,238), (33523,206), (5571,167), (30706,223), (1240,164), (1255,220), (6065,512)] (by decide +kernel)
private theorem r33768 : OptReplay.Span certDb 33768 33769 :=
  OptReplay.advanceRup certDb 33768 [(18295,279), (4525,327), (13944,512)] (by decide +kernel)
private theorem r33769 : OptReplay.Span certDb 33769 33770 :=
  OptReplay.advanceRup certDb 33769 [(1249,206), (858,175), (5800,223), (5820,159), (5809,215), (1255,220), (1237,156), (8894,180), (5682,512)] (by decide +kernel)
private theorem r33770 : OptReplay.Span certDb 33770 33771 :=
  OptReplay.advanceRup certDb 33770 [(1261,236), (1249,206), (5589,231), (5602,223), (5626,159), (5621,199), (1255,220), (1237,156), (5832,229), (5856,197), (16483,512)] (by decide +kernel)
private theorem r33771 : OptReplay.Span certDb 33771 33772 :=
  OptReplay.advanceRup certDb 33771 [(876,141), (1237,158), (7366,220), (5625,167), (5859,165), (1240,512)] (by decide +kernel)
private theorem r33772 : OptReplay.Span certDb 33772 33773 :=
  OptReplay.advanceRup certDb 33772 [(5636,221), (828,149), (5647,157), (5646,165), (1255,222), (1234,150), (1237,158), (1240,166), (6049,512)] (by decide +kernel)
private theorem r33773 : OptReplay.Span certDb 33773 33774 :=
  OptReplay.advanceRup certDb 33773 [(5800,223), (5820,159), (1255,220), (1237,156), (929,512)] (by decide +kernel)
private theorem r33774 : OptReplay.Span certDb 33774 33775 :=
  OptReplay.advanceRup certDb 33774 [(1261,238), (5793,231), (5807,223), (8901,196), (1255,220), (928,512)] (by decide +kernel)
private theorem r33775 : OptReplay.Span certDb 33775 33776 :=
  OptReplay.advanceRup certDb 33775 [(33772,237), (1261,238), (865,143), (33773,207), (33774,159), (1237,156), (7368,222), (899,229), (5400,253), (33596,189), (17273,173), (7397,512)] (by decide +kernel)
private theorem r33776 : OptReplay.Span certDb 33776 33777 :=
  OptReplay.advanceRup certDb 33776 [(33772,237), (33775,151), (1234,148), (5698,157), (5694,197), (5675,221), (1237,158), (29578,223), (1255,512)] (by decide +kernel)
private theorem r33777 : OptReplay.Span certDb 33777 33778 :=
  OptReplay.advanceRup certDb 33777 [(5610,223), (5634,167), (1255,220), (1240,164), (5853,512)] (by decide +kernel)
private theorem r33778 : OptReplay.Span certDb 33778 33779 :=
  OptReplay.advanceRup certDb 33778 [(1261,238), (5572,207), (5565,223), (32980,196), (1255,220), (928,512)] (by decide +kernel)
private theorem r33779 : OptReplay.Span certDb 33779 33780 :=
  OptReplay.advanceRup certDb 33779 [(1261,238), (33778,159), (1237,156), (929,221), (6171,197), (1255,222), (32980,206), (5562,512)] (by decide +kernel)
private theorem r33780 : OptReplay.Span certDb 33780 33781 :=
  OptReplay.advanceRup certDb 33780 [(663,335), (32535,366), (32140,512)] (by decide +kernel)
private theorem r33781 : OptReplay.Span certDb 33781 33782 :=
  OptReplay.advanceRup certDb 33781 [(1252,212), (8894,180), (835,512)] (by decide +kernel)
private theorem r33782 : OptReplay.Span certDb 33782 33783 :=
  OptReplay.advanceRup certDb 33782 [(8904,252), (791,173), (5404,181), (7396,512)] (by decide +kernel)
private theorem r33783 : OptReplay.Span certDb 33783 33784 :=
  OptReplay.advanceRup certDb 33783 [(777,253), (5641,213), (32964,512)] (by decide +kernel)
private theorem r33784 : OptReplay.Span certDb 33784 33785 :=
  OptReplay.advanceRup certDb 33784 [(5799,167), (915,215), (1240,164), (1252,212), (5684,512)] (by decide +kernel)
private theorem r33785 : OptReplay.Span certDb 33785 33786 :=
  OptReplay.advanceRup certDb 33785 [(30409,199), (5929,231), (7414,512)] (by decide +kernel)
private theorem r33786 : OptReplay.Span certDb 33786 33787 :=
  OptReplay.advanceRup certDb 33786 [(1261,236), (777,253), (5641,213), (5646,165), (1252,214), (1240,166), (33785,223), (8904,246), (33477,191), (5619,175), (762,255), (7399,512)] (by decide +kernel)
private theorem r33787 : OptReplay.Span certDb 33787 33788 :=
  OptReplay.advanceRup certDb 33787 [(28468,321), (994,193), (1014,169), (7391,296), (32516,329), (7416,200), (5913,233), (6012,225), (7431,352), (16718,360), (4445,512)] (by decide +kernel)
private theorem r33788 : OptReplay.Span certDb 33788 33789 :=
  OptReplay.advanceRup certDb 33788 [(1261,236), (8883,140), (870,512)] (by decide +kernel)
private theorem r33789 : OptReplay.Span certDb 33789 33790 :=
  OptReplay.advanceRup certDb 33789 [(32980,196), (32978,253), (957,213), (7424,512)] (by decide +kernel)
private theorem r33790 : OptReplay.Span certDb 33790 33791 :=
  OptReplay.advanceRup certDb 33790 [(1249,206), (858,175), (5703,149), (837,181), (1234,150), (8894,214), (5809,512)] (by decide +kernel)
private theorem r33791 : OptReplay.Span certDb 33791 33792 :=
  OptReplay.advanceRup certDb 33791 [(1249,206), (858,175), (33742,231), (7425,254), (8894,180), (5347,159), (5407,253), (1237,156), (8877,132), (8576,512)] (by decide +kernel)
private theorem r33792 : OptReplay.Span certDb 33792 33793 :=
  OptReplay.advanceRup certDb 33792 [(1249,206), (1261,238), (33516,247), (858,175), (1243,172), (17259,229), (7413,196), (33790,165), (1240,166), (5799,223), (5816,191), (33791,214), (5342,255), (5809,151), (1234,148), (5700,189), (5410,253), (16477,512)] (by decide +kernel)
private theorem r33793 : OptReplay.Span certDb 33793 33794 :=
  OptReplay.advanceRup certDb 33793 [(33195,247), (1249,206), (7425,254), (8894,174), (5360,231), (6162,159), (8877,512)] (by decide +kernel)
private theorem r33794 : OptReplay.Span certDb 33794 33795 :=
  OptReplay.advanceRup certDb 33794 [(1249,206), (33793,214), (5940,231), (6104,159), (8877,512)] (by decide +kernel)
private theorem r33795 : OptReplay.Span certDb 33795 33796 :=
  OptReplay.advanceRup certDb 33795 [(829,141), (7366,156), (5652,189), (5654,181), (777,253), (30903,223), (33794,132), (5705,165), (1240,166), (7387,196), (17517,172), (8562,512)] (by decide +kernel)
private theorem r33796 : OptReplay.Span certDb 33796 33797 :=
  OptReplay.advanceRup certDb 33796 [(1249,206), (33792,236), (828,149), (829,141), (1234,150), (29591,221), (7366,156), (5654,181), (33795,238), (858,175), (5809,215), (8894,512)] (by decide +kernel)
private theorem r33797 : OptReplay.Span certDb 33797 33798 :=
  OptReplay.advanceRup certDb 33797 [(1261,236), (1249,206), (1240,166), (7386,180), (31951,172), (5620,199), (817,231), (5874,197), (16483,512)] (by decide +kernel)
private theorem r33798 : OptReplay.Span certDb 33798 33799 :=
  OptReplay.advanceRup certDb 33798 [(1249,206), (918,159), (5602,151), (5601,175), (1237,156), (1234,148), (8894,180), (1019,512)] (by decide +kernel)
private theorem r33799 : OptReplay.Span certDb 33799 33800 :=
  OptReplay.advanceRup certDb 33799 [(1237,158), (33771,149), (5626,151), (1234,512)] (by decide +kernel)
private theorem r33800 : OptReplay.Span certDb 33800 33801 :=
  OptReplay.advanceRup certDb 33800 [(1261,236), (1249,206), (33195,180), (5621,199), (5589,231), (5875,197), (16483,512)] (by decide +kernel)
private theorem r33801 : OptReplay.Span certDb 33801 33802 :=
  OptReplay.advanceRup certDb 33801 [(1249,206), (33796,245), (1264,246), (33516,239), (1261,236), (19043,229), (33797,164), (33799,156), (33800,151), (1234,148), (5881,173), (5880,181), (5428,253), (1038,133), (1243,174), (8889,190), (33192,231), (8877,158), (6158,512)] (by decide +kernel)
private theorem r33802 : OptReplay.Span certDb 33802 33803 :=
  OptReplay.advanceRup certDb 33802 [(33742,231), (858,175), (1243,172), (5674,221), (5695,165), (5399,253), (5696,149), (1234,150), (5820,159), (1237,156), (8877,132), (6172,189), (8571,197), (7387,512)] (by decide +kernel)
private theorem r33803 : OptReplay.Span certDb 33803 33804 :=
  OptReplay.advanceRup certDb 33803 [(865,143), (863,191), (5806,223), (5792,231), (5826,175), (7368,158), (8901,196), (1243,172), (5351,255), (5397,253), (6164,189), (16477,512)] (by decide +kernel)
private theorem r33804 : OptReplay.Span certDb 33804 33805 :=
  OptReplay.advanceRup certDb 33804 [(5698,157), (5694,197), (1237,158), (31055,512)] (by decide +kernel)
private theorem r33805 : OptReplay.Span certDb 33805 33806 :=
  OptReplay.advanceRup certDb 33805 [(33762,238), (33804,149), (1234,150), (861,199), (863,191), (33764,223), (33803,167), (7389,512)] (by decide +kernel)
private theorem r33806 : OptReplay.Span certDb 33806 33807 :=
  OptReplay.advanceRup certDb 33806 [(33801,204), (33762,238), (33802,207), (33805,236), (5636,221), (869,173), (828,149), (30901,223), (1243,174), (1234,150), (21804,512)] (by decide +kernel)
private theorem r33807 : OptReplay.Span certDb 33807 33808 :=
  OptReplay.advanceRup certDb 33807 [(33515,239), (1261,236), (869,173), (1243,174), (31951,167), (5624,151), (1240,164), (1234,148), (5871,181), (5873,157), (8886,190), (1237,158), (6158,512)] (by decide +kernel)
private theorem r33808 : OptReplay.Span certDb 33808 33809 :=
  OptReplay.advanceRup certDb 33808 [(869,173), (822,215), (33360,191), (824,183), (17617,157), (16476,212), (7374,148), (33640,512)] (by decide +kernel)
private theorem r33809 : OptReplay.Span certDb 33809 33810 :=
  OptReplay.advanceRup certDb 33809 [(33807,207), (1261,236), (19043,229), (869,173), (1243,174), (31951,167), (1240,164), (5869,189), (5871,181), (33808,151), (1234,148), (5873,157), (5862,213), (1237,158), (8886,190), (1000,183), (6112,215), (16476,512)] (by decide +kernel)
private theorem r33810 : OptReplay.Span certDb 33810 33811 :=
  OptReplay.advanceRup certDb 33810 [(6167,181), (6171,157), (8886,512)] (by decide +kernel)
private theorem r33811 : OptReplay.Span certDb 33811 33812 :=
  OptReplay.advanceRup certDb 33811 [(33801,204), (33806,245), (1264,246), (33807,207), (33809,238), (814,151), (33357,191), (1234,148), (33810,197), (32980,236), (5872,181), (5873,157), (8886,512)] (by decide +kernel)
private theorem r33812 : OptReplay.Span certDb 33812 33813 :=
  OptReplay.advanceRup certDb 33812 [(829,141), (5652,157), (7366,512)] (by decide +kernel)
private theorem r33813 : OptReplay.Span certDb 33813 33814 :=
  OptReplay.advanceRup certDb 33813 [(1249,206), (858,175), (5809,215), (5820,159), (8894,180), (1237,156), (1006,512)] (by decide +kernel)
private theorem r33814 : OptReplay.Span certDb 33814 33815 :=
  OptReplay.advanceRup certDb 33814 [(1237,158), (33273,512)] (by decide +kernel)
private theorem r33815 : OptReplay.Span certDb 33815 33816 :=
  OptReplay.advanceRup certDb 33815 [(5959,231), (6194,199), (7414,512)] (by decide +kernel)
private theorem r33816 : OptReplay.Span certDb 33816 33817 :=
  OptReplay.advanceRup certDb 33816 [(1261,236), (5647,157), (5645,181), (5646,165), (1237,158), (1240,166), (33815,151), (8886,190), (987,199), (5955,231), (7414,512)] (by decide +kernel)
private theorem r33817 : OptReplay.Span certDb 33817 33818 :=
  OptReplay.advanceRup certDb 33817 [(29419,329), (578,353), (33730,313), (7416,200), (7431,224), (7405,184), (5997,512)] (by decide +kernel)
private theorem r33818 : OptReplay.Span certDb 33818 33819 :=
  OptReplay.advanceRup certDb 33818 [(31777,409), (24034,512)] (by decide +kernel)
private theorem r33819 : OptReplay.Span certDb 33819 33820 :=
  OptReplay.advanceRup certDb 33819 [(937,209), (941,137), (7419,464), (7359,392), (2421,489), (2628,481), (7566,512)] (by decide +kernel)
private theorem r33820 : OptReplay.Span certDb 33820 33821 :=
  OptReplay.advanceRup certDb 33820 [(777,253), (829,141), (33812,189), (32964,212), (7366,156), (1246,190), (5642,197), (33478,165), (7387,512)] (by decide +kernel)
private theorem r33821 : OptReplay.Span certDb 33821 33822 :=
  OptReplay.advanceRup certDb 33821 [(957,213), (5397,253), (32964,512)] (by decide +kernel)
private theorem r33822 : OptReplay.Span certDb 33822 33823 :=
  OptReplay.advanceRup certDb 33822 [(957,213), (5397,253), (8904,512)] (by decide +kernel)
private theorem r33823 : OptReplay.Span certDb 33823 33824 :=
  OptReplay.advanceRup certDb 33823 [(33789,236), (868,197), (33359,188), (5861,213), (782,253), (7424,512)] (by decide +kernel)
private theorem r33824 : OptReplay.Span certDb 33824 33825 :=
  OptReplay.advanceRup certDb 33824 [(1249,206), (1261,238), (5566,215), (1252,212), (33012,512)] (by decide +kernel)
private theorem r33825 : OptReplay.Span certDb 33825 33826 :=
  OptReplay.advanceRup certDb 33825 [(1264,246), (1249,206), (915,215), (918,159), (819,167), (5602,151), (5601,175), (1252,212), (1237,156), (1240,164), (8883,140), (8894,180), (33085,512)] (by decide +kernel)
private theorem r33826 : OptReplay.Span certDb 33826 33827 :=
  OptReplay.advanceRup certDb 33826 [(33824,236), (1249,206), (1240,166), (19063,229), (5620,199), (817,231), (5625,159), (16483,196), (7386,180), (1237,156), (5876,512)] (by decide +kernel)
private theorem r33827 : OptReplay.Span certDb 33827 33828 :=
  OptReplay.advanceRup certDb 33827 [(1252,212), (1264,246), (1237,158), (33771,149), (33184,140), (5326,255), (33676,253), (935,221), (16486,512)] (by decide +kernel)
private theorem r33828 : OptReplay.Span certDb 33828 33829 :=
  OptReplay.advanceRup certDb 33828 [(1252,212), (1264,246), (1249,206), (936,221), (33085,181), (8518,253), (16486,254), (8894,174), (5325,512)] (by decide +kernel)
private theorem r33829 : OptReplay.Span certDb 33829 33830 :=
  OptReplay.advanceRup certDb 33829 [(33800,228), (33195,180), (902,512)] (by decide +kernel)
private theorem r33830 : OptReplay.Span certDb 33830 33831 :=
  OptReplay.advanceRup certDb 33830 [(1249,206), (33827,156), (33828,512)] (by decide +kernel)
private theorem r33831 : OptReplay.Span certDb 33831 33832 :=
  OptReplay.advanceRup certDb 33831 [(1264,246), (33824,236), (1249,206), (33825,223), (33826,164), (33829,151), (8883,140), (5846,229), (1032,133), (33830,214), (948,199), (5585,231), (5612,159), (16483,196), (8877,252), (1237,156), (5424,512)] (by decide +kernel)
private theorem r33832 : OptReplay.Span certDb 33832 33833 :=
  OptReplay.advanceRup certDb 33832 [(1261,236), (33816,206), (33783,512)] (by decide +kernel)
private theorem r33833 : OptReplay.Span certDb 33833 33834 :=
  OptReplay.advanceRup certDb 33833 [(1252,212), (33023,512)] (by decide +kernel)
private theorem r33834 : OptReplay.Span certDb 33834 33835 :=
  OptReplay.advanceRup certDb 33834 [(33784,223), (33821,197), (1240,166), (7387,188), (5816,191), (33282,181), (33513,213), (8886,156), (32964,252), (5400,512)] (by decide +kernel)
private theorem r33835 : OptReplay.Span certDb 33835 33836 :=
  OptReplay.advanceRup certDb 33835 [(5626,159), (5589,231), (8877,512)] (by decide +kernel)
private theorem r33836 : OptReplay.Span certDb 33836 33837 :=
  OptReplay.advanceRup certDb 33836 [(1264,246), (759,255), (5566,215), (5572,159), (5562,223), (1252,212), (1237,156), (926,221), (5456,253), (16486,512)] (by decide +kernel)
private theorem r33837 : OptReplay.Span certDb 33837 33838 :=
  OptReplay.advanceRup certDb 33837 [(1264,246), (33836,207), (33357,191), (33743,231), (759,255), (814,151), (1252,212), (926,221), (958,181), (957,197), (8886,156), (32980,236), (5456,253), (5863,133), (16486,222), (8877,158), (5565,512)] (by decide +kernel)
private theorem r33838 : OptReplay.Span certDb 33838 33839 :=
  OptReplay.advanceRup certDb 33838 [(632,343), (3336,383), (7515,512)] (by decide +kernel)
private theorem r33839 : OptReplay.Span certDb 33839 33840 :=
  OptReplay.advanceRup certDb 33839 [(33724,71), (33551,512)] (by decide +kernel)
private theorem r33840 : OptReplay.Span certDb 33840 33841 :=
  OptReplay.advanceRup certDb 33840 [(1264,246), (1237,158), (33827,165), (5625,167), (1240,512)] (by decide +kernel)
private theorem r33841 : OptReplay.Span certDb 33841 33842 :=
  OptReplay.advanceRup certDb 33841 [(1264,246), (33266,189), (1246,190), (33074,212), (5419,253), (963,149), (6055,221), (16486,254), (33086,150), (5331,512)] (by decide +kernel)
private theorem r33842 : OptReplay.Span certDb 33842 33843 :=
  OptReplay.advanceRup certDb 33842 [(1264,246), (1249,206), (33825,223), (33840,156), (33266,189), (1246,190), (33841,181), (33195,151), (8883,140), (33269,148), (876,512)] (by decide +kernel)
private theorem r33843 : OptReplay.Span certDb 33843 33844 :=
  OptReplay.advanceRup certDb 33843 [(33825,223), (1264,246), (1249,206), (33842,158), (33184,140), (5625,167), (33830,165), (1240,512)] (by decide +kernel)
private theorem r33844 : OptReplay.Span certDb 33844 33845 :=
  OptReplay.advanceRup certDb 33844 [(1264,246), (1249,206), (33074,212), (33843,214), (950,175), (822,151), (5611,167), (5612,159), (762,255), (7399,190), (8883,140), (1240,164), (1237,156), (876,149), (33085,181), (33269,512)] (by decide +kernel)
private theorem r33845 : OptReplay.Span certDb 33845 33846 :=
  OptReplay.advanceRup certDb 33845 [(1249,206), (33074,212), (1264,246), (33824,236), (33844,238), (759,255), (33194,180), (5566,215), (5562,223), (5419,253), (33840,156), (16486,220), (6055,512)] (by decide +kernel)
private theorem r33846 : OptReplay.Span certDb 33846 33847 :=
  OptReplay.advanceRup certDb 33846 [(33730,257), (692,273), (7347,128), (7370,144), (21599,512)] (by decide +kernel)
private theorem r33847 : OptReplay.Span certDb 33847 33848 :=
  OptReplay.advanceRup certDb 33847 [(33513,213), (982,157), (930,221), (8886,180), (7424,252), (5468,512)] (by decide +kernel)
private theorem r33848 : OptReplay.Span certDb 33848 33849 :=
  OptReplay.advanceRup certDb 33848 [(1261,236), (33786,206), (33783,512)] (by decide +kernel)
private theorem r33849 : OptReplay.Span certDb 33849 33850 :=
  OptReplay.advanceRup certDb 33849 [(31043,505), (248,409), (25629,481), (7528,512)] (by decide +kernel)
private theorem r33850 : OptReplay.Span certDb 33850 33851 :=
  OptReplay.advanceRup certDb 33850 [(5684,213), (5405,253), (8904,512)] (by decide +kernel)
private theorem r33851 : OptReplay.Span certDb 33851 33852 :=
  OptReplay.advanceRup certDb 33851 [(5692,181), (6165,157), (8886,150), (1237,158), (5820,512)] (by decide +kernel)
private theorem r33852 : OptReplay.Span certDb 33852 33853 :=
  OptReplay.advanceRup certDb 33852 [(24790,265), (909,225), (7431,352), (4098,369), (7439,240), (33426,329), (5761,201), (7416,512)] (by decide +kernel)
private theorem r33853 : OptReplay.Span certDb 33853 33854 :=
  OptReplay.advanceRup certDb 33853 [(996,129), (33852,257), (7347,512)] (by decide +kernel)
private theorem r33854 : OptReplay.Span certDb 33854 33855 :=
  OptReplay.advanceRup certDb 33854 [(858,239), (950,215), (1261,236), (1252,212), (5642,512)] (by decide +kernel)
private theorem r33855 : OptReplay.Span certDb 33855 33856 :=
  OptReplay.advanceRup certDb 33855 [(778,229), (777,237), (7413,512)] (by decide +kernel)
private theorem r33856 : OptReplay.Span certDb 33856 33857 :=
  OptReplay.advanceRup certDb 33856 [(25670,342), (4954,512)] (by decide +kernel)
private theorem r33857 : OptReplay.Span certDb 33857 33858 :=
  OptReplay.advanceRup certDb 33857 [(1042,137), (5772,241), (5922,233), (7361,512)] (by decide +kernel)
private theorem r33858 : OptReplay.Span certDb 33858 33859 :=
  OptReplay.advanceRup certDb 33858 [(827,229), (1258,230), (33727,238), (33742,512)] (by decide +kernel)
private theorem r33859 : OptReplay.Span certDb 33859 33860 :=
  OptReplay.advanceRup certDb 33859 [(1249,206), (7425,254), (8894,174), (5384,199), (775,135), (7357,512)] (by decide +kernel)
private theorem r33860 : OptReplay.Span certDb 33860 33861 :=
  OptReplay.advanceRup certDb 33860 [(33728,206), (33548,221), (1255,222), (33176,181), (33319,191), (918,159), (33178,228), (899,157), (5665,149), (7374,188), (1234,150), (32872,512)] (by decide +kernel)
private theorem r33861 : OptReplay.Span certDb 33861 33862 :=
  OptReplay.advanceRup certDb 33861 [(33547,207), (33542,512)] (by decide +kernel)
private theorem r33862 : OptReplay.Span certDb 33862 33863 :=
  OptReplay.advanceRup certDb 33862 [(33860,246), (33561,151), (1234,148), (33861,512)] (by decide +kernel)
private theorem r33863 : OptReplay.Span certDb 33863 33864 :=
  OptReplay.advanceRup certDb 33863 [(918,159), (5600,183), (5602,151), (7375,512)] (by decide +kernel)
private theorem r33864 : OptReplay.Span certDb 33864 33865 :=
  OptReplay.advanceRup certDb 33864 [(33740,230), (5589,512)] (by decide +kernel)
private theorem r33865 : OptReplay.Span certDb 33865 33866 :=
  OptReplay.advanceRup certDb 33865 [(33155,189), (33185,512)] (by decide +kernel)
private theorem r33866 : OptReplay.Span certDb 33866 33867 :=
  OptReplay.advanceRup certDb 33866 [(1264,246), (33565,141), (33864,151), (8883,238), (33184,159), (1234,148), (5562,223), (33742,231), (858,175), (1255,220), (1258,228), (1243,172), (5429,253), (8639,133), (8877,512)] (by decide +kernel)
private theorem r33867 : OptReplay.Span certDb 33867 33868 :=
  OptReplay.advanceRup certDb 33867 [(816,183), (5583,159), (7375,512)] (by decide +kernel)
private theorem r33868 : OptReplay.Span certDb 33868 33869 :=
  OptReplay.advanceRup certDb 33868 [(1264,244), (32410,237), (5674,173), (930,141), (1243,174), (33373,512)] (by decide +kernel)
private theorem r33869 : OptReplay.Span certDb 33869 33870 :=
  OptReplay.advanceRup certDb 33869 [(23508,493), (23572,476), (17098,512)] (by decide +kernel)
private theorem r33870 : OptReplay.Span certDb 33870 33871 :=
  OptReplay.advanceRup certDb 33870 [(28426,491), (27415,467), (25311,499), (234,475), (25320,411), (21326,459), (7541,512)] (by decide +kernel)
private theorem r33871 : OptReplay.Span certDb 33871 33872 :=
  OptReplay.advanceRup certDb 33871 [(1239,418), (28426,491), (1257,484), (7297,114), (23508,493), (33869,437), (1260,106), (18415,498), (6826,19), (28367,412), (2055,403), (1233,404), (2923,512)] (by decide +kernel)
private theorem r33872 : OptReplay.Span certDb 33872 33873 :=
  OptReplay.advanceRup certDb 33872 [(28426,491), (33870,443), (8888,512)] (by decide +kernel)
private theorem r33873 : OptReplay.Span certDb 33873 33874 :=
  OptReplay.advanceRup certDb 33873 [(7297,114), (1239,418), (22672,501), (7306,74), (27415,467), (1251,468), (33871,429), (33872,508), (16942,507), (27,477), (21382,410), (1254,474), (2808,512)] (by decide +kernel)
private theorem r33874 : OptReplay.Span certDb 33874 33875 :=
  OptReplay.advanceRup certDb 33874 [(89,501), (2268,493), (17124,469), (1470,509), (31661,512)] (by decide +kernel)
private theorem r33875 : OptReplay.Span certDb 33875 33876 :=
  OptReplay.advanceRup certDb 33875 [(1251,466), (31642,491), (21322,459), (28550,512)] (by decide +kernel)
private theorem r33876 : OptReplay.Span certDb 33876 33877 :=
  OptReplay.advanceRup certDb 33876 [(2590,475), (2604,403), (24838,512)] (by decide +kernel)
private theorem r33877 : OptReplay.Span certDb 33877 33878 :=
  OptReplay.advanceRup certDb 33877 [(28486,451), (260,461), (33876,467), (21385,458), (21381,402), (2593,475), (148,491), (2622,411), (1254,476), (17775,485), (24511,404), (28558,512)] (by decide +kernel)
private theorem r33878 : OptReplay.Span certDb 33878 33879 :=
  OptReplay.advanceRup certDb 33878 [(19571,493), (26175,444), (17124,429), (32745,512)] (by decide +kernel)
private theorem r33879 : OptReplay.Span certDb 33879 33880 :=
  OptReplay.advanceRup certDb 33879 [(25132,445), (7548,436), (2918,389), (24320,512)] (by decide +kernel)
private theorem r33880 : OptReplay.Span certDb 33880 33881 :=
  OptReplay.advanceRup certDb 33880 [(2918,389), (184,485), (7534,512)] (by decide +kernel)
private theorem r33881 : OptReplay.Span certDb 33881 33882 :=
  OptReplay.advanceRup certDb 33881 [(2923,429), (2778,477), (366,397), (23392,512)] (by decide +kernel)
private theorem r33882 : OptReplay.Span certDb 33882 33883 :=
  OptReplay.advanceRup certDb 33882 [(33881,405), (28486,451), (27415,467), (21381,402), (24511,429), (24535,492), (22433,485), (28560,437), (18155,411), (24614,443), (32785,491), (8888,512)] (by decide +kernel)
private theorem r33883 : OptReplay.Span certDb 33883 33884 :=
  OptReplay.advanceRup certDb 33883 [(350,397), (33874,485), (27822,499), (8893,512)] (by decide +kernel)
private theorem r33884 : OptReplay.Span certDb 33884 33885 :=
  OptReplay.advanceRup certDb 33884 [(1483,429), (27,469), (1242,426), (1251,466), (27415,512)] (by decide +kernel)
private theorem r33885 : OptReplay.Span certDb 33885 33886 :=
  OptReplay.advanceRup certDb 33885 [(1497,437), (1518,445), (1530,413), (1502,405), (7548,512)] (by decide +kernel)
private theorem r33886 : OptReplay.Span certDb 33886 33887 :=
  OptReplay.advanceRup certDb 33886 [(31446,507), (22749,451), (32586,411), (21382,482), (1239,418), (102,499), (22672,501), (2351,491), (2624,403), (21381,466), (21383,442), (27415,427), (2590,475), (21328,461), (1242,428), (1254,476), (8903,468), (23508,493), (24511,404), (17775,485), (7568,452), (261,512)] (by decide +kernel)
private theorem r33887 : OptReplay.Span certDb 33887 33888 :=
  OptReplay.advanceRup certDb 33887 [(31446,507), (22749,451), (32586,411), (21382,482), (22672,501), (2351,491), (2624,403), (31661,468), (21381,466), (27415,427), (2590,475), (17758,512)] (by decide +kernel)
private theorem r33888 : OptReplay.Span certDb 33888 33889 :=
  OptReplay.advanceRup certDb 33888 [(31661,500), (27306,491), (21322,459), (26877,512)] (by decide +kernel)
private theorem r33889 : OptReplay.Span certDb 33889 33890 :=
  OptReplay.advanceRup certDb 33889 [(31446,507), (22749,451), (32586,411), (21382,482), (2624,403), (21381,466), (21383,442), (27415,427), (2590,475), (1242,428), (1254,476), (28343,412), (29,512)] (by decide +kernel)
private theorem r33890 : OptReplay.Span certDb 33890 33891 :=
  OptReplay.advanceRup certDb 33890 [(321,437), (224,413), (26064,512)] (by decide +kernel)
private theorem r33891 : OptReplay.Span certDb 33891 33892 :=
  OptReplay.advanceRup certDb 33891 [(1242,428), (27317,451), (1251,466), (31974,403), (21868,507), (26011,493), (16475,512)] (by decide +kernel)
private theorem r33892 : OptReplay.Span certDb 33892 33893 :=
  OptReplay.advanceRup certDb 33892 [(7297,114), (1239,418), (22672,501), (7306,74), (33886,395), (1242,428), (21566,443), (17747,476), (24511,404), (33890,445), (33891,468), (26174,412), (2923,512)] (by decide +kernel)
private theorem r33893 : OptReplay.Span certDb 33893 33894 :=
  OptReplay.advanceRup certDb 33893 [(7297,114), (7306,74), (1239,418), (33886,395), (33892,426), (28426,491), (21602,468), (33872,428), (1260,492), (23508,512)] (by decide +kernel)
private theorem r33894 : OptReplay.Span certDb 33894 33895 :=
  OptReplay.advanceRup certDb 33894 [(1242,426), (33887,395), (31996,442), (33870,512)] (by decide +kernel)
private theorem r33895 : OptReplay.Span certDb 33895 33896 :=
  OptReplay.advanceRup certDb 33895 [(28597,507), (1242,426), (1257,484), (21384,498), (21382,410), (18269,443), (18155,403), (1233,404), (19511,512)] (by decide +kernel)
private theorem r33896 : OptReplay.Span certDb 33896 33897 :=
  OptReplay.advanceRup certDb 33896 [(1242,426), (26002,397), (21669,501), (23392,476), (33882,512)] (by decide +kernel)
private theorem r33897 : OptReplay.Span certDb 33897 33898 :=
  OptReplay.advanceRup certDb 33897 [(7268,2), (1199,19), (7306,74), (6447,123), (7177,27), (7297,114), (6594,107), (33893,420), (17748,429), (1242,426), (26222,468), (27415,467), (33894,419), (33895,482), (28486,451), (21381,402), (18155,411), (1236,412), (32785,491), (8888,442), (33896,498), (2008,512)] (by decide +kernel)
private theorem r33898 : OptReplay.Span certDb 33898 33899 :=
  OptReplay.advanceRup certDb 33898 [(7297,114), (1239,418), (33889,395), (22672,501), (1257,484), (33873,427), (25,413), (1242,428), (26064,436), (1468,512)] (by decide +kernel)
private theorem r33899 : OptReplay.Span certDb 33899 33900 :=
  OptReplay.advanceRup certDb 33899 [(7297,114), (24,493), (21566,443), (17747,476), (1260,490), (17749,402), (2350,512)] (by decide +kernel)
private theorem r33900 : OptReplay.Span certDb 33900 33901 :=
  OptReplay.advanceRup certDb 33900 [(33897,508), (16942,507), (7268,2), (1199,19), (7306,74), (7177,27), (7287,58), (6447,123), (7297,114), (6594,107), (1239,418), (33898,482), (24205,459), (33899,429), (1242,426), (21629,477), (28426,491), (2620,411), (8880,396), (1260,492), (1236,412), (1447,512)] (by decide +kernel)
private theorem r33901 : OptReplay.Span certDb 33901 33902 :=
  OptReplay.advanceRup certDb 33901 [(8885,442), (26063,499), (26607,475), (8903,512)] (by decide +kernel)
private theorem r33902 : OptReplay.Span certDb 33902 33903 :=
  OptReplay.advanceRup certDb 33902 [(1257,484), (1251,466), (31974,403), (26185,437), (28552,490), (33901,412), (2269,493), (326,445), (2571,453), (27546,512)] (by decide +kernel)
private theorem r33903 : OptReplay.Span certDb 33903 33904 :=
  OptReplay.advanceRup certDb 33903 [(27317,451), (1257,484), (7329,114), (22672,501), (24511,404), (33902,468), (23508,493), (23828,445), (2923,413), (2925,397), (1260,490), (1236,410), (22979,443), (24241,512)] (by decide +kernel)
private theorem r33904 : OptReplay.Span certDb 33904 33905 :=
  OptReplay.advanceRup certDb 33904 [(1254,474), (7572,468), (23508,493), (1260,490), (2366,403), (31772,459), (21381,466), (25462,512)] (by decide +kernel)
private theorem r33905 : OptReplay.Span certDb 33905 33906 :=
  OptReplay.advanceRup certDb 33905 [(7329,114), (22672,501), (27317,451), (33904,476), (33903,394), (31446,507), (32586,411), (21382,512)] (by decide +kernel)
private theorem r33906 : OptReplay.Span certDb 33906 33907 :=
  OptReplay.advanceRup certDb 33906 [(21602,468), (28426,491), (23508,493), (1260,512)] (by decide +kernel)
private theorem r33907 : OptReplay.Span certDb 33907 33908 :=
  OptReplay.advanceRup certDb 33907 [(7329,114), (33875,468), (33877,512)] (by decide +kernel)
private theorem r33908 : OptReplay.Span certDb 33908 33909 :=
  OptReplay.advanceRup certDb 33908 [(7329,114), (22672,501), (7287,58), (7306,74), (21565,461), (33906,427), (27317,451), (33905,482), (33904,476), (24511,404), (25871,484), (33907,394), (32586,411), (2351,491), (1236,412), (1260,492), (2269,512)] (by decide +kernel)
private theorem r33909 : OptReplay.Span certDb 33909 33910 :=
  OptReplay.advanceRup certDb 33909 [(7329,114), (22672,501), (33908,429), (1242,426), (31996,442), (33872,394), (28426,491), (25311,499), (20428,482), (2624,403), (32773,512)] (by decide +kernel)
private theorem r33910 : OptReplay.Span certDb 33910 33911 :=
  OptReplay.advanceRup certDb 33910 [(28597,507), (21384,498), (21382,410), (25127,395), (27421,467), (21380,426), (1251,468), (23508,493), (1260,490), (2393,403), (24647,459), (17937,453), (8900,512)] (by decide +kernel)
private theorem r33911 : OptReplay.Span certDb 33911 33912 :=
  OptReplay.advanceRup certDb 33911 [(17821,469), (2269,493), (31642,491), (1260,512)] (by decide +kernel)
private theorem r33912 : OptReplay.Span certDb 33912 33913 :=
  OptReplay.advanceRup certDb 33912 [(27574,437), (7554,512)] (by decide +kernel)
private theorem r33913 : OptReplay.Span certDb 33913 33914 :=
  OptReplay.advanceRup certDb 33913 [(28486,451), (28597,507), (21380,394), (32586,411), (1236,412), (33911,485), (33912,500), (22634,474), (22122,402), (25190,491), (2805,443), (7561,512)] (by decide +kernel)
private theorem r33914 : OptReplay.Span certDb 33914 33915 :=
  OptReplay.advanceRup certDb 33914 [(7287,58), (33910,482), (28486,451), (33913,426), (27415,467), (1251,468), (21381,402), (23508,493), (260,461), (1260,490), (99,499), (2393,411), (1236,412), (17821,485), (21682,453), (7568,512)] (by decide +kernel)
private theorem r33915 : OptReplay.Span certDb 33915 33916 :=
  OptReplay.advanceRup certDb 33915 [(224,445), (7563,492), (2255,485), (28560,437), (8893,512)] (by decide +kernel)
private theorem r33916 : OptReplay.Span certDb 33916 33917 :=
  OptReplay.advanceRup certDb 33916 [(32138,382), (3338,512)] (by decide +kernel)
private theorem r33917 : OptReplay.Span certDb 33917 33918 :=
  OptReplay.advanceRup certDb 33917 [(7397,188), (21632,167), (5699,181), (8895,512)] (by decide +kernel)
private theorem r33918 : OptReplay.Span certDb 33918 33919 :=
  OptReplay.advanceRup certDb 33918 [(829,237), (1255,222), (33917,172), (1027,133), (7355,156), (33244,191), (8573,189), (1246,512)] (by decide +kernel)
private theorem r33919 : OptReplay.Span certDb 33919 33920 :=
  OptReplay.advanceRup certDb 33919 [(278,385), (277,401), (7346,128), (7369,144), (974,512)] (by decide +kernel)
private theorem r33920 : OptReplay.Span certDb 33920 33921 :=
  OptReplay.advanceRup certDb 33920 [(27696,385), (280,433), (21378,256), (21379,304), (28492,265), (27315,512)] (by decide +kernel)
private theorem r33921 : OptReplay.Span certDb 33921 33922 :=
  OptReplay.advanceRup certDb 33921 [(370,409), (27380,393), (7476,280), (7460,264), (5055,512)] (by decide +kernel)
private theorem r33922 : OptReplay.Span certDb 33922 33923 :=
  OptReplay.advanceRup certDb 33922 [(831,165), (778,253), (1255,222), (1246,188), (5666,197), (5668,173), (21632,167), (8889,238), (16480,198), (861,512)] (by decide +kernel)
private theorem r33923 : OptReplay.Span certDb 33923 33924 :=
  OptReplay.advanceRup certDb 33923 [(779,253), (5679,173), (8889,512)] (by decide +kernel)
private theorem r33924 : OptReplay.Span certDb 33924 33925 :=
  OptReplay.advanceRup certDb 33924 [(1246,188), (7424,212), (8889,172), (6122,197), (5974,165), (16480,512)] (by decide +kernel)
private theorem r33925 : OptReplay.Span certDb 33925 33926 :=
  OptReplay.advanceRup certDb 33925 [(33141,205), (33362,191), (32833,236), (1246,188), (874,512)] (by decide +kernel)
private theorem r33926 : OptReplay.Span certDb 33926 33927 :=
  OptReplay.advanceRup certDb 33926 [(1258,230), (33925,221), (1255,222), (32889,191), (33867,512)] (by decide +kernel)
private theorem r33927 : OptReplay.Span certDb 33927 33928 :=
  OptReplay.advanceRup certDb 33927 [(27462,23), (1168,79), (1086,119), (1172,47), (6975,95), (7075,63), (6869,103), (33598,512)] (by decide +kernel)
private theorem r33928 : OptReplay.Span certDb 33928 33929 :=
  OptReplay.advanceRup certDb 33928 [(27950,484), (18151,436), (1468,512)] (by decide +kernel)
private theorem r33929 : OptReplay.Span certDb 33929 33930 :=
  OptReplay.advanceRup certDb 33929 [(27583,437), (25,485), (8893,512)] (by decide +kernel)
private theorem r33930 : OptReplay.Span certDb 33930 33931 :=
  OptReplay.advanceRup certDb 33930 [(27415,467), (1251,468), (27,477), (1254,474), (16942,507), (28426,491), (25963,459), (21694,405), (2808,411), (1260,492), (8880,396), (27630,512)] (by decide +kernel)
private theorem r33931 : OptReplay.Span certDb 33931 33932 :=
  OptReplay.advanceRup certDb 33931 [(27828,499), (2365,411), (33929,413), (1236,512)] (by decide +kernel)
private theorem r33932 : OptReplay.Span certDb 33932 33933 :=
  OptReplay.advanceRup certDb 33932 [(321,437), (25396,493), (7568,484), (2574,413), (1904,501), (1236,410), (1263,498), (22983,475), (26063,419), (1254,476), (27421,467), (23828,469), (1251,512)] (by decide +kernel)
private theorem r33933 : OptReplay.Span certDb 33933 33934 :=
  OptReplay.advanceRup certDb 33933 [(28426,491), (18276,483), (1257,484), (18260,459), (22389,507), (7567,450), (21382,410), (27378,402), (3136,512)] (by decide +kernel)
private theorem r33934 : OptReplay.Span certDb 33934 33935 :=
  OptReplay.advanceRup certDb 33934 [(7267,6), (29335,15), (26806,39), (13938,512)] (by decide +kernel)
private theorem r33935 : OptReplay.Span certDb 33935 33936 :=
  OptReplay.advanceRup certDb 33935 [(7093,7), (7079,71), (7267,262), (7319,326), (631,512)] (by decide +kernel)
private theorem r33936 : OptReplay.Span certDb 33936 33937 :=
  OptReplay.advanceRup certDb 33936 [(631,263), (33501,287), (23500,383), (23143,359), (7459,512)] (by decide +kernel)
private theorem r33937 : OptReplay.Span certDb 33937 33938 :=
  OptReplay.advanceRup certDb 33937 [(1168,79), (24611,95), (6727,111), (7282,14), (33927,512)] (by decide +kernel)
private theorem r33938 : OptReplay.Span certDb 33938 33939 :=
  OptReplay.advanceRup certDb 33938 [(23967,58), (6349,512)] (by decide +kernel)
private theorem r33939 : OptReplay.Span certDb 33939 33940 :=
  OptReplay.advanceRup certDb 33939 [(29335,15), (6548,119), (7073,79), (1135,103), (1225,23), (7093,55), (6982,95), (7089,63), (1171,71), (26561,47), (33152,512)] (by decide +kernel)
private theorem r33940 : OptReplay.Span certDb 33940 33941 :=
  OptReplay.advanceRup certDb 33940 [(7306,74), (33938,115), (7279,18), (23190,509), (7194,27), (6459,59), (18224,501), (23655,461), (1263,498), (18210,492), (22841,402), (22942,443), (1245,444), (23128,476), (23136,512)] (by decide +kernel)
private theorem r33941 : OptReplay.Span certDb 33941 33942 :=
  OptReplay.advanceRup certDb 33941 [(33285,39), (1172,47), (7271,512)] (by decide +kernel)
private theorem r33942 : OptReplay.Span certDb 33942 33943 :=
  OptReplay.advanceRup certDb 33942 [(3822,335), (32374,512)] (by decide +kernel)
private theorem r33943 : OptReplay.Span certDb 33943 33944 :=
  OptReplay.advanceRup certDb 33943 [(27463,295), (4956,319), (631,327), (7487,512)] (by decide +kernel)
private theorem r33944 : OptReplay.Span certDb 33944 33945 :=
  OptReplay.advanceRup certDb 33944 [(26607,475), (1254,476), (25311,499), (2342,483), (1263,500), (1257,484), (89,421), (1908,389), (1907,397), (31037,453), (25138,404), (22979,412), (1909,512)] (by decide +kernel)
private theorem r33945 : OptReplay.Span certDb 33945 33946 :=
  OptReplay.advanceRup certDb 33945 [(23190,509), (23655,461), (23147,445), (1260,490), (7563,428), (1245,442), (26607,475), (156,403), (1254,476), (22399,507), (23512,466), (25946,451), (33944,419), (27421,411), (25272,459), (21382,482), (1236,412), (24885,499), (27717,500), (31551,512)] (by decide +kernel)
private theorem r33946 : OptReplay.Span certDb 33946 33947 :=
  OptReplay.advanceRup certDb 33946 [(25311,499), (234,475), (1263,500), (1254,476), (24503,512)] (by decide +kernel)
private theorem r33947 : OptReplay.Span certDb 33947 33948 :=
  OptReplay.advanceRup certDb 33947 [(23993,485), (24503,501), (25871,405), (24511,512)] (by decide +kernel)
private theorem r33948 : OptReplay.Span certDb 33948 33949 :=
  OptReplay.advanceRup certDb 33948 [(25396,445), (1245,442), (33947,477), (1254,474), (23043,396), (24256,499), (87,501), (1263,512)] (by decide +kernel)
private theorem r33949 : OptReplay.Span certDb 33949 33950 :=
  OptReplay.advanceRup certDb 33949 [(27415,467), (1251,468), (23993,485), (23127,445), (27224,501), (1257,482), (1245,442), (18226,512)] (by decide +kernel)
private theorem r33950 : OptReplay.Span certDb 33950 33951 :=
  OptReplay.advanceRup certDb 33950 [(33582,126), (6332,512)] (by decide +kernel)
private theorem r33951 : OptReplay.Span certDb 33951 33952 :=
  OptReplay.advanceRup certDb 33951 [(33713,86), (7092,512)] (by decide +kernel)
private theorem r33952 : OptReplay.Span certDb 33952 33953 :=
  OptReplay.advanceRup certDb 33952 [(682,279), (729,303), (7496,334), (23990,318), (5074,512)] (by decide +kernel)
private theorem r33953 : OptReplay.Span certDb 33953 33954 :=
  OptReplay.advanceRup certDb 33953 [(7082,39), (33937,512)] (by decide +kernel)
private theorem r33954 : OptReplay.Span certDb 33954 33955 :=
  OptReplay.advanceRup certDb 33954 [(7104,3), (7182,27), (6436,123), (7270,512)] (by decide +kernel)
private theorem r33955 : OptReplay.Span certDb 33955 33956 :=
  OptReplay.advanceRup certDb 33955 [(1258,230), (33698,512)] (by decide +kernel)
private theorem r33956 : OptReplay.Span certDb 33956 33957 :=
  OptReplay.advanceRup certDb 33956 [(33109,245), (866,237), (930,141), (7365,512)] (by decide +kernel)
private theorem r33957 : OptReplay.Span certDb 33957 33958 :=
  OptReplay.advanceRup certDb 33957 [(814,247), (1240,166), (5806,223), (5825,183), (19345,181), (16471,512)] (by decide +kernel)
private theorem r33958 : OptReplay.Span certDb 33958 33959 :=
  OptReplay.advanceRup certDb 33958 [(1240,166), (814,247), (33957,244), (5806,223), (832,213), (8904,512)] (by decide +kernel)
private theorem r33959 : OptReplay.Span certDb 33959 33960 :=
  OptReplay.advanceRup certDb 33959 [(32964,207), (8904,222), (33708,512)] (by decide +kernel)
private theorem r33960 : OptReplay.Span certDb 33960 33961 :=
  OptReplay.advanceRup certDb 33960 [(6053,189), (5836,237), (7397,172), (21793,141), (32402,207), (960,197), (8901,512)] (by decide +kernel)
private theorem r33961 : OptReplay.Span certDb 33961 33962 :=
  OptReplay.advanceRup certDb 33961 [(974,129), (972,177), (850,241), (7346,384), (7400,432), (7438,496), (32254,505), (23746,489), (19457,441), (21858,425), (7559,512)] (by decide +kernel)
private theorem r33962 : OptReplay.Span certDb 33962 33963 :=
  OptReplay.advanceRup certDb 33962 [(19274,441), (7500,312), (5060,289), (5056,305), (7478,416), (21379,432), (3076,393), (32056,512)] (by decide +kernel)
private theorem r33963 : OptReplay.Span certDb 33963 33964 :=
  OptReplay.advanceRup certDb 33963 [(910,225), (3706,377), (31926,329), (4138,369), (14012,152), (7416,200), (7439,240), (812,249), (6179,185), (5717,233), (8588,169), (7393,512)] (by decide +kernel)
private theorem r33964 : OptReplay.Span certDb 33964 33965 :=
  OptReplay.advanceRup certDb 33964 [(900,197), (32403,207), (5831,237), (8901,512)] (by decide +kernel)
private theorem r33965 : OptReplay.Span certDb 33965 33966 :=
  OptReplay.advanceRup certDb 33965 [(24934,396), (31654,468), (2925,512)] (by decide +kernel)
private theorem r33966 : OptReplay.Span certDb 33966 33967 :=
  OptReplay.advanceRup certDb 33966 [(763,255), (5792,151), (5789,175), (5785,191), (5778,223), (1234,148), (16477,188), (1255,220), (8904,212), (6053,512)] (by decide +kernel)
private theorem r33967 : OptReplay.Span certDb 33967 33968 :=
  OptReplay.advanceRup certDb 33967 [(1252,214), (8904,222), (5776,512)] (by decide +kernel)
private theorem r33968 : OptReplay.Span certDb 33968 33969 :=
  OptReplay.advanceRup certDb 33968 [(33529,385), (3151,393), (3075,457), (7359,136), (32056,433), (7415,200), (23959,177), (7400,512)] (by decide +kernel)
private theorem r33969 : OptReplay.Span certDb 33969 33970 :=
  OptReplay.advanceRup certDb 33969 [(446,377), (19162,345), (4172,369), (7511,512)] (by decide +kernel)
private theorem r33970 : OptReplay.Span certDb 33970 33971 :=
  OptReplay.advanceRup certDb 33970 [(32053,424), (33507,496), (23752,441), (2160,433), (7404,184), (7400,176), (1011,512)] (by decide +kernel)
private theorem r33971 : OptReplay.Span certDb 33971 33972 :=
  OptReplay.advanceRup certDb 33971 [(974,145), (914,225), (6146,177), (33857,161), (5758,241), (7382,512)] (by decide +kernel)
private theorem r33972 : OptReplay.Span certDb 33972 33973 :=
  OptReplay.advanceRup certDb 33972 [(2455,489), (3142,441), (7434,232), (7404,184), (19275,457), (5913,201), (7415,512)] (by decide +kernel)
private theorem r33973 : OptReplay.Span certDb 33973 33974 :=
  OptReplay.advanceRup certDb 33973 [(21667,215), (5434,213), (1252,512)] (by decide +kernel)
private theorem r33974 : OptReplay.Span certDb 33974 33975 :=
  OptReplay.advanceRup certDb 33974 [(33529,417), (7380,160), (1033,137), (33972,393), (7359,512)] (by decide +kernel)
private theorem r33975 : OptReplay.Span certDb 33975 33976 :=
  OptReplay.advanceRup certDb 33975 [(31172,328), (429,361), (23260,489), (7520,512)] (by decide +kernel)
private theorem r33976 : OptReplay.Span certDb 33976 33977 :=
  OptReplay.advanceRup certDb 33976 [(20,509), (27224,469), (23576,437), (7563,444), (19786,485), (23624,405), (31607,443), (1233,402), (8888,490), (17719,512)] (by decide +kernel)
private theorem r33977 : OptReplay.Span certDb 33977 33978 :=
  OptReplay.advanceRup certDb 33977 [(1242,426), (27415,467), (21381,402), (1254,474), (23392,396), (24226,419), (18155,411), (27622,421), (18092,512)] (by decide +kernel)
private theorem r33978 : OptReplay.Span certDb 33978 33979 :=
  OptReplay.advanceRup certDb 33978 [(1254,474), (1242,426), (27415,467), (21381,402), (33977,508), (19,485), (1412,397), (1409,437), (21742,411), (8880,512)] (by decide +kernel)
private theorem r33979 : OptReplay.Span certDb 33979 33980 :=
  OptReplay.advanceRup certDb 33979 [(21284,509), (28387,512)] (by decide +kernel)
private theorem r33980 : OptReplay.Span certDb 33980 33981 :=
  OptReplay.advanceRup certDb 33980 [(6369,123), (1254,474), (33979,499), (27344,451), (7297,34), (7104,3), (26204,26), (6824,19), (33954,59), (1245,444), (17175,459), (33978,512)] (by decide +kernel)
private theorem r33981 : OptReplay.Span certDb 33981 33982 :=
  OptReplay.advanceRup certDb 33981 [(7510,464), (7420,208), (27696,401), (974,145), (7369,512)] (by decide +kernel)
private theorem r33982 : OptReplay.Span certDb 33982 33983 :=
  OptReplay.advanceRup certDb 33982 [(1245,444), (8888,428), (25396,512)] (by decide +kernel)
private theorem r33983 : OptReplay.Span certDb 33983 33984 :=
  OptReplay.advanceRup certDb 33983 [(23164,509), (1263,498), (22840,491), (33982,442), (18226,483), (24256,475), (25311,419), (23491,459), (22942,403), (31550,512)] (by decide +kernel)
private theorem r33984 : OptReplay.Span certDb 33984 33985 :=
  OptReplay.advanceRup certDb 33984 [(4731,353), (714,305), (21390,512)] (by decide +kernel)
private theorem r33985 : OptReplay.Span certDb 33985 33986 :=
  OptReplay.advanceRup certDb 33985 [(736,289), (4725,353), (7381,160), (25701,313), (994,185), (7405,512)] (by decide +kernel)
private theorem r33986 : OptReplay.Span certDb 33986 33987 :=
  OptReplay.advanceRup certDb 33986 [(362,417), (371,409), (7380,160), (7376,152), (5554,512)] (by decide +kernel)
private theorem r33987 : OptReplay.Span certDb 33987 33988 :=
  OptReplay.advanceRup certDb 33987 [(33964,165), (784,157), (781,237), (5429,205), (787,189), (5430,197), (5431,181), (786,213), (7396,172), (7374,148), (8901,206), (8521,141), (32402,512)] (by decide +kernel)
private theorem r33988 : OptReplay.Span certDb 33988 33989 :=
  OptReplay.advanceRup certDb 33988 [(2434,441), (362,417), (2421,473), (7551,512)] (by decide +kernel)
private theorem r33989 : OptReplay.Span certDb 33989 33990 :=
  OptReplay.advanceRup certDb 33989 [(371,409), (28493,505), (7376,152), (7442,248), (5541,512)] (by decide +kernel)
private theorem r33990 : OptReplay.Span certDb 33990 33991 :=
  OptReplay.advanceRup certDb 33990 [(27380,401), (371,409), (28493,505), (13995,128), (7376,152), (7442,248), (812,512)] (by decide +kernel)
private theorem r33991 : OptReplay.Span certDb 33991 33992 :=
  OptReplay.advanceRup certDb 33991 [(362,417), (33986,249), (33988,489), (7380,160), (7434,232), (943,217), (5719,241), (7421,512)] (by decide +kernel)
private theorem r33992 : OptReplay.Span certDb 33992 33993 :=
  OptReplay.advanceRup certDb 33992 [(969,145), (938,217), (7370,272), (7427,344), (4894,512)] (by decide +kernel)
private theorem r33993 : OptReplay.Span certDb 33993 33994 :=
  OptReplay.advanceRup certDb 33993 [(23604,217), (7427,344), (7421,240), (616,329), (5763,201), (7416,512)] (by decide +kernel)
private theorem r33994 : OptReplay.Span certDb 33994 33995 :=
  OptReplay.advanceRup certDb 33994 [(1040,145), (947,217), (7370,272), (7427,344), (4894,512)] (by decide +kernel)
private theorem r33995 : OptReplay.Span certDb 33995 33996 :=
  OptReplay.advanceRup certDb 33995 [(939,201), (5532,169), (7416,328), (7391,296), (677,512)] (by decide +kernel)
private theorem r33996 : OptReplay.Span certDb 33996 33997 :=
  OptReplay.advanceRup certDb 33996 [(25396,493), (1959,397), (1958,405), (18043,482), (16462,490), (2336,512)] (by decide +kernel)
private theorem r33997 : OptReplay.Span certDb 33997 33998 :=
  OptReplay.advanceRup certDb 33997 [(6369,123), (33980,476), (31996,508), (20,512)] (by decide +kernel)
private theorem r33998 : OptReplay.Span certDb 33998 33999 :=
  OptReplay.advanceRup certDb 33998 [(7297,34), (33954,59), (1245,444), (7104,3), (6369,123), (26204,26), (6824,19), (33997,428), (1904,485), (1958,405), (1257,482), (1233,402), (28486,451), (102,499), (2624,395), (33996,475), (32628,467), (7571,512)] (by decide +kernel)
private theorem r33999 : OptReplay.Span certDb 33999 34000 :=
  OptReplay.advanceRup certDb 33999 [(321,437), (1904,485), (8893,512)] (by decide +kernel)
private theorem r34000 : OptReplay.Span certDb 34000 34001 :=
  OptReplay.advanceRup certDb 34000 [(7297,34), (7104,3), (6369,123), (26204,26), (6824,19), (33954,59), (33980,476), (33976,512)] (by decide +kernel)
private theorem r34001 : OptReplay.Span certDb 34001 34002 :=
  OptReplay.advanceRup certDb 34001 [(7297,34), (33954,59), (1245,444), (27328,493), (34000,428), (1959,397), (1904,485), (33999,498), (1257,482), (27822,476), (26533,461), (23644,512)] (by decide +kernel)
private theorem r34002 : OptReplay.Span certDb 34002 34003 :=
  OptReplay.advanceRup certDb 34002 [(7297,34), (7104,3), (6369,123), (26204,26), (6824,19), (33954,59), (1245,444), (34001,418), (33997,428), (33998,506), (25396,493), (1959,397), (1904,485), (1958,405), (22389,458), (22399,402), (1257,482), (17154,475), (17742,476), (25107,512)] (by decide +kernel)
private theorem r34003 : OptReplay.Span certDb 34003 34004 :=
  OptReplay.advanceRup certDb 34003 [(618,345), (22091,313), (7427,216), (7405,184), (942,512)] (by decide +kernel)
private theorem r34004 : OptReplay.Span certDb 34004 34005 :=
  OptReplay.advanceRup certDb 34004 [(200,481), (371,409), (32444,512)] (by decide +kernel)
private theorem r34005 : OptReplay.Span certDb 34005 34006 :=
  OptReplay.advanceRup certDb 34005 [(25311,499), (27344,451), (1242,426), (33435,482), (27415,467), (2617,403), (21381,512)] (by decide +kernel)
private theorem r34006 : OptReplay.Span certDb 34006 34007 :=
  OptReplay.advanceRup certDb 34006 [(23491,459), (27714,450), (23619,512)] (by decide +kernel)
private theorem r34007 : OptReplay.Span certDb 34007 34008 :=
  OptReplay.advanceRup certDb 34007 [(538,361), (29417,265), (32084,337), (7520,488), (7460,392), (7510,464), (33988,512)] (by decide +kernel)
private theorem r34008 : OptReplay.Span certDb 34008 34009 :=
  OptReplay.advanceRup certDb 34008 [(968,169), (5908,233), (7390,424), (7434,488), (162,512)] (by decide +kernel)
private theorem r34009 : OptReplay.Span certDb 34009 34010 :=
  OptReplay.advanceRup certDb 34009 [(33999,498), (1958,405), (22942,403), (1233,512)] (by decide +kernel)
private theorem r34010 : OptReplay.Span certDb 34010 34011 :=
  OptReplay.advanceRup certDb 34010 [(817,247), (5778,223), (33967,212), (1255,220), (926,512)] (by decide +kernel)
private theorem r34011 : OptReplay.Span certDb 34011 34012 :=
  OptReplay.advanceRup certDb 34011 [(1240,164), (19339,512)] (by decide +kernel)
private theorem r34012 : OptReplay.Span certDb 34012 34013 :=
  OptReplay.advanceRup certDb 34012 [(33742,207), (1249,204), (34011,166), (5778,223), (34010,252), (1255,220), (5429,512)] (by decide +kernel)
private theorem r34013 : OptReplay.Span certDb 34013 34014 :=
  OptReplay.advanceRup certDb 34013 [(34012,231), (1240,164), (34011,205), (904,133), (902,181), (1249,206), (8877,158), (33194,247), (976,183), (7388,512)] (by decide +kernel)
private theorem r34014 : OptReplay.Span certDb 34014 34015 :=
  OptReplay.advanceRup certDb 34014 [(5571,247), (5799,223), (5817,183), (8904,212), (1255,220), (19345,181), (33709,512)] (by decide +kernel)
private theorem r34015 : OptReplay.Span certDb 34015 34016 :=
  OptReplay.advanceRup certDb 34015 [(1240,164), (34011,205), (902,181), (5432,221), (19338,223), (1255,512)] (by decide +kernel)
private theorem r34016 : OptReplay.Span certDb 34016 34017 :=
  OptReplay.advanceRup certDb 34016 [(897,197), (5436,189), (5429,221), (7387,512)] (by decide +kernel)
private theorem r34017 : OptReplay.Span certDb 34017 34018 :=
  OptReplay.advanceRup certDb 34017 [(33742,207), (33743,190), (33357,512)] (by decide +kernel)
private theorem r34018 : OptReplay.Span certDb 34018 34019 :=
  OptReplay.advanceRup certDb 34018 [(22091,313), (28524,305), (7500,440), (21379,432), (2963,512)] (by decide +kernel)
private theorem r34019 : OptReplay.Span certDb 34019 34020 :=
  OptReplay.advanceRup certDb 34019 [(5806,223), (33958,221), (1255,512)] (by decide +kernel)
private theorem r34020 : OptReplay.Span certDb 34020 34021 :=
  OptReplay.advanceRup certDb 34020 [(819,247), (6030,183), (16471,512)] (by decide +kernel)
private theorem r34021 : OptReplay.Span certDb 34021 34022 :=
  OptReplay.advanceRup certDb 34021 [(34013,252), (34015,512)] (by decide +kernel)
private theorem r34022 : OptReplay.Span certDb 34022 34023 :=
  OptReplay.advanceRup certDb 34022 [(898,181), (5806,151), (1234,148), (5970,213), (5665,245), (1252,214), (7424,220), (34020,164), (5964,512)] (by decide +kernel)
private theorem r34023 : OptReplay.Span certDb 34023 34024 :=
  OptReplay.advanceRup certDb 34023 [(26481,401), (25788,408), (358,393), (21858,488), (19378,496), (31827,512)] (by decide +kernel)
private theorem r34024 : OptReplay.Span certDb 34024 34025 :=
  OptReplay.advanceRup certDb 34024 [(972,177), (7400,432), (34023,425), (32053,409), (14060,200), (7376,152), (6135,512)] (by decide +kernel)
private theorem r34025 : OptReplay.Span certDb 34025 34026 :=
  OptReplay.advanceRup certDb 34025 [(973,169), (974,145), (7391,296), (7370,272), (738,265), (4170,369), (7439,240), (14026,232), (33729,512)] (by decide +kernel)
private theorem r34026 : OptReplay.Span certDb 34026 34027 :=
  OptReplay.advanceRup certDb 34026 [(27344,451), (31775,409), (2432,489), (2127,497), (7476,280), (7520,360), (7522,368), (4093,512)] (by decide +kernel)
private theorem r34027 : OptReplay.Span certDb 34027 34028 :=
  OptReplay.advanceRup certDb 34027 [(7502,320), (33745,217), (28468,345), (7427,512)] (by decide +kernel)
private theorem r34028 : OptReplay.Span certDb 34028 34029 :=
  OptReplay.advanceRup certDb 34028 [(28468,345), (33730,313), (26490,273), (7405,184), (7370,144), (995,512)] (by decide +kernel)
private theorem r34029 : OptReplay.Span certDb 34029 34030 :=
  OptReplay.advanceRup certDb 34029 [(7419,208), (969,145), (7370,272), (692,313), (7405,184), (882,233), (6137,153), (5754,241), (6136,177), (7376,408), (7361,136), (7400,432), (21860,425), (21747,201), (14060,512)] (by decide +kernel)
private theorem r34030 : OptReplay.Span certDb 34030 34031 :=
  OptReplay.advanceRup certDb 34030 [(31037,485), (8893,436), (23576,492), (1877,512)] (by decide +kernel)
private theorem r34031 : OptReplay.Span certDb 34031 34032 :=
  OptReplay.advanceRup certDb 34031 [(23043,396), (22977,436), (1963,512)] (by decide +kernel)
private theorem r34032 : OptReplay.Span certDb 34032 34033 :=
  OptReplay.advanceRup certDb 34032 [(87,493), (31434,509), (27526,437), (32706,512)] (by decide +kernel)
private theorem r34033 : OptReplay.Span certDb 34033 34034 :=
  OptReplay.advanceRup certDb 34033 [(1255,220), (5859,149), (5853,205), (1234,150), (1249,206), (5949,191), (888,199), (7389,512)] (by decide +kernel)
private theorem r34034 : OptReplay.Span certDb 34034 34035 :=
  OptReplay.advanceRup certDb 34034 [(1258,230), (5859,149), (5853,205), (1234,150), (1249,206), (5589,247), (33178,180), (32964,212), (6054,512)] (by decide +kernel)
private theorem r34035 : OptReplay.Span certDb 34035 34036 :=
  OptReplay.advanceRup certDb 34035 [(5932,207), (5929,215), (1249,204), (1252,212), (5417,512)] (by decide +kernel)
private theorem r34036 : OptReplay.Span certDb 34036 34037 :=
  OptReplay.advanceRup certDb 34036 [(781,253), (904,133), (5831,221), (8877,158), (1255,222), (918,512)] (by decide +kernel)
private theorem r34037 : OptReplay.Span certDb 34037 34038 :=
  OptReplay.advanceRup certDb 34037 [(542,361), (692,313), (7435,232), (7405,184), (882,512)] (by decide +kernel)
private theorem r34038 : OptReplay.Span certDb 34038 34039 :=
  OptReplay.advanceRup certDb 34038 [(5932,207), (5929,215), (5938,159), (1249,204), (1252,212), (870,141), (926,221), (8882,512)] (by decide +kernel)
private theorem r34039 : OptReplay.Span certDb 34039 34040 :=
  OptReplay.advanceRup certDb 34039 [(1258,228), (866,205), (827,245), (781,253), (1249,206), (34036,165), (1240,166), (19063,247), (32964,212), (5829,221), (5836,149), (5834,181), (1255,222), (1234,150), (16471,182), (6040,512)] (by decide +kernel)
private theorem r34040 : OptReplay.Span certDb 34040 34041 :=
  OptReplay.advanceRup certDb 34040 [(34034,228), (5831,512)] (by decide +kernel)
private theorem r34041 : OptReplay.Span certDb 34041 34042 :=
  OptReplay.advanceRup certDb 34041 [(362,417), (32260,433), (7478,288), (21379,304), (5051,512)] (by decide +kernel)
private theorem r34042 : OptReplay.Span certDb 34042 34043 :=
  OptReplay.advanceRup certDb 34042 [(1249,204), (870,141), (5871,181), (8882,158), (866,229), (8895,246), (5583,512)] (by decide +kernel)
private theorem r34043 : OptReplay.Span certDb 34043 34044 :=
  OptReplay.advanceRup certDb 34043 [(27317,426), (2055,403), (27378,512)] (by decide +kernel)
private theorem r34044 : OptReplay.Span certDb 34044 34045 :=
  OptReplay.advanceRup certDb 34044 [(5871,205), (1032,141), (8615,157), (7366,512)] (by decide +kernel)
private theorem r34045 : OptReplay.Span certDb 34045 34046 :=
  OptReplay.advanceRup certDb 34045 [(883,145), (882,185), (7405,312), (5050,281), (5049,305), (14031,512)] (by decide +kernel)
private theorem r34046 : OptReplay.Span certDb 34046 34047 :=
  OptReplay.advanceRup certDb 34046 [(28468,345), (658,337), (7427,216), (7420,208), (938,512)] (by decide +kernel)
private theorem r34047 : OptReplay.Span certDb 34047 34048 :=
  OptReplay.advanceRup certDb 34047 [(7510,464), (275,433), (24286,496), (31832,409), (2122,417), (21379,304), (7476,280), (7478,288), (31210,345), (31225,512)] (by decide +kernel)
private theorem r34048 : OptReplay.Span certDb 34048 34049 :=
  OptReplay.advanceRup certDb 34048 [(1240,164), (34033,512)] (by decide +kernel)
private theorem r34049 : OptReplay.Span certDb 34049 34050 :=
  OptReplay.advanceRup certDb 34049 [(24256,475), (34006,468), (1254,476), (27224,512)] (by decide +kernel)
private theorem r34050 : OptReplay.Span certDb 34050 34051 :=
  OptReplay.advanceRup certDb 34050 [(20,509), (28727,388), (34005,428), (1924,512)] (by decide +kernel)
private theorem r34051 : OptReplay.Span certDb 34051 34052 :=
  OptReplay.advanceRup certDb 34051 [(85,485), (23650,445), (31044,413), (31289,411), (1236,512)] (by decide +kernel)
private theorem r34052 : OptReplay.Span certDb 34052 34053 :=
  OptReplay.advanceRup certDb 34052 [(7267,6), (33934,86), (33939,512)] (by decide +kernel)
private theorem r34053 : OptReplay.Span certDb 34053 34054 :=
  OptReplay.advanceRup certDb 34053 [(5989,229), (990,197), (7413,512)] (by decide +kernel)
private theorem r34054 : OptReplay.Span certDb 34054 34055 :=
  OptReplay.advanceRup certDb 34054 [(34017,247), (763,255), (856,199), (5779,159), (5776,215), (5778,167), (1237,156), (1252,212), (33720,245), (1240,164), (21802,149), (7365,140), (982,205), (1025,173), (34053,189), (7397,252), (5434,229), (5472,197), (7413,512)] (by decide +kernel)
private theorem r34055 : OptReplay.Span certDb 34055 34056 :=
  OptReplay.advanceRup certDb 34055 [(17535,183), (23535,135), (34017,247), (763,255), (856,199), (33742,207), (34054,223), (1255,220), (7425,214), (5782,175), (5783,151), (1243,172), (1234,148), (33643,157), (1237,158), (5786,191), (7389,166), (33966,252), (8596,143), (5448,205), (16465,140), (32833,228), (8521,512)] (by decide +kernel)
private theorem r34056 : OptReplay.Span certDb 34056 34057 :=
  OptReplay.advanceRup certDb 34056 [(870,141), (5853,221), (8882,512)] (by decide +kernel)
private theorem r34057 : OptReplay.Span certDb 34057 34058 :=
  OptReplay.advanceRup certDb 34057 [(934,221), (8612,141), (8882,512)] (by decide +kernel)
private theorem r34058 : OptReplay.Span certDb 34058 34059 :=
  OptReplay.advanceRup certDb 34058 [(14116,488), (23746,433), (19136,512)] (by decide +kernel)
private theorem r34059 : OptReplay.Span certDb 34059 34060 :=
  OptReplay.advanceRup certDb 34059 [(34017,247), (763,255), (1255,220), (7425,214), (33692,149), (5783,151), (1234,512)] (by decide +kernel)
private theorem r34060 : OptReplay.Span certDb 34060 34061 :=
  OptReplay.advanceRup certDb 34060 [(26809,475), (1254,476), (34050,419), (22567,461), (34030,453), (23644,445), (8897,512)] (by decide +kernel)
private theorem r34061 : OptReplay.Span certDb 34061 34062 :=
  OptReplay.advanceRup certDb 34061 [(1261,236), (33626,245), (8889,172), (33622,228), (5835,512)] (by decide +kernel)
private theorem r34062 : OptReplay.Span certDb 34062 34063 :=
  OptReplay.advanceRup certDb 34062 [(927,221), (8611,141), (8882,512)] (by decide +kernel)
private theorem r34063 : OptReplay.Span certDb 34063 34064 :=
  OptReplay.advanceRup certDb 34063 [(6055,221), (33085,141), (8882,512)] (by decide +kernel)
private theorem r34064 : OptReplay.Span certDb 34064 34065 :=
  OptReplay.advanceRup certDb 34064 [(970,209), (997,145), (996,161), (7420,336), (7381,288), (32084,329), (5054,265), (4135,369), (7416,200), (14026,232), (879,512)] (by decide +kernel)
private theorem r34065 : OptReplay.Span certDb 34065 34066 :=
  OptReplay.advanceRup certDb 34065 [(7404,184), (33971,153), (6142,177), (14034,512)] (by decide +kernel)
private theorem r34066 : OptReplay.Span certDb 34066 34067 :=
  OptReplay.advanceRup certDb 34066 [(1033,161), (1042,153), (7381,288), (7377,280), (33969,512)] (by decide +kernel)
private theorem r34067 : OptReplay.Span certDb 34067 34068 :=
  OptReplay.advanceRup certDb 34067 [(234,475), (32613,403), (1254,476), (1233,404), (20,509), (31037,485), (218,461), (32607,428), (25871,512)] (by decide +kernel)
private theorem r34068 : OptReplay.Span certDb 34068 34069 :=
  OptReplay.advanceRup certDb 34068 [(17619,197), (17620,245), (7354,132), (794,253), (8889,172), (7424,220), (5857,512)] (by decide +kernel)
private theorem r34069 : OptReplay.Span certDb 34069 34070 :=
  OptReplay.advanceRup certDb 34069 [(1261,236), (5929,167), (5946,159), (915,207), (6029,191), (1240,164), (1237,156), (17620,245), (34068,212), (34061,252), (33622,228), (781,512)] (by decide +kernel)
private theorem r34070 : OptReplay.Span certDb 34070 34071 :=
  OptReplay.advanceRup certDb 34070 [(766,255), (5946,215), (5599,247), (7425,512)] (by decide +kernel)
private theorem r34071 : OptReplay.Span certDb 34071 34072 :=
  OptReplay.advanceRup certDb 34071 [(1252,212), (927,197), (5829,237), (33253,151), (8901,206), (29542,199), (7357,134), (5819,512)] (by decide +kernel)
private theorem r34072 : OptReplay.Span certDb 34072 34073 :=
  OptReplay.advanceRup certDb 34072 [(863,191), (5820,207), (5351,255), (5827,175), (17540,512)] (by decide +kernel)
private theorem r34073 : OptReplay.Span certDb 34073 34074 :=
  OptReplay.advanceRup certDb 34073 [(33964,165), (1240,166), (8901,196), (931,189), (927,213), (5450,253), (7397,172), (17283,247), (8904,222), (5340,255), (33706,175), (17540,512)] (by decide +kernel)
private theorem r34074 : OptReplay.Span certDb 34074 34075 :=
  OptReplay.advanceRup certDb 34074 [(814,247), (5807,223), (8904,512)] (by decide +kernel)
private theorem r34075 : OptReplay.Span certDb 34075 34076 :=
  OptReplay.advanceRup certDb 34075 [(7404,184), (19275,457), (6188,201), (7415,512)] (by decide +kernel)
private theorem r34076 : OptReplay.Span certDb 34076 34077 :=
  OptReplay.advanceRup certDb 34076 [(1261,236), (33688,220), (781,253), (19120,199), (5829,213), (7414,206), (1252,214), (33040,247), (32964,512)] (by decide +kernel)
private theorem r34077 : OptReplay.Span certDb 34077 34078 :=
  OptReplay.advanceRup certDb 34077 [(1261,238), (34055,512)] (by decide +kernel)
private theorem r34078 : OptReplay.Span certDb 34078 34079 :=
  OptReplay.advanceRup certDb 34078 [(876,141), (5859,221), (8882,512)] (by decide +kernel)
private theorem r34079 : OptReplay.Span certDb 34079 34080 :=
  OptReplay.advanceRup certDb 34079 [(1237,158), (33641,215), (34070,222), (33624,172), (1252,212), (873,189), (962,181), (7374,512)] (by decide +kernel)
private theorem r34080 : OptReplay.Span certDb 34080 34081 :=
  OptReplay.advanceRup certDb 34080 [(905,133), (5966,197), (936,141), (5962,213), (7353,172), (8901,206), (17256,247), (32964,512)] (by decide +kernel)
private theorem r34081 : OptReplay.Span certDb 34081 34082 :=
  OptReplay.advanceRup certDb 34081 [(33592,247), (922,223), (8904,512)] (by decide +kernel)
private theorem r34082 : OptReplay.Span certDb 34082 34083 :=
  OptReplay.advanceRup certDb 34082 [(33707,220), (33964,165), (1240,166), (34080,157), (1237,158), (34072,151), (1234,148), (34081,191), (34073,206), (33580,247), (32964,512)] (by decide +kernel)
private theorem r34083 : OptReplay.Span certDb 34083 34084 :=
  OptReplay.advanceRup certDb 34083 [(33707,220), (33964,165), (1240,166), (34080,157), (1237,158), (34072,151), (34071,214), (1234,148), (34082,212), (927,197), (6053,189), (8901,206), (858,175), (5808,191), (5342,255), (16477,512)] (by decide +kernel)
private theorem r34084 : OptReplay.Span certDb 34084 34085 :=
  OptReplay.advanceRup certDb 34084 [(22942,403), (24256,475), (25311,419), (23491,459), (26479,467), (21381,450), (23512,491), (28486,483), (31550,512)] (by decide +kernel)
private theorem r34085 : OptReplay.Span certDb 34085 34086 :=
  OptReplay.advanceRup certDb 34085 [(1258,228), (33631,206), (33638,512)] (by decide +kernel)
private theorem r34086 : OptReplay.Span certDb 34086 34087 :=
  OptReplay.advanceRup certDb 34086 [(33431,189), (16477,512)] (by decide +kernel)
private theorem r34087 : OptReplay.Span certDb 34087 34088 :=
  OptReplay.advanceRup certDb 34087 [(1261,238), (33742,207), (33648,150), (5783,215), (5793,159), (1252,212), (1237,156), (5456,205), (784,229), (5459,197), (7413,512)] (by decide +kernel)
private theorem r34088 : OptReplay.Span certDb 34088 34089 :=
  OptReplay.advanceRup certDb 34088 [(1237,156), (33636,207), (33628,245), (33623,228), (5848,141), (5832,221), (8882,512)] (by decide +kernel)
private theorem r34089 : OptReplay.Span certDb 34089 34090 :=
  OptReplay.advanceRup certDb 34089 [(33648,206), (33649,512)] (by decide +kernel)
private theorem r34090 : OptReplay.Span certDb 34090 34091 :=
  OptReplay.advanceRup certDb 34090 [(34089,150), (34088,158), (5793,239), (5959,167), (5599,247), (34070,222), (33624,172), (33642,149), (17519,157), (34079,512)] (by decide +kernel)
private theorem r34091 : OptReplay.Span certDb 34091 34092 :=
  OptReplay.advanceRup certDb 34091 [(1258,228), (34085,151), (5847,149), (1234,512)] (by decide +kernel)
private theorem r34092 : OptReplay.Span certDb 34092 34093 :=
  OptReplay.advanceRup certDb 34092 [(33638,207), (33632,238), (34074,212), (5807,223), (5829,221), (1255,512)] (by decide +kernel)
private theorem r34093 : OptReplay.Span certDb 34093 34094 :=
  OptReplay.advanceRup certDb 34093 [(34090,231), (1258,228), (34091,157), (1237,158), (34092,151), (1234,148), (33648,206), (33650,512)] (by decide +kernel)
private theorem r34094 : OptReplay.Span certDb 34094 34095 :=
  OptReplay.advanceRup certDb 34094 [(34093,252), (781,229), (1258,230), (34089,150), (34088,158), (5946,215), (33654,180), (1252,212), (33625,512)] (by decide +kernel)
private theorem r34095 : OptReplay.Span certDb 34095 34096 :=
  OptReplay.advanceRup certDb 34095 [(1258,228), (1261,238), (34085,157), (34072,159), (1237,512)] (by decide +kernel)
private theorem r34096 : OptReplay.Span certDb 34096 34097 :=
  OptReplay.advanceRup certDb 34096 [(1261,238), (7365,244), (21799,512)] (by decide +kernel)
private theorem r34097 : OptReplay.Span certDb 34097 34098 :=
  OptReplay.advanceRup certDb 34097 [(1261,238), (34077,231), (1258,228), (34095,151), (34083,252), (1234,148), (5435,512)] (by decide +kernel)
private theorem r34098 : OptReplay.Span certDb 34098 34099 :=
  OptReplay.advanceRup certDb 34098 [(5054,289), (5055,281), (4136,369), (32448,512)] (by decide +kernel)
private theorem r34099 : OptReplay.Span certDb 34099 34100 :=
  OptReplay.advanceRup certDb 34099 [(28574,345), (32084,329), (7416,200), (34098,265), (7462,280), (5050,313), (7405,184), (6178,169), (994,161), (21747,137), (7348,512)] (by decide +kernel)
private theorem r34100 : OptReplay.Span certDb 34100 34101 :=
  OptReplay.advanceRup certDb 34100 [(7558,432), (23350,512)] (by decide +kernel)
private theorem r34101 : OptReplay.Span certDb 34101 34102 :=
  OptReplay.advanceRup certDb 34101 [(34061,252), (33622,228), (781,512)] (by decide +kernel)
private theorem r34102 : OptReplay.Span certDb 34102 34103 :=
  OptReplay.advanceRup certDb 34102 [(5365,191), (17516,167), (766,159), (1240,164), (1237,156), (17620,245), (34101,206), (888,199), (5352,223), (7389,512)] (by decide +kernel)
private theorem r34103 : OptReplay.Span certDb 34103 34104 :=
  OptReplay.advanceRup certDb 34103 [(34097,236), (1258,228), (34076,238), (33707,220), (5829,512)] (by decide +kernel)
private theorem r34104 : OptReplay.Span certDb 34104 34105 :=
  OptReplay.advanceRup certDb 34104 [(34077,236), (5776,223), (34059,512)] (by decide +kernel)
private theorem r34105 : OptReplay.Span certDb 34105 34106 :=
  OptReplay.advanceRup certDb 34105 [(22091,313), (574,353), (28524,305), (7405,184), (7431,224), (994,161), (5735,241), (14038,512)] (by decide +kernel)
private theorem r34106 : OptReplay.Span certDb 34106 34107 :=
  OptReplay.advanceRup certDb 34106 [(1261,236), (33642,149), (1234,150), (5945,167), (951,199), (822,247), (34069,223), (1255,220), (17538,173), (7389,190), (1243,174), (6113,512)] (by decide +kernel)
private theorem r34107 : OptReplay.Span certDb 34107 34108 :=
  OptReplay.advanceRup certDb 34107 [(5288,287), (27625,512)] (by decide +kernel)
private theorem r34108 : OptReplay.Span certDb 34108 34109 :=
  OptReplay.advanceRup certDb 34108 [(967,177), (974,145), (5752,241), (6132,185), (7361,232), (7371,152), (8625,512)] (by decide +kernel)
private theorem r34109 : OptReplay.Span certDb 34109 34110 :=
  OptReplay.advanceRup certDb 34109 [(7380,416), (14002,424), (345,512)] (by decide +kernel)
private theorem r34110 : OptReplay.Span certDb 34110 34111 :=
  OptReplay.advanceRup certDb 34110 [(17621,246), (5598,512)] (by decide +kernel)
private theorem r34111 : OptReplay.Span certDb 34111 34112 :=
  OptReplay.advanceRup certDb 34111 [(33951,15), (32550,95), (24308,6), (20410,512)] (by decide +kernel)
private theorem r34112 : OptReplay.Span certDb 34112 34113 :=
  OptReplay.advanceRup certDb 34112 [(996,161), (28493,505), (358,425), (163,489), (32260,433), (7442,248), (7559,440), (23607,241), (24418,496), (14037,480), (2094,512)] (by decide +kernel)
private theorem r34113 : OptReplay.Span certDb 34113 34114 :=
  OptReplay.advanceRup certDb 34113 [(996,161), (997,145), (34045,233), (7381,288), (5054,265), (4135,369), (14026,512)] (by decide +kernel)
private theorem r34114 : OptReplay.Span certDb 34114 34115 :=
  OptReplay.advanceRup certDb 34114 [(876,149), (782,189), (786,221), (5418,197), (33676,156), (7387,164), (8518,512)] (by decide +kernel)
private theorem r34115 : OptReplay.Span certDb 34115 34116 :=
  OptReplay.advanceRup certDb 34115 [(26481,401), (808,249), (34065,440), (7442,504), (3142,393), (23528,512)] (by decide +kernel)
private theorem r34116 : OptReplay.Span certDb 34116 34117 :=
  OptReplay.advanceRup certDb 34116 [(34077,231), (34095,512)] (by decide +kernel)
private theorem r34117 : OptReplay.Span certDb 34117 34118 :=
  OptReplay.advanceRup certDb 34117 [(34104,239), (34106,512)] (by decide +kernel)
private theorem r34118 : OptReplay.Span certDb 34118 34119 :=
  OptReplay.advanceRup certDb 34118 [(1234,148), (34117,215), (33642,238), (856,199), (17535,183), (23535,135), (7357,512)] (by decide +kernel)
private theorem r34119 : OptReplay.Span certDb 34119 34120 :=
  OptReplay.advanceRup certDb 34119 [(28468,345), (33730,313), (27489,377), (28492,265), (29419,329), (27315,305), (7405,184), (7443,248), (7416,200), (7401,176), (5550,512)] (by decide +kernel)
private theorem r34120 : OptReplay.Span certDb 34120 34121 :=
  OptReplay.advanceRup certDb 34120 [(23649,342), (3813,512)] (by decide +kernel)
private theorem r34121 : OptReplay.Span certDb 34121 34122 :=
  OptReplay.advanceRup certDb 34121 [(5074,335), (23102,512)] (by decide +kernel)
private theorem r34122 : OptReplay.Span certDb 34122 34123 :=
  OptReplay.advanceRup certDb 34122 [(7154,79), (1201,63), (1090,119), (33442,512)] (by decide +kernel)
private theorem r34123 : OptReplay.Span certDb 34123 34124 :=
  OptReplay.advanceRup certDb 34123 [(3779,335), (3776,343), (32341,512)] (by decide +kernel)
private theorem r34124 : OptReplay.Span certDb 34124 34125 :=
  OptReplay.advanceRup certDb 34124 [(20,509), (22567,418), (26533,429), (31996,512)] (by decide +kernel)
private theorem r34125 : OptReplay.Span certDb 34125 34126 :=
  OptReplay.advanceRup certDb 34125 [(1263,500), (1245,444), (1248,460), (34124,477), (1254,474), (17179,428), (1949,405), (18022,410), (33999,418), (1233,402), (2622,483), (24402,512)] (by decide +kernel)
private theorem r34126 : OptReplay.Span certDb 34126 34127 :=
  OptReplay.advanceRup certDb 34126 [(23644,460), (34124,512)] (by decide +kernel)
private theorem r34127 : OptReplay.Span certDb 34127 34128 :=
  OptReplay.advanceRup certDb 34127 [(1245,444), (1263,500), (34125,458), (32026,395), (34126,477), (1254,474), (17179,428), (31772,491), (1959,397), (25396,493), (1958,405), (16462,512)] (by decide +kernel)
private theorem r34128 : OptReplay.Span certDb 34128 34129 :=
  OptReplay.advanceRup certDb 34128 [(17708,453), (20104,477), (17156,429), (17179,512)] (by decide +kernel)
private theorem r34129 : OptReplay.Span certDb 34129 34130 :=
  OptReplay.advanceRup certDb 34129 [(1248,458), (24647,491), (25628,483), (1257,484), (31527,419), (28597,507), (23509,403), (25713,475), (1233,404), (19775,477), (1254,512)] (by decide +kernel)
private theorem r34130 : OptReplay.Span certDb 34130 34131 :=
  OptReplay.advanceRup certDb 34130 [(7297,34), (7280,26), (33471,106), (1184,19), (7241,59), (1245,444), (6384,123), (6834,67), (34127,498), (34129,460), (33983,493), (34128,512)] (by decide +kernel)
private theorem r34131 : OptReplay.Span certDb 34131 34132 :=
  OptReplay.advanceRup certDb 34131 [(21284,509), (24647,491), (25628,483), (8888,428), (1257,484), (1904,512)] (by decide +kernel)
private theorem r34132 : OptReplay.Span certDb 34132 34133 :=
  OptReplay.advanceRup certDb 34132 [(22582,466), (26533,429), (27415,427), (1242,512)] (by decide +kernel)
private theorem r34133 : OptReplay.Span certDb 34133 34134 :=
  OptReplay.advanceRup certDb 34133 [(7280,26), (33471,106), (6834,67), (1184,19), (7297,34), (7241,59), (6384,123), (1245,444), (34127,498), (34129,460), (34130,500), (34131,459), (34132,477), (1254,474), (17179,428), (26770,483), (1904,485), (1257,512)] (by decide +kernel)
private theorem r34134 : OptReplay.Span certDb 34134 34135 :=
  OptReplay.advanceRup certDb 34134 [(1263,500), (1248,460), (34132,477), (1254,474), (23043,396), (34031,429), (234,419), (31451,421), (1901,485), (17179,445), (8893,436), (7555,452), (25905,512)] (by decide +kernel)
private theorem r34135 : OptReplay.Span certDb 34135 34136 :=
  OptReplay.advanceRup certDb 34135 [(1263,500), (17182,428), (26533,461), (24503,493), (23576,437), (25321,419), (8897,452), (34030,512)] (by decide +kernel)
private theorem r34136 : OptReplay.Span certDb 34136 34137 :=
  OptReplay.advanceRup certDb 34136 [(7280,26), (33471,106), (7297,34), (6384,123), (7241,59), (1184,19), (6834,67), (34133,442), (34084,499), (1263,500), (34134,458), (26809,475), (1254,476), (34135,444), (23644,460), (1891,485), (31258,437), (26533,429), (21821,427), (1242,512)] (by decide +kernel)
private theorem r34137 : OptReplay.Span certDb 34137 34138 :=
  OptReplay.advanceRup certDb 34137 [(34094,237), (1261,238), (1234,148), (33648,206), (34089,231), (33580,247), (1258,228), (33651,157), (1237,158), (918,223), (33090,191), (1255,220), (19345,181), (8886,512)] (by decide +kernel)
private theorem r34138 : OptReplay.Span certDb 34138 34139 :=
  OptReplay.advanceRup certDb 34138 [(21633,236), (6071,221), (21624,223), (1255,512)] (by decide +kernel)
private theorem r34139 : OptReplay.Span certDb 34139 34140 :=
  OptReplay.advanceRup certDb 34139 [(822,247), (5945,167), (5946,159), (1240,164), (1237,156), (34138,181), (8895,228), (5992,173), (5968,221), (5989,189), (33685,237), (7397,512)] (by decide +kernel)
private theorem r34140 : OptReplay.Span certDb 34140 34141 :=
  OptReplay.advanceRup certDb 34140 [(5458,197), (5463,181), (7413,204), (33654,159), (5456,157), (1237,512)] (by decide +kernel)
private theorem r34141 : OptReplay.Span certDb 34141 34142 :=
  OptReplay.advanceRup certDb 34141 [(780,245), (1240,166), (7386,180), (5959,159), (5464,157), (1237,512)] (by decide +kernel)
private theorem r34142 : OptReplay.Span certDb 34142 34143 :=
  OptReplay.advanceRup certDb 34142 [(786,221), (1255,222), (34141,164), (5463,181), (34140,236), (33654,159), (34114,141), (8882,206), (5589,247), (33178,512)] (by decide +kernel)
private theorem r34143 : OptReplay.Span certDb 34143 34144 :=
  OptReplay.advanceRup certDb 34143 [(34142,228), (784,157), (5434,165), (1237,158), (1240,166), (5959,512)] (by decide +kernel)
private theorem r34144 : OptReplay.Span certDb 34144 34145 :=
  OptReplay.advanceRup certDb 34144 [(814,247), (1240,164), (7388,182), (5974,173), (5824,175), (1243,512)] (by decide +kernel)
private theorem r34145 : OptReplay.Span certDb 34145 34146 :=
  OptReplay.advanceRup certDb 34145 [(1258,228), (34144,166), (34019,164), (5806,223), (5961,221), (1255,512)] (by decide +kernel)
private theorem r34146 : OptReplay.Span certDb 34146 34147 :=
  OptReplay.advanceRup certDb 34146 [(814,247), (34145,213), (1252,214), (8904,222), (5796,512)] (by decide +kernel)
private theorem r34147 : OptReplay.Span certDb 34147 34148 :=
  OptReplay.advanceRup certDb 34147 [(1258,228), (34146,252), (784,157), (778,245), (1237,158), (5807,223), (1255,220), (5432,165), (33957,512)] (by decide +kernel)
private theorem r34148 : OptReplay.Span certDb 34148 34149 :=
  OptReplay.advanceRup certDb 34148 [(1258,228), (1240,166), (17517,172), (5975,157), (5662,245), (962,181), (1237,158), (1017,183), (17512,254), (5338,247), (16471,512)] (by decide +kernel)
private theorem r34149 : OptReplay.Span certDb 34149 34150 :=
  OptReplay.advanceRup certDb 34149 [(1258,228), (34148,164), (5974,173), (5961,221), (8889,190), (17517,167), (1255,222), (5607,247), (1001,183), (7388,512)] (by decide +kernel)
private theorem r34150 : OptReplay.Span certDb 34150 34151 :=
  OptReplay.advanceRup certDb 34150 [(34147,239), (34149,213), (1252,214), (951,199), (822,247), (7414,206), (32964,512)] (by decide +kernel)
private theorem r34151 : OptReplay.Span certDb 34151 34152 :=
  OptReplay.advanceRup certDb 34151 [(789,173), (5434,165), (1243,174), (1240,166), (6207,512)] (by decide +kernel)
private theorem r34152 : OptReplay.Span certDb 34152 34153 :=
  OptReplay.advanceRup certDb 34152 [(17552,190), (21802,157), (5786,159), (1237,512)] (by decide +kernel)
private theorem r34153 : OptReplay.Span certDb 34153 34154 :=
  OptReplay.advanceRup certDb 34153 [(1234,148), (856,199), (34017,247), (17535,183), (23535,135), (7357,214), (5776,223), (5782,175), (1255,220), (34059,237), (1243,172), (33696,228), (19345,181), (34152,213), (33967,252), (784,157), (1237,158), (8886,190), (5786,512)] (by decide +kernel)
private theorem r34154 : OptReplay.Span certDb 34154 34155 :=
  OptReplay.advanceRup certDb 34154 [(21802,236), (33639,512)] (by decide +kernel)
private theorem r34155 : OptReplay.Span certDb 34155 34156 :=
  OptReplay.advanceRup certDb 34155 [(1252,212), (963,181), (34154,157), (1237,158), (8886,190), (890,207), (894,183), (5954,175), (7398,512)] (by decide +kernel)
private theorem r34156 : OptReplay.Span certDb 34156 34157 :=
  OptReplay.advanceRup certDb 34156 [(5587,247), (5930,223), (8904,512)] (by decide +kernel)
private theorem r34157 : OptReplay.Span certDb 34157 34158 :=
  OptReplay.advanceRup certDb 34157 [(34156,159), (1237,156), (33639,237), (1009,189), (7397,172), (6208,165), (1240,166), (817,247), (5929,223), (8904,512)] (by decide +kernel)
private theorem r34158 : OptReplay.Span certDb 34158 34159 :=
  OptReplay.advanceRup certDb 34158 [(34155,214), (34157,212), (963,181), (965,133), (34154,157), (8886,190), (1237,158), (7355,228), (5955,167), (5976,165), (1240,512)] (by decide +kernel)
private theorem r34159 : OptReplay.Span certDb 34159 34160 :=
  OptReplay.advanceRup certDb 34159 [(33641,237), (5930,223), (5944,175), (1255,220), (1243,172), (32833,204), (5448,512)] (by decide +kernel)
private theorem r34160 : OptReplay.Span certDb 34160 34161 :=
  OptReplay.advanceRup certDb 34160 [(1237,156), (788,221), (1037,141), (1255,222), (8882,206), (915,512)] (by decide +kernel)
private theorem r34161 : OptReplay.Span certDb 34161 34162 :=
  OptReplay.advanceRup certDb 34161 [(1234,148), (34153,239), (34155,214), (34158,252), (34160,158), (766,255), (5930,223), (5944,175), (34159,228), (1255,220), (7399,190), (5432,165), (5955,167), (1240,512)] (by decide +kernel)
private theorem r34162 : OptReplay.Span certDb 34162 34163 :=
  OptReplay.advanceRup certDb 34162 [(1252,212), (963,181), (5976,165), (5977,157), (8886,190), (1240,166), (1237,158), (764,255), (5575,247), (6160,207), (1000,183), (17611,512)] (by decide +kernel)
private theorem r34163 : OptReplay.Span certDb 34163 34164 :=
  OptReplay.advanceRup certDb 34163 [(1258,228), (1237,156), (903,181), (5993,165), (5672,245), (1240,166), (34020,223), (34014,207), (8904,246), (7368,142), (815,512)] (by decide +kernel)
private theorem r34164 : OptReplay.Span certDb 34164 34165 :=
  OptReplay.advanceRup certDb 34164 [(5576,247), (5794,223), (8904,512)] (by decide +kernel)
private theorem r34165 : OptReplay.Span certDb 34165 34166 :=
  OptReplay.advanceRup certDb 34165 [(1258,228), (836,245), (963,181), (5976,165), (5977,157), (1240,166), (8886,190), (5575,247), (5812,183), (16471,512)] (by decide +kernel)
private theorem r34166 : OptReplay.Span certDb 34166 34167 :=
  OptReplay.advanceRup certDb 34166 [(963,181), (5976,165), (5977,157), (1240,166), (1237,158), (8886,190), (6160,207), (987,199), (7414,512)] (by decide +kernel)
private theorem r34167 : OptReplay.Span certDb 34167 34168 :=
  OptReplay.advanceRup certDb 34167 [(5631,247), (923,223), (8904,512)] (by decide +kernel)
private theorem r34168 : OptReplay.Span certDb 34168 34169 :=
  OptReplay.advanceRup certDb 34168 [(1237,158), (1252,214), (1258,228), (1240,166), (34167,191), (8886,180), (830,245), (7424,220), (32397,207), (7414,198), (916,223), (5615,247), (8904,512)] (by decide +kernel)
private theorem r34169 : OptReplay.Span certDb 34169 34170 :=
  OptReplay.advanceRup certDb 34169 [(1252,214), (1258,228), (1237,158), (34168,164), (902,181), (8886,190), (6107,199), (6102,207), (7414,512)] (by decide +kernel)
private theorem r34170 : OptReplay.Span certDb 34170 34171 :=
  OptReplay.advanceRup certDb 34170 [(1258,228), (34166,213), (1252,214), (34169,156), (903,181), (899,205), (5993,165), (5672,245), (7396,172), (32943,220), (1240,166), (34020,223), (32399,207), (8904,246), (7414,198), (5615,512)] (by decide +kernel)
private theorem r34171 : OptReplay.Span certDb 34171 34172 :=
  OptReplay.advanceRup certDb 34171 [(814,247), (5783,215), (33742,207), (763,255), (17535,183), (5793,159), (5792,167), (1252,212), (7425,222), (23535,135), (1237,156), (1240,164), (34054,236), (34063,181), (33700,229), (8895,512)] (by decide +kernel)
private theorem r34172 : OptReplay.Span certDb 34172 34173 :=
  OptReplay.advanceRup certDb 34172 [(822,247), (5945,167), (5946,159), (34139,252), (1240,164), (8895,180), (1237,156), (5476,512)] (by decide +kernel)
private theorem r34173 : OptReplay.Span certDb 34173 34174 :=
  OptReplay.advanceRup certDb 34173 [(1237,158), (7355,132), (34070,222), (964,173), (33624,512)] (by decide +kernel)
private theorem r34174 : OptReplay.Span certDb 34174 34175 :=
  OptReplay.advanceRup certDb 34174 [(1240,166), (17517,172), (962,181), (6057,221), (6127,189), (7386,244), (1255,222), (7387,196), (5932,207), (8569,141), (8882,512)] (by decide +kernel)
private theorem r34175 : OptReplay.Span certDb 34175 34176 :=
  OptReplay.advanceRup certDb 34175 [(5589,207), (33360,191), (8889,172), (5691,245), (33620,512)] (by decide +kernel)
private theorem r34176 : OptReplay.Span certDb 34176 34177 :=
  OptReplay.advanceRup certDb 34176 [(17517,172), (6056,221), (5691,245), (1255,222), (33620,206), (5932,512)] (by decide +kernel)
private theorem r34177 : OptReplay.Span certDb 34177 34178 :=
  OptReplay.advanceRup certDb 34177 [(34174,164), (34175,247), (34176,167), (8895,180), (6054,221), (33633,190), (33085,141), (22850,512)] (by decide +kernel)
private theorem r34178 : OptReplay.Span certDb 34178 34179 :=
  OptReplay.advanceRup certDb 34178 [(34177,158), (5959,167), (33654,180), (1240,164), (33625,237), (21633,512)] (by decide +kernel)
private theorem r34179 : OptReplay.Span certDb 34179 34180 :=
  OptReplay.advanceRup certDb 34179 [(34172,215), (1252,212), (34143,253), (34173,156), (34178,512)] (by decide +kernel)
private theorem r34180 : OptReplay.Span certDb 34180 34181 :=
  OptReplay.advanceRup certDb 34180 [(5946,159), (34139,252), (1237,156), (784,512)] (by decide +kernel)
private theorem r34181 : OptReplay.Span certDb 34181 34182 :=
  OptReplay.advanceRup certDb 34181 [(34070,222), (5959,167), (33624,172), (1240,164), (5974,512)] (by decide +kernel)
private theorem r34182 : OptReplay.Span certDb 34182 34183 :=
  OptReplay.advanceRup certDb 34182 [(34179,228), (34180,215), (1252,212), (34143,253), (34181,159), (1237,156), (5962,221), (5975,173), (33685,237), (17517,167), (7397,188), (1240,164), (5989,512)] (by decide +kernel)
private theorem r34183 : OptReplay.Span certDb 34183 34184 :=
  OptReplay.advanceRup certDb 34183 [(34171,239), (34182,512)] (by decide +kernel)
private theorem r34184 : OptReplay.Span certDb 34184 34185 :=
  OptReplay.advanceRup certDb 34184 [(34183,231), (1258,228), (34147,239), (34150,252), (784,157), (1237,158), (34151,213), (1252,214), (951,199), (6104,207), (7414,512)] (by decide +kernel)
private theorem r34185 : OptReplay.Span certDb 34185 34186 :=
  OptReplay.advanceRup certDb 34185 [(1240,166), (5956,191), (1246,188), (5866,181), (5643,245), (7386,512)] (by decide +kernel)
private theorem r34186 : OptReplay.Span certDb 34186 34187 :=
  OptReplay.advanceRup certDb 34186 [(7355,132), (33640,149), (5863,205), (1032,141), (7366,220), (5849,189), (6054,181), (7374,512)] (by decide +kernel)
private theorem r34187 : OptReplay.Span certDb 34187 34188 :=
  OptReplay.advanceRup certDb 34187 [(34186,156), (933,221), (8613,133), (34057,206), (1255,222), (33835,247), (33178,512)] (by decide +kernel)
private theorem r34188 : OptReplay.Span certDb 34188 34189 :=
  OptReplay.advanceRup certDb 34188 [(34187,189), (1246,190), (5596,247), (5956,167), (8895,512)] (by decide +kernel)
private theorem r34189 : OptReplay.Span certDb 34189 34190 :=
  OptReplay.advanceRup certDb 34189 [(1005,189), (6054,221), (33085,141), (1246,190), (22850,512)] (by decide +kernel)
private theorem r34190 : OptReplay.Span certDb 34190 34191 :=
  OptReplay.advanceRup certDb 34190 [(34186,156), (34189,181), (33654,159), (34188,512)] (by decide +kernel)
private theorem r34191 : OptReplay.Span certDb 34191 34192 :=
  OptReplay.advanceRup certDb 34191 [(34190,252), (5461,189), (34114,141), (5415,221), (1246,190), (22850,512)] (by decide +kernel)
private theorem r34192 : OptReplay.Span certDb 34192 34193 :=
  OptReplay.advanceRup certDb 34192 [(34185,164), (34191,512)] (by decide +kernel)
private theorem r34193 : OptReplay.Span certDb 34193 34194 :=
  OptReplay.advanceRup certDb 34193 [(34192,213), (1252,214), (822,247), (5945,167), (1240,164), (17520,253), (8895,180), (8904,222), (1005,189), (6029,191), (1246,512)] (by decide +kernel)
private theorem r34194 : OptReplay.Span certDb 34194 34195 :=
  OptReplay.advanceRup certDb 34194 [(5838,189), (5846,141), (1246,190), (22850,512)] (by decide +kernel)
private theorem r34195 : OptReplay.Span certDb 34195 34196 :=
  OptReplay.advanceRup certDb 34195 [(814,247), (1252,214), (5796,223), (1255,220), (8904,252), (787,512)] (by decide +kernel)
private theorem r34196 : OptReplay.Span certDb 34196 34197 :=
  OptReplay.advanceRup certDb 34196 [(1258,228), (1240,166), (34019,252), (5806,223), (787,221), (1255,512)] (by decide +kernel)
private theorem r34197 : OptReplay.Span certDb 34197 34198 :=
  OptReplay.advanceRup certDb 34197 [(1258,228), (863,191), (1246,188), (34195,212), (34196,164), (5442,253), (5961,221), (904,133), (1255,222), (8877,158), (5807,512)] (by decide +kernel)
private theorem r34198 : OptReplay.Span certDb 34198 34199 :=
  OptReplay.advanceRup certDb 34198 [(1252,214), (951,199), (822,247), (7414,206), (32964,512)] (by decide +kernel)
private theorem r34199 : OptReplay.Span certDb 34199 34200 :=
  OptReplay.advanceRup certDb 34199 [(1258,230), (34017,247), (1252,214), (33967,252), (5776,223), (1255,220), (787,189), (5453,181), (1246,190), (8895,166), (5785,512)] (by decide +kernel)
private theorem r34200 : OptReplay.Span certDb 34200 34201 :=
  OptReplay.advanceRup certDb 34200 [(1258,230), (34017,247), (34199,212), (836,245), (963,181), (7386,164), (8895,166), (6129,189), (5785,191), (1246,512)] (by decide +kernel)
private theorem r34201 : OptReplay.Span certDb 34201 34202 :=
  OptReplay.advanceRup certDb 34201 [(34017,247), (1252,214), (33967,252), (5776,223), (5443,189), (1255,220), (1246,190), (5432,165), (5785,167), (1240,512)] (by decide +kernel)
private theorem r34202 : OptReplay.Span certDb 34202 34203 :=
  OptReplay.advanceRup certDb 34202 [(34201,212), (5976,165), (1240,166), (5785,191), (5778,223), (1246,188), (1255,220), (6053,512)] (by decide +kernel)
private theorem r34203 : OptReplay.Span certDb 34203 34204 :=
  OptReplay.advanceRup certDb 34203 [(1240,166), (33706,175), (34020,215), (6047,183), (7398,512)] (by decide +kernel)
private theorem r34204 : OptReplay.Span certDb 34204 34205 :=
  OptReplay.advanceRup certDb 34204 [(32667,62), (6538,71), (6478,111), (13987,512)] (by decide +kernel)
private theorem r34205 : OptReplay.Span certDb 34205 34206 :=
  OptReplay.advanceRup certDb 34205 [(1079,111), (6552,71), (13987,512)] (by decide +kernel)
private theorem r34206 : OptReplay.Span certDb 34206 34207 :=
  OptReplay.advanceRup certDb 34206 [(5672,157), (830,181), (8886,512)] (by decide +kernel)
private theorem r34207 : OptReplay.Span certDb 34207 34208 :=
  OptReplay.advanceRup certDb 34207 [(5795,223), (5569,247), (8904,512)] (by decide +kernel)
private theorem r34208 : OptReplay.Span certDb 34208 34209 :=
  OptReplay.advanceRup certDb 34208 [(905,157), (8644,181), (8886,512)] (by decide +kernel)
private theorem r34209 : OptReplay.Span certDb 34209 34210 :=
  OptReplay.advanceRup certDb 34209 [(6074,157), (21633,181), (8886,512)] (by decide +kernel)
private theorem r34210 : OptReplay.Span certDb 34210 34211 :=
  OptReplay.advanceRup certDb 34210 [(5860,157), (33647,512)] (by decide +kernel)
private theorem r34211 : OptReplay.Span certDb 34211 34212 :=
  OptReplay.advanceRup certDb 34211 [(6069,157), (6068,181), (8886,512)] (by decide +kernel)
private theorem r34212 : OptReplay.Span certDb 34212 34213 :=
  OptReplay.advanceRup certDb 34212 [(7405,184), (14040,216), (942,512)] (by decide +kernel)
private theorem r34213 : OptReplay.Span certDb 34213 34214 :=
  OptReplay.advanceRup certDb 34213 [(997,145), (970,209), (31926,329), (714,305), (7416,200), (14053,168), (939,217), (811,249), (6178,185), (983,177), (7421,240), (7371,152), (8588,512)] (by decide +kernel)
private theorem r34214 : OptReplay.Span certDb 34214 34215 :=
  OptReplay.advanceRup certDb 34214 [(664,335), (553,359), (13987,512)] (by decide +kernel)
private theorem r34215 : OptReplay.Span certDb 34215 34216 :=
  OptReplay.advanceRup certDb 34215 [(997,145), (970,209), (4493,281), (4472,305), (14053,168), (7377,152), (14031,184), (8591,512)] (by decide +kernel)
private theorem r34216 : OptReplay.Span certDb 34216 34217 :=
  OptReplay.advanceRup certDb 34216 [(6551,71), (6484,111), (13987,512)] (by decide +kernel)
private theorem r34217 : OptReplay.Span certDb 34217 34218 :=
  OptReplay.advanceRup certDb 34217 [(1147,95), (1128,103), (1167,87), (7271,6), (34184,30), (7145,512)] (by decide +kernel)
private theorem r34218 : OptReplay.Span certDb 34218 34219 :=
  OptReplay.advanceRup certDb 34218 [(863,191), (34197,230), (5792,167), (7389,512)] (by decide +kernel)
private theorem r34219 : OptReplay.Span certDb 34219 34220 :=
  OptReplay.advanceRup certDb 34219 [(1255,220), (29482,199), (34218,239), (1261,236), (5829,229), (1258,230), (34193,512)] (by decide +kernel)
private theorem r34220 : OptReplay.Span certDb 34220 34221 :=
  OptReplay.advanceRup certDb 34220 [(34197,230), (5783,512)] (by decide +kernel)
private theorem r34221 : OptReplay.Span certDb 34221 34222 :=
  OptReplay.advanceRup certDb 34221 [(34220,239), (951,199), (915,207), (6035,167), (6029,191), (7414,230), (1240,164), (1246,188), (34193,228), (5838,512)] (by decide +kernel)
private theorem r34222 : OptReplay.Span certDb 34222 34223 :=
  OptReplay.advanceRup certDb 34222 [(963,181), (836,245), (965,133), (34200,228), (34202,231), (5976,165), (8877,158), (1240,166), (34014,207), (34203,223), (1255,220), (6053,189), (30384,183), (1246,190), (33709,246), (5631,512)] (by decide +kernel)
private theorem r34223 : OptReplay.Span certDb 34223 34224 :=
  OptReplay.advanceRup certDb 34223 [(34222,239), (1261,236), (30851,220), (5851,512)] (by decide +kernel)
private theorem r34224 : OptReplay.Span certDb 34224 34225 :=
  OptReplay.advanceRup certDb 34224 [(5794,191), (1246,188), (1007,181), (5990,165), (33584,245), (1240,166), (34020,512)] (by decide +kernel)
private theorem r34225 : OptReplay.Span certDb 34225 34226 :=
  OptReplay.advanceRup certDb 34225 [(1234,148), (1147,95), (1128,103), (1167,87), (7271,6), (7145,31), (34161,231), (1258,228), (34076,238), (784,157), (778,245), (5445,181), (34162,214), (1237,158), (8886,190), (5618,247), (1000,183), (923,223), (16471,164), (1255,220), (5432,512)] (by decide +kernel)
private theorem r34226 : OptReplay.Span certDb 34226 34227 :=
  OptReplay.advanceRup certDb 34226 [(5420,237), (5435,229), (1261,238), (34200,512)] (by decide +kernel)
private theorem r34227 : OptReplay.Span certDb 34227 34228 :=
  OptReplay.advanceRup certDb 34227 [(34226,213), (1252,214), (34200,228), (34202,231), (778,245), (5445,181), (5443,189), (34224,223), (1246,190), (1255,220), (5568,247), (5812,183), (5432,165), (16471,512)] (by decide +kernel)
private theorem r34228 : OptReplay.Span certDb 34228 34229 :=
  OptReplay.advanceRup certDb 34228 [(25186,499), (31772,459), (26780,461), (1248,512)] (by decide +kernel)
private theorem r34229 : OptReplay.Span certDb 34229 34230 :=
  OptReplay.advanceRup certDb 34229 [(7469,270), (33613,263), (4954,327), (32381,367), (7507,512)] (by decide +kernel)
private theorem r34230 : OptReplay.Span certDb 34230 34231 :=
  OptReplay.advanceRup certDb 34230 [(814,247), (863,191), (1264,244), (33321,207), (1246,188), (33322,221), (1249,204), (32885,229), (1255,222), (33323,181), (8895,166), (5806,512)] (by decide +kernel)
private theorem r34231 : OptReplay.Span certDb 34231 34232 :=
  OptReplay.advanceRup certDb 34231 [(7443,248), (33750,512)] (by decide +kernel)
private theorem r34232 : OptReplay.Span certDb 34232 34233 :=
  OptReplay.advanceRup certDb 34232 [(1249,204), (869,173), (5641,213), (5645,181), (8889,190), (32855,512)] (by decide +kernel)
private theorem r34233 : OptReplay.Span certDb 34233 34234 :=
  OptReplay.advanceRup certDb 34233 [(1255,222), (951,199), (6035,167), (6029,191), (8895,180), (33139,512)] (by decide +kernel)
private theorem r34234 : OptReplay.Span certDb 34234 34235 :=
  OptReplay.advanceRup certDb 34234 [(1249,204), (5399,173), (780,213), (5398,181), (32881,183), (16476,512)] (by decide +kernel)
private theorem r34235 : OptReplay.Span certDb 34235 34236 :=
  OptReplay.advanceRup certDb 34235 [(28038,461), (27,469), (25461,512)] (by decide +kernel)
private theorem r34236 : OptReplay.Span certDb 34236 34237 :=
  OptReplay.advanceRup certDb 34236 [(33393,221), (1255,222), (32914,512)] (by decide +kernel)
private theorem r34237 : OptReplay.Span certDb 34237 34238 :=
  OptReplay.advanceRup certDb 34237 [(33501,287), (631,263), (28567,279), (32543,367), (13954,512)] (by decide +kernel)
private theorem r34238 : OptReplay.Span certDb 34238 34239 :=
  OptReplay.advanceRup certDb 34238 [(16475,444), (8900,452), (221,512)] (by decide +kernel)
private theorem r34239 : OptReplay.Span certDb 34239 34240 :=
  OptReplay.advanceRup certDb 34239 [(1254,476), (1242,428), (34238,492), (2255,413), (18240,512)] (by decide +kernel)
private theorem r34240 : OptReplay.Span certDb 34240 34241 :=
  OptReplay.advanceRup certDb 34240 [(1254,476), (21380,418), (1242,428), (33907,483), (1257,484), (33874,421), (34239,458), (21322,468), (23508,493), (23828,445), (16475,512)] (by decide +kernel)
private theorem r34241 : OptReplay.Span certDb 34241 34242 :=
  OptReplay.advanceRup certDb 34241 [(970,209), (996,161), (7419,464), (7380,416), (32710,408), (33968,512)] (by decide +kernel)
private theorem r34242 : OptReplay.Span certDb 34242 34243 :=
  OptReplay.advanceRup certDb 34242 [(21378,256), (7346,128), (26490,273), (997,145), (7370,512)] (by decide +kernel)
private theorem r34243 : OptReplay.Span certDb 34243 34244 :=
  OptReplay.advanceRup certDb 34243 [(1251,468), (31996,428), (23508,493), (33906,427), (1260,490), (27317,451), (21385,458), (21381,402), (32031,512)] (by decide +kernel)
private theorem r34244 : OptReplay.Span certDb 34244 34245 :=
  OptReplay.advanceRup certDb 34244 [(1239,418), (34243,508), (16942,507), (33930,427), (32645,459), (21385,512)] (by decide +kernel)
private theorem r34245 : OptReplay.Span certDb 34245 34246 :=
  OptReplay.advanceRup certDb 34245 [(16942,509), (22389,458), (22399,402), (32031,512)] (by decide +kernel)
private theorem r34246 : OptReplay.Span certDb 34246 34247 :=
  OptReplay.advanceRup certDb 34246 [(943,161), (939,201), (910,225), (21815,241), (14071,488), (7382,176), (163,393), (23759,137), (7359,512)] (by decide +kernel)
private theorem r34247 : OptReplay.Span certDb 34247 34248 :=
  OptReplay.advanceRup certDb 34247 [(28343,412), (29,512)] (by decide +kernel)
private theorem r34248 : OptReplay.Span certDb 34248 34249 :=
  OptReplay.advanceRup certDb 34248 [(25946,451), (27415,427), (28552,490), (25785,483), (21380,418), (26607,475), (156,403), (20426,499), (2377,459), (1233,404), (8903,468), (18528,493), (261,453), (8900,512)] (by decide +kernel)
private theorem r34249 : OptReplay.Span certDb 34249 34250 :=
  OptReplay.advanceRup certDb 34249 [(7298,58), (26022,83), (27415,427), (21450,476), (25946,451), (1242,428), (34247,509), (34248,394), (32586,411), (33886,420), (1236,412), (24221,501), (2778,405), (24511,512)] (by decide +kernel)
private theorem r34250 : OptReplay.Span certDb 34250 34251 :=
  OptReplay.advanceRup certDb 34250 [(156,403), (23512,512)] (by decide +kernel)
private theorem r34251 : OptReplay.Span certDb 34251 34252 :=
  OptReplay.advanceRup certDb 34251 [(4719,353), (31091,305), (21390,512)] (by decide +kernel)
private theorem r34252 : OptReplay.Span certDb 34252 34253 :=
  OptReplay.advanceRup certDb 34252 [(7278,270), (32522,367), (460,279), (13954,512)] (by decide +kernel)
private theorem r34253 : OptReplay.Span certDb 34253 34254 :=
  OptReplay.advanceRup certDb 34253 [(33447,31), (33442,512)] (by decide +kernel)
private theorem r34254 : OptReplay.Span certDb 34254 34255 :=
  OptReplay.advanceRup certDb 34254 [(17282,7), (7321,102), (13952,30), (6907,47), (31853,86), (32550,95), (1133,55), (1052,127), (6876,23), (33767,512)] (by decide +kernel)
private theorem r34255 : OptReplay.Span certDb 34255 34256 :=
  OptReplay.advanceRup certDb 34255 [(34018,465), (29417,265), (22091,313), (28524,305), (7460,392), (7500,440), (21379,432), (19406,512)] (by decide +kernel)
private theorem r34256 : OptReplay.Span certDb 34256 34257 :=
  OptReplay.advanceRup certDb 34256 [(7511,344), (4695,353), (25378,512)] (by decide +kernel)
private theorem r34257 : OptReplay.Span certDb 34257 34258 :=
  OptReplay.advanceRup certDb 34257 [(17560,361), (32591,345), (7503,352), (25748,512)] (by decide +kernel)
private theorem r34258 : OptReplay.Span certDb 34258 34259 :=
  OptReplay.advanceRup certDb 34258 [(358,425), (32255,433), (7558,464), (33988,489), (2091,481), (7566,512)] (by decide +kernel)
private theorem r34259 : OptReplay.Span certDb 34259 34260 :=
  OptReplay.advanceRup certDb 34259 [(918,159), (1237,156), (5640,237), (5683,149), (1261,238), (1234,150), (5800,512)] (by decide +kernel)
private theorem r34260 : OptReplay.Span certDb 34260 34261 :=
  OptReplay.advanceRup certDb 34260 [(918,159), (5580,231), (5602,151), (1237,156), (8877,132), (1234,148), (1038,512)] (by decide +kernel)
private theorem r34261 : OptReplay.Span certDb 34261 34262 :=
  OptReplay.advanceRup certDb 34261 [(814,239), (5626,159), (1261,236), (29611,512)] (by decide +kernel)
private theorem r34262 : OptReplay.Span certDb 34262 34263 :=
  OptReplay.advanceRup certDb 34262 [(5741,217), (21798,137), (14017,512)] (by decide +kernel)
private theorem r34263 : OptReplay.Span certDb 34263 34264 :=
  OptReplay.advanceRup certDb 34263 [(837,165), (5654,237), (1240,166), (1261,238), (5806,512)] (by decide +kernel)
private theorem r34264 : OptReplay.Span certDb 34264 34265 :=
  OptReplay.advanceRup certDb 34264 [(777,237), (5412,149), (1261,238), (1234,150), (5800,512)] (by decide +kernel)
private theorem r34265 : OptReplay.Span certDb 34265 34266 :=
  OptReplay.advanceRup certDb 34265 [(34260,252), (5601,175), (5562,239), (1243,172), (1261,236), (783,512)] (by decide +kernel)
private theorem r34266 : OptReplay.Span certDb 34266 34267 :=
  OptReplay.advanceRup certDb 34266 [(6083,161), (6077,185), (32809,512)] (by decide +kernel)
private theorem r34267 : OptReplay.Span certDb 34267 34268 :=
  OptReplay.advanceRup certDb 34267 [(938,193), (5900,233), (7408,196), (7434,236), (872,512)] (by decide +kernel)
private theorem r34268 : OptReplay.Span certDb 34268 34269 :=
  OptReplay.advanceRup certDb 34268 [(27,509), (25132,445), (26175,512)] (by decide +kernel)
private theorem r34269 : OptReplay.Span certDb 34269 34270 :=
  OptReplay.advanceRup certDb 34269 [(1251,468), (1260,490), (17124,429), (1242,426), (34268,477), (1254,474), (19423,396), (2362,451), (21635,509), (21381,402), (23225,404), (27675,512)] (by decide +kernel)
private theorem r34270 : OptReplay.Span certDb 34270 34271 :=
  OptReplay.advanceRup certDb 34270 [(693,289), (28492,265), (27315,305), (33730,313), (7478,416), (21379,432), (7500,440), (201,481), (23589,512)] (by decide +kernel)
private theorem r34271 : OptReplay.Span certDb 34271 34272 :=
  OptReplay.advanceRup certDb 34271 [(362,417), (34258,497), (33988,489), (7478,288), (7522,368), (7520,360), (4085,512)] (by decide +kernel)
private theorem r34272 : OptReplay.Span certDb 34272 34273 :=
  OptReplay.advanceRup certDb 34272 [(7522,368), (7538,488), (4156,313), (2434,441), (7500,512)] (by decide +kernel)
private theorem r34273 : OptReplay.Span certDb 34273 34274 :=
  OptReplay.advanceRup certDb 34273 [(33051,247), (918,159), (915,215), (1264,244), (1237,156), (1252,212), (836,149), (33061,151), (1234,512)] (by decide +kernel)
private theorem r34274 : OptReplay.Span certDb 34274 34275 :=
  OptReplay.advanceRup certDb 34274 [(32990,220), (1252,214), (32935,246), (33057,512)] (by decide +kernel)
private theorem r34275 : OptReplay.Span certDb 34275 34276 :=
  OptReplay.advanceRup certDb 34275 [(836,149), (1234,150), (32868,159), (33061,157), (1237,512)] (by decide +kernel)
private theorem r34276 : OptReplay.Span certDb 34276 34277 :=
  OptReplay.advanceRup certDb 34276 [(5624,175), (5589,231), (1243,172), (1258,228), (17244,512)] (by decide +kernel)
private theorem r34277 : OptReplay.Span certDb 34277 34278 :=
  OptReplay.advanceRup certDb 34277 [(28972,95), (32371,23), (7281,14), (7083,87), (33951,55), (30320,127), (7330,512)] (by decide +kernel)
private theorem r34278 : OptReplay.Span certDb 34278 34279 :=
  OptReplay.advanceRup certDb 34278 [(7469,334), (31243,278), (4215,512)] (by decide +kernel)
private theorem r34279 : OptReplay.Span certDb 34279 34280 :=
  OptReplay.advanceRup certDb 34279 [(5055,281), (4136,369), (7476,408), (7522,496), (2069,512)] (by decide +kernel)
private theorem r34280 : OptReplay.Span certDb 34280 34281 :=
  OptReplay.advanceRup certDb 34280 [(507,367), (755,279), (13954,512)] (by decide +kernel)
private theorem r34281 : OptReplay.Span certDb 34281 34282 :=
  OptReplay.advanceRup certDb 34281 [(554,359), (4229,335), (13987,512)] (by decide +kernel)
private theorem r34282 : OptReplay.Span certDb 34282 34283 :=
  OptReplay.advanceRup certDb 34282 [(1260,490), (34245,507), (26022,83), (17098,469), (1251,466), (31642,483), (21322,459), (27415,427), (34249,443), (34238,512)] (by decide +kernel)
private theorem r34283 : OptReplay.Span certDb 34283 34284 :=
  OptReplay.advanceRup certDb 34283 [(1260,490), (1254,474), (26607,443), (31772,459), (1236,410), (21303,461), (2365,427), (2367,403), (7543,396), (1242,428), (16475,444), (1233,404), (3165,512)] (by decide +kernel)
private theorem r34284 : OptReplay.Span certDb 34284 34285 :=
  OptReplay.advanceRup certDb 34284 [(1260,490), (34245,507), (26022,83), (34282,477), (1254,474), (34283,412), (342,405), (323,445), (1233,402), (21708,512)] (by decide +kernel)
private theorem r34285 : OptReplay.Span certDb 34285 34286 :=
  OptReplay.advanceRup certDb 34285 [(1095,51), (1061,123), (1096,35), (24608,19), (18102,58), (6621,27), (6617,67), (26022,83), (7269,2), (6779,107), (1260,490), (34245,507), (34283,476), (23487,11), (34284,437), (7563,428), (21640,421), (1239,418), (20398,442), (23230,466), (34249,512)] (by decide +kernel)
private theorem r34286 : OptReplay.Span certDb 34286 34287 :=
  OptReplay.advanceRup certDb 34286 [(1095,51), (1096,35), (1061,123), (24608,19), (18102,58), (6621,27), (6617,67), (26022,83), (7269,2), (23487,11), (6779,107), (34284,437), (1260,490), (34245,507), (18151,483), (34283,476), (34285,444), (25132,421), (221,453), (1239,418), (8900,458), (23230,466), (2927,443), (28353,512)] (by decide +kernel)
private theorem r34287 : OptReplay.Span certDb 34287 34288 :=
  OptReplay.advanceRup certDb 34287 [(1260,490), (34245,507), (26022,83), (224,445), (7563,428), (21640,421), (1239,418), (23230,466), (28426,427), (34249,443), (16475,512)] (by decide +kernel)
private theorem r34288 : OptReplay.Span certDb 34288 34289 :=
  OptReplay.advanceRup certDb 34288 [(34244,420), (34269,512)] (by decide +kernel)
private theorem r34289 : OptReplay.Span certDb 34289 34290 :=
  OptReplay.advanceRup certDb 34289 [(1095,51), (1061,123), (1096,35), (24608,19), (18102,58), (6617,67), (26022,83), (7269,2), (6779,107), (1260,490), (34245,507), (23487,11), (6621,27), (34286,412), (34287,477), (1254,474), (31772,459), (26607,443), (34288,466), (27415,427), (2358,395), (2334,483), (1242,428), (21380,418), (16475,444), (8900,452), (22672,501), (18404,512)] (by decide +kernel)
private theorem r34290 : OptReplay.Span certDb 34290 34291 :=
  OptReplay.advanceRup certDb 34290 [(34289,508), (1095,51), (1061,123), (1096,35), (24608,19), (18102,58), (6617,67), (26022,83), (7269,2), (6779,107), (1260,490), (23487,11), (6621,27), (33884,421), (27,469), (29,413), (1239,418), (1251,466), (28426,427), (34249,443), (1242,428), (27933,484), (1463,453), (1468,437), (28353,512)] (by decide +kernel)
private theorem r34291 : OptReplay.Span certDb 34291 34292 :=
  OptReplay.advanceRup certDb 34291 [(1095,51), (1061,123), (1096,35), (24608,19), (18102,58), (6617,67), (26022,83), (7269,2), (6779,107), (23487,11), (6621,27), (1260,490), (34289,508), (34290,477), (1254,474), (31772,459), (26607,443), (34288,466), (27415,427), (2334,483), (2357,403), (1242,428), (8900,452), (1233,404), (1514,512)] (by decide +kernel)
private theorem r34292 : OptReplay.Span certDb 34292 34293 :=
  OptReplay.advanceRup certDb 34292 [(24503,501), (2325,405), (24511,512)] (by decide +kernel)
private theorem r34293 : OptReplay.Span certDb 34293 34294 :=
  OptReplay.advanceRup certDb 34293 [(26222,468), (18155,403), (19571,405), (1233,512)] (by decide +kernel)
private theorem r34294 : OptReplay.Span certDb 34294 34295 :=
  OptReplay.advanceRup certDb 34294 [(33901,402), (31519,512)] (by decide +kernel)
private theorem r34295 : OptReplay.Span certDb 34295 34296 :=
  OptReplay.advanceRup certDb 34295 [(25396,445), (341,421), (2311,453), (7555,512)] (by decide +kernel)
private theorem r34296 : OptReplay.Span certDb 34296 34297 :=
  OptReplay.advanceRup certDb 34296 [(1236,410), (34293,428), (25396,445), (34295,437), (7548,404), (26202,468), (19571,512)] (by decide +kernel)
private theorem r34297 : OptReplay.Span certDb 34297 34298 :=
  OptReplay.advanceRup certDb 34297 [(19457,441), (7520,360), (7559,424), (4495,257), (34023,385), (21378,512)] (by decide +kernel)
private theorem r34298 : OptReplay.Span certDb 34298 34299 :=
  OptReplay.advanceRup certDb 34298 [(358,425), (25784,464), (7559,440), (2963,512)] (by decide +kernel)
private theorem r34299 : OptReplay.Span certDb 34299 34300 :=
  OptReplay.advanceRup certDb 34299 [(24397,409), (66,465), (7476,280), (7510,336), (5055,512)] (by decide +kernel)
private theorem r34300 : OptReplay.Span certDb 34300 34301 :=
  OptReplay.advanceRup certDb 34300 [(23669,107), (21946,458), (1260,490), (148,483), (24647,499), (34245,507), (31772,475), (32031,403), (23233,466), (21382,410), (21384,418), (1233,404), (19933,443), (27415,427), (32373,428), (24241,444), (321,437), (326,413), (28340,512)] (by decide +kernel)
private theorem r34301 : OptReplay.Span certDb 34301 34302 :=
  OptReplay.advanceRup certDb 34301 [(23669,107), (31569,461), (24503,501), (34292,437), (1248,458), (24511,404), (2329,421), (2332,389), (2330,413), (1239,418), (28727,443), (1236,410), (28340,402), (3060,427), (19967,467), (8892,512)] (by decide +kernel)
private theorem r34302 : OptReplay.Span certDb 34302 34303 :=
  OptReplay.advanceRup certDb 34302 [(1233,404), (26011,512)] (by decide +kernel)
private theorem r34303 : OptReplay.Span certDb 34303 34304 :=
  OptReplay.advanceRup certDb 34303 [(21470,459), (18183,461), (1248,512)] (by decide +kernel)
private theorem r34304 : OptReplay.Span certDb 34304 34305 :=
  OptReplay.advanceRup certDb 34304 [(16942,507), (21946,458), (1260,490), (31772,475), (23233,466), (1254,476), (27415,427), (29,413), (1242,428), (28342,512)] (by decide +kernel)
private theorem r34305 : OptReplay.Span certDb 34305 34306 :=
  OptReplay.advanceRup certDb 34305 [(24358,445), (27,469), (27726,460), (21449,420), (25424,512)] (by decide +kernel)
private theorem r34306 : OptReplay.Span certDb 34306 34307 :=
  OptReplay.advanceRup certDb 34306 [(31078,288), (4173,512)] (by decide +kernel)
private theorem r34307 : OptReplay.Span certDb 34307 34308 :=
  OptReplay.advanceRup certDb 34307 [(5480,201), (5486,185), (7416,206), (7405,190), (6038,512)] (by decide +kernel)
private theorem r34308 : OptReplay.Span certDb 34308 34309 :=
  OptReplay.advanceRup certDb 34308 [(33573,245), (34116,236), (822,215), (814,239), (1252,212), (34103,230), (33599,207), (5599,159), (5596,191), (1237,156), (34101,512)] (by decide +kernel)
private theorem r34309 : OptReplay.Span certDb 34309 34310 :=
  OptReplay.advanceRup certDb 34309 [(7508,328), (32269,344), (618,512)] (by decide +kernel)
private theorem r34310 : OptReplay.Span certDb 34310 34311 :=
  OptReplay.advanceRup certDb 34310 [(27225,103), (25741,15), (6753,111), (6325,127), (25993,512)] (by decide +kernel)
private theorem r34311 : OptReplay.Span certDb 34311 34312 :=
  OptReplay.advanceRup certDb 34311 [(26750,95), (7300,70), (1108,79), (6748,31), (33056,512)] (by decide +kernel)
private theorem r34312 : OptReplay.Span certDb 34312 34313 :=
  OptReplay.advanceRup certDb 34312 [(371,385), (369,401), (7346,128), (7369,144), (1044,512)] (by decide +kernel)
private theorem r34313 : OptReplay.Span certDb 34313 34314 :=
  OptReplay.advanceRup certDb 34313 [(23655,461), (25396,445), (33947,477), (31577,436), (34295,512)] (by decide +kernel)
private theorem r34314 : OptReplay.Span certDb 34314 34315 :=
  OptReplay.advanceRup certDb 34314 [(23136,445), (23993,485), (1245,442), (1257,482), (2008,512)] (by decide +kernel)
private theorem r34315 : OptReplay.Span certDb 34315 34316 :=
  OptReplay.advanceRup certDb 34315 [(24790,345), (742,289), (7480,312), (7478,416), (4495,361), (2452,489), (7520,512)] (by decide +kernel)
private theorem r34316 : OptReplay.Span certDb 34316 34317 :=
  OptReplay.advanceRup certDb 34316 [(969,209), (854,241), (21601,201), (23900,176), (7415,456), (6093,217), (242,473), (7426,512)] (by decide +kernel)
private theorem r34317 : OptReplay.Span certDb 34317 34318 :=
  OptReplay.advanceRup certDb 34317 [(6181,201), (6093,217), (1021,153), (7362,512)] (by decide +kernel)
private theorem r34318 : OptReplay.Span certDb 34318 34319 :=
  OptReplay.advanceRup certDb 34318 [(4499,361), (5062,337), (714,313), (7520,488), (7510,464), (7500,440), (2434,512)] (by decide +kernel)
private theorem r34319 : OptReplay.Span certDb 34319 34320 :=
  OptReplay.advanceRup certDb 34319 [(27415,427), (1242,428), (33874,421), (1239,418), (21868,507), (1260,490), (16475,444), (18250,483), (221,453), (18255,459), (8900,512)] (by decide +kernel)
private theorem r34320 : OptReplay.Span certDb 34320 34321 :=
  OptReplay.advanceRup certDb 34320 [(27415,427), (1242,428), (27317,451), (1260,490), (33874,421), (1239,418), (33475,395), (34319,442), (25311,499), (25785,483), (2927,459), (1263,500), (8900,452), (31037,512)] (by decide +kernel)
private theorem r34321 : OptReplay.Span certDb 34321 34322 :=
  OptReplay.advanceRup certDb 34321 [(1260,490), (21868,507), (27415,427), (1242,428), (31569,461), (34320,485), (7568,452), (25871,405), (221,445), (1233,402), (16475,442), (156,512)] (by decide +kernel)
private theorem r34322 : OptReplay.Span certDb 34322 34323 :=
  OptReplay.advanceRup certDb 34322 [(34250,443), (31996,428), (28426,427), (23230,506), (31569,461), (25871,484), (21385,458), (22399,402), (18259,445), (31772,475), (22526,500), (25409,512)] (by decide +kernel)
private theorem r34323 : OptReplay.Span certDb 34323 34324 :=
  OptReplay.advanceRup certDb 34323 [(34268,469), (24221,501), (31661,512)] (by decide +kernel)
private theorem r34324 : OptReplay.Span certDb 34324 34325 :=
  OptReplay.advanceRup certDb 34324 [(23651,107), (1260,490), (6399,123), (7329,82), (31686,67), (1177,51), (6939,19), (6938,35), (1138,27), (34321,467), (34250,443), (34323,421), (1239,418), (31996,428), (23230,506), (34322,405), (31569,461), (22399,402), (16869,475), (25107,512)] (by decide +kernel)
private theorem r34325 : OptReplay.Span certDb 34325 34326 :=
  OptReplay.advanceRup certDb 34325 [(31772,459), (22389,507), (27828,499), (26607,443), (27415,427), (2334,483), (2357,403), (21382,410), (25835,512)] (by decide +kernel)
private theorem r34326 : OptReplay.Span certDb 34326 34327 :=
  OptReplay.advanceRup certDb 34326 [(24503,501), (34292,437), (24511,404), (2329,421), (2330,413), (24860,512)] (by decide +kernel)
private theorem r34327 : OptReplay.Span certDb 34327 34328 :=
  OptReplay.advanceRup certDb 34327 [(27415,467), (28426,419), (34250,443), (1239,420), (18082,405), (24221,501), (1233,402), (1263,498), (100,512)] (by decide +kernel)
private theorem r34328 : OptReplay.Span certDb 34328 34329 :=
  OptReplay.advanceRup certDb 34328 [(34295,437), (25396,445), (27675,397), (2330,413), (24096,461), (7543,512)] (by decide +kernel)
private theorem r34329 : OptReplay.Span certDb 34329 34330 :=
  OptReplay.advanceRup certDb 34329 [(33932,452), (221,512)] (by decide +kernel)
private theorem r34330 : OptReplay.Span certDb 34330 34331 :=
  OptReplay.advanceRup certDb 34330 [(6250,127), (33582,512)] (by decide +kernel)
private theorem r34331 : OptReplay.Span certDb 34331 34332 :=
  OptReplay.advanceRup certDb 34331 [(6399,59), (6401,11), (1068,3), (23222,18), (7268,34), (23190,512)] (by decide +kernel)
private theorem r34332 : OptReplay.Span certDb 34332 34333 :=
  OptReplay.advanceRup certDb 34332 [(1260,490), (23167,445), (27,469), (20,501), (29,413), (1263,498), (27802,459), (28348,429), (21303,461), (100,403), (20469,485), (7562,436), (1233,404), (22266,512)] (by decide +kernel)
private theorem r34333 : OptReplay.Span certDb 34333 34334 :=
  OptReplay.advanceRup certDb 34333 [(447,359), (3754,335), (13987,512)] (by decide +kernel)
private theorem r34334 : OptReplay.Span certDb 34334 34335 :=
  OptReplay.advanceRup certDb 34334 [(34333,375), (34214,311), (34281,295), (555,359), (7486,512)] (by decide +kernel)
private theorem r34335 : OptReplay.Span certDb 34335 34336 :=
  OptReplay.advanceRup certDb 34335 [(7306,50), (23821,482), (6381,27), (6380,35), (18274,443), (1245,444), (21531,421), (18275,429), (1239,418), (1242,426), (33933,512)] (by decide +kernel)
private theorem r34336 : OptReplay.Span certDb 34336 34337 :=
  OptReplay.advanceRup certDb 34336 [(1242,428), (1254,474), (34228,491), (25186,499), (7561,506), (26780,461), (23261,436), (23611,483), (23572,485), (1257,512)] (by decide +kernel)
private theorem r34337 : OptReplay.Span certDb 34337 34338 :=
  OptReplay.advanceRup certDb 34337 [(1252,212), (34162,239), (34166,512)] (by decide +kernel)
private theorem r34338 : OptReplay.Span certDb 34338 34339 :=
  OptReplay.advanceRup certDb 34338 [(1240,164), (7388,182), (5993,157), (902,181), (5812,191), (8886,512)] (by decide +kernel)
private theorem r34339 : OptReplay.Span certDb 34339 34340 :=
  OptReplay.advanceRup certDb 34339 [(1258,228), (34337,214), (7367,246), (34170,252), (34160,158), (5445,181), (784,157), (5618,191), (8886,512)] (by decide +kernel)
private theorem r34340 : OptReplay.Span certDb 34340 34341 :=
  OptReplay.advanceRup certDb 34340 [(1248,460), (34132,512)] (by decide +kernel)
private theorem r34341 : OptReplay.Span certDb 34341 34342 :=
  OptReplay.advanceRup certDb 34341 [(1258,228), (33410,245), (1237,158), (8886,190), (34164,252), (923,223), (1000,183), (1255,220), (16471,164), (5432,512)] (by decide +kernel)
private theorem r34342 : OptReplay.Span certDb 34342 34343 :=
  OptReplay.advanceRup certDb 34342 [(1258,228), (5993,165), (5672,245), (1019,181), (784,253), (34020,223), (8904,512)] (by decide +kernel)
private theorem r34343 : OptReplay.Span certDb 34343 34344 :=
  OptReplay.advanceRup certDb 34343 [(1255,220), (8886,180), (898,205), (8643,141), (16465,512)] (by decide +kernel)
private theorem r34344 : OptReplay.Span certDb 34344 34345 :=
  OptReplay.advanceRup certDb 34344 [(1258,228), (34337,214), (815,247), (5797,223), (34165,213), (34338,166), (1255,220), (34342,157), (19345,181), (34341,512)] (by decide +kernel)
private theorem r34345 : OptReplay.Span certDb 34345 34346 :=
  OptReplay.advanceRup certDb 34345 [(1258,228), (34337,214), (34344,239), (34170,252), (34160,158), (5445,181), (784,157), (978,207), (8886,190), (7414,198), (6107,512)] (by decide +kernel)
private theorem r34346 : OptReplay.Span certDb 34346 34347 :=
  OptReplay.advanceRup certDb 34346 [(814,247), (33630,229), (34063,181), (8895,512)] (by decide +kernel)
private theorem r34347 : OptReplay.Span certDb 34347 34348 :=
  OptReplay.advanceRup certDb 34347 [(1234,148), (34153,231), (34162,229), (1258,512)] (by decide +kernel)
private theorem r34348 : OptReplay.Span certDb 34348 34349 :=
  OptReplay.advanceRup certDb 34348 [(1234,148), (24374,78), (34347,214), (34153,231), (21704,70), (34165,213), (1258,228), (22137,15), (34225,253), (34207,175), (34163,158), (34164,191), (34206,245), (7424,220), (34210,237), (34086,254), (768,223), (759,247), (8904,512)] (by decide +kernel)
private theorem r34349 : OptReplay.Span certDb 34349 34350 :=
  OptReplay.advanceRup certDb 34349 [(812,153), (5550,177), (14034,512)] (by decide +kernel)
private theorem r34350 : OptReplay.Span certDb 34350 34351 :=
  OptReplay.advanceRup certDb 34350 [(6485,31), (1080,15), (1045,127), (1109,47), (6478,87), (6473,95), (34184,512)] (by decide +kernel)
private theorem r34351 : OptReplay.Span certDb 34351 34352 :=
  OptReplay.advanceRup certDb 34351 [(5834,181), (5840,189), (905,157), (7374,512)] (by decide +kernel)
private theorem r34352 : OptReplay.Span certDb 34352 34353 :=
  OptReplay.advanceRup certDb 34352 [(200,481), (33529,417), (371,409), (2842,473), (26874,432), (32260,457), (7376,152), (7415,200), (6188,185), (6183,193), (14047,512)] (by decide +kernel)
private theorem r34353 : OptReplay.Span certDb 34353 34354 :=
  OptReplay.advanceRup certDb 34353 [(1128,71), (1106,111), (13987,512)] (by decide +kernel)
private theorem r34354 : OptReplay.Span certDb 34354 34355 :=
  OptReplay.advanceRup certDb 34354 [(6536,31), (34204,512)] (by decide +kernel)
private theorem r34355 : OptReplay.Span certDb 34355 34356 :=
  OptReplay.advanceRup certDb 34355 [(1258,228), (7288,30), (34224,110), (6485,512)] (by decide +kernel)
private theorem r34356 : OptReplay.Span certDb 34356 34357 :=
  OptReplay.advanceRup certDb 34356 [(34353,103), (13987,70), (7134,31), (7133,47), (7273,6), (34348,512)] (by decide +kernel)
private theorem r34357 : OptReplay.Span certDb 34357 34358 :=
  OptReplay.advanceRup certDb 34357 [(34339,142), (34345,512)] (by decide +kernel)
private theorem r34358 : OptReplay.Span certDb 34358 34359 :=
  OptReplay.advanceRup certDb 34358 [(1234,148), (6485,31), (1080,15), (1109,47), (34161,231), (34357,512)] (by decide +kernel)
private theorem r34359 : OptReplay.Span certDb 34359 34360 :=
  OptReplay.advanceRup certDb 34359 [(33692,246), (5859,165), (817,167), (1240,512)] (by decide +kernel)
private theorem r34360 : OptReplay.Span certDb 34360 34361 :=
  OptReplay.advanceRup certDb 34360 [(828,245), (7424,212), (5867,173), (8889,512)] (by decide +kernel)
private theorem r34361 : OptReplay.Span certDb 34361 34362 :=
  OptReplay.advanceRup certDb 34361 [(32522,367), (34120,303), (23112,512)] (by decide +kernel)
private theorem r34362 : OptReplay.Span certDb 34362 34363 :=
  OptReplay.advanceRup certDb 34362 [(7280,26), (34136,50), (7126,512)] (by decide +kernel)
private theorem r34363 : OptReplay.Span certDb 34363 34364 :=
  OptReplay.advanceRup certDb 34363 [(23655,461), (1245,444), (25090,477), (23650,493), (1254,474), (24643,484), (17174,428), (1904,512)] (by decide +kernel)
private theorem r34364 : OptReplay.Span certDb 34364 34365 :=
  OptReplay.advanceRup certDb 34364 [(7486,294), (33856,512)] (by decide +kernel)
private theorem r34365 : OptReplay.Span certDb 34365 34366 :=
  OptReplay.advanceRup certDb 34365 [(13987,70), (6550,55), (6553,15), (34354,87), (34205,23), (34216,39), (34353,103), (7145,31), (32498,62), (7141,47), (34184,151), (34161,231), (34356,239), (1234,148), (34357,512)] (by decide +kernel)
private theorem r34366 : OptReplay.Span certDb 34366 34367 :=
  OptReplay.advanceRup certDb 34366 [(693,289), (29419,329), (28492,265), (28468,345), (658,337), (27489,377), (27315,305), (7478,416), (7462,280), (7511,368), (21379,432), (4093,361), (32056,392), (7520,488), (2452,512)] (by decide +kernel)
private theorem r34367 : OptReplay.Span certDb 34367 34368 :=
  OptReplay.advanceRup certDb 34367 [(357,425), (362,393), (31809,465), (3088,457), (7415,200), (31174,505), (879,233), (7442,248), (14062,184), (5548,512)] (by decide +kernel)
private theorem r34368 : OptReplay.Span certDb 34368 34369 :=
  OptReplay.advanceRup certDb 34368 [(1245,444), (1263,498), (20104,477), (17708,453), (1254,474), (27812,396), (25186,426), (31451,421), (25436,405), (1233,402), (2017,451), (2055,419), (16479,512)] (by decide +kernel)
private theorem r34369 : OptReplay.Span certDb 34369 34370 :=
  OptReplay.advanceRup certDb 34369 [(20,509), (26533,429), (32717,512)] (by decide +kernel)
private theorem r34370 : OptReplay.Span certDb 34370 34371 :=
  OptReplay.advanceRup certDb 34370 [(27344,451), (1245,442), (23079,493), (34369,477), (1254,474), (23043,396), (26607,491), (234,419), (26775,429), (7567,482), (7563,508), (30443,411), (16860,512)] (by decide +kernel)
private theorem r34371 : OptReplay.Span certDb 34371 34372 :=
  OptReplay.advanceRup certDb 34371 [(21284,509), (1248,460), (34340,50), (1891,485), (26533,429), (6381,123), (1257,482), (8888,490), (99,512)] (by decide +kernel)
private theorem r34372 : OptReplay.Span certDb 34372 34373 :=
  OptReplay.advanceRup certDb 34372 [(22389,507), (2055,403), (26425,512)] (by decide +kernel)
private theorem r34373 : OptReplay.Span certDb 34373 34374 :=
  OptReplay.advanceRup certDb 34373 [(1254,474), (27822,483), (8880,410), (1257,484), (24402,403), (1906,405), (1233,512)] (by decide +kernel)
private theorem r34374 : OptReplay.Span certDb 34374 34375 :=
  OptReplay.advanceRup certDb 34374 [(25214,395), (23602,403), (32671,512)] (by decide +kernel)
private theorem r34375 : OptReplay.Span certDb 34375 34376 :=
  OptReplay.advanceRup certDb 34375 [(814,247), (863,191), (5807,159), (5800,207), (1246,188), (8882,220), (1249,204), (933,165), (6060,181), (33322,245), (5963,229), (7386,512)] (by decide +kernel)
private theorem r34376 : OptReplay.Span certDb 34376 34377 :=
  OptReplay.advanceRup certDb 34376 [(1029,169), (851,177), (33729,209), (5716,201), (7392,512)] (by decide +kernel)
private theorem r34377 : OptReplay.Span certDb 34377 34378 :=
  OptReplay.advanceRup certDb 34377 [(1033,137), (2140,457), (2127,465), (7415,200), (7419,208), (34108,512)] (by decide +kernel)
private theorem r34378 : OptReplay.Span certDb 34378 34379 :=
  OptReplay.advanceRup certDb 34378 [(33751,505), (7460,264), (7524,376), (28492,321), (18297,512)] (by decide +kernel)
private theorem r34379 : OptReplay.Span certDb 34379 34380 :=
  OptReplay.advanceRup certDb 34379 [(8882,220), (1249,204), (926,512)] (by decide +kernel)
private theorem r34380 : OptReplay.Span certDb 34380 34381 :=
  OptReplay.advanceRup certDb 34380 [(959,205), (6052,221), (6127,157), (7366,512)] (by decide +kernel)
private theorem r34381 : OptReplay.Span certDb 34381 34382 :=
  OptReplay.advanceRup certDb 34381 [(7524,376), (33818,433), (31172,328), (18297,265), (21379,304), (25759,361), (3630,369), (23305,512)] (by decide +kernel)
private theorem r34382 : OptReplay.Span certDb 34382 34383 :=
  OptReplay.advanceRup certDb 34382 [(6049,167), (6044,199), (923,191), (918,207), (1246,188), (1249,204), (33453,228), (33119,220), (5980,149), (33956,512)] (by decide +kernel)
private theorem r34383 : OptReplay.Span certDb 34383 34384 :=
  OptReplay.advanceRup certDb 34383 [(1483,509), (2329,493), (34323,512)] (by decide +kernel)
private theorem r34384 : OptReplay.Span certDb 34384 34385 :=
  OptReplay.advanceRup certDb 34384 [(814,247), (863,191), (861,199), (5806,167), (1246,188), (33119,229), (8895,180), (33139,245), (958,213), (5468,253), (7424,512)] (by decide +kernel)
private theorem r34385 : OptReplay.Span certDb 34385 34386 :=
  OptReplay.advanceRup certDb 34385 [(1033,137), (34108,512)] (by decide +kernel)
private theorem r34386 : OptReplay.Span certDb 34386 34387 :=
  OptReplay.advanceRup certDb 34386 [(5437,253), (32818,220), (8877,132), (8639,512)] (by decide +kernel)
private theorem r34387 : OptReplay.Span certDb 34387 34388 :=
  OptReplay.advanceRup certDb 34387 [(918,159), (919,143), (915,215), (32864,190), (6037,175), (5931,231), (5798,239), (1243,172), (1258,228), (7367,246), (32814,189), (34386,205), (33163,220), (8894,180), (32805,237), (32792,512)] (by decide +kernel)
private theorem r34388 : OptReplay.Span certDb 34388 34389 :=
  OptReplay.advanceRup certDb 34388 [(840,245), (930,221), (1007,181), (6119,213), (5980,229), (7424,252), (7386,164), (8528,512)] (by decide +kernel)
private theorem r34389 : OptReplay.Span certDb 34389 34390 :=
  OptReplay.advanceRup certDb 34389 [(33322,246), (33561,512)] (by decide +kernel)
private theorem r34390 : OptReplay.Span certDb 34390 34391 :=
  OptReplay.advanceRup certDb 34390 [(930,141), (6062,149), (5852,237), (7365,512)] (by decide +kernel)
private theorem r34391 : OptReplay.Span certDb 34391 34392 :=
  OptReplay.advanceRup certDb 34391 [(1255,220), (1249,204), (928,197), (34389,245), (34390,189), (8898,166), (1246,190), (988,199), (863,239), (5956,231), (7414,512)] (by decide +kernel)
private theorem r34392 : OptReplay.Span certDb 34392 34393 :=
  OptReplay.advanceRup certDb 34392 [(32423,159), (32426,189), (1246,190), (6159,175), (5949,231), (863,239), (32853,237), (1243,172), (1258,228), (33738,245), (7365,148), (34386,512)] (by decide +kernel)
private theorem r34393 : OptReplay.Span certDb 34393 34394 :=
  OptReplay.advanceRup certDb 34393 [(5809,215), (858,175), (33138,512)] (by decide +kernel)
private theorem r34394 : OptReplay.Span certDb 34394 34395 :=
  OptReplay.advanceRup certDb 34394 [(1246,188), (787,253), (931,197), (34393,239), (33923,245), (8889,172), (873,237), (1004,181), (7365,148), (7413,228), (33794,132), (5991,512)] (by decide +kernel)
private theorem r34395 : OptReplay.Span certDb 34395 34396 :=
  OptReplay.advanceRup certDb 34395 [(34392,205), (34394,190), (33090,159), (6159,175), (5949,231), (6103,215), (33334,245), (32853,237), (1243,172), (1258,228), (8894,180), (33739,512)] (by decide +kernel)
private theorem r34396 : OptReplay.Span certDb 34396 34397 :=
  OptReplay.advanceRup certDb 34396 [(930,205), (1246,188), (787,253), (34393,239), (8889,172), (1027,133), (1004,181), (33794,512)] (by decide +kernel)
private theorem r34397 : OptReplay.Span certDb 34397 34398 :=
  OptReplay.advanceRup certDb 34397 [(34395,140), (834,245), (930,205), (34396,190), (33090,159), (6159,175), (5949,231), (6103,215), (32853,237), (1243,172), (1258,228), (8894,180), (33739,512)] (by decide +kernel)
private theorem r34398 : OptReplay.Span certDb 34398 34399 :=
  OptReplay.advanceRup certDb 34398 [(1255,220), (34391,206), (33864,247), (34397,512)] (by decide +kernel)
private theorem r34399 : OptReplay.Span certDb 34399 34400 :=
  OptReplay.advanceRup certDb 34399 [(1234,148), (32423,159), (32426,189), (928,197), (32411,165), (5854,237), (6064,181), (5675,245), (32864,190), (8898,166), (32838,172), (7386,228), (5948,231), (34386,512)] (by decide +kernel)
private theorem r34400 : OptReplay.Span certDb 34400 34401 :=
  OptReplay.advanceRup certDb 34400 [(33859,180), (7425,254), (32898,230), (32800,166), (5364,512)] (by decide +kernel)
private theorem r34401 : OptReplay.Span certDb 34401 34402 :=
  OptReplay.advanceRup certDb 34401 [(681,263), (3338,287), (17728,512)] (by decide +kernel)
private theorem r34402 : OptReplay.Span certDb 34402 34403 :=
  OptReplay.advanceRup certDb 34402 [(21564,74), (1105,19), (1099,91), (23487,99), (7183,35), (21536,51), (1233,404), (31443,512)] (by decide +kernel)
private theorem r34403 : OptReplay.Span certDb 34403 34404 :=
  OptReplay.advanceRup certDb 34403 [(13946,6), (33536,87), (7016,95), (21829,62), (7233,512)] (by decide +kernel)
private theorem r34404 : OptReplay.Span certDb 34404 34405 :=
  OptReplay.advanceRup certDb 34404 [(23669,107), (7320,512)] (by decide +kernel)
private theorem r34405 : OptReplay.Span certDb 34405 34406 :=
  OptReplay.advanceRup certDb 34405 [(31814,83), (22115,11), (26590,107), (7329,122), (7279,18), (6461,512)] (by decide +kernel)
private theorem r34406 : OptReplay.Span certDb 34406 34407 :=
  OptReplay.advanceRup certDb 34406 [(22672,115), (22115,11), (31814,83), (34405,90), (1163,35), (26507,19), (27307,27), (27345,75), (1070,123), (6922,99), (7297,50), (25448,512)] (by decide +kernel)
private theorem r34407 : OptReplay.Span certDb 34407 34408 :=
  OptReplay.advanceRup certDb 34407 [(814,247), (5806,167), (1264,244), (1240,164), (5697,512)] (by decide +kernel)
private theorem r34408 : OptReplay.Span certDb 34408 34409 :=
  OptReplay.advanceRup certDb 34408 [(33809,247), (33762,245), (1264,512)] (by decide +kernel)
private theorem r34409 : OptReplay.Span certDb 34409 34410 :=
  OptReplay.advanceRup certDb 34409 [(5807,159), (34407,157), (1237,512)] (by decide +kernel)
private theorem r34410 : OptReplay.Span certDb 34410 34411 :=
  OptReplay.advanceRup certDb 34410 [(1249,204), (980,181), (6120,213), (6176,173), (5698,245), (32894,247), (1264,512)] (by decide +kernel)
private theorem r34411 : OptReplay.Span certDb 34411 34412 :=
  OptReplay.advanceRup certDb 34411 [(1249,204), (34408,238), (34409,151), (1234,148), (34410,157), (1237,158), (923,191), (5565,247), (8886,180), (1264,244), (838,512)] (by decide +kernel)
private theorem r34412 : OptReplay.Span certDb 34412 34413 :=
  OptReplay.advanceRup certDb 34412 [(34411,206), (34265,247), (1264,244), (33758,204), (33762,238), (33802,512)] (by decide +kernel)
private theorem r34413 : OptReplay.Span certDb 34413 34414 :=
  OptReplay.advanceRup certDb 34413 [(929,157), (5675,149), (5673,181), (1234,150), (7374,188), (33597,512)] (by decide +kernel)
private theorem r34414 : OptReplay.Span certDb 34414 34415 :=
  OptReplay.advanceRup certDb 34414 [(1249,204), (34408,238), (929,157), (34413,245), (1264,246), (814,151), (33357,191), (1234,148), (8886,180), (6064,512)] (by decide +kernel)
private theorem r34415 : OptReplay.Span certDb 34415 34416 :=
  OptReplay.advanceRup certDb 34415 [(33807,247), (33802,245), (1264,512)] (by decide +kernel)
private theorem r34416 : OptReplay.Span certDb 34416 34417 :=
  OptReplay.advanceRup certDb 34416 [(34412,223), (1255,220), (34414,206), (31052,237), (1261,238), (34415,205), (33758,245), (33516,247), (1264,512)] (by decide +kernel)
private theorem r34417 : OptReplay.Span certDb 34417 34418 :=
  OptReplay.advanceRup certDb 34417 [(34402,11), (27415,427), (1242,428), (1095,51), (1096,35), (1061,123), (6621,27), (26751,19), (6779,107), (6617,67), (33382,74), (34249,443), (34291,492), (34302,512)] (by decide +kernel)
private theorem r34418 : OptReplay.Span certDb 34418 34419 :=
  OptReplay.advanceRup certDb 34418 [(2329,493), (3124,453), (33874,485), (7568,512)] (by decide +kernel)
private theorem r34419 : OptReplay.Span certDb 34419 34420 :=
  OptReplay.advanceRup certDb 34419 [(34048,166), (23606,512)] (by decide +kernel)
private theorem r34420 : OptReplay.Span certDb 34420 34421 :=
  OptReplay.advanceRup certDb 34420 [(17539,176), (23959,512)] (by decide +kernel)
private theorem r34421 : OptReplay.Span certDb 34421 34422 :=
  OptReplay.advanceRup certDb 34421 [(782,253), (5861,213), (7424,512)] (by decide +kernel)
private theorem r34422 : OptReplay.Span certDb 34422 34423 :=
  OptReplay.advanceRup certDb 34422 [(927,197), (1261,238), (7413,228), (858,175), (30847,215), (1243,172), (33718,512)] (by decide +kernel)
private theorem r34423 : OptReplay.Span certDb 34423 34424 :=
  OptReplay.advanceRup certDb 34423 [(33717,231), (5795,175), (5794,191), (1258,228), (1243,172), (1246,188), (5978,512)] (by decide +kernel)
private theorem r34424 : OptReplay.Span certDb 34424 34425 :=
  OptReplay.advanceRup certDb 34424 [(30874,199), (33588,247), (915,207), (34423,239), (1261,236), (7414,230), (869,173), (30852,151), (5930,159), (5928,183), (1243,174), (7375,190), (33589,512)] (by decide +kernel)
private theorem r34425 : OptReplay.Span certDb 34425 34426 :=
  OptReplay.advanceRup certDb 34425 [(33717,231), (33706,229), (1258,512)] (by decide +kernel)
private theorem r34426 : OptReplay.Span certDb 34426 34427 :=
  OptReplay.advanceRup certDb 34426 [(1261,238), (21802,149), (5800,151), (1234,512)] (by decide +kernel)
private theorem r34427 : OptReplay.Span certDb 34427 34428 :=
  OptReplay.advanceRup certDb 34427 [(1045,119), (1050,63), (34311,512)] (by decide +kernel)
private theorem r34428 : OptReplay.Span certDb 34428 34429 :=
  OptReplay.advanceRup certDb 34428 [(818,247), (1264,244), (33482,221), (33772,237), (32983,239), (1261,512)] (by decide +kernel)
private theorem r34429 : OptReplay.Span certDb 34429 34430 :=
  OptReplay.advanceRup certDb 34429 [(34409,151), (5805,159), (1234,148), (1237,156), (6120,512)] (by decide +kernel)
private theorem r34430 : OptReplay.Span certDb 34430 34431 :=
  OptReplay.advanceRup certDb 34430 [(1242,428), (33898,509), (33905,512)] (by decide +kernel)
private theorem r34431 : OptReplay.Span certDb 34431 34432 :=
  OptReplay.advanceRup certDb 34431 [(24111,23), (26813,7), (33537,31), (1048,119), (24158,14), (6243,111), (6299,79), (1053,95), (1056,47), (33598,102), (7300,70), (6264,512)] (by decide +kernel)
private theorem r34432 : OptReplay.Span certDb 34432 34433 :=
  OptReplay.advanceRup certDb 34432 [(33769,151), (19338,180), (1234,148), (838,512)] (by decide +kernel)
private theorem r34433 : OptReplay.Span certDb 34433 34434 :=
  OptReplay.advanceRup certDb 34433 [(33776,245), (929,157), (1264,246), (1237,158), (33778,236), (33777,151), (5854,149), (1234,512)] (by decide +kernel)
private theorem r34434 : OptReplay.Span certDb 34434 34435 :=
  OptReplay.advanceRup certDb 34434 [(1249,206), (1255,220), (34261,247), (1264,244), (29591,237), (33569,239), (1261,512)] (by decide +kernel)
private theorem r34435 : OptReplay.Span certDb 34435 34436 :=
  OptReplay.advanceRup certDb 34435 [(1234,148), (34433,205), (1249,206), (858,175), (33516,247), (1243,172), (1264,244), (17273,228), (5683,157), (34206,190), (1237,158), (33090,512)] (by decide +kernel)
private theorem r34436 : OptReplay.Span certDb 34436 34437 :=
  OptReplay.advanceRup certDb 34436 [(33603,247), (1264,244), (5698,157), (5696,173), (1237,158), (1243,174), (5805,512)] (by decide +kernel)
private theorem r34437 : OptReplay.Span certDb 34437 34438 :=
  OptReplay.advanceRup certDb 34437 [(1035,135), (1034,143), (822,247), (6116,175), (7356,166), (1264,244), (1243,172), (17270,512)] (by decide +kernel)
private theorem r34438 : OptReplay.Span certDb 34438 34439 :=
  OptReplay.advanceRup certDb 34438 [(34261,247), (1264,244), (29591,237), (832,213), (1261,238), (1252,214), (5809,512)] (by decide +kernel)
private theorem r34439 : OptReplay.Span certDb 34439 34440 :=
  OptReplay.advanceRup certDb 34439 [(1167,79), (1171,7), (1170,23), (24611,95), (7282,14), (7082,39), (6729,111), (7081,47), (6540,119), (33953,55), (34416,126), (33590,512)] (by decide +kernel)
private theorem r34440 : OptReplay.Span certDb 34440 34441 :=
  OptReplay.advanceRup certDb 34440 [(33588,247), (33772,237), (33482,221), (1261,238), (1255,222), (32984,215), (34425,175), (1252,212), (1243,172), (959,512)] (by decide +kernel)
private theorem r34441 : OptReplay.Span certDb 34441 34442 :=
  OptReplay.advanceRup certDb 34441 [(27426,83), (23545,35), (6669,11), (6670,51), (33900,512)] (by decide +kernel)
private theorem r34442 : OptReplay.Span certDb 34442 34443 :=
  OptReplay.advanceRup certDb 34442 [(17124,492), (17896,512)] (by decide +kernel)
private theorem r34443 : OptReplay.Span certDb 34443 34444 :=
  OptReplay.advanceRup certDb 34443 [(33881,508), (1446,512)] (by decide +kernel)
private theorem r34444 : OptReplay.Span certDb 34444 34445 :=
  OptReplay.advanceRup certDb 34444 [(28468,345), (658,337), (34270,465), (7510,512)] (by decide +kernel)
private theorem r34445 : OptReplay.Span certDb 34445 34446 :=
  OptReplay.advanceRup certDb 34445 [(34268,492), (33879,404), (24812,512)] (by decide +kernel)
private theorem r34446 : OptReplay.Span certDb 34446 34447 :=
  OptReplay.advanceRup certDb 34446 [(17821,485), (341,437), (8893,512)] (by decide +kernel)
private theorem r34447 : OptReplay.Span certDb 34447 34448 :=
  OptReplay.advanceRup certDb 34447 [(31434,397), (34305,477), (27830,512)] (by decide +kernel)
private theorem r34448 : OptReplay.Span certDb 34448 34449 :=
  OptReplay.advanceRup certDb 34448 [(1068,123), (21712,397), (222,477), (27821,512)] (by decide +kernel)
private theorem r34449 : OptReplay.Span certDb 34449 34450 :=
  OptReplay.advanceRup certDb 34449 [(2778,477), (366,397), (8880,512)] (by decide +kernel)
private theorem r34450 : OptReplay.Span certDb 34450 34451 :=
  OptReplay.advanceRup certDb 34450 [(17743,476), (23692,512)] (by decide +kernel)
private theorem r34451 : OptReplay.Span certDb 34451 34452 :=
  OptReplay.advanceRup certDb 34451 [(281,425), (2434,441), (34272,496), (19137,432), (24465,512)] (by decide +kernel)
private theorem r34452 : OptReplay.Span certDb 34452 34453 :=
  OptReplay.advanceRup certDb 34452 [(27859,461), (34445,477), (24340,397), (7543,512)] (by decide +kernel)
private theorem r34453 : OptReplay.Span certDb 34453 34454 :=
  OptReplay.advanceRup certDb 34453 [(4142,289), (4080,361), (7478,416), (7520,488), (2452,512)] (by decide +kernel)
private theorem r34454 : OptReplay.Span certDb 34454 34455 :=
  OptReplay.advanceRup certDb 34454 [(234,475), (25320,411), (1254,476), (17780,512)] (by decide +kernel)
private theorem r34455 : OptReplay.Span certDb 34455 34456 :=
  OptReplay.advanceRup certDb 34455 [(27344,451), (1242,428), (24,509), (34454,419), (21380,394), (1239,420), (32586,411), (21669,501), (31661,468), (34446,512)] (by decide +kernel)
private theorem r34456 : OptReplay.Span certDb 34456 34457 :=
  OptReplay.advanceRup certDb 34456 [(824,183), (814,239), (822,215), (1261,236), (33770,204), (869,173), (5872,181), (33807,207), (5862,213), (16476,512)] (by decide +kernel)
private theorem r34457 : OptReplay.Span certDb 34457 34458 :=
  OptReplay.advanceRup certDb 34457 [(34456,151), (34433,221), (33807,207), (33779,236), (5873,157), (1255,222), (33310,191), (5872,181), (8886,512)] (by decide +kernel)
private theorem r34458 : OptReplay.Span certDb 34458 34459 :=
  OptReplay.advanceRup certDb 34458 [(34457,205), (1249,206), (33516,239), (33132,220), (1261,236), (5860,157), (33799,512)] (by decide +kernel)
private theorem r34459 : OptReplay.Span certDb 34459 34460 :=
  OptReplay.advanceRup certDb 34459 [(836,213), (1252,214), (5675,221), (34428,223), (1255,512)] (by decide +kernel)
private theorem r34460 : OptReplay.Span certDb 34460 34461 :=
  OptReplay.advanceRup certDb 34460 [(1261,238), (21799,512)] (by decide +kernel)
private theorem r34461 : OptReplay.Span certDb 34461 34462 :=
  OptReplay.advanceRup certDb 34461 [(2434,441), (19136,432), (24465,512)] (by decide +kernel)
private theorem r34462 : OptReplay.Span certDb 34462 34463 :=
  OptReplay.advanceRup certDb 34462 [(2269,485), (33912,512)] (by decide +kernel)
private theorem r34463 : OptReplay.Span certDb 34463 34464 :=
  OptReplay.advanceRup certDb 34463 [(1105,11), (1242,426), (33459,508), (33930,512)] (by decide +kernel)
private theorem r34464 : OptReplay.Span certDb 34464 34465 :=
  OptReplay.advanceRup certDb 34464 [(28559,474), (21772,512)] (by decide +kernel)
private theorem r34465 : OptReplay.Span certDb 34465 34466 :=
  OptReplay.advanceRup certDb 34465 [(1234,150), (33380,221), (33420,512)] (by decide +kernel)
private theorem r34466 : OptReplay.Span certDb 34466 34467 :=
  OptReplay.advanceRup certDb 34466 [(27344,451), (32586,395), (25320,443), (28552,467), (7540,402), (2622,483), (3211,427), (2809,475), (28616,512)] (by decide +kernel)
private theorem r34467 : OptReplay.Span certDb 34467 34468 :=
  OptReplay.advanceRup certDb 34467 [(7279,114), (27416,442), (34249,512)] (by decide +kernel)
private theorem r34468 : OptReplay.Span certDb 34468 34469 :=
  OptReplay.advanceRup certDb 34468 [(24,509), (350,397), (21640,477), (23043,512)] (by decide +kernel)
private theorem r34469 : OptReplay.Span certDb 34469 34470 :=
  OptReplay.advanceRup certDb 34469 [(4959,279), (4949,327), (13944,512)] (by decide +kernel)
private theorem r34470 : OptReplay.Span certDb 34470 34471 :=
  OptReplay.advanceRup certDb 34470 [(6820,27), (1121,11), (1065,123), (26204,512)] (by decide +kernel)
private theorem r34471 : OptReplay.Span certDb 34471 34472 :=
  OptReplay.advanceRup certDb 34471 [(23576,477), (23572,485), (27862,461), (31380,512)] (by decide +kernel)
private theorem r34472 : OptReplay.Span certDb 34472 34473 :=
  OptReplay.advanceRup certDb 34472 [(7524,376), (34381,320), (27489,512)] (by decide +kernel)
private theorem r34473 : OptReplay.Span certDb 34473 34474 :=
  OptReplay.advanceRup certDb 34473 [(25871,484), (1909,512)] (by decide +kernel)
private theorem r34474 : OptReplay.Span certDb 34474 34475 :=
  OptReplay.advanceRup certDb 34474 [(4725,353), (25701,512)] (by decide +kernel)
private theorem r34475 : OptReplay.Span certDb 34475 34476 :=
  OptReplay.advanceRup certDb 34475 [(21381,402), (21385,458), (23602,512)] (by decide +kernel)
private theorem r34476 : OptReplay.Span certDb 34476 34477 :=
  OptReplay.advanceRup certDb 34476 [(6449,123), (1192,27), (7270,512)] (by decide +kernel)
private theorem r34477 : OptReplay.Span certDb 34477 34478 :=
  OptReplay.advanceRup certDb 34477 [(6938,35), (1138,27), (23543,91), (26751,19), (34326,493), (34332,509), (34324,512)] (by decide +kernel)
private theorem r34478 : OptReplay.Span certDb 34478 34479 :=
  OptReplay.advanceRup certDb 34478 [(1263,500), (1883,493), (26247,405), (1963,397), (16462,512)] (by decide +kernel)
private theorem r34479 : OptReplay.Span certDb 34479 34480 :=
  OptReplay.advanceRup certDb 34479 [(59,425), (1658,417), (7526,512)] (by decide +kernel)
private theorem r34480 : OptReplay.Span certDb 34480 34481 :=
  OptReplay.advanceRup certDb 34480 [(24397,409), (7476,280), (26480,401), (3726,289), (27460,417), (7478,512)] (by decide +kernel)
private theorem r34481 : OptReplay.Span certDb 34481 34482 :=
  OptReplay.advanceRup certDb 34481 [(538,329), (31445,280), (3653,512)] (by decide +kernel)
private theorem r34482 : OptReplay.Span certDb 34482 34483 :=
  OptReplay.advanceRup certDb 34482 [(20412,107), (7279,512)] (by decide +kernel)
private theorem r34483 : OptReplay.Span certDb 34483 34484 :=
  OptReplay.advanceRup certDb 34483 [(26533,477), (31435,421), (1949,405), (1254,474), (27722,512)] (by decide +kernel)
private theorem r34484 : OptReplay.Span certDb 34484 34485 :=
  OptReplay.advanceRup certDb 34484 [(26751,19), (34483,461), (1248,458), (31772,475), (1254,476), (24503,493), (20,509), (23576,437), (31331,403), (21381,466), (1233,404), (26253,50), (25871,484), (6945,67), (6405,123), (6776,107), (34320,512)] (by decide +kernel)
private theorem r34485 : OptReplay.Span certDb 34485 34486 :=
  OptReplay.advanceRup certDb 34485 [(26751,19), (34482,10), (28409,27), (28426,427), (1242,428), (34484,34), (19885,107), (6406,123), (21537,443), (21541,461), (1248,458), (31772,475), (148,483), (1254,476), (24503,493), (1924,389), (20,509), (24241,411), (8876,512)] (by decide +kernel)
private theorem r34486 : OptReplay.Span certDb 34486 34487 :=
  OptReplay.advanceRup certDb 34486 [(7567,482), (1248,460), (21385,466), (34369,477), (2590,475), (1254,512)] (by decide +kernel)
private theorem r34487 : OptReplay.Span certDb 34487 34488 :=
  OptReplay.advanceRup certDb 34487 [(28428,475), (8892,436), (1254,476), (1883,493), (23576,512)] (by decide +kernel)
private theorem r34488 : OptReplay.Span certDb 34488 34489 :=
  OptReplay.advanceRup certDb 34488 [(26751,19), (34482,10), (28409,27), (6945,67), (6405,123), (6776,107), (28414,512)] (by decide +kernel)
private theorem r34489 : OptReplay.Span certDb 34489 34490 :=
  OptReplay.advanceRup certDb 34489 [(28428,475), (34487,460), (1254,476), (34369,512)] (by decide +kernel)
private theorem r34490 : OptReplay.Span certDb 34490 34491 :=
  OptReplay.advanceRup certDb 34490 [(26751,19), (34482,10), (28409,27), (1242,428), (34486,458), (23570,402), (19967,467), (32645,506), (16942,509), (34489,50), (1141,35), (34488,512)] (by decide +kernel)
private theorem r34491 : OptReplay.Span certDb 34491 34492 :=
  OptReplay.advanceRup certDb 34491 [(28426,427), (1242,428), (26751,19), (23551,51), (34245,507), (1061,123), (6621,27), (6617,67), (23669,107), (7306,82), (23230,466), (21565,461), (1248,458), (148,483), (2377,443), (19967,403), (21382,410), (34302,493), (24241,508), (34304,512)] (by decide +kernel)
private theorem r34492 : OptReplay.Span certDb 34492 34493 :=
  OptReplay.advanceRup certDb 34492 [(27344,451), (34491,115), (1263,500), (34485,512)] (by decide +kernel)
private theorem r34493 : OptReplay.Span certDb 34493 34494 :=
  OptReplay.advanceRup certDb 34493 [(23669,107), (1260,492), (7268,10), (23551,51), (1242,428), (28428,475), (24,509), (1254,476), (34301,512)] (by decide +kernel)
private theorem r34494 : OptReplay.Span certDb 34494 34495 :=
  OptReplay.advanceRup certDb 34494 [(27344,451), (21381,402), (22389,507), (1248,460), (7571,474), (32613,443), (21565,429), (1436,509), (24226,512)] (by decide +kernel)
private theorem r34495 : OptReplay.Span certDb 34495 34496 :=
  OptReplay.advanceRup certDb 34495 [(26751,19), (27344,451), (23551,51), (1096,35), (1061,123), (6621,27), (6617,67), (23669,107), (1260,492), (34493,426), (27415,467), (21381,402), (3211,411), (1236,412), (34494,458), (2797,475), (1254,476), (22105,512)] (by decide +kernel)
private theorem r34496 : OptReplay.Span certDb 34496 34497 :=
  OptReplay.advanceRup certDb 34496 [(1217,47), (32266,87), (7308,512)] (by decide +kernel)
private theorem r34497 : OptReplay.Span certDb 34497 34498 :=
  OptReplay.advanceRup certDb 34497 [(7270,98), (7268,10), (6923,51), (1263,500), (20127,483), (21384,418), (28426,427), (1242,428), (26229,469), (26201,404), (1968,421), (1969,389), (1417,509), (28427,477), (31062,512)] (by decide +kernel)
private theorem r34498 : OptReplay.Span certDb 34498 34499 :=
  OptReplay.advanceRup certDb 34498 [(588,319), (682,279), (7475,512)] (by decide +kernel)
private theorem r34499 : OptReplay.Span certDb 34499 34500 :=
  OptReplay.advanceRup certDb 34499 [(33723,383), (586,335), (593,271), (553,359), (4783,303), (31878,366), (18937,512)] (by decide +kernel)
private theorem r34500 : OptReplay.Span certDb 34500 34501 :=
  OptReplay.advanceRup certDb 34500 [(21450,476), (17739,512)] (by decide +kernel)
private theorem r34501 : OptReplay.Span certDb 34501 34502 :=
  OptReplay.advanceRup certDb 34501 [(23551,51), (27426,83), (7306,74), (23685,123), (31862,27), (7270,512)] (by decide +kernel)
private theorem r34502 : OptReplay.Span certDb 34502 34503 :=
  OptReplay.advanceRup certDb 34502 [(1263,500), (27344,451), (21381,402), (1251,468), (27224,477), (94,405), (93,437), (1254,474), (7548,412), (33441,428), (21621,419), (25094,485), (8893,512)] (by decide +kernel)
private theorem r34503 : OptReplay.Span certDb 34503 34504 :=
  OptReplay.advanceRup certDb 34503 [(593,287), (13946,358), (4516,319), (19460,367), (23553,512)] (by decide +kernel)
private theorem r34504 : OptReplay.Span certDb 34504 34505 :=
  OptReplay.advanceRup certDb 34504 [(7083,71), (6547,119), (7319,326), (7342,374), (31869,512)] (by decide +kernel)
private theorem r34505 : OptReplay.Span certDb 34505 34506 :=
  OptReplay.advanceRup certDb 34505 [(7267,262), (32420,327), (755,279), (13944,512)] (by decide +kernel)
private theorem r34506 : OptReplay.Span certDb 34506 34507 :=
  OptReplay.advanceRup certDb 34506 [(584,343), (682,279), (31869,375), (31929,367), (7468,512)] (by decide +kernel)
private theorem r34507 : OptReplay.Span certDb 34507 34508 :=
  OptReplay.advanceRup certDb 34507 [(829,141), (33812,189), (22850,191), (1246,512)] (by decide +kernel)
private theorem r34508 : OptReplay.Span certDb 34508 34509 :=
  OptReplay.advanceRup certDb 34508 [(3299,279), (3297,295), (26810,327), (13944,512)] (by decide +kernel)
private theorem r34509 : OptReplay.Span certDb 34509 34510 :=
  OptReplay.advanceRup certDb 34509 [(28449,50), (6945,512)] (by decide +kernel)
private theorem r34510 : OptReplay.Span certDb 34510 34511 :=
  OptReplay.advanceRup certDb 34510 [(34508,383), (3792,375), (4763,279), (31871,366), (13944,326), (505,512)] (by decide +kernel)
private theorem r34511 : OptReplay.Span certDb 34511 34512 :=
  OptReplay.advanceRup certDb 34511 [(25842,402), (2809,512)] (by decide +kernel)
private theorem r34512 : OptReplay.Span certDb 34512 34513 :=
  OptReplay.advanceRup certDb 34512 [(21868,507), (27415,427), (7561,512)] (by decide +kernel)
private theorem r34513 : OptReplay.Span certDb 34513 34514 :=
  OptReplay.advanceRup certDb 34513 [(1260,492), (1191,11), (32747,35), (27344,451), (21868,507), (34500,429), (28552,394), (21450,476), (32586,411), (34305,509), (21382,482), (33458,402), (32775,474), (2783,512)] (by decide +kernel)
private theorem r34514 : OptReplay.Span certDb 34514 34515 :=
  OptReplay.advanceRup certDb 34514 [(27344,451), (21381,402), (23230,419), (32572,411), (1239,420), (1236,412), (26003,512)] (by decide +kernel)
private theorem r34515 : OptReplay.Span certDb 34515 34516 :=
  OptReplay.advanceRup certDb 34515 [(4521,343), (28691,512)] (by decide +kernel)
private theorem r34516 : OptReplay.Span certDb 34516 34517 :=
  OptReplay.advanceRup certDb 34516 [(32312,366), (3246,512)] (by decide +kernel)
private theorem r34517 : OptReplay.Span certDb 34517 34518 :=
  OptReplay.advanceRup certDb 34517 [(7567,458), (25713,512)] (by decide +kernel)
private theorem r34518 : OptReplay.Span certDb 34518 34519 :=
  OptReplay.advanceRup certDb 34518 [(1260,492), (27344,451), (21381,466), (34500,429), (21450,476), (34305,509), (21470,459), (33455,512)] (by decide +kernel)
private theorem r34519 : OptReplay.Span certDb 34519 34520 :=
  OptReplay.advanceRup certDb 34519 [(1206,51), (1163,35), (27307,27), (7297,114), (33452,74), (32485,512)] (by decide +kernel)
private theorem r34520 : OptReplay.Span certDb 34520 34521 :=
  OptReplay.advanceRup certDb 34520 [(1258,230), (7430,224), (817,167), (909,161), (7381,512)] (by decide +kernel)
private theorem r34521 : OptReplay.Span certDb 34521 34522 :=
  OptReplay.advanceRup certDb 34521 [(849,177), (7400,180), (5692,197), (5712,193), (7408,512)] (by decide +kernel)
private theorem r34522 : OptReplay.Span certDb 34522 34523 :=
  OptReplay.advanceRup certDb 34522 [(23602,459), (20172,461), (1248,512)] (by decide +kernel)
private theorem r34523 : OptReplay.Span certDb 34523 34524 :=
  OptReplay.advanceRup certDb 34523 [(27344,451), (21381,466), (1233,404), (34518,490), (34500,429), (21450,476), (26607,475), (21470,459), (22634,501), (1248,460), (25458,469), (32768,508), (20265,421), (21449,512)] (by decide +kernel)
private theorem r34524 : OptReplay.Span certDb 34524 34525 :=
  OptReplay.advanceRup certDb 34524 [(829,141), (827,229), (7359,136), (7430,224), (6020,169), (910,129), (7390,172), (13993,164), (5655,512)] (by decide +kernel)
private theorem r34525 : OptReplay.Span certDb 34525 34526 :=
  OptReplay.advanceRup certDb 34525 [(33537,87), (6334,47), (7308,512)] (by decide +kernel)
private theorem r34526 : OptReplay.Span certDb 34526 34527 :=
  OptReplay.advanceRup certDb 34526 [(6338,127), (25242,110), (22561,79), (7232,63), (7209,71), (1216,47), (1090,119), (6909,103), (29335,7), (33503,95), (1224,23), (1264,244), (33321,207), (33322,221), (34236,149), (1249,204), (1255,222), (1234,150), (32915,229), (921,167), (920,191), (8895,180), (33323,512)] (by decide +kernel)
private theorem r34527 : OptReplay.Span certDb 34527 34528 :=
  OptReplay.advanceRup certDb 34527 [(33498,95), (33532,127), (32184,512)] (by decide +kernel)
private theorem r34528 : OptReplay.Span certDb 34528 34529 :=
  OptReplay.advanceRup certDb 34528 [(32759,90), (23776,512)] (by decide +kernel)
private theorem r34529 : OptReplay.Span certDb 34529 34530 :=
  OptReplay.advanceRup certDb 34529 [(7329,90), (34369,461), (27224,469), (20,509), (1248,458), (21831,405), (31330,512)] (by decide +kernel)
private theorem r34530 : OptReplay.Span certDb 34530 34531 :=
  OptReplay.advanceRup certDb 34530 [(26607,491), (26809,459), (1260,492), (1248,460), (23079,512)] (by decide +kernel)
private theorem r34531 : OptReplay.Span certDb 34531 34532 :=
  OptReplay.advanceRup certDb 34531 [(22634,501), (23437,91), (1254,476), (20104,461), (1248,458), (23289,35), (25132,421), (1239,418), (7280,26), (6621,99), (27426,83), (23669,107), (33471,42), (34522,403), (28426,427), (148,483), (25947,509), (25948,512)] (by decide +kernel)
private theorem r34532 : OptReplay.Span certDb 34532 34533 :=
  OptReplay.advanceRup certDb 34532 [(23437,91), (7280,26), (6621,99), (27426,83), (23669,107), (23276,123), (1254,476), (34531,491), (1260,492), (24358,509), (24597,469), (8903,512)] (by decide +kernel)
private theorem r34533 : OptReplay.Span certDb 34533 34534 :=
  OptReplay.advanceRup certDb 34533 [(1263,500), (27345,91), (34405,3), (23651,107), (34476,11), (7279,18), (1209,51), (25768,34), (1211,27), (33954,83), (32697,43), (7270,122), (18217,493), (6444,67), (23147,460), (24641,476), (25407,485), (31992,469), (26533,429), (224,413), (24452,512)] (by decide +kernel)
private theorem r34534 : OptReplay.Span certDb 34534 34535 :=
  OptReplay.advanceRup certDb 34534 [(7280,26), (34482,18), (1211,512)] (by decide +kernel)
private theorem r34535 : OptReplay.Span certDb 34535 34536 :=
  OptReplay.advanceRup certDb 34535 [(34340,458), (23644,460), (17183,428), (26533,512)] (by decide +kernel)
private theorem r34536 : OptReplay.Span certDb 34536 34537 :=
  OptReplay.advanceRup certDb 34536 [(23167,491), (24358,493), (1260,512)] (by decide +kernel)
private theorem r34537 : OptReplay.Span certDb 34537 34538 :=
  OptReplay.advanceRup certDb 34537 [(21537,419), (26607,491), (27328,493), (1260,512)] (by decide +kernel)
private theorem r34538 : OptReplay.Span certDb 34538 34539 :=
  OptReplay.advanceRup certDb 34538 [(6768,107), (6921,51), (6922,3), (1161,67), (1070,123), (27307,27), (1163,35), (1263,500), (26751,19), (34497,491), (1260,492), (24358,509), (25396,429), (27328,418), (1880,437), (26228,469), (18158,403), (32714,459), (32713,512)] (by decide +kernel)
private theorem r34539 : OptReplay.Span certDb 34539 34540 :=
  OptReplay.advanceRup certDb 34539 [(31569,429), (33423,512)] (by decide +kernel)
private theorem r34540 : OptReplay.Span certDb 34540 34541 :=
  OptReplay.advanceRup certDb 34540 [(1405,509), (258,469), (8903,512)] (by decide +kernel)
private theorem r34541 : OptReplay.Span certDb 34541 34542 :=
  OptReplay.advanceRup certDb 34541 [(27307,27), (1070,123), (7052,11), (28106,83), (1263,500), (25708,413), (20040,437), (18151,483), (1161,67), (32533,459), (1248,460), (34539,477), (34540,453), (8900,492), (24358,509), (25396,429), (32695,512)] (by decide +kernel)
private theorem r34542 : OptReplay.Span certDb 34542 34543 :=
  OptReplay.advanceRup certDb 34542 [(27307,27), (1070,123), (34538,42), (7052,11), (28106,83), (1263,500), (25708,413), (20040,437), (6768,107), (32532,18), (6921,51), (1161,67), (18151,483), (21384,418), (34541,403), (8885,442), (25321,460), (25326,492), (34539,477), (24358,509), (33427,389), (31587,512)] (by decide +kernel)
private theorem r34543 : OptReplay.Span certDb 34543 34544 :=
  OptReplay.advanceRup certDb 34543 [(29,477), (24488,485), (33885,397), (1257,482), (27822,512)] (by decide +kernel)
private theorem r34544 : OptReplay.Span certDb 34544 34545 :=
  OptReplay.advanceRup certDb 34544 [(33531,382), (3311,512)] (by decide +kernel)
private theorem r34545 : OptReplay.Span certDb 34545 34546 :=
  OptReplay.advanceRup certDb 34545 [(1258,228), (7431,224), (898,205), (5734,201), (7415,512)] (by decide +kernel)
private theorem r34546 : OptReplay.Span certDb 34546 34547 :=
  OptReplay.advanceRup certDb 34546 [(1258,228), (7431,224), (844,177), (796,249), (7400,180), (7442,252), (5445,512)] (by decide +kernel)
private theorem r34547 : OptReplay.Span certDb 34547 34548 :=
  OptReplay.advanceRup certDb 34547 [(7431,224), (34546,149), (844,177), (7369,144), (7400,180), (34545,512)] (by decide +kernel)
private theorem r34548 : OptReplay.Span certDb 34548 34549 :=
  OptReplay.advanceRup certDb 34548 [(852,177), (5736,225), (5762,201), (7400,180), (7430,228), (7415,204), (898,512)] (by decide +kernel)
private theorem r34549 : OptReplay.Span certDb 34549 34550 :=
  OptReplay.advanceRup certDb 34549 [(26022,83), (25311,443), (34043,451), (102,483), (34512,467), (1257,484), (7567,458), (1251,468), (17775,410), (2046,512)] (by decide +kernel)
private theorem r34550 : OptReplay.Span certDb 34550 34551 :=
  OptReplay.advanceRup certDb 34550 [(1260,492), (34305,509), (34549,419), (1239,420), (31661,468), (25673,405), (1233,402), (28557,485), (22942,443), (1257,482), (7553,450), (28486,512)] (by decide +kernel)
private theorem r34551 : OptReplay.Span certDb 34551 34552 :=
  OptReplay.advanceRup certDb 34551 [(27828,491), (25186,426), (103,467), (24256,443), (1260,492), (2015,459), (1251,468), (27850,395), (34372,419), (1239,420), (22120,501), (34452,412), (34450,429), (34543,509), (28387,512)] (by decide +kernel)
private theorem r34552 : OptReplay.Span certDb 34552 34553 :=
  OptReplay.advanceRup certDb 34552 [(862,175), (1243,172), (34387,207), (5777,231), (923,159), (5794,215), (1249,204), (1258,228), (32814,189), (34386,512)] (by decide +kernel)
private theorem r34553 : OptReplay.Span certDb 34553 34554 :=
  OptReplay.advanceRup certDb 34553 [(1246,188), (7405,184), (1009,157), (7376,152), (5758,209), (5772,161), (7419,212), (7380,164), (6129,512)] (by decide +kernel)
private theorem r34554 : OptReplay.Span certDb 34554 34555 :=
  OptReplay.advanceRup certDb 34554 [(33561,151), (1234,148), (828,237), (33861,205), (33542,206), (33132,220), (32833,228), (34387,223), (5680,189), (32901,191), (1246,512)] (by decide +kernel)
private theorem r34555 : OptReplay.Span certDb 34555 34556 :=
  OptReplay.advanceRup certDb 34555 [(1234,148), (34017,231), (862,175), (34552,223), (33357,206), (5575,167), (5568,215), (1258,228), (1255,220), (34399,205), (32789,181), (8894,512)] (by decide +kernel)
private theorem r34556 : OptReplay.Span certDb 34556 34557 :=
  OptReplay.advanceRup certDb 34556 [(5800,207), (34375,140), (1249,204), (930,221), (34384,512)] (by decide +kernel)
private theorem r34557 : OptReplay.Span certDb 34557 34558 :=
  OptReplay.advanceRup certDb 34557 [(1234,148), (34017,231), (34555,191), (1258,228), (1246,188), (5980,205), (1007,181), (33194,512)] (by decide +kernel)
private theorem r34558 : OptReplay.Span certDb 34558 34559 :=
  OptReplay.advanceRup certDb 34558 [(33575,329), (692,273), (20173,377), (24841,296), (4155,305), (4721,353), (21390,512)] (by decide +kernel)
private theorem r34559 : OptReplay.Span certDb 34559 34560 :=
  OptReplay.advanceRup certDb 34559 [(19406,464), (2963,512)] (by decide +kernel)
private theorem r34560 : OptReplay.Span certDb 34560 34561 :=
  OptReplay.advanceRup certDb 34560 [(31049,472), (1647,512)] (by decide +kernel)
private theorem r34561 : OptReplay.Span certDb 34561 34562 :=
  OptReplay.advanceRup certDb 34561 [(34398,222), (34556,512)] (by decide +kernel)
private theorem r34562 : OptReplay.Span certDb 34562 34563 :=
  OptReplay.advanceRup certDb 34562 [(28468,345), (33730,512)] (by decide +kernel)
private theorem r34563 : OptReplay.Span certDb 34563 34564 :=
  OptReplay.advanceRup certDb 34563 [(33311,191), (34465,148), (1246,188), (34236,206), (34553,241), (33320,220), (7438,244), (5680,512)] (by decide +kernel)
private theorem r34564 : OptReplay.Span certDb 34564 34565 :=
  OptReplay.advanceRup certDb 34564 [(34043,451), (102,483), (22829,459), (7567,512)] (by decide +kernel)
private theorem r34565 : OptReplay.Span certDb 34565 34566 :=
  OptReplay.advanceRup certDb 34565 [(22399,507), (1233,404), (143,453), (34564,419), (1239,420), (2271,485), (25673,477), (2326,437), (1257,482), (27822,396), (27652,512)] (by decide +kernel)
private theorem r34566 : OptReplay.Span certDb 34566 34567 :=
  OptReplay.advanceRup certDb 34566 [(34501,2), (24647,459), (27828,475), (99,483), (1254,476), (1257,484), (25132,421), (221,453), (2253,493), (34441,67), (8900,512)] (by decide +kernel)
private theorem r34567 : OptReplay.Span certDb 34567 34568 :=
  OptReplay.advanceRup certDb 34567 [(26022,83), (34501,2), (34566,491), (1260,492), (24358,509), (25396,429), (1242,426), (27415,467), (1251,468), (24597,477), (1254,474), (24256,443), (28387,122), (17902,11), (1075,27), (25188,501), (21475,437), (6457,51), (22982,512)] (by decide +kernel)
private theorem r34568 : OptReplay.Span certDb 34568 34569 :=
  OptReplay.advanceRup certDb 34568 [(34528,43), (27828,475), (100,403), (34245,507), (1254,476), (34417,467), (19486,418), (23230,512)] (by decide +kernel)
private theorem r34569 : OptReplay.Span certDb 34569 34570 :=
  OptReplay.advanceRup certDb 34569 [(6617,67), (7269,2), (34568,491), (23487,11), (34528,43), (1061,123), (1096,35), (22399,507), (34417,467), (1233,404), (34564,419), (1251,468), (19571,412), (1239,420), (34443,512)] (by decide +kernel)
private theorem r34570 : OptReplay.Span certDb 34570 34571 :=
  OptReplay.advanceRup certDb 34570 [(34305,509), (23692,429), (8888,512)] (by decide +kernel)
private theorem r34571 : OptReplay.Span certDb 34571 34572 :=
  OptReplay.advanceRup certDb 34571 [(34452,444), (25132,477), (24339,512)] (by decide +kernel)
private theorem r34572 : OptReplay.Span certDb 34572 34573 :=
  OptReplay.advanceRup certDb 34572 [(99,483), (25127,395), (1257,484), (27828,475), (1254,476), (24647,459), (25768,34), (23190,509), (33954,83), (7329,122), (19501,493), (23148,501), (18523,452), (7563,428), (25183,405), (25859,468), (24837,512)] (by decide +kernel)
private theorem r34573 : OptReplay.Span certDb 34573 34574 :=
  OptReplay.advanceRup certDb 34573 [(23242,34), (20399,512)] (by decide +kernel)
private theorem r34574 : OptReplay.Span certDb 34574 34575 :=
  OptReplay.advanceRup certDb 34574 [(23651,107), (34573,18), (25768,34), (33954,83), (7329,122), (24647,459), (27828,475), (99,483), (1254,476), (1257,484), (34572,444), (221,453), (2253,493), (18523,512)] (by decide +kernel)
private theorem r34575 : OptReplay.Span certDb 34575 34576 :=
  OptReplay.advanceRup certDb 34575 [(23651,107), (1260,492), (25150,11), (8881,396), (25183,405), (24508,429), (23643,436), (27629,388), (31660,468), (2921,512)] (by decide +kernel)
private theorem r34576 : OptReplay.Span certDb 34576 34577 :=
  OptReplay.advanceRup certDb 34576 [(23651,107), (1260,492), (34575,500), (85,485), (24503,429), (27224,469), (1868,413), (22956,512)] (by decide +kernel)
private theorem r34577 : OptReplay.Span certDb 34577 34578 :=
  OptReplay.advanceRup certDb 34577 [(23651,107), (34574,491), (1260,492), (34573,18), (25768,34), (33954,83), (7329,122), (25150,11), (34576,477), (1254,474), (25188,501), (103,467), (19518,483), (8881,396), (1257,484), (23506,512)] (by decide +kernel)
private theorem r34578 : OptReplay.Span certDb 34578 34579 :=
  OptReplay.advanceRup certDb 34578 [(6399,123), (7329,82), (1177,51), (31686,67), (6939,19), (6938,35), (1138,27), (23651,107), (27828,475), (1254,476), (34477,429), (1242,426), (34327,493), (34324,508), (34332,512)] (by decide +kernel)
private theorem r34579 : OptReplay.Span certDb 34579 34580 :=
  OptReplay.advanceRup certDb 34579 [(1233,404), (34302,429), (2326,437), (28387,508), (8885,412), (23630,460), (1436,512)] (by decide +kernel)
private theorem r34580 : OptReplay.Span certDb 34580 34581 :=
  OptReplay.advanceRup certDb 34580 [(24647,459), (27828,475), (99,483), (100,403), (34245,507), (22634,501), (1257,484), (21382,410), (1233,404), (26683,443), (19511,421), (1239,418), (28426,427), (1242,428), (33496,509), (34302,493), (16475,444), (34238,477), (31270,512)] (by decide +kernel)
private theorem r34581 : OptReplay.Span certDb 34581 34582 :=
  OptReplay.advanceRup certDb 34581 [(27345,114), (23678,107), (1163,35), (27307,27), (7035,19), (1070,123), (1161,67), (6915,99), (32485,43), (7033,51), (34580,491), (1260,492), (27883,83), (34549,419), (34305,509), (1239,420), (21640,429), (31437,501), (28387,475), (34550,512)] (by decide +kernel)
private theorem r34582 : OptReplay.Span certDb 34582 34583 :=
  OptReplay.advanceRup certDb 34582 [(27315,305), (578,353), (21390,512)] (by decide +kernel)
private theorem r34583 : OptReplay.Span certDb 34583 34584 :=
  OptReplay.advanceRup certDb 34583 [(849,177), (6141,153), (7371,512)] (by decide +kernel)
private theorem r34584 : OptReplay.Span certDb 34584 34585 :=
  OptReplay.advanceRup certDb 34584 [(31910,113), (32281,81), (21291,89), (1262,372), (1250,340), (32507,25), (1253,348), (31819,365), (1235,284), (25245,512)] (by decide +kernel)
private theorem r34585 : OptReplay.Span certDb 34585 34586 :=
  OptReplay.advanceRup certDb 34585 [(670,269), (668,309), (7465,398), (7499,438), (2995,512)] (by decide +kernel)
private theorem r34586 : OptReplay.Span certDb 34586 34587 :=
  OptReplay.advanceRup certDb 34586 [(1235,24), (24133,512)] (by decide +kernel)
private theorem r34587 : OptReplay.Span certDb 34587 34588 :=
  OptReplay.advanceRup certDb 34587 [(34584,33), (31797,89), (1238,292), (1253,348), (25284,512)] (by decide +kernel)
private theorem r34588 : OptReplay.Span certDb 34588 34589 :=
  OptReplay.advanceRup certDb 34588 [(1235,24), (34587,105), (1259,364), (25167,277), (521,301), (17136,293), (32625,81), (1241,40), (1238,32), (10932,121), (31927,113), (21293,89), (7327,512)] (by decide +kernel)
private theorem r34589 : OptReplay.Span certDb 34589 34590 :=
  OptReplay.advanceRup certDb 34589 [(1235,284), (7290,414), (22328,512)] (by decide +kernel)
private theorem r34590 : OptReplay.Span certDb 34590 34591 :=
  OptReplay.advanceRup certDb 34590 [(18566,81), (27447,41), (22101,49), (7303,512)] (by decide +kernel)
private theorem r34591 : OptReplay.Span certDb 34591 34592 :=
  OptReplay.advanceRup certDb 34591 [(1790,503), (2504,399), (170,455), (7523,372), (7465,268), (7505,324), (3942,512)] (by decide +kernel)
private theorem r34592 : OptReplay.Span certDb 34592 34593 :=
  OptReplay.advanceRup certDb 34592 [(23995,121), (32307,81), (31797,89), (7327,112), (24479,0), (11525,512)] (by decide +kernel)
private theorem r34593 : OptReplay.Span certDb 34593 34594 :=
  OptReplay.advanceRup certDb 34593 [(515,357), (1256,96), (23304,113), (18583,41), (28598,89), (1262,372), (1253,348), (3853,512)] (by decide +kernel)
private theorem r34594 : OptReplay.Span certDb 34594 34595 :=
  OptReplay.advanceRup certDb 34594 [(34588,284), (25117,357), (602,349), (1256,96), (1253,88), (19054,113), (23724,121), (23981,81), (1262,372), (17448,512)] (by decide +kernel)
private theorem r34595 : OptReplay.Span certDb 34595 34596 :=
  OptReplay.advanceRup certDb 34595 [(23702,333), (20433,512)] (by decide +kernel)
private theorem r34596 : OptReplay.Span certDb 34596 34597 :=
  OptReplay.advanceRup certDb 34596 [(1262,112), (24985,357), (1256,96), (25269,301), (23312,41), (1241,512)] (by decide +kernel)
private theorem r34597 : OptReplay.Span certDb 34597 34598 :=
  OptReplay.advanceRup certDb 34597 [(32103,349), (4621,357), (1253,88), (25384,512)] (by decide +kernel)
private theorem r34598 : OptReplay.Span certDb 34598 34599 :=
  OptReplay.advanceRup certDb 34598 [(515,357), (3377,381), (595,349), (640,261), (1256,96), (1253,88), (23943,121), (11707,1), (8875,512)] (by decide +kernel)
private theorem r34599 : OptReplay.Span certDb 34599 34600 :=
  OptReplay.advanceRup certDb 34599 [(357,425), (27696,465), (34100,512)] (by decide +kernel)
private theorem r34600 : OptReplay.Span certDb 34600 34601 :=
  OptReplay.advanceRup certDb 34600 [(24151,497), (61,505), (200,449), (33988,465), (2399,473), (7570,512)] (by decide +kernel)
private theorem r34601 : OptReplay.Span certDb 34601 34602 :=
  OptReplay.advanceRup certDb 34601 [(443,297), (31172,257), (7489,304), (22096,512)] (by decide +kernel)
private theorem r34602 : OptReplay.Span certDb 34602 34603 :=
  OptReplay.advanceRup certDb 34602 [(32624,0), (23730,512)] (by decide +kernel)
private theorem r34603 : OptReplay.Span certDb 34603 34604 :=
  OptReplay.advanceRup certDb 34603 [(1259,104), (27366,293), (31910,33), (1238,512)] (by decide +kernel)
private theorem r34604 : OptReplay.Span certDb 34604 34605 :=
  OptReplay.advanceRup certDb 34604 [(1235,24), (26834,293), (34592,105), (26835,365), (1259,512)] (by decide +kernel)
private theorem r34605 : OptReplay.Span certDb 34605 34606 :=
  OptReplay.advanceRup certDb 34605 [(31917,292), (3869,512)] (by decide +kernel)
private theorem r34606 : OptReplay.Span certDb 34606 34607 :=
  OptReplay.advanceRup certDb 34606 [(7288,54), (23457,512)] (by decide +kernel)
private theorem r34607 : OptReplay.Span certDb 34607 34608 :=
  OptReplay.advanceRup certDb 34607 [(26383,97), (20437,89), (7335,486), (7332,478), (1781,512)] (by decide +kernel)
private theorem r34608 : OptReplay.Span certDb 34608 34609 :=
  OptReplay.advanceRup certDb 34608 [(23518,364), (24998,512)] (by decide +kernel)
private theorem r34609 : OptReplay.Span certDb 34609 34610 :=
  OptReplay.advanceRup certDb 34609 [(18558,81), (32507,512)] (by decide +kernel)
private theorem r34610 : OptReplay.Span certDb 34610 34611 :=
  OptReplay.advanceRup certDb 34610 [(34421,220), (5852,512)] (by decide +kernel)
private theorem r34611 : OptReplay.Span certDb 34611 34612 :=
  OptReplay.advanceRup certDb 34611 [(18307,113), (32625,276), (1262,372), (462,512)] (by decide +kernel)
private theorem r34612 : OptReplay.Span certDb 34612 34613 :=
  OptReplay.advanceRup certDb 34612 [(602,349), (1253,88), (703,309), (31810,381), (706,277), (25000,365), (31933,33), (32496,293), (1238,512)] (by decide +kernel)
private theorem r34613 : OptReplay.Span certDb 34613 34614 :=
  OptReplay.advanceRup certDb 34613 [(4972,293), (34608,512)] (by decide +kernel)
private theorem r34614 : OptReplay.Span certDb 34614 34615 :=
  OptReplay.advanceRup certDb 34614 [(34613,341), (25000,365), (34612,105), (1259,512)] (by decide +kernel)
private theorem r34615 : OptReplay.Span certDb 34615 34616 :=
  OptReplay.advanceRup certDb 34615 [(703,309), (1250,80), (7494,300), (24778,512)] (by decide +kernel)
private theorem r34616 : OptReplay.Span certDb 34616 34617 :=
  OptReplay.advanceRup certDb 34616 [(1235,24), (18307,113), (1262,372), (20433,349), (24132,261), (7467,268), (24438,277), (7455,324), (3942,512)] (by decide +kernel)
private theorem r34617 : OptReplay.Span certDb 34617 34618 :=
  OptReplay.advanceRup certDb 34617 [(19257,261), (4601,357), (3439,381), (7456,512)] (by decide +kernel)
private theorem r34618 : OptReplay.Span certDb 34618 34619 :=
  OptReplay.advanceRup certDb 34618 [(4754,295), (4509,359), (7486,512)] (by decide +kernel)
private theorem r34619 : OptReplay.Span certDb 34619 34620 :=
  OptReplay.advanceRup certDb 34619 [(25141,15), (1087,23), (1145,79), (24261,103), (24611,71), (23559,63), (7321,110), (32667,30), (6477,512)] (by decide +kernel)
private theorem r34620 : OptReplay.Span certDb 34620 34621 :=
  OptReplay.advanceRup certDb 34620 [(33444,62), (34310,512)] (by decide +kernel)
private theorem r34621 : OptReplay.Span certDb 34621 34622 :=
  OptReplay.advanceRup certDb 34621 [(31988,364), (32149,292), (4323,512)] (by decide +kernel)
private theorem r34622 : OptReplay.Span certDb 34622 34623 :=
  OptReplay.advanceRup certDb 34622 [(3449,381), (34621,512)] (by decide +kernel)
private theorem r34623 : OptReplay.Span certDb 34623 34624 :=
  OptReplay.advanceRup certDb 34623 [(24371,32), (31461,512)] (by decide +kernel)
private theorem r34624 : OptReplay.Span certDb 34624 34625 :=
  OptReplay.advanceRup certDb 34624 [(21737,494), (1303,512)] (by decide +kernel)
private theorem r34625 : OptReplay.Span certDb 34625 34626 :=
  OptReplay.advanceRup certDb 34625 [(714,305), (25216,345), (7489,296), (7511,376), (443,512)] (by decide +kernel)
private theorem r34626 : OptReplay.Span certDb 34626 34627 :=
  OptReplay.advanceRup certDb 34626 [(23621,287), (554,359), (13946,512)] (by decide +kernel)
private theorem r34627 : OptReplay.Span certDb 34627 34628 :=
  OptReplay.advanceRup certDb 34627 [(33939,31), (32266,512)] (by decide +kernel)
private theorem r34628 : OptReplay.Span certDb 34628 34629 :=
  OptReplay.advanceRup certDb 34628 [(24796,358), (26669,367), (450,311), (18403,270), (3772,335), (31256,318), (3224,512)] (by decide +kernel)
private theorem r34629 : OptReplay.Span certDb 34629 34630 :=
  OptReplay.advanceRup certDb 34629 [(7566,456), (7550,496), (2124,512)] (by decide +kernel)
private theorem r34630 : OptReplay.Span certDb 34630 34631 :=
  OptReplay.advanceRup certDb 34630 [(20104,445), (2564,405), (26412,512)] (by decide +kernel)
private theorem r34631 : OptReplay.Span certDb 34631 34632 :=
  OptReplay.advanceRup certDb 34631 [(4473,361), (5060,289), (5056,305), (7520,488), (7478,416), (21379,432), (1662,409), (19329,392), (1664,512)] (by decide +kernel)
private theorem r34632 : OptReplay.Span certDb 34632 34633 :=
  OptReplay.advanceRup certDb 34632 [(7478,416), (7480,320), (2458,489), (34481,361), (7520,512)] (by decide +kernel)
private theorem r34633 : OptReplay.Span certDb 34633 34634 :=
  OptReplay.advanceRup certDb 34633 [(4914,345), (3657,377), (7511,512)] (by decide +kernel)
private theorem r34634 : OptReplay.Span certDb 34634 34635 :=
  OptReplay.advanceRup certDb 34634 [(392,287), (383,359), (681,295), (17729,311), (7486,512)] (by decide +kernel)
private theorem r34635 : OptReplay.Span certDb 34635 34636 :=
  OptReplay.advanceRup certDb 34635 [(3300,351), (383,359), (739,295), (18949,319), (7487,512)] (by decide +kernel)
private theorem r34636 : OptReplay.Span certDb 34636 34637 :=
  OptReplay.advanceRup certDb 34636 [(23935,121), (31684,1), (8875,512)] (by decide +kernel)
private theorem r34637 : OptReplay.Span certDb 34637 34638 :=
  OptReplay.advanceRup certDb 34637 [(319,431), (31276,511), (14120,512)] (by decide +kernel)
private theorem r34638 : OptReplay.Span certDb 34638 34639 :=
  OptReplay.advanceRup certDb 34638 [(34613,333), (3885,357), (3920,325), (7506,512)] (by decide +kernel)
private theorem r34639 : OptReplay.Span certDb 34639 34640 :=
  OptReplay.advanceRup certDb 34639 [(34562,321), (34257,512)] (by decide +kernel)
private theorem r34640 : OptReplay.Span certDb 34640 34641 :=
  OptReplay.advanceRup certDb 34640 [(27366,341), (31867,333), (471,309), (1250,80), (7494,300), (34597,512)] (by decide +kernel)
private theorem r34641 : OptReplay.Span certDb 34641 34642 :=
  OptReplay.advanceRup certDb 34641 [(21386,426), (7478,418), (27415,467), (34564,490), (23230,512)] (by decide +kernel)
private theorem r34642 : OptReplay.Span certDb 34642 34643 :=
  OptReplay.advanceRup certDb 34642 [(358,393), (357,417), (34641,512)] (by decide +kernel)
private theorem r34643 : OptReplay.Span certDb 34643 34644 :=
  OptReplay.advanceRup certDb 34643 [(1826,503), (28726,479), (2207,463), (22817,512)] (by decide +kernel)
private theorem r34644 : OptReplay.Span certDb 34644 34645 :=
  OptReplay.advanceRup certDb 34644 [(319,431), (34637,399), (14120,510), (25287,512)] (by decide +kernel)
private theorem r34645 : OptReplay.Span certDb 34645 34646 :=
  OptReplay.advanceRup certDb 34645 [(19480,473), (33731,449), (7551,512)] (by decide +kernel)
private theorem r34646 : OptReplay.Span certDb 34646 34647 :=
  OptReplay.advanceRup certDb 34646 [(27828,491), (2025,403), (8881,512)] (by decide +kernel)
private theorem r34647 : OptReplay.Span certDb 34647 34648 :=
  OptReplay.advanceRup certDb 34647 [(34564,490), (23230,512)] (by decide +kernel)
private theorem r34648 : OptReplay.Span certDb 34648 34649 :=
  OptReplay.advanceRup certDb 34648 [(27437,113), (32216,49), (20180,33), (7294,96), (31541,40), (12415,512)] (by decide +kernel)
private theorem r34649 : OptReplay.Span certDb 34649 34650 :=
  OptReplay.advanceRup certDb 34649 [(7544,398), (25339,512)] (by decide +kernel)
private theorem r34650 : OptReplay.Span certDb 34650 34651 :=
  OptReplay.advanceRup certDb 34650 [(23252,25), (12661,49), (7285,512)] (by decide +kernel)
private theorem r34651 : OptReplay.Span certDb 34651 34652 :=
  OptReplay.advanceRup certDb 34651 [(1764,439), (1766,415), (72,407), (7549,512)] (by decide +kernel)
private theorem r34652 : OptReplay.Span certDb 34652 34653 :=
  OptReplay.advanceRup certDb 34652 [(7556,438), (31673,512)] (by decide +kernel)
private theorem r34653 : OptReplay.Span certDb 34653 34654 :=
  OptReplay.advanceRup certDb 34653 [(24304,1), (13763,25), (13375,97), (10739,121), (7266,512)] (by decide +kernel)
private theorem r34654 : OptReplay.Span certDb 34654 34655 :=
  OptReplay.advanceRup certDb 34654 [(34605,300), (521,512)] (by decide +kernel)
private theorem r34655 : OptReplay.Span certDb 34655 34656 :=
  OptReplay.advanceRup certDb 34655 [(919,143), (5798,239), (7367,512)] (by decide +kernel)
private theorem r34656 : OptReplay.Span certDb 34656 34657 :=
  OptReplay.advanceRup certDb 34656 [(10209,57), (10007,89), (10186,65), (10231,33), (7295,512)] (by decide +kernel)
private theorem r34657 : OptReplay.Span certDb 34657 34658 :=
  OptReplay.advanceRup certDb 34657 [(7570,496), (18291,433), (19137,512)] (by decide +kernel)
private theorem r34658 : OptReplay.Span certDb 34658 34659 :=
  OptReplay.advanceRup certDb 34658 [(6505,31), (6503,71), (32667,62), (13987,110), (6480,512)] (by decide +kernel)
private theorem r34659 : OptReplay.Span certDb 34659 34660 :=
  OptReplay.advanceRup certDb 34659 [(827,229), (828,149), (33594,189), (1258,230), (1234,150), (1246,190), (5949,512)] (by decide +kernel)
private theorem r34660 : OptReplay.Span certDb 34660 34661 :=
  OptReplay.advanceRup certDb 34660 [(33588,247), (34440,205), (1249,206), (34659,237), (1261,238), (33717,231), (858,175), (1258,228), (1243,172), (17230,512)] (by decide +kernel)
private theorem r34661 : OptReplay.Span certDb 34661 34662 :=
  OptReplay.advanceRup certDb 34661 [(377,351), (20388,335), (392,287), (7469,270), (32347,512)] (by decide +kernel)
private theorem r34662 : OptReplay.Span certDb 34662 34663 :=
  OptReplay.advanceRup certDb 34662 [(27624,279), (33942,327), (13944,512)] (by decide +kernel)
private theorem r34663 : OptReplay.Span certDb 34663 34664 :=
  OptReplay.advanceRup certDb 34663 [(377,351), (3343,287), (17189,512)] (by decide +kernel)
private theorem r34664 : OptReplay.Span certDb 34664 34665 :=
  OptReplay.advanceRup certDb 34664 [(23507,389), (260,429), (7532,396), (1461,509), (34630,477), (24099,512)] (by decide +kernel)
private theorem r34665 : OptReplay.Span certDb 34665 34666 :=
  OptReplay.advanceRup certDb 34665 [(1074,43), (1075,27), (25274,10), (6458,512)] (by decide +kernel)
private theorem r34666 : OptReplay.Span certDb 34666 34667 :=
  OptReplay.advanceRup certDb 34666 [(28624,285), (21484,512)] (by decide +kernel)
private theorem r34667 : OptReplay.Span certDb 34667 34668 :=
  OptReplay.advanceRup certDb 34667 [(17560,361), (7503,320), (4134,337), (4155,305), (7489,512)] (by decide +kernel)
private theorem r34668 : OptReplay.Span certDb 34668 34669 :=
  OptReplay.advanceRup certDb 34668 [(22500,309), (639,341), (7494,512)] (by decide +kernel)
private theorem r34669 : OptReplay.Span certDb 34669 34670 :=
  OptReplay.advanceRup certDb 34669 [(34667,313), (7503,320), (7489,336), (7490,376), (27420,512)] (by decide +kernel)
private theorem r34670 : OptReplay.Span certDb 34670 34671 :=
  OptReplay.advanceRup certDb 34670 [(34258,448), (34004,504), (32254,512)] (by decide +kernel)
private theorem r34671 : OptReplay.Span certDb 34671 34672 :=
  OptReplay.advanceRup certDb 34671 [(526,363), (31769,306), (571,512)] (by decide +kernel)
private theorem r34672 : OptReplay.Span certDb 34672 34673 :=
  OptReplay.advanceRup certDb 34672 [(28486,451), (32586,395), (2615,427), (2616,419), (21380,512)] (by decide +kernel)
private theorem r34673 : OptReplay.Span certDb 34673 34674 :=
  OptReplay.advanceRup certDb 34673 [(4492,289), (4439,353), (7479,512)] (by decide +kernel)
private theorem r34674 : OptReplay.Span certDb 34674 34675 :=
  OptReplay.advanceRup certDb 34674 [(34673,313), (7471,272), (4450,353), (4505,289), (7479,512)] (by decide +kernel)
private theorem r34675 : OptReplay.Span certDb 34675 34676 :=
  OptReplay.advanceRup certDb 34675 [(3068,441), (3079,401), (21389,512)] (by decide +kernel)
private theorem r34676 : OptReplay.Span certDb 34676 34677 :=
  OptReplay.advanceRup certDb 34676 [(34562,313), (26490,273), (7471,512)] (by decide +kernel)
private theorem r34677 : OptReplay.Span certDb 34677 34678 :=
  OptReplay.advanceRup certDb 34677 [(13992,114), (7328,82), (26022,512)] (by decide +kernel)
private theorem r34678 : OptReplay.Span certDb 34678 34679 :=
  OptReplay.advanceRup certDb 34678 [(1177,51), (26022,115), (6928,99), (7104,35), (7297,512)] (by decide +kernel)
private theorem r34679 : OptReplay.Span certDb 34679 34680 :=
  OptReplay.advanceRup certDb 34679 [(7469,286), (33916,295), (392,263), (7457,512)] (by decide +kernel)
private theorem r34680 : OptReplay.Span certDb 34680 34681 :=
  OptReplay.advanceRup certDb 34680 [(33554,31), (34620,512)] (by decide +kernel)
private theorem r34681 : OptReplay.Span certDb 34681 34682 :=
  OptReplay.advanceRup certDb 34681 [(34678,3), (1192,27), (6941,99), (6440,123), (7270,512)] (by decide +kernel)
private theorem r34682 : OptReplay.Span certDb 34682 34683 :=
  OptReplay.advanceRup certDb 34682 [(25113,58), (6938,512)] (by decide +kernel)
private theorem r34683 : OptReplay.Span certDb 34683 34684 :=
  OptReplay.advanceRup certDb 34683 [(392,383), (631,343), (33942,375), (34499,351), (7515,512)] (by decide +kernel)
private theorem r34684 : OptReplay.Span certDb 34684 34685 :=
  OptReplay.advanceRup certDb 34684 [(631,343), (5073,335), (32320,512)] (by decide +kernel)
private theorem r34685 : OptReplay.Span certDb 34685 34686 :=
  OptReplay.advanceRup certDb 34685 [(33529,385), (32056,512)] (by decide +kernel)
private theorem r34686 : OptReplay.Span certDb 34686 34687 :=
  OptReplay.advanceRup certDb 34686 [(23532,273), (7471,312), (33575,329), (621,345), (4156,265), (7462,512)] (by decide +kernel)
private theorem r34687 : OptReplay.Span certDb 34687 34688 :=
  OptReplay.advanceRup certDb 34687 [(34686,369), (34676,257), (32664,345), (7471,312), (31095,377), (7511,512)] (by decide +kernel)
private theorem r34688 : OptReplay.Span certDb 34688 34689 :=
  OptReplay.advanceRup certDb 34688 [(22634,501), (224,445), (2255,485), (8897,58), (27266,405), (25957,512)] (by decide +kernel)
private theorem r34689 : OptReplay.Span certDb 34689 34690 :=
  OptReplay.advanceRup certDb 34689 [(23658,58), (6820,512)] (by decide +kernel)
private theorem r34690 : OptReplay.Span certDb 34690 34691 :=
  OptReplay.advanceRup certDb 34690 [(499,369), (3654,377), (23672,337), (7511,512)] (by decide +kernel)
private theorem r34691 : OptReplay.Span certDb 34691 34692 :=
  OptReplay.advanceRup certDb 34691 [(29571,265), (23672,337), (25759,377), (34690,289), (7511,368), (7480,312), (4086,512)] (by decide +kernel)
private theorem r34692 : OptReplay.Span certDb 34692 34693 :=
  OptReplay.advanceRup certDb 34692 [(34691,329), (31445,377), (7462,264), (25755,336), (4474,512)] (by decide +kernel)
private theorem r34693 : OptReplay.Span certDb 34693 34694 :=
  OptReplay.advanceRup certDb 34693 [(34692,320), (538,329), (4469,337), (7462,264), (31813,512)] (by decide +kernel)
private theorem r34694 : OptReplay.Span certDb 34694 34695 :=
  OptReplay.advanceRup certDb 34694 [(295,425), (163,393), (33563,417), (7526,512)] (by decide +kernel)
private theorem r34695 : OptReplay.Span certDb 34695 34696 :=
  OptReplay.advanceRup certDb 34695 [(23414,33), (31909,41), (24373,512)] (by decide +kernel)
private theorem r34696 : OptReplay.Span certDb 34696 34697 :=
  OptReplay.advanceRup certDb 34696 [(11207,41), (24468,1), (11209,9), (25988,33), (7264,512)] (by decide +kernel)
private theorem r34697 : OptReplay.Span certDb 34697 34698 :=
  OptReplay.advanceRup certDb 34697 [(34695,17), (34696,81), (25987,33), (7264,8), (7265,64), (11265,512)] (by decide +kernel)
private theorem r34698 : OptReplay.Span certDb 34698 34699 :=
  OptReplay.advanceRup certDb 34698 [(34696,81), (34695,17), (21766,1), (11262,65), (7265,512)] (by decide +kernel)
private theorem r34699 : OptReplay.Span certDb 34699 34700 :=
  OptReplay.advanceRup certDb 34699 [(1815,431), (2705,463), (26670,512)] (by decide +kernel)
private theorem r34700 : OptReplay.Span certDb 34700 34701 :=
  OptReplay.advanceRup certDb 34700 [(19040,17), (27438,97), (34696,25), (32304,57), (7266,0), (7285,48), (11206,512)] (by decide +kernel)
private theorem r34701 : OptReplay.Span certDb 34701 34702 :=
  OptReplay.advanceRup certDb 34701 [(32303,57), (24470,512)] (by decide +kernel)
private theorem r34702 : OptReplay.Span certDb 34702 34703 :=
  OptReplay.advanceRup certDb 34702 [(20,477), (1411,445), (1407,453), (7555,512)] (by decide +kernel)
private theorem r34703 : OptReplay.Span certDb 34703 34704 :=
  OptReplay.advanceRup certDb 34703 [(2100,497), (19094,512)] (by decide +kernel)
private theorem r34704 : OptReplay.Span certDb 34704 34705 :=
  OptReplay.advanceRup certDb 34704 [(4550,359), (18949,374), (3836,512)] (by decide +kernel)
private theorem r34705 : OptReplay.Span certDb 34705 34706 :=
  OptReplay.advanceRup certDb 34705 [(142,493), (221,477), (182,485), (22497,413), (19952,397), (7543,512)] (by decide +kernel)
private theorem r34706 : OptReplay.Span certDb 34706 34707 :=
  OptReplay.advanceRup certDb 34706 [(225,477), (33885,509), (27675,512)] (by decide +kernel)
private theorem r34707 : OptReplay.Span certDb 34707 34708 :=
  OptReplay.advanceRup certDb 34707 [(34683,294), (5293,512)] (by decide +kernel)
private theorem r34708 : OptReplay.Span certDb 34708 34709 :=
  OptReplay.advanceRup certDb 34708 [(221,477), (2904,413), (258,461), (7543,512)] (by decide +kernel)
private theorem r34709 : OptReplay.Span certDb 34709 34710 :=
  OptReplay.advanceRup certDb 34709 [(24342,303), (7497,382), (20475,287), (27356,294), (33613,512)] (by decide +kernel)
private theorem r34710 : OptReplay.Span certDb 34710 34711 :=
  OptReplay.advanceRup certDb 34710 [(4182,359), (3751,375), (739,295), (4222,311), (7486,512)] (by decide +kernel)
private theorem r34711 : OptReplay.Span certDb 34711 34712 :=
  OptReplay.advanceRup certDb 34711 [(24352,461), (34705,512)] (by decide +kernel)
private theorem r34712 : OptReplay.Span certDb 34712 34713 :=
  OptReplay.advanceRup certDb 34712 [(1520,509), (3165,429), (32745,512)] (by decide +kernel)
private theorem r34713 : OptReplay.Span certDb 34713 34714 :=
  OptReplay.advanceRup certDb 34713 [(1247,328), (490,273), (24148,312), (539,297), (24840,256), (4473,337), (8890,512)] (by decide +kernel)
private theorem r34714 : OptReplay.Span certDb 34714 34715 :=
  OptReplay.advanceRup certDb 34714 [(4170,257), (5193,281), (3632,377), (7449,512)] (by decide +kernel)
private theorem r34715 : OptReplay.Span certDb 34715 34716 :=
  OptReplay.advanceRup certDb 34715 [(23590,489), (2147,441), (13976,512)] (by decide +kernel)
private theorem r34716 : OptReplay.Span certDb 34716 34717 :=
  OptReplay.advanceRup certDb 34716 [(2666,393), (196,457), (19138,433), (7558,512)] (by decide +kernel)
private theorem r34717 : OptReplay.Span certDb 34717 34718 :=
  OptReplay.advanceRup certDb 34717 [(61,505), (22997,489), (34703,441), (7559,512)] (by decide +kernel)
private theorem r34718 : OptReplay.Span certDb 34718 34719 :=
  OptReplay.advanceRup certDb 34718 [(31122,377), (30660,512)] (by decide +kernel)
private theorem r34719 : OptReplay.Span certDb 34719 34720 :=
  OptReplay.advanceRup certDb 34719 [(4120,345), (27376,353), (34714,512)] (by decide +kernel)
private theorem r34720 : OptReplay.Span certDb 34720 34721 :=
  OptReplay.advanceRup certDb 34720 [(22137,15), (1195,23), (1107,111), (1135,31), (7281,118), (25983,512)] (by decide +kernel)
private theorem r34721 : OptReplay.Span certDb 34721 34722 :=
  OptReplay.advanceRup certDb 34721 [(31849,15), (1059,31), (27225,39), (1046,119), (27470,55), (24108,23), (23623,63), (7288,512)] (by decide +kernel)
private theorem r34722 : OptReplay.Span certDb 34722 34723 :=
  OptReplay.advanceRup certDb 34722 [(6253,39), (1050,63), (34311,512)] (by decide +kernel)
private theorem r34723 : OptReplay.Span certDb 34723 34724 :=
  OptReplay.advanceRup certDb 34723 [(276,457), (67,441), (62,473), (56,497), (25685,417), (18582,449), (7551,512)] (by decide +kernel)
private theorem r34724 : OptReplay.Span certDb 34724 34725 :=
  OptReplay.advanceRup certDb 34724 [(1247,328), (34718,337), (34719,297), (8890,512)] (by decide +kernel)
private theorem r34725 : OptReplay.Span certDb 34725 34726 :=
  OptReplay.advanceRup certDb 34725 [(27696,385), (2823,393), (2819,417), (7526,512)] (by decide +kernel)
private theorem r34726 : OptReplay.Span certDb 34726 34727 :=
  OptReplay.advanceRup certDb 34726 [(33554,31), (7206,71), (33551,62), (1152,512)] (by decide +kernel)
private theorem r34727 : OptReplay.Span certDb 34727 34728 :=
  OptReplay.advanceRup certDb 34727 [(1087,119), (1170,71), (7095,47), (7087,63), (6875,103), (7099,15), (6979,95), (33391,30), (33183,512)] (by decide +kernel)
private theorem r34728 : OptReplay.Span certDb 34728 34729 :=
  OptReplay.advanceRup certDb 34728 [(32285,416), (34685,512)] (by decide +kernel)
private theorem r34729 : OptReplay.Span certDb 34729 34730 :=
  OptReplay.advanceRup certDb 34729 [(33538,31), (34122,39), (34427,111), (6292,47), (32527,79), (6260,103), (19402,63), (19061,23), (25141,119), (33722,512)] (by decide +kernel)
private theorem r34730 : OptReplay.Span certDb 34730 34731 :=
  OptReplay.advanceRup certDb 34730 [(1057,63), (6336,31), (6337,23), (7288,512)] (by decide +kernel)
private theorem r34731 : OptReplay.Span certDb 34731 34732 :=
  OptReplay.advanceRup certDb 34731 [(1057,63), (19080,71), (1217,39), (31792,95), (7300,512)] (by decide +kernel)
private theorem r34732 : OptReplay.Span certDb 34732 34733 :=
  OptReplay.advanceRup certDb 34732 [(1247,328), (1235,280), (19256,297), (8890,336), (24149,360), (19446,272), (30660,376), (23883,512)] (by decide +kernel)
private theorem r34733 : OptReplay.Span certDb 34733 34734 :=
  OptReplay.advanceRup certDb 34733 [(1235,280), (490,273), (4088,313), (8884,512)] (by decide +kernel)
private theorem r34734 : OptReplay.Span certDb 34734 34735 :=
  OptReplay.advanceRup certDb 34734 [(22125,65), (31407,97), (7318,512)] (by decide +kernel)
private theorem r34735 : OptReplay.Span certDb 34735 34736 :=
  OptReplay.advanceRup certDb 34735 [(18933,72), (23313,17), (32365,512)] (by decide +kernel)
private theorem r34736 : OptReplay.Span certDb 34736 34737 :=
  OptReplay.advanceRup certDb 34736 [(34723,465), (1752,401), (23255,512)] (by decide +kernel)
private theorem r34737 : OptReplay.Span certDb 34737 34738 :=
  OptReplay.advanceRup certDb 34737 [(33951,31), (34122,39), (1080,119), (6751,63), (34311,512)] (by decide +kernel)
private theorem r34738 : OptReplay.Span certDb 34738 34739 :=
  OptReplay.advanceRup certDb 34738 [(31328,119), (25131,38), (26681,512)] (by decide +kernel)
private theorem r34739 : OptReplay.Span certDb 34739 34740 :=
  OptReplay.advanceRup certDb 34739 [(1216,39), (1080,119), (26750,95), (22803,87), (7330,512)] (by decide +kernel)
private theorem r34740 : OptReplay.Span certDb 34740 34741 :=
  OptReplay.advanceRup certDb 34740 [(279,465), (295,457), (168,489), (19407,481), (7566,512)] (by decide +kernel)
private theorem r34741 : OptReplay.Span certDb 34741 34742 :=
  OptReplay.advanceRup certDb 34741 [(1259,360), (489,353), (24148,329), (8899,512)] (by decide +kernel)
private theorem r34742 : OptReplay.Span certDb 34742 34743 :=
  OptReplay.advanceRup certDb 34742 [(6232,119), (34277,512)] (by decide +kernel)
private theorem r34743 : OptReplay.Span certDb 34743 34744 :=
  OptReplay.advanceRup certDb 34743 [(1045,119), (34722,512)] (by decide +kernel)
private theorem r34744 : OptReplay.Span certDb 34744 34745 :=
  OptReplay.advanceRup certDb 34744 [(23463,74), (7182,512)] (by decide +kernel)
private theorem r34745 : OptReplay.Span certDb 34745 34746 :=
  OptReplay.advanceRup certDb 34745 [(2365,427), (25190,512)] (by decide +kernel)
private theorem r34746 : OptReplay.Span certDb 34746 34747 :=
  OptReplay.advanceRup certDb 34746 [(25079,378), (3584,512)] (by decide +kernel)
private theorem r34747 : OptReplay.Span certDb 34747 34748 :=
  OptReplay.advanceRup certDb 34747 [(21868,507), (231,395), (19967,403), (25713,482), (25645,512)] (by decide +kernel)
private theorem r34748 : OptReplay.Span certDb 34748 34749 :=
  OptReplay.advanceRup certDb 34748 [(1211,59), (1227,11), (31447,35), (23565,91), (22831,397), (32039,66), (8880,476), (20076,512)] (by decide +kernel)
private theorem r34749 : OptReplay.Span certDb 34749 34750 :=
  OptReplay.advanceRup certDb 34749 [(25673,421), (27298,461), (1239,34), (1248,74), (6666,512)] (by decide +kernel)
private theorem r34750 : OptReplay.Span certDb 34750 34751 :=
  OptReplay.advanceRup certDb 34750 [(27415,427), (27317,451), (2334,491), (32769,403), (34512,442), (2590,419), (2591,411), (34747,459), (103,499), (1260,492), (34748,19), (1233,404), (19941,91), (34749,477), (21450,10), (1192,75), (28458,67), (7320,512)] (by decide +kernel)
private theorem r34751 : OptReplay.Span certDb 34751 34752 :=
  OptReplay.advanceRup certDb 34751 [(34689,75), (23669,59), (23374,35), (8880,10), (32039,66), (6833,512)] (by decide +kernel)
private theorem r34752 : OptReplay.Span certDb 34752 34753 :=
  OptReplay.advanceRup certDb 34752 [(34689,75), (1248,460), (34751,396), (34712,445), (31451,421), (3025,453), (7555,512)] (by decide +kernel)
private theorem r34753 : OptReplay.Span certDb 34753 34754 :=
  OptReplay.advanceRup certDb 34753 [(22428,271), (7468,512)] (by decide +kernel)
private theorem r34754 : OptReplay.Span certDb 34754 34755 :=
  OptReplay.advanceRup certDb 34754 [(631,343), (24431,359), (7336,102), (6879,63), (7315,318), (32387,286), (32320,366), (4246,512)] (by decide +kernel)
private theorem r34755 : OptReplay.Span certDb 34755 34756 :=
  OptReplay.advanceRup certDb 34755 [(32175,295), (5291,311), (3848,375), (7486,512)] (by decide +kernel)
private theorem r34756 : OptReplay.Span certDb 34756 34757 :=
  OptReplay.advanceRup certDb 34756 [(6856,95), (6878,39), (13973,512)] (by decide +kernel)
private theorem r34757 : OptReplay.Span certDb 34757 34758 :=
  OptReplay.advanceRup certDb 34757 [(7324,78), (1193,71), (6734,111), (16618,512)] (by decide +kernel)
private theorem r34758 : OptReplay.Span certDb 34758 34759 :=
  OptReplay.advanceRup certDb 34758 [(3088,385), (34694,512)] (by decide +kernel)
private theorem r34759 : OptReplay.Span certDb 34759 34760 :=
  OptReplay.advanceRup certDb 34759 [(27317,451), (751,259), (21378,256), (7522,370), (4039,339), (4060,315), (477,363), (25342,337), (14116,296), (7520,360), (7511,344), (4920,321), (4504,273), (14087,512)] (by decide +kernel)
private theorem r34760 : OptReplay.Span certDb 34760 34761 :=
  OptReplay.advanceRup certDb 34760 [(751,259), (32596,347), (4415,315), (3528,379), (19551,323), (7482,512)] (by decide +kernel)
private theorem r34761 : OptReplay.Span certDb 34761 34762 :=
  OptReplay.advanceRup certDb 34761 [(751,259), (21378,256), (28597,507), (27415,427), (103,499), (21380,394), (2793,403), (2358,491), (34759,368), (7520,360), (4091,297), (7488,298), (14116,314), (5272,512)] (by decide +kernel)
private theorem r34762 : OptReplay.Span certDb 34762 34763 :=
  OptReplay.advanceRup certDb 34762 [(23290,383), (7345,126), (6297,87), (6315,55), (7328,82), (7312,50), (1100,512)] (by decide +kernel)
private theorem r34763 : OptReplay.Span certDb 34763 34764 :=
  OptReplay.advanceRup certDb 34763 [(509,367), (28567,343), (34762,310), (720,287), (32528,382), (32333,295), (3294,351), (3281,359), (7336,102), (6856,95), (6878,39), (7333,90), (7296,34), (25633,512)] (by decide +kernel)
private theorem r34764 : OptReplay.Span certDb 34764 34765 :=
  OptReplay.advanceRup certDb 34764 [(7324,78), (26333,123), (633,343), (720,287), (32333,295), (7487,350), (3294,383), (32009,367), (7345,126), (6297,87), (6268,103), (1050,111), (6312,71), (7328,82), (16618,66), (6585,512)] (by decide +kernel)
private theorem r34765 : OptReplay.Span certDb 34765 34766 :=
  OptReplay.advanceRup certDb 34765 [(7324,78), (6297,87), (6268,103), (1050,111), (6312,71), (6315,55), (7336,358), (7312,50), (1102,35), (1100,83), (7328,342), (4530,295), (4181,367), (7296,38), (16618,66), (6325,7), (6594,3), (7267,512)] (by decide +kernel)
private theorem r34766 : OptReplay.Span certDb 34766 34767 :=
  OptReplay.advanceRup certDb 34766 [(7324,78), (32784,99), (1100,51), (6585,67), (7312,54), (34757,39), (6984,95), (13973,512)] (by decide +kernel)
private theorem r34767 : OptReplay.Span certDb 34767 34768 :=
  OptReplay.advanceRup certDb 34767 [(7324,78), (32784,99), (34766,83), (7328,86), (6724,111), (1167,71), (1168,55), (7067,39), (16618,66), (7312,50), (7296,34), (6828,512)] (by decide +kernel)
private theorem r34768 : OptReplay.Span certDb 34768 34769 :=
  OptReplay.advanceRup certDb 34768 [(7324,78), (32784,99), (26333,123), (7315,62), (34763,327), (34764,311), (34765,127), (7345,382), (23292,350), (18225,367), (384,343), (7507,358), (21497,295), (34767,102), (1129,55), (6878,39), (34756,66), (7312,50), (7296,34), (6828,512)] (by decide +kernel)
private theorem r34769 : OptReplay.Span certDb 34769 34770 :=
  OptReplay.advanceRup certDb 34769 [(698,311), (28567,343), (588,351), (20197,383), (7515,512)] (by decide +kernel)
private theorem r34770 : OptReplay.Span certDb 34770 34771 :=
  OptReplay.advanceRup certDb 34770 [(1102,35), (1100,83), (7296,38), (7328,86), (33537,31), (33532,512)] (by decide +kernel)
private theorem r34771 : OptReplay.Span certDb 34771 34772 :=
  OptReplay.advanceRup certDb 34771 [(17675,349), (28355,341), (3455,381), (7514,512)] (by decide +kernel)
private theorem r34772 : OptReplay.Span certDb 34772 34773 :=
  OptReplay.advanceRup certDb 34772 [(25388,263), (28719,382), (20477,335), (23663,512)] (by decide +kernel)
private theorem r34773 : OptReplay.Span certDb 34773 34774 :=
  OptReplay.advanceRup certDb 34773 [(682,263), (34769,512)] (by decide +kernel)
private theorem r34774 : OptReplay.Span certDb 34774 34775 :=
  OptReplay.advanceRup certDb 34774 [(27574,429), (323,445), (2313,493), (27583,509), (7563,512)] (by decide +kernel)
private theorem r34775 : OptReplay.Span certDb 34775 34776 :=
  OptReplay.advanceRup certDb 34775 [(469,341), (557,333), (20178,269), (7467,512)] (by decide +kernel)
private theorem r34776 : OptReplay.Span certDb 34776 34777 :=
  OptReplay.advanceRup certDb 34776 [(2522,399), (32552,512)] (by decide +kernel)
private theorem r34777 : OptReplay.Span certDb 34777 34778 :=
  OptReplay.advanceRup certDb 34777 [(18308,349), (31948,269), (28599,333), (7467,512)] (by decide +kernel)
private theorem r34778 : OptReplay.Span certDb 34778 34779 :=
  OptReplay.advanceRup certDb 34778 [(26089,477), (18404,445), (34774,437), (261,405), (2552,485), (26092,492), (7554,420), (2314,512)] (by decide +kernel)
private theorem r34779 : OptReplay.Span certDb 34779 34780 :=
  OptReplay.advanceRup certDb 34779 [(26089,477), (34778,469), (7572,508), (26329,421), (25,485), (33912,512)] (by decide +kernel)
private theorem r34780 : OptReplay.Span certDb 34780 34781 :=
  OptReplay.advanceRup certDb 34780 [(23542,58), (6966,11), (23629,512)] (by decide +kernel)
private theorem r34781 : OptReplay.Span certDb 34781 34782 :=
  OptReplay.advanceRup certDb 34781 [(751,267), (32161,512)] (by decide +kernel)
private theorem r34782 : OptReplay.Span certDb 34782 34783 :=
  OptReplay.advanceRup certDb 34782 [(698,311), (7496,334), (7328,82), (4534,359), (34780,99), (7336,512)] (by decide +kernel)
private theorem r34783 : OptReplay.Span certDb 34783 34784 :=
  OptReplay.advanceRup certDb 34783 [(7192,75), (1220,35), (13981,50), (1208,59), (7221,67), (7057,91), (7298,512)] (by decide +kernel)
private theorem r34784 : OptReplay.Span certDb 34784 34785 :=
  OptReplay.advanceRup certDb 34784 [(22590,419), (21325,427), (27850,395), (21380,512)] (by decide +kernel)
private theorem r34785 : OptReplay.Span certDb 34785 34786 :=
  OptReplay.advanceRup certDb 34785 [(116,497), (32644,456), (32641,505), (24291,512)] (by decide +kernel)
private theorem r34786 : OptReplay.Span certDb 34786 34787 :=
  OptReplay.advanceRup certDb 34786 [(31269,484), (2261,512)] (by decide +kernel)
private theorem r34787 : OptReplay.Span certDb 34787 34788 :=
  OptReplay.advanceRup certDb 34787 [(23602,491), (1245,442), (31299,411), (2608,483), (32598,427), (19893,512)] (by decide +kernel)
private theorem r34788 : OptReplay.Span certDb 34788 34789 :=
  OptReplay.advanceRup certDb 34788 [(33463,491), (33465,512)] (by decide +kernel)
private theorem r34789 : OptReplay.Span certDb 34789 34790 :=
  OptReplay.advanceRup certDb 34789 [(27415,427), (1248,458), (34747,475), (19984,499), (19967,403), (22634,501), (1233,404), (24967,420), (34418,429), (34788,508), (31436,476), (26044,410), (21467,512)] (by decide +kernel)
private theorem r34790 : OptReplay.Span certDb 34790 34791 :=
  OptReplay.advanceRup certDb 34790 [(34747,475), (27415,427), (21868,507), (27290,490), (27944,483), (31299,444), (20282,485), (1257,512)] (by decide +kernel)
private theorem r34791 : OptReplay.Span certDb 34791 34792 :=
  OptReplay.advanceRup certDb 34791 [(27415,427), (27317,451), (34747,475), (19984,499), (19967,403), (34790,411), (34374,491), (32635,419), (18172,512)] (by decide +kernel)
private theorem r34792 : OptReplay.Span certDb 34792 34793 :=
  OptReplay.advanceRup certDb 34792 [(748,269), (410,381), (4320,365), (703,317), (3943,373), (24912,348), (32047,512)] (by decide +kernel)
private theorem r34793 : OptReplay.Span certDb 34793 34794 :=
  OptReplay.advanceRup certDb 34793 [(4761,335), (4745,343), (7496,512)] (by decide +kernel)
private theorem r34794 : OptReplay.Span certDb 34794 34795 :=
  OptReplay.advanceRup certDb 34794 [(7570,496), (18291,512)] (by decide +kernel)
private theorem r34795 : OptReplay.Span certDb 34795 34796 :=
  OptReplay.advanceRup certDb 34795 [(426,283), (3591,331), (14096,512)] (by decide +kernel)
private theorem r34796 : OptReplay.Span certDb 34796 34797 :=
  OptReplay.advanceRup certDb 34796 [(5232,283), (5138,331), (14096,512)] (by decide +kernel)
private theorem r34797 : OptReplay.Span certDb 34797 34798 :=
  OptReplay.advanceRup certDb 34797 [(25076,283), (3555,355), (21388,512)] (by decide +kernel)
private theorem r34798 : OptReplay.Span certDb 34798 34799 :=
  OptReplay.advanceRup certDb 34798 [(645,331), (5023,283), (14096,512)] (by decide +kernel)
private theorem r34799 : OptReplay.Span certDb 34799 34800 :=
  OptReplay.advanceRup certDb 34799 [(5020,291), (5021,267), (21386,512)] (by decide +kernel)
private theorem r34800 : OptReplay.Span certDb 34800 34801 :=
  OptReplay.advanceRup certDb 34800 [(1263,500), (23651,59), (23644,445), (1245,512)] (by decide +kernel)
private theorem r34801 : OptReplay.Span certDb 34801 34802 :=
  OptReplay.advanceRup certDb 34801 [(1260,106), (34800,114), (26022,83), (6590,35), (1251,468), (1239,420), (34268,512)] (by decide +kernel)
private theorem r34802 : OptReplay.Span certDb 34802 34803 :=
  OptReplay.advanceRup certDb 34802 [(6399,123), (17980,43), (8888,512)] (by decide +kernel)
private theorem r34803 : OptReplay.Span certDb 34803 34804 :=
  OptReplay.advanceRup certDb 34803 [(332,443), (34305,509), (24597,445), (1245,58), (27224,501), (2809,419), (2025,499), (34571,412), (2773,437), (2255,485), (23692,429), (34802,99), (21742,50), (1189,43), (23550,2), (6450,123), (34570,512)] (by decide +kernel)
private theorem r34804 : OptReplay.Span certDb 34804 34805 :=
  OptReplay.advanceRup certDb 34804 [(2025,499), (2809,419), (32760,459), (32572,491), (332,443), (1248,74), (34801,492), (34305,509), (26022,83), (1251,468), (24597,445), (1245,58), (34803,421), (1239,34), (23508,429), (31447,19), (1096,99), (1102,51), (32747,43), (6349,123), (34293,412), (33915,512)] (by decide +kernel)
private theorem r34805 : OptReplay.Span certDb 34805 34806 :=
  OptReplay.advanceRup certDb 34805 [(332,443), (32760,459), (2025,499), (32572,491), (2809,419), (1248,74), (34801,492), (34804,115), (1263,500), (27328,445), (24221,421), (27224,469), (1868,413), (1245,58), (27558,512)] (by decide +kernel)
private theorem r34806 : OptReplay.Span certDb 34806 34807 :=
  OptReplay.advanceRup certDb 34806 [(25424,421), (25714,501), (1239,34), (23575,445), (1263,114), (26429,469), (1096,99), (1245,58), (1251,82), (27426,512)] (by decide +kernel)
private theorem r34807 : OptReplay.Span certDb 34807 34808 :=
  OptReplay.advanceRup certDb 34807 [(1124,43), (26780,35), (1239,420), (24343,469), (24221,501), (1251,82), (1263,114), (21306,512)] (by decide +kernel)
private theorem r34808 : OptReplay.Span certDb 34808 34809 :=
  OptReplay.advanceRup certDb 34808 [(332,443), (32760,459), (2025,499), (32572,491), (2809,419), (34805,460), (34806,493), (1260,106), (34807,59), (1245,444), (25132,421), (224,413), (20104,500), (1239,34), (31258,437), (26533,429), (1891,485), (19885,99), (24441,397), (21742,50), (31578,512)] (by decide +kernel)
private theorem r34809 : OptReplay.Span certDb 34809 34810 :=
  OptReplay.advanceRup certDb 34809 [(1214,43), (6380,123), (31578,396), (26775,429), (1412,509), (18155,512)] (by decide +kernel)
private theorem r34810 : OptReplay.Span certDb 34810 34811 :=
  OptReplay.advanceRup certDb 34810 [(1901,485), (1957,437), (21742,512)] (by decide +kernel)
private theorem r34811 : OptReplay.Span certDb 34811 34812 :=
  OptReplay.advanceRup certDb 34811 [(324,405), (24313,509), (32663,43), (27853,75), (32709,512)] (by decide +kernel)
private theorem r34812 : OptReplay.Span certDb 34812 34813 :=
  OptReplay.advanceRup certDb 34812 [(1260,106), (2809,419), (1239,34), (19885,99), (332,443), (1245,444), (32760,459), (2025,499), (32586,395), (22665,115), (34809,51), (7287,26), (33999,429), (34810,397), (7532,388), (34811,437), (8893,484), (1906,405), (19,509), (16462,10), (27853,75), (32709,42), (1126,512)] (by decide +kernel)
private theorem r34813 : OptReplay.Span certDb 34813 34814 :=
  OptReplay.advanceRup certDb 34813 [(332,443), (1245,444), (1260,106), (2809,419), (2025,499), (1239,34), (24641,19), (34812,501), (1263,114), (17708,453), (25633,91), (6600,43), (16479,66), (23545,512)] (by decide +kernel)
private theorem r34814 : OptReplay.Span certDb 34814 34815 :=
  OptReplay.advanceRup certDb 34814 [(24402,482), (332,443), (2809,419), (1245,444), (34813,420), (24350,469), (27876,500), (1410,509), (33405,512)] (by decide +kernel)
private theorem r34815 : OptReplay.Span certDb 34815 34816 :=
  OptReplay.advanceRup certDb 34815 [(32572,491), (1260,106), (1124,43), (26780,35), (1065,123), (27326,469), (26569,75), (18420,99), (27945,3), (7268,10), (7270,26), (28409,512)] (by decide +kernel)
private theorem r34816 : OptReplay.Span certDb 34816 34817 :=
  OptReplay.advanceRup certDb 34816 [(21381,402), (24402,482), (32760,459), (2025,499), (32572,491), (2809,419), (1260,106), (34814,58), (1124,43), (1065,123), (26780,35), (1239,420), (31451,397), (31435,429), (18155,508), (34815,501), (1263,114), (7542,404), (23669,74), (6586,83), (23678,91), (6818,51), (34291,99), (1251,468), (1458,485), (1497,437), (21742,512)] (by decide +kernel)
private theorem r34817 : OptReplay.Span certDb 34817 34818 :=
  OptReplay.advanceRup certDb 34817 [(23575,445), (27859,469), (7548,404), (1251,82), (25716,74), (26022,512)] (by decide +kernel)
private theorem r34818 : OptReplay.Span certDb 34818 34819 :=
  OptReplay.advanceRup certDb 34818 [(21381,402), (332,443), (32760,459), (2025,499), (32572,491), (2809,419), (34816,492), (139,453), (23334,437), (25714,501), (23575,445), (1263,114), (7555,420), (1245,58), (31451,397), (31435,429), (34817,412), (27861,468), (1436,509), (23507,389), (23406,75), (17902,11), (23463,35), (31525,91), (23276,123), (23356,19), (7280,26), (23392,42), (6621,99), (1208,51), (23629,83), (21651,512)] (by decide +kernel)
private theorem r34819 : OptReplay.Span certDb 34819 34820 :=
  OptReplay.advanceRup certDb 34819 [(3281,279), (3264,351), (7286,22), (7333,94), (6722,512)] (by decide +kernel)
private theorem r34820 : OptReplay.Span certDb 34820 34821 :=
  OptReplay.advanceRup certDb 34820 [(6288,47), (6290,23), (7305,302), (7286,278), (5319,512)] (by decide +kernel)
private theorem r34821 : OptReplay.Span certDb 34821 34822 :=
  OptReplay.advanceRup certDb 34821 [(33554,86), (31842,512)] (by decide +kernel)
private theorem r34822 : OptReplay.Span certDb 34822 34823 :=
  OptReplay.advanceRup certDb 34822 [(824,183), (822,215), (7401,176), (7420,208), (967,512)] (by decide +kernel)
private theorem r34823 : OptReplay.Span certDb 34823 34824 :=
  OptReplay.advanceRup certDb 34823 [(32463,70), (20440,512)] (by decide +kernel)
private theorem r34824 : OptReplay.Span certDb 34824 34825 :=
  OptReplay.advanceRup certDb 34824 [(34726,78), (6989,512)] (by decide +kernel)
private theorem r34825 : OptReplay.Span certDb 34825 34826 :=
  OptReplay.advanceRup certDb 34825 [(1051,127), (1217,7), (6703,103), (7273,512)] (by decide +kernel)
private theorem r34826 : OptReplay.Span certDb 34826 34827 :=
  OptReplay.advanceRup certDb 34826 [(33723,351), (3341,303), (33714,271), (7333,94), (13952,78), (7305,46), (6990,512)] (by decide +kernel)
private theorem r34827 : OptReplay.Span certDb 34827 34828 :=
  OptReplay.advanceRup certDb 34827 [(30316,15), (1051,47), (7271,512)] (by decide +kernel)
private theorem r34828 : OptReplay.Span certDb 34828 34829 :=
  OptReplay.advanceRup certDb 34828 [(1249,204), (33411,213), (33030,215), (1252,512)] (by decide +kernel)
private theorem r34829 : OptReplay.Span certDb 34829 34830 :=
  OptReplay.advanceRup certDb 34829 [(33511,245), (33409,191), (1246,188), (34610,237), (33261,159), (1261,238), (1237,156), (33271,512)] (by decide +kernel)
private theorem r34830 : OptReplay.Span certDb 34830 34831 :=
  OptReplay.advanceRup certDb 34830 [(1249,204), (34828,220), (33479,512)] (by decide +kernel)
private theorem r34831 : OptReplay.Span certDb 34831 34832 :=
  OptReplay.advanceRup certDb 34831 [(26806,86), (34627,512)] (by decide +kernel)
private theorem r34832 : OptReplay.Span certDb 34832 34833 :=
  OptReplay.advanceRup certDb 34832 [(7008,95), (6757,111), (7333,350), (7339,366), (4212,512)] (by decide +kernel)
private theorem r34833 : OptReplay.Span certDb 34833 34834 :=
  OptReplay.advanceRup certDb 34833 [(7260,47), (34525,127), (7308,86), (34727,512)] (by decide +kernel)
private theorem r34834 : OptReplay.Span certDb 34834 34835 :=
  OptReplay.advanceRup certDb 34834 [(32191,127), (7282,94), (33839,62), (1152,512)] (by decide +kernel)
private theorem r34835 : OptReplay.Span certDb 34835 34836 :=
  OptReplay.advanceRup certDb 34835 [(7312,310), (719,295), (7296,38), (33389,15), (34833,31), (34527,87), (34834,512)] (by decide +kernel)
private theorem r34836 : OptReplay.Span certDb 34836 34837 :=
  OptReplay.advanceRup certDb 34836 [(26569,107), (1260,492), (1885,429), (20274,468), (1419,509), (34802,99), (21669,50), (1208,27), (1206,43), (32705,512)] (by decide +kernel)
private theorem r34837 : OptReplay.Span certDb 34837 34838 :=
  OptReplay.advanceRup certDb 34837 [(1245,444), (27328,501), (27877,107), (1263,114), (23235,18), (31447,512)] (by decide +kernel)
private theorem r34838 : OptReplay.Span certDb 34838 34839 :=
  OptReplay.advanceRup certDb 34838 [(1245,444), (34837,493), (1260,106), (1120,43), (1121,11), (6590,115), (19885,99), (6797,91), (6821,51), (1263,500), (27409,421), (34002,83), (33999,429), (31284,389), (23642,437), (7532,396), (7329,122), (1412,509), (6375,27), (32705,512)] (by decide +kernel)
private theorem r34839 : OptReplay.Span certDb 34839 34840 :=
  OptReplay.advanceRup certDb 34839 [(1260,106), (7568,484), (23658,115), (89,501), (1263,512)] (by decide +kernel)
private theorem r34840 : OptReplay.Span certDb 34840 34841 :=
  OptReplay.advanceRup certDb 34840 [(23658,107), (27222,91), (32780,123), (7298,66), (7307,42), (23249,19), (6662,11), (1189,51), (23222,99), (20263,512)] (by decide +kernel)
private theorem r34841 : OptReplay.Span certDb 34841 34842 :=
  OptReplay.advanceRup certDb 34841 [(34834,86), (34527,512)] (by decide +kernel)
private theorem r34842 : OptReplay.Span certDb 34842 34843 :=
  OptReplay.advanceRup certDb 34842 [(33389,15), (34841,512)] (by decide +kernel)
private theorem r34843 : OptReplay.Span certDb 34843 34844 :=
  OptReplay.advanceRup certDb 34843 [(34831,31), (6578,119), (34620,512)] (by decide +kernel)
private theorem r34844 : OptReplay.Span certDb 34844 34845 :=
  OptReplay.advanceRup certDb 34844 [(7070,15), (34527,512)] (by decide +kernel)
private theorem r34845 : OptReplay.Span certDb 34845 34846 :=
  OptReplay.advanceRup certDb 34845 [(1216,15), (1217,7), (1131,71), (6906,31), (24309,63), (6880,79), (6873,87), (33551,512)] (by decide +kernel)
private theorem r34846 : OptReplay.Span certDb 34846 34847 :=
  OptReplay.advanceRup certDb 34846 [(1009,157), (5980,229), (6119,213), (1237,158), (1258,230), (1252,214), (5946,512)] (by decide +kernel)
private theorem r34847 : OptReplay.Span certDb 34847 34848 :=
  OptReplay.advanceRup certDb 34847 [(33069,205), (1249,206), (34276,151), (33060,159), (1234,148), (1237,156), (6131,173), (5977,229), (17252,231), (1258,512)] (by decide +kernel)
private theorem r34848 : OptReplay.Span certDb 34848 34849 :=
  OptReplay.advanceRup certDb 34848 [(739,271), (5261,279), (4244,367), (7468,512)] (by decide +kernel)
private theorem r34849 : OptReplay.Span certDb 34849 34850 :=
  OptReplay.advanceRup certDb 34849 [(24480,355), (34781,283), (21388,512)] (by decide +kernel)
private theorem r34850 : OptReplay.Span certDb 34850 34851 :=
  OptReplay.advanceRup certDb 34850 [(1217,47), (30111,71), (34831,31), (25741,15), (34627,87), (27221,127), (33551,78), (6991,95), (7309,110), (23221,512)] (by decide +kernel)
private theorem r34851 : OptReplay.Span certDb 34851 34852 :=
  OptReplay.advanceRup certDb 34851 [(94,501), (261,453), (28332,512)] (by decide +kernel)
private theorem r34852 : OptReplay.Span certDb 34852 34853 :=
  OptReplay.advanceRup certDb 34852 [(31259,394), (2054,512)] (by decide +kernel)
private theorem r34853 : OptReplay.Span certDb 34853 34854 :=
  OptReplay.advanceRup certDb 34853 [(23650,493), (21,509), (31978,512)] (by decide +kernel)
private theorem r34854 : OptReplay.Span certDb 34854 34855 :=
  OptReplay.advanceRup certDb 34854 [(4098,345), (24287,512)] (by decide +kernel)
private theorem r34855 : OptReplay.Span certDb 34855 34856 :=
  OptReplay.advanceRup certDb 34855 [(312,441), (1737,409), (14116,488), (32649,512)] (by decide +kernel)
private theorem r34856 : OptReplay.Span certDb 34856 34857 :=
  OptReplay.advanceRup certDb 34856 [(32053,385), (19274,457), (2956,465), (19457,433), (7558,512)] (by decide +kernel)
private theorem r34857 : OptReplay.Span certDb 34857 34858 :=
  OptReplay.advanceRup certDb 34857 [(31435,429), (23655,19), (1139,99), (1102,51), (20267,512)] (by decide +kernel)
private theorem r34858 : OptReplay.Span certDb 34858 34859 :=
  OptReplay.advanceRup certDb 34858 [(7464,346), (32253,298), (3565,512)] (by decide +kernel)
private theorem r34859 : OptReplay.Span certDb 34859 34860 :=
  OptReplay.advanceRup certDb 34859 [(23557,63), (7207,71), (7300,512)] (by decide +kernel)
private theorem r34860 : OptReplay.Span certDb 34860 34861 :=
  OptReplay.advanceRup certDb 34860 [(32683,107), (7224,67), (31447,115), (7320,74), (28625,512)] (by decide +kernel)
private theorem r34861 : OptReplay.Span certDb 34861 34862 :=
  OptReplay.advanceRup certDb 34861 [(23670,95), (33951,31), (7300,38), (34122,512)] (by decide +kernel)
private theorem r34862 : OptReplay.Span certDb 34862 34863 :=
  OptReplay.advanceRup certDb 34862 [(383,263), (3278,295), (3272,335), (7267,258), (7296,290), (7324,330), (4865,512)] (by decide +kernel)
private theorem r34863 : OptReplay.Span certDb 34863 34864 :=
  OptReplay.advanceRup certDb 34863 [(32391,91), (32683,107), (34860,35), (1211,59), (7298,66), (6456,123), (32685,114), (21868,507), (27421,411), (21382,482), (34750,475), (1254,476), (22634,501), (27415,427), (27317,451), (23249,75), (19932,403), (23491,499), (34374,491), (27736,509), (1260,492), (33464,512)] (by decide +kernel)
private theorem r34864 : OptReplay.Span certDb 34864 34865 :=
  OptReplay.advanceRup certDb 34864 [(21868,507), (34860,35), (1211,59), (32391,91), (7298,66), (6456,123), (32685,114), (7217,51), (23249,75), (32683,107), (1227,11), (27421,411), (1239,420), (21382,482), (34750,475), (22634,501), (1254,476), (25132,445), (225,397), (34863,459), (1248,460), (31435,429), (24343,469), (25424,493), (20265,405), (7542,512)] (by decide +kernel)
private theorem r34865 : OptReplay.Span certDb 34865 34866 :=
  OptReplay.advanceRup certDb 34865 [(34860,35), (1211,59), (32391,91), (7298,66), (6456,123), (32685,114), (1101,83), (7217,51), (23249,75), (32683,107), (1227,11), (34864,418), (234,475), (2927,459), (22634,501), (1254,476), (1248,460), (20104,445), (218,453), (21328,508), (28038,429), (34305,493), (21485,397), (21449,420), (21338,469), (7542,404), (20265,512)] (by decide +kernel)
private theorem r34866 : OptReplay.Span certDb 34866 34867 :=
  OptReplay.advanceRup certDb 34866 [(21858,488), (166,512)] (by decide +kernel)
private theorem r34867 : OptReplay.Span certDb 34867 34868 :=
  OptReplay.advanceRup certDb 34867 [(27317,451), (7488,424), (7489,336), (279,465), (25342,512)] (by decide +kernel)
private theorem r34868 : OptReplay.Span certDb 34868 34869 :=
  OptReplay.advanceRup certDb 34868 [(578,321), (4729,313), (7502,448), (7500,440), (19457,512)] (by decide +kernel)
private theorem r34869 : OptReplay.Span certDb 34869 34870 :=
  OptReplay.advanceRup certDb 34869 [(19136,440), (166,512)] (by decide +kernel)
private theorem r34870 : OptReplay.Span certDb 34870 34871 :=
  OptReplay.advanceRup certDb 34870 [(21378,256), (25752,265), (27315,321), (2088,465), (2098,441), (14087,272), (7500,312), (716,512)] (by decide +kernel)
private theorem r34871 : OptReplay.Span certDb 34871 34872 :=
  OptReplay.advanceRup certDb 34871 [(34860,35), (32391,91), (1211,59), (7298,66), (23249,75), (7217,51), (6456,123), (32685,114), (1101,83), (1251,468), (21338,509), (32683,107), (27317,451), (21385,458), (21381,402), (34475,491), (32678,395), (33467,498), (1260,492), (21380,418), (25186,475), (32753,512)] (by decide +kernel)
private theorem r34872 : OptReplay.Span certDb 34872 34873 :=
  OptReplay.advanceRup certDb 34872 [(32391,91), (34860,35), (1211,59), (7298,66), (6456,123), (32685,114), (1101,83), (23249,75), (1227,11), (34522,491), (34871,426), (7217,51), (1251,468), (21338,509), (32683,107), (2045,499), (33467,512)] (by decide +kernel)
private theorem r34873 : OptReplay.Span certDb 34873 34874 :=
  OptReplay.advanceRup certDb 34873 [(1239,420), (25714,501), (34571,512)] (by decide +kernel)
private theorem r34874 : OptReplay.Span certDb 34874 34875 :=
  OptReplay.advanceRup certDb 34874 [(22389,507), (1251,468), (27344,451), (7571,474), (7567,482), (32776,411), (18281,413), (34873,418), (234,443), (22673,501), (1245,444), (23575,512)] (by decide +kernel)
private theorem r34875 : OptReplay.Span certDb 34875 34876 :=
  OptReplay.advanceRup certDb 34875 [(34871,426), (34860,35), (1211,59), (32391,91), (7298,66), (6456,123), (32685,114), (1101,83), (7217,51), (23249,75), (32683,107), (1227,11), (34522,491), (1260,492), (34872,459), (22389,507), (1248,460), (34874,498), (22942,443), (34647,419), (1245,444), (1239,420), (20260,512)] (by decide +kernel)
private theorem r34876 : OptReplay.Span certDb 34876 34877 :=
  OptReplay.advanceRup certDb 34876 [(32391,91), (1211,59), (34860,35), (7298,66), (23249,75), (32683,107), (34875,403), (22399,507), (21381,450), (22749,395), (27344,498), (28486,483), (34043,419), (21382,410), (1257,484), (1239,420), (31259,444), (25132,477), (24974,461), (2262,493), (1254,474), (1248,458), (1260,490), (31772,512)] (by decide +kernel)
private theorem r34877 : OptReplay.Span certDb 34877 34878 :=
  OptReplay.advanceRup certDb 34877 [(27415,427), (34747,475), (21467,477), (1254,512)] (by decide +kernel)
private theorem r34878 : OptReplay.Span certDb 34878 34879 :=
  OptReplay.advanceRup certDb 34878 [(951,199), (21722,223), (6104,207), (1034,143), (5946,231), (6116,175), (1258,228), (7414,238), (1243,172), (34072,236), (5844,157), (875,141), (16465,512)] (by decide +kernel)
private theorem r34879 : OptReplay.Span certDb 34879 34880 :=
  OptReplay.advanceRup certDb 34879 [(21722,223), (1017,183), (7425,254), (17526,238), (5351,512)] (by decide +kernel)
private theorem r34880 : OptReplay.Span certDb 34880 34881 :=
  OptReplay.advanceRup certDb 34880 [(5541,249), (6139,177), (7442,252), (7400,180), (5426,512)] (by decide +kernel)
private theorem r34881 : OptReplay.Span certDb 34881 34882 :=
  OptReplay.advanceRup certDb 34881 [(21722,223), (1255,220), (34070,231), (5832,229), (1258,512)] (by decide +kernel)
private theorem r34882 : OptReplay.Span certDb 34882 34883 :=
  OptReplay.advanceRup certDb 34882 [(279,465), (2634,473), (7570,512)] (by decide +kernel)
private theorem r34883 : OptReplay.Span certDb 34883 34884 :=
  OptReplay.advanceRup certDb 34883 [(1261,238), (918,207), (923,191), (770,255), (5805,175), (17540,512)] (by decide +kernel)
private theorem r34884 : OptReplay.Span certDb 34884 34885 :=
  OptReplay.advanceRup certDb 34884 [(864,175), (925,223), (978,207), (5786,191), (894,183), (856,199), (7389,166), (7398,214), (8596,512)] (by decide +kernel)
private theorem r34885 : OptReplay.Span certDb 34885 34886 :=
  OptReplay.advanceRup certDb 34885 [(1261,238), (29578,159), (7387,164), (1237,156), (5993,229), (1037,141), (1258,230), (8882,206), (33742,512)] (by decide +kernel)
private theorem r34886 : OptReplay.Span certDb 34886 34887 :=
  OptReplay.advanceRup certDb 34886 [(1237,156), (1037,141), (5987,229), (8882,206), (1258,230), (33742,512)] (by decide +kernel)
private theorem r34887 : OptReplay.Span certDb 34887 34888 :=
  OptReplay.advanceRup certDb 34887 [(1261,238), (5779,231), (1258,228), (34883,512)] (by decide +kernel)
private theorem r34888 : OptReplay.Span certDb 34888 34889 :=
  OptReplay.advanceRup certDb 34888 [(1237,156), (1009,189), (1261,238), (34885,196), (34886,512)] (by decide +kernel)
private theorem r34889 : OptReplay.Span certDb 34889 34890 :=
  OptReplay.advanceRup certDb 34889 [(5860,157), (5859,165), (1237,158), (1240,166), (17505,247), (6047,183), (5938,231), (19344,512)] (by decide +kernel)
private theorem r34890 : OptReplay.Span certDb 34890 34891 :=
  OptReplay.advanceRup certDb 34890 [(872,197), (876,141), (874,189), (34889,221), (7387,164), (5845,229), (5880,181), (5881,173), (1258,230), (1243,174), (22850,191), (33867,247), (33178,207), (8895,166), (34078,158), (6048,512)] (by decide +kernel)
private theorem r34891 : OptReplay.Span certDb 34891 34892 :=
  OptReplay.advanceRup certDb 34891 [(1237,158), (890,207), (766,255), (5958,175), (5955,191), (16465,142), (7399,238), (34884,512)] (by decide +kernel)
private theorem r34892 : OptReplay.Span certDb 34892 34893 :=
  OptReplay.advanceRup certDb 34892 [(34562,313), (29419,329), (578,353), (26490,273), (7500,440), (7508,456), (7518,480), (7470,400), (2652,512)] (by decide +kernel)
private theorem r34893 : OptReplay.Span certDb 34893 34894 :=
  OptReplay.advanceRup certDb 34893 [(26481,401), (7522,496), (14095,488), (32379,408), (31827,512)] (by decide +kernel)
private theorem r34894 : OptReplay.Span certDb 34894 34895 :=
  OptReplay.advanceRup certDb 34894 [(7522,496), (25221,441), (19056,512)] (by decide +kernel)
private theorem r34895 : OptReplay.Span certDb 34895 34896 :=
  OptReplay.advanceRup certDb 34895 [(7508,456), (32221,496), (19090,440), (31157,304), (2100,401), (31091,273), (7470,512)] (by decide +kernel)
private theorem r34896 : OptReplay.Span certDb 34896 34897 :=
  OptReplay.advanceRup certDb 34896 [(32221,496), (2092,512)] (by decide +kernel)
private theorem r34897 : OptReplay.Span certDb 34897 34898 :=
  OptReplay.advanceRup certDb 34897 [(2098,441), (19056,512)] (by decide +kernel)
private theorem r34898 : OptReplay.Span certDb 34898 34899 :=
  OptReplay.advanceRup certDb 34898 [(7500,312), (3678,377), (34058,449), (14116,488), (23533,512)] (by decide +kernel)
private theorem r34899 : OptReplay.Span certDb 34899 34900 :=
  OptReplay.advanceRup certDb 34899 [(7409,198), (7408,196), (861,239), (951,215), (988,191), (1252,212), (5865,173), (5418,253), (8889,512)] (by decide +kernel)
private theorem r34900 : OptReplay.Span certDb 34900 34901 :=
  OptReplay.advanceRup certDb 34900 [(6183,153), (6184,137), (7377,158), (7360,142), (1034,512)] (by decide +kernel)
private theorem r34901 : OptReplay.Span certDb 34901 34902 :=
  OptReplay.advanceRup certDb 34901 [(26701,296), (5250,265), (22416,305), (7460,392), (21379,432), (32260,512)] (by decide +kernel)
private theorem r34902 : OptReplay.Span certDb 34902 34903 :=
  OptReplay.advanceRup certDb 34902 [(358,393), (34023,433), (7460,264), (21379,304), (3684,377), (25753,512)] (by decide +kernel)
private theorem r34903 : OptReplay.Span certDb 34903 34904 :=
  OptReplay.advanceRup certDb 34903 [(19482,504), (19348,392), (1632,512)] (by decide +kernel)
private theorem r34904 : OptReplay.Span certDb 34904 34905 :=
  OptReplay.advanceRup certDb 34904 [(1261,238), (8901,206), (858,512)] (by decide +kernel)
private theorem r34905 : OptReplay.Span certDb 34905 34906 :=
  OptReplay.advanceRup certDb 34905 [(5516,209), (6018,169), (14052,512)] (by decide +kernel)
private theorem r34906 : OptReplay.Span certDb 34906 34907 :=
  OptReplay.advanceRup certDb 34906 [(1002,191), (783,253), (5850,221), (34061,206), (1255,222), (6041,512)] (by decide +kernel)
private theorem r34907 : OptReplay.Span certDb 34907 34908 :=
  OptReplay.advanceRup certDb 34907 [(6207,159), (1002,191), (1237,156), (33633,181), (17617,205), (34906,173), (17517,252), (33741,221), (777,245), (1255,222), (34101,206), (6041,512)] (by decide +kernel)
private theorem r34908 : OptReplay.Span certDb 34908 34909 :=
  OptReplay.advanceRup certDb 34908 [(5792,239), (34102,255), (5956,191), (34907,175), (7399,512)] (by decide +kernel)
private theorem r34909 : OptReplay.Span certDb 34909 34910 :=
  OptReplay.advanceRup certDb 34909 [(24374,78), (7330,118), (32498,62), (34720,103), (7195,55), (22137,15), (1195,23), (30111,39), (7141,47), (34217,151), (1234,148), (34348,239), (34161,231), (34357,512)] (by decide +kernel)
private theorem r34910 : OptReplay.Span certDb 34910 34911 :=
  OptReplay.advanceRup certDb 34910 [(7312,306), (13981,298), (723,512)] (by decide +kernel)
private theorem r34911 : OptReplay.Span certDb 34911 34912 :=
  OptReplay.advanceRup certDb 34911 [(592,295), (584,327), (583,335), (4743,319), (4222,367), (17543,512)] (by decide +kernel)
private theorem r34912 : OptReplay.Span certDb 34912 34913 :=
  OptReplay.advanceRup certDb 34912 [(34620,39), (7330,126), (22357,62), (23623,512)] (by decide +kernel)
private theorem r34913 : OptReplay.Span certDb 34913 34914 :=
  OptReplay.advanceRup certDb 34913 [(661,337), (738,265), (21890,281), (7420,208), (7360,136), (7377,152), (6141,512)] (by decide +kernel)
private theorem r34914 : OptReplay.Span certDb 34914 34915 :=
  OptReplay.advanceRup certDb 34914 [(430,369), (27487,512)] (by decide +kernel)
private theorem r34915 : OptReplay.Span certDb 34915 34916 :=
  OptReplay.advanceRup certDb 34915 [(34562,313), (27489,377), (658,337), (28462,361), (7490,512)] (by decide +kernel)
private theorem r34916 : OptReplay.Span certDb 34916 34917 :=
  OptReplay.advanceRup certDb 34916 [(34831,39), (6749,71), (32462,512)] (by decide +kernel)
private theorem r34917 : OptReplay.Span certDb 34917 34918 :=
  OptReplay.advanceRup certDb 34917 [(3575,323), (24023,512)] (by decide +kernel)
private theorem r34918 : OptReplay.Span certDb 34918 34919 :=
  OptReplay.advanceRup certDb 34918 [(31822,347), (17188,259), (7333,350), (7267,262), (583,335), (34618,374), (32340,512)] (by decide +kernel)
private theorem r34919 : OptReplay.Span certDb 34919 34920 :=
  OptReplay.advanceRup certDb 34919 [(583,335), (34618,374), (32340,512)] (by decide +kernel)
private theorem r34920 : OptReplay.Span certDb 34920 34921 :=
  OptReplay.advanceRup certDb 34920 [(33723,287), (3299,279), (7475,512)] (by decide +kernel)
private theorem r34921 : OptReplay.Span certDb 34921 34922 :=
  OptReplay.advanceRup certDb 34921 [(899,229), (980,181), (7386,164), (6175,173), (1243,174), (5795,239), (6028,191), (1261,236), (17617,512)] (by decide +kernel)
private theorem r34922 : OptReplay.Span certDb 34922 34923 :=
  OptReplay.advanceRup certDb 34922 [(768,255), (915,207), (1249,204), (33766,245), (34921,157), (1237,158), (6033,175), (923,191), (1243,172), (7399,238), (979,181), (5807,151), (8886,512)] (by decide +kernel)
private theorem r34923 : OptReplay.Span certDb 34923 34924 :=
  OptReplay.advanceRup certDb 34923 [(923,191), (1243,172), (7398,182), (869,237), (981,141), (1017,151), (29578,196), (7365,148), (33810,512)] (by decide +kernel)
private theorem r34924 : OptReplay.Span certDb 34924 34925 :=
  OptReplay.advanceRup certDb 34924 [(1249,204), (923,191), (34923,174), (5805,239), (6048,167), (6046,183), (1261,236), (1240,164), (869,173), (34610,189), (17617,157), (5871,181), (8889,252), (7374,148), (16476,212), (21609,512)] (by decide +kernel)
private theorem r34925 : OptReplay.Span certDb 34925 34926 :=
  OptReplay.advanceRup certDb 34925 [(34717,401), (61,505), (7369,144), (7442,248), (5553,512)] (by decide +kernel)
private theorem r34926 : OptReplay.Span certDb 34926 34927 :=
  OptReplay.advanceRup certDb 34926 [(1249,204), (899,229), (980,181), (7386,164), (6175,173), (1243,174), (6170,197), (982,141), (1261,238), (8901,230), (7365,148), (21802,213), (5787,183), (16476,512)] (by decide +kernel)
private theorem r34927 : OptReplay.Span certDb 34927 34928 :=
  OptReplay.advanceRup certDb 34927 [(24055,329), (3679,377), (7416,200), (7443,248), (5549,512)] (by decide +kernel)
private theorem r34928 : OptReplay.Span certDb 34928 34929 :=
  OptReplay.advanceRup certDb 34928 [(27276,500), (22595,512)] (by decide +kernel)
private theorem r34929 : OptReplay.Span certDb 34929 34930 :=
  OptReplay.advanceRup certDb 34929 [(7481,354), (7482,322), (29086,512)] (by decide +kernel)
private theorem r34930 : OptReplay.Span certDb 34930 34931 :=
  OptReplay.advanceRup certDb 34930 [(34559,448), (3142,512)] (by decide +kernel)
private theorem r34931 : OptReplay.Span certDb 34931 34932 :=
  OptReplay.advanceRup certDb 34931 [(27828,499), (26607,443), (27344,451), (7500,312), (7502,320), (34562,512)] (by decide +kernel)
private theorem r34932 : OptReplay.Span certDb 34932 34933 :=
  OptReplay.advanceRup certDb 34932 [(32255,497), (34740,425), (19326,408), (32145,512)] (by decide +kernel)
private theorem r34933 : OptReplay.Span certDb 34933 34934 :=
  OptReplay.advanceRup certDb 34933 [(34932,504), (31043,473), (24844,465), (7551,416), (7527,400), (3087,457), (23350,512)] (by decide +kernel)
private theorem r34934 : OptReplay.Span certDb 34934 34935 :=
  OptReplay.advanceRup certDb 34934 [(7450,266), (32380,322), (25706,283), (3537,379), (25619,307), (24936,512)] (by decide +kernel)
private theorem r34935 : OptReplay.Span certDb 34935 34936 :=
  OptReplay.advanceRup certDb 34935 [(2666,449), (280,465), (19407,512)] (by decide +kernel)
private theorem r34936 : OptReplay.Span certDb 34936 34937 :=
  OptReplay.advanceRup certDb 34936 [(7518,354), (478,371), (29321,291), (21390,512)] (by decide +kernel)
private theorem r34937 : OptReplay.Span certDb 34937 34938 :=
  OptReplay.advanceRup certDb 34937 [(31822,347), (31668,363), (7516,474), (7520,490), (27828,512)] (by decide +kernel)
private theorem r34938 : OptReplay.Span certDb 34938 34939 :=
  OptReplay.advanceRup certDb 34938 [(27415,467), (32391,91), (34876,27), (24249,11), (1254,476), (7280,74), (32697,59), (1120,107), (1178,83), (32744,115), (1260,492), (34314,512)] (by decide +kernel)
private theorem r34939 : OptReplay.Span certDb 34939 34940 :=
  OptReplay.advanceRup certDb 34939 [(24647,491), (2015,475), (34938,19), (1233,404), (27415,467), (1251,468), (21325,34), (18200,75), (1220,3), (1214,51), (24435,91), (7269,66), (28449,11), (7280,512)] (by decide +kernel)
private theorem r34940 : OptReplay.Span certDb 34940 34941 :=
  OptReplay.advanceRup certDb 34940 [(34939,82), (1183,3), (1072,123), (7270,512)] (by decide +kernel)
private theorem r34941 : OptReplay.Span certDb 34941 34942 :=
  OptReplay.advanceRup certDb 34941 [(23629,59), (1245,444), (2253,493), (18197,114), (25944,512)] (by decide +kernel)
private theorem r34942 : OptReplay.Span certDb 34942 34943 :=
  OptReplay.advanceRup certDb 34942 [(1178,75), (6656,115), (1126,107), (32727,512)] (by decide +kernel)
private theorem r34943 : OptReplay.Span certDb 34943 34944 :=
  OptReplay.advanceRup certDb 34943 [(23485,507), (28486,483), (21382,410), (27317,426), (3061,403), (27344,498), (24647,491), (2015,475), (34938,19), (1233,404), (34043,419), (34940,26), (1257,484), (27415,467), (19934,443), (34942,11), (34941,477), (17123,107), (1254,90), (20403,512)] (by decide +kernel)
private theorem r34944 : OptReplay.Span certDb 34944 34945 :=
  OptReplay.advanceRup certDb 34944 [(27317,426), (27344,498), (2015,475), (24647,491), (27415,467), (23485,507), (28486,483), (21382,410), (3061,403), (19934,443), (34043,419), (34938,19), (34940,26), (1233,404), (34943,83), (1251,468), (21325,34), (18200,75), (6468,123), (24435,91), (7329,114), (21521,445), (23289,59), (1245,512)] (by decide +kernel)
private theorem r34945 : OptReplay.Span certDb 34945 34946 :=
  OptReplay.advanceRup certDb 34945 [(27317,426), (27415,467), (1251,468), (34944,43), (27344,498), (2015,475), (24647,491), (23485,507), (28486,483), (21382,410), (3061,403), (34043,419), (1233,404), (21325,34), (18200,75), (94,501), (7306,50), (1102,115), (20133,493), (22518,444), (1260,106), (34712,397), (6845,11), (8881,512)] (by decide +kernel)
private theorem r34946 : OptReplay.Span certDb 34946 34947 :=
  OptReplay.advanceRup certDb 34946 [(27317,426), (27344,498), (2015,475), (24647,491), (27415,467), (23485,507), (28486,483), (21382,410), (3061,403), (19934,443), (34043,419), (18200,75), (94,501), (33436,106), (26675,59), (22896,396), (1245,444), (34712,512)] (by decide +kernel)
private theorem r34947 : OptReplay.Span certDb 34947 34948 :=
  OptReplay.advanceRup certDb 34947 [(27317,426), (27415,467), (1251,468), (27344,498), (24647,491), (23485,507), (28486,483), (21382,410), (3061,403), (19934,443), (34043,419), (33436,106), (7306,50), (26675,59), (23821,123), (6844,35), (1245,444), (1239,420), (24824,509), (325,429), (8888,512)] (by decide +kernel)
private theorem r34948 : OptReplay.Span certDb 34948 34949 :=
  OptReplay.advanceRup certDb 34948 [(34944,43), (28486,483), (1257,484), (27317,426), (27344,498), (2015,475), (24647,491), (27415,467), (23485,507), (21382,410), (3061,403), (19934,443), (34043,419), (1251,468), (34945,18), (34946,405), (34947,74), (17910,492), (23960,91), (28557,477), (1254,512)] (by decide +kernel)
private theorem r34949 : OptReplay.Span certDb 34949 34950 :=
  OptReplay.advanceRup certDb 34949 [(34948,82), (34944,43), (28486,483), (1257,484), (27317,426), (27344,498), (2015,475), (24647,491), (27415,467), (23485,507), (21382,410), (3061,403), (19934,443), (34043,419), (18195,75), (1101,115), (27835,509), (1182,51), (33436,106), (7297,34), (26675,59), (19588,91), (1245,444), (1254,476), (1891,501), (20099,123), (22896,396), (8888,428), (34712,405), (24508,512)] (by decide +kernel)
private theorem r34950 : OptReplay.Span certDb 34950 34951 :=
  OptReplay.advanceRup certDb 34950 [(699,295), (4744,351), (3813,375), (23495,359), (7486,512)] (by decide +kernel)
private theorem r34951 : OptReplay.Span certDb 34951 34952 :=
  OptReplay.advanceRup certDb 34951 [(31875,367), (32320,512)] (by decide +kernel)
private theorem r34952 : OptReplay.Span certDb 34952 34953 :=
  OptReplay.advanceRup certDb 34952 [(3233,375), (33723,351), (13992,512)] (by decide +kernel)
private theorem r34953 : OptReplay.Span certDb 34953 34954 :=
  OptReplay.advanceRup certDb 34953 [(1237,156), (5685,205), (33081,207), (1249,512)] (by decide +kernel)
private theorem r34954 : OptReplay.Span certDb 34954 34955 :=
  OptReplay.advanceRup certDb 34954 [(923,191), (1246,188), (33513,150), (5861,237), (33596,239), (1261,512)] (by decide +kernel)
private theorem r34955 : OptReplay.Span certDb 34955 34956 :=
  OptReplay.advanceRup certDb 34955 [(3822,335), (32478,512)] (by decide +kernel)
private theorem r34956 : OptReplay.Span certDb 34956 34957 :=
  OptReplay.advanceRup certDb 34956 [(34829,247), (1264,244), (33518,239), (5641,237), (1261,512)] (by decide +kernel)
private theorem r34957 : OptReplay.Span certDb 34957 34958 :=
  OptReplay.advanceRup certDb 34957 [(27344,498), (34043,512)] (by decide +kernel)
private theorem r34958 : OptReplay.Span certDb 34958 34959 :=
  OptReplay.advanceRup certDb 34958 [(27828,491), (25186,426), (7567,458), (2015,512)] (by decide +kernel)
private theorem r34959 : OptReplay.Span certDb 34959 34960 :=
  OptReplay.advanceRup certDb 34959 [(19912,98), (31547,512)] (by decide +kernel)
private theorem r34960 : OptReplay.Span certDb 34960 34961 :=
  OptReplay.advanceRup certDb 34960 [(22829,506), (16942,509), (34957,451), (19984,467), (21381,402), (2046,411), (2044,427), (102,483), (34958,475), (25311,443), (1254,476), (34959,501), (22526,444), (31527,485), (224,413), (25834,429), (1257,98), (1236,26), (1242,42), (6966,11), (23571,35), (34482,18), (24608,512)] (by decide +kernel)
private theorem r34961 : OptReplay.Span certDb 34961 34962 :=
  OptReplay.advanceRup certDb 34961 [(21381,402), (224,413), (20104,461), (1236,26), (17079,436), (27307,59), (24436,469), (32487,512)] (by decide +kernel)
private theorem r34962 : OptReplay.Span certDb 34962 34963 :=
  OptReplay.advanceRup certDb 34962 [(1236,26), (18505,107), (19798,493), (1260,512)] (by decide +kernel)
private theorem r34963 : OptReplay.Span certDb 34963 34964 :=
  OptReplay.advanceRup certDb 34963 [(7568,484), (1260,106), (18260,42), (6785,3), (20467,123), (8876,512)] (by decide +kernel)
private theorem r34964 : OptReplay.Span certDb 34964 34965 :=
  OptReplay.advanceRup certDb 34964 [(22829,506), (16942,509), (34957,451), (25311,443), (25255,395), (19984,467), (2044,427), (2046,411), (34961,477), (7572,468), (31270,405), (24647,491), (102,483), (34958,475), (34962,412), (2904,453), (323,437), (33449,389), (16964,67), (17079,27), (34963,492), (2263,485), (25396,429), (1242,42), (17108,123), (8876,2), (6785,107), (6917,75), (16482,512)] (by decide +kernel)
private theorem r34965 : OptReplay.Span certDb 34965 34966 :=
  OptReplay.advanceRup certDb 34965 [(22829,506), (16942,509), (2046,411), (2044,427), (24647,491), (19984,467), (25311,443), (25255,395), (102,483), (34957,451), (34961,477), (7572,468), (34964,460), (260,429), (23575,493), (32034,413), (23377,107), (1260,512)] (by decide +kernel)
private theorem r34966 : OptReplay.Span certDb 34966 34967 :=
  OptReplay.advanceRup certDb 34966 [(20104,477), (23575,493), (181,413), (7572,468), (1260,106), (260,429), (23377,512)] (by decide +kernel)
private theorem r34967 : OptReplay.Span certDb 34967 34968 :=
  OptReplay.advanceRup certDb 34967 [(34619,119), (24611,71), (1145,79), (1053,127), (7342,374), (7319,326), (7324,334), (7345,382), (3822,311), (3216,287), (23683,319), (7475,278), (17624,512)] (by decide +kernel)
private theorem r34968 : OptReplay.Span certDb 34968 34969 :=
  OptReplay.advanceRup certDb 34968 [(34121,302), (34120,512)] (by decide +kernel)
private theorem r34969 : OptReplay.Span certDb 34969 34970 :=
  OptReplay.advanceRup certDb 34969 [(5074,335), (23766,359), (13987,512)] (by decide +kernel)
private theorem r34970 : OptReplay.Span certDb 34970 34971 :=
  OptReplay.advanceRup certDb 34970 [(6222,127), (6560,71), (7345,382), (7319,326), (20197,512)] (by decide +kernel)
private theorem r34971 : OptReplay.Span certDb 34971 34972 :=
  OptReplay.advanceRup certDb 34971 [(27307,59), (32685,34), (24435,512)] (by decide +kernel)
private theorem r34972 : OptReplay.Span certDb 34972 34973 :=
  OptReplay.advanceRup certDb 34972 [(25949,351), (695,311), (699,295), (510,367), (25654,335), (7486,358), (23292,279), (382,287), (3283,271), (31993,512)] (by decide +kernel)
private theorem r34973 : OptReplay.Span certDb 34973 34974 :=
  OptReplay.advanceRup certDb 34973 [(34972,303), (25949,351), (7468,366), (24506,263), (7457,294), (7458,342), (3308,512)] (by decide +kernel)
private theorem r34974 : OptReplay.Span certDb 34974 34975 :=
  OptReplay.advanceRup certDb 34974 [(7082,15), (1170,23), (6539,119), (7281,512)] (by decide +kernel)
private theorem r34975 : OptReplay.Span certDb 34975 34976 :=
  OptReplay.advanceRup certDb 34975 [(1193,63), (34277,31), (33442,512)] (by decide +kernel)
private theorem r34976 : OptReplay.Span certDb 34976 34977 :=
  OptReplay.advanceRup certDb 34976 [(1184,19), (6775,107), (6922,59), (23247,512)] (by decide +kernel)
private theorem r34977 : OptReplay.Span certDb 34977 34978 :=
  OptReplay.advanceRup certDb 34977 [(7496,310), (34679,512)] (by decide +kernel)
private theorem r34978 : OptReplay.Span certDb 34978 34979 :=
  OptReplay.advanceRup certDb 34978 [(412,355), (3483,331), (13985,512)] (by decide +kernel)
private theorem r34979 : OptReplay.Span certDb 34979 34980 :=
  OptReplay.advanceRup certDb 34979 [(647,339), (25780,347), (7512,512)] (by decide +kernel)
private theorem r34980 : OptReplay.Span certDb 34980 34981 :=
  OptReplay.advanceRup certDb 34980 [(32313,19), (1163,59), (23247,512)] (by decide +kernel)
private theorem r34981 : OptReplay.Span certDb 34981 34982 :=
  OptReplay.advanceRup certDb 34981 [(417,379), (4359,291), (4361,259), (4360,283), (32090,346), (23039,267), (25433,512)] (by decide +kernel)
private theorem r34982 : OptReplay.Span certDb 34982 34983 :=
  OptReplay.advanceRup certDb 34982 [(26696,95), (6271,127), (6509,119), (6888,31), (7330,86), (34439,512)] (by decide +kernel)
private theorem r34983 : OptReplay.Span certDb 34983 34984 :=
  OptReplay.advanceRup certDb 34983 [(7481,290), (23637,347), (5028,339), (7512,512)] (by decide +kernel)
private theorem r34984 : OptReplay.Span certDb 34984 34985 :=
  OptReplay.advanceRup certDb 34984 [(1063,115), (6440,35), (7297,50), (1177,75), (7320,106), (20467,91), (6836,59), (7298,512)] (by decide +kernel)
private theorem r34985 : OptReplay.Span certDb 34985 34986 :=
  OptReplay.advanceRup certDb 34985 [(28549,321), (32297,345), (26532,329), (33562,336), (7503,360), (3649,512)] (by decide +kernel)
private theorem r34986 : OptReplay.Span certDb 34986 34987 :=
  OptReplay.advanceRup certDb 34986 [(28549,321), (34985,256), (18297,512)] (by decide +kernel)
private theorem r34987 : OptReplay.Span certDb 34987 34988 :=
  OptReplay.advanceRup certDb 34987 [(28581,440), (1713,512)] (by decide +kernel)
private theorem r34988 : OptReplay.Span certDb 34988 34989 :=
  OptReplay.advanceRup certDb 34988 [(7510,464), (21387,400), (2402,512)] (by decide +kernel)
private theorem r34989 : OptReplay.Span certDb 34989 34990 :=
  OptReplay.advanceRup certDb 34989 [(7510,464), (2401,425), (34988,448), (28581,440), (24077,512)] (by decide +kernel)
private theorem r34990 : OptReplay.Span certDb 34990 34991 :=
  OptReplay.advanceRup certDb 34990 [(27415,427), (1242,428), (28486,451), (28552,394), (34512,442), (32586,411), (24885,499), (23355,500), (1949,461), (34060,459), (1248,512)] (by decide +kernel)
private theorem r34991 : OptReplay.Span certDb 34991 34992 :=
  OptReplay.advanceRup certDb 34991 [(28486,451), (1233,404), (21381,466), (34990,490), (148,459), (20125,461), (1248,512)] (by decide +kernel)
private theorem r34992 : OptReplay.Span certDb 34992 34993 :=
  OptReplay.advanceRup certDb 34992 [(1236,412), (23055,10), (1950,421), (1126,43), (1239,34), (26780,59), (23655,19), (6845,51), (7287,512)] (by decide +kernel)
private theorem r34993 : OptReplay.Span certDb 34993 34994 :=
  OptReplay.advanceRup certDb 34993 [(34992,26), (18505,99), (22665,115), (16860,83), (19,485), (1401,437), (7329,122), (8893,50), (6381,512)] (by decide +kernel)
private theorem r34994 : OptReplay.Span certDb 34994 34995 :=
  OptReplay.advanceRup certDb 34994 [(34992,26), (18505,99), (21669,421), (34993,509), (22665,115), (21384,482), (27344,451), (8893,484), (1901,397), (25903,453), (31982,469), (8880,10), (7555,444), (23494,3), (1126,43), (1121,75), (1227,19), (28409,59), (6386,123), (6833,67), (33999,429), (34991,402), (18157,443), (27866,512)] (by decide +kernel)
private theorem r34995 : OptReplay.Span certDb 34995 34996 :=
  OptReplay.advanceRup certDb 34995 [(58,441), (2446,401), (34645,416), (27460,512)] (by decide +kernel)
private theorem r34996 : OptReplay.Span certDb 34996 34997 :=
  OptReplay.advanceRup certDb 34996 [(7308,46), (1252,214), (1057,127), (915,223), (948,199), (32964,246), (7389,166), (5611,512)] (by decide +kernel)
private theorem r34997 : OptReplay.Span certDb 34997 34998 :=
  OptReplay.advanceRup certDb 34997 [(1249,206), (7086,23), (6970,95), (7076,71), (26561,7), (7085,31), (24260,14), (1234,150), (33516,239), (34739,111), (33770,512)] (by decide +kernel)
private theorem r34998 : OptReplay.Span certDb 34998 34999 :=
  OptReplay.advanceRup certDb 34998 [(814,239), (33195,180), (1261,236), (8889,172), (5878,512)] (by decide +kernel)
private theorem r34999 : OptReplay.Span certDb 34999 35000 :=
  OptReplay.advanceRup certDb 34999 [(8889,238), (1243,174), (858,512)] (by decide +kernel)
private theorem r35000 : OptReplay.Span certDb 35000 35001 :=
  OptReplay.advanceRup certDb 35000 [(1249,206), (34997,47), (34999,172), (34998,151), (1234,22), (34727,39), (24880,14), (6971,95), (1170,71), (1224,31), (17269,512)] (by decide +kernel)
private theorem r35001 : OptReplay.Span certDb 35001 35002 :=
  OptReplay.advanceRup certDb 35001 [(1249,206), (33863,223), (34997,47), (34999,172), (35000,110), (6710,95), (1114,23), (1255,220), (1234,150), (6070,181), (33195,512)] (by decide +kernel)
private theorem r35002 : OptReplay.Span certDb 35002 35003 :=
  OptReplay.advanceRup certDb 35002 [(1249,206), (33863,223), (35001,126), (1053,95), (1048,119), (6304,39), (19062,23), (1050,111), (1057,47), (33537,31), (34434,151), (1234,512)] (by decide +kernel)
private theorem r35003 : OptReplay.Span certDb 35003 35004 :=
  OptReplay.advanceRup certDb 35003 [(964,213), (905,229), (1038,149), (1261,236), (34068,165), (873,189), (5858,221), (5878,181), (7386,244), (7387,196), (8562,512)] (by decide +kernel)
private theorem r35004 : OptReplay.Span certDb 35004 35005 :=
  OptReplay.advanceRup certDb 35004 [(7424,220), (7365,236), (5858,512)] (by decide +kernel)
private theorem r35005 : OptReplay.Span certDb 35005 35006 :=
  OptReplay.advanceRup certDb 35005 [(1038,149), (1039,141), (794,253), (964,213), (35004,244), (905,229), (5858,237), (8567,197), (7413,512)] (by decide +kernel)
private theorem r35006 : OptReplay.Span certDb 35006 35007 :=
  OptReplay.advanceRup certDb 35006 [(915,215), (33178,102), (19338,239), (8894,174), (1261,110), (6041,167), (6698,39), (1240,512)] (by decide +kernel)
private theorem r35007 : OptReplay.Span certDb 35007 35008 :=
  OptReplay.advanceRup certDb 35007 [(794,253), (34999,172), (964,213), (915,215), (1252,86), (33863,247), (1038,149), (1039,141), (35004,244), (905,229), (7413,196), (8574,189), (1246,62), (8576,181), (5705,165), (35005,221), (35006,54), (23600,102), (6869,71), (1201,39), (1081,119), (1133,31), (6730,111), (27462,23), (30901,239), (35003,512)] (by decide +kernel)
private theorem r35008 : OptReplay.Span certDb 35008 35009 :=
  OptReplay.advanceRup certDb 35008 [(1038,149), (1039,141), (794,253), (34999,172), (964,213), (35004,244), (905,229), (7413,196), (8574,189), (1246,62), (5705,165), (915,215), (1252,86), (35007,78), (7067,39), (6724,111), (1240,166), (35003,238), (5799,512)] (by decide +kernel)
private theorem r35009 : OptReplay.Span certDb 35009 35010 :=
  OptReplay.advanceRup certDb 35009 [(32550,31), (1152,39), (1145,87), (32527,127), (6985,47), (6986,23), (6714,111), (1252,214), (32964,246), (33040,512)] (by decide +kernel)
private theorem r35010 : OptReplay.Span certDb 35010 35011 :=
  OptReplay.advanceRup certDb 35010 [(35009,79), (23559,119), (1261,238), (25142,102), (858,175), (6862,55), (8894,214), (34996,86), (5809,151), (6971,23), (1234,512)] (by decide +kernel)
private theorem r35011 : OptReplay.Span certDb 35011 35012 :=
  OptReplay.advanceRup certDb 35011 [(1152,39), (1240,166), (35009,79), (35010,110), (6710,87), (1114,23), (6690,103), (1252,214), (17233,231), (1258,512)] (by decide +kernel)
private theorem r35012 : OptReplay.Span certDb 35012 35013 :=
  OptReplay.advanceRup certDb 35012 [(1038,149), (1039,141), (794,253), (964,213), (35004,244), (5705,165), (905,229), (35005,221), (35002,247), (1255,222), (7387,196), (8576,181), (8562,237), (35006,512)] (by decide +kernel)
private theorem r35013 : OptReplay.Span certDb 35013 35014 :=
  OptReplay.advanceRup certDb 35013 [(1038,149), (1039,141), (794,253), (964,213), (35004,244), (5705,165), (35012,204), (8571,197), (929,221), (7387,512)] (by decide +kernel)
private theorem r35014 : OptReplay.Span certDb 35014 35015 :=
  OptReplay.advanceRup certDb 35014 [(1038,149), (1039,141), (794,253), (964,213), (35004,244), (905,229), (5652,237), (8574,197), (6172,205), (7413,512)] (by decide +kernel)
private theorem r35015 : OptReplay.Span certDb 35015 35016 :=
  OptReplay.advanceRup certDb 35015 [(35014,189), (1246,62), (1038,149), (1039,141), (794,253), (964,213), (35004,244), (5705,165), (35013,54), (23600,102), (1201,39), (1172,47), (6730,111), (27462,23), (6274,127), (1240,166), (35003,238), (1234,150), (17270,205), (5800,223), (35005,221), (1255,512)] (by decide +kernel)
private theorem r35016 : OptReplay.Span certDb 35016 35017 :=
  OptReplay.advanceRup certDb 35016 [(1038,149), (1039,141), (794,253), (964,213), (35004,244), (5674,205), (35005,512)] (by decide +kernel)
private theorem r35017 : OptReplay.Span certDb 35017 35018 :=
  OptReplay.advanceRup certDb 35017 [(1038,149), (1039,141), (794,253), (964,213), (35004,244), (5705,165), (35014,189), (35016,221), (7387,196), (8571,205), (8562,237), (1246,62), (1255,222), (915,215), (1252,86), (35015,78), (1169,47), (6297,127), (35008,512)] (by decide +kernel)
private theorem r35018 : OptReplay.Span certDb 35018 35019 :=
  OptReplay.advanceRup certDb 35018 [(794,253), (1039,141), (905,229), (1038,149), (964,213), (35004,244), (5705,165), (35014,189), (1246,62), (35016,221), (7387,196), (8576,181), (8562,237), (8571,205), (35017,94), (35011,512)] (by decide +kernel)
private theorem r35019 : OptReplay.Span certDb 35019 35020 :=
  OptReplay.advanceRup certDb 35019 [(794,253), (1039,141), (905,229), (1038,149), (7413,196), (7397,188), (7365,244), (961,213), (5699,181), (7396,512)] (by decide +kernel)
private theorem r35020 : OptReplay.Span certDb 35020 35021 :=
  OptReplay.advanceRup certDb 35020 [(7396,180), (7424,244), (5654,512)] (by decide +kernel)
private theorem r35021 : OptReplay.Span certDb 35021 35022 :=
  OptReplay.advanceRup certDb 35021 [(5705,165), (5652,189), (7387,512)] (by decide +kernel)
private theorem r35022 : OptReplay.Span certDb 35022 35023 :=
  OptReplay.advanceRup certDb 35022 [(1152,39), (32527,127), (6985,47), (34999,512)] (by decide +kernel)
private theorem r35023 : OptReplay.Span certDb 35023 35024 :=
  OptReplay.advanceRup certDb 35023 [(23559,119), (1264,246), (1200,55), (7003,15), (33195,151), (33194,239), (8883,512)] (by decide +kernel)
private theorem r35024 : OptReplay.Span certDb 35024 35025 :=
  OptReplay.advanceRup certDb 35024 [(26696,71), (23622,55), (26476,14), (34738,512)] (by decide +kernel)
private theorem r35025 : OptReplay.Span certDb 35025 35026 :=
  OptReplay.advanceRup certDb 35025 [(961,197), (1006,189), (8615,165), (7387,512)] (by decide +kernel)
private theorem r35026 : OptReplay.Span certDb 35026 35027 :=
  OptReplay.advanceRup certDb 35026 [(35024,127), (35022,79), (35023,47), (34999,512)] (by decide +kernel)
private theorem r35027 : OptReplay.Span certDb 35027 35028 :=
  OptReplay.advanceRup certDb 35027 [(35019,236), (794,253), (35020,212), (961,197), (35021,245), (905,229), (35025,181), (7386,164), (8613,189), (1039,141), (1038,149), (1246,62), (1152,39), (35024,127), (35026,207), (1249,78), (6856,103), (1145,87), (6985,47), (6986,23), (6714,111), (6984,55), (1258,230), (8889,238), (1234,150), (21585,167), (34017,247), (21589,512)] (by decide +kernel)
private theorem r35028 : OptReplay.Span certDb 35028 35029 :=
  OptReplay.advanceRup certDb 35028 [(6856,103), (6986,23), (6984,55), (1258,230), (8895,246), (1234,150), (5596,512)] (by decide +kernel)
private theorem r35029 : OptReplay.Span certDb 35029 35030 :=
  OptReplay.advanceRup certDb 35029 [(35024,127), (773,255), (1002,167), (35028,79), (1249,206), (23559,119), (950,215), (6037,223), (6159,151), (16486,86), (1234,22), (6971,512)] (by decide +kernel)
private theorem r35030 : OptReplay.Span certDb 35030 35031 :=
  OptReplay.advanceRup certDb 35030 [(35029,175), (1243,46), (6985,79), (35023,512)] (by decide +kernel)
private theorem r35031 : OptReplay.Span certDb 35031 35032 :=
  OptReplay.advanceRup certDb 35031 [(1264,246), (1195,7), (6892,31), (6890,55), (6861,15), (33844,238), (33194,512)] (by decide +kernel)
private theorem r35032 : OptReplay.Span certDb 35032 35033 :=
  OptReplay.advanceRup certDb 35032 [(34824,39), (1249,206), (1264,246), (24876,102), (35031,71), (8898,222), (32957,239), (30409,199), (5580,231), (8883,14), (16483,110), (34739,512)] (by decide +kernel)
private theorem r35033 : OptReplay.Span certDb 35033 35034 :=
  OptReplay.advanceRup certDb 35033 [(1249,206), (6575,7), (6529,55), (6532,31), (25097,71), (8894,214), (8898,222), (915,512)] (by decide +kernel)
private theorem r35034 : OptReplay.Span certDb 35034 35035 :=
  OptReplay.advanceRup certDb 35034 [(33488,31), (6852,55), (33272,512)] (by decide +kernel)
private theorem r35035 : OptReplay.Span certDb 35035 35036 :=
  OptReplay.advanceRup certDb 35035 [(1234,22), (35033,119), (33469,39), (1264,246), (24876,102), (35034,87), (35032,126), (33493,31), (6277,55), (6337,15), (33194,239), (33191,159), (33269,512)] (by decide +kernel)
private theorem r35036 : OptReplay.Span certDb 35036 35037 :=
  OptReplay.advanceRup certDb 35036 [(1249,206), (1234,22), (35035,166), (5816,239), (6101,215), (987,199), (5948,231), (8894,54), (1258,102), (6859,71), (23795,111), (16483,512)] (by decide +kernel)
private theorem r35037 : OptReplay.Span certDb 35037 35038 :=
  OptReplay.advanceRup certDb 35037 [(1249,206), (1243,46), (35036,150), (6103,215), (863,239), (988,199), (5949,231), (8894,54), (1258,102), (6859,71), (6700,111), (16483,512)] (by decide +kernel)
private theorem r35038 : OptReplay.Span certDb 35038 35039 :=
  OptReplay.advanceRup certDb 35038 [(1249,206), (35037,174), (1002,167), (6037,223), (6159,151), (5947,231), (8898,70), (1234,22), (1258,102), (6892,31), (24611,87), (6259,127), (6498,119), (33724,39), (35031,512)] (by decide +kernel)
private theorem r35039 : OptReplay.Span certDb 35039 35040 :=
  OptReplay.advanceRup certDb 35039 [(32530,15), (1148,31), (1147,71), (1234,22), (6522,119), (6988,55), (1264,246), (8883,238), (33359,206), (33184,159), (5574,183), (16468,512)] (by decide +kernel)
private theorem r35040 : OptReplay.Span certDb 35040 35041 :=
  OptReplay.advanceRup certDb 35040 [(35038,78), (1147,71), (1148,31), (35039,150), (23989,247), (1264,118), (6522,23), (34606,512)] (by decide +kernel)
private theorem r35041 : OptReplay.Span certDb 35041 35042 :=
  OptReplay.advanceRup certDb 35041 [(35019,236), (794,253), (1039,141), (905,229), (1038,149), (35020,212), (961,197), (35021,245), (35025,181), (7386,164), (8613,189), (35027,190), (35030,63), (35040,512)] (by decide +kernel)
private theorem r35042 : OptReplay.Span certDb 35042 35043 :=
  OptReplay.advanceRup certDb 35042 [(35019,236), (5640,245), (905,229), (7396,212), (7386,164), (8607,512)] (by decide +kernel)
private theorem r35043 : OptReplay.Span certDb 35043 35044 :=
  OptReplay.advanceRup certDb 35043 [(1246,190), (6114,167), (6029,223), (8898,512)] (by decide +kernel)
private theorem r35044 : OptReplay.Span certDb 35044 35045 :=
  OptReplay.advanceRup certDb 35044 [(1147,71), (1145,87), (32530,15), (1252,214), (35043,151), (1234,22), (6522,119), (1264,246), (8883,238), (33359,206), (5566,512)] (by decide +kernel)
private theorem r35045 : OptReplay.Span certDb 35045 35046 :=
  OptReplay.advanceRup certDb 35045 [(1246,190), (915,223), (6101,167), (8898,512)] (by decide +kernel)
private theorem r35046 : OptReplay.Span certDb 35046 35047 :=
  OptReplay.advanceRup certDb 35046 [(1246,190), (35045,215), (1252,86), (34619,119), (25385,46), (7095,39), (6978,15), (8883,238), (32931,512)] (by decide +kernel)
private theorem r35047 : OptReplay.Span certDb 35047 35048 :=
  OptReplay.advanceRup certDb 35047 [(35046,70), (6995,55), (24611,87), (6524,119), (7000,15), (6287,127), (6998,31), (33724,39), (33074,512)] (by decide +kernel)
private theorem r35048 : OptReplay.Span certDb 35048 35049 :=
  OptReplay.advanceRup certDb 35048 [(1234,22), (35047,512)] (by decide +kernel)
private theorem r35049 : OptReplay.Span certDb 35049 35050 :=
  OptReplay.advanceRup certDb 35049 [(1246,190), (35044,79), (1249,206), (35048,150), (6103,215), (6159,175), (5949,231), (1252,86), (1243,46), (1258,102), (34619,119), (6976,39), (35034,247), (1264,512)] (by decide +kernel)
private theorem r35050 : OptReplay.Span certDb 35050 35051 :=
  OptReplay.advanceRup certDb 35050 [(35024,127), (1249,206), (23559,119), (32946,46), (1264,246), (6970,87), (5611,215), (1252,512)] (by decide +kernel)
private theorem r35051 : OptReplay.Span certDb 35051 35052 :=
  OptReplay.advanceRup certDb 35051 [(794,253), (1039,141), (905,229), (1038,149), (35019,236), (35041,220), (934,189), (5640,245), (5856,197), (35042,180), (6055,213), (6071,165), (35049,62), (1152,39), (35024,127), (1240,166), (35050,78), (6856,103), (1145,87), (6985,47), (6986,23), (1258,230), (1234,150), (21585,512)] (by decide +kernel)
private theorem r35052 : OptReplay.Span certDb 35052 35053 :=
  OptReplay.advanceRup certDb 35052 [(929,221), (794,253), (5647,245), (5863,213), (7424,512)] (by decide +kernel)
private theorem r35053 : OptReplay.Span certDb 35053 35054 :=
  OptReplay.advanceRup certDb 35053 [(35024,127), (905,229), (1038,149), (6856,103), (1145,87), (6985,47), (6986,23), (1258,230), (1234,150), (21585,512)] (by decide +kernel)
private theorem r35054 : OptReplay.Span certDb 35054 35055 :=
  OptReplay.advanceRup certDb 35054 [(1252,214), (1243,174), (17517,238), (34207,512)] (by decide +kernel)
private theorem r35055 : OptReplay.Span certDb 35055 35056 :=
  OptReplay.advanceRup certDb 35055 [(1252,214), (34074,159), (5809,207), (21799,223), (865,143), (7368,512)] (by decide +kernel)
private theorem r35056 : OptReplay.Span certDb 35056 35057 :=
  OptReplay.advanceRup certDb 35056 [(1261,238), (1252,214), (32968,247), (8901,230), (33967,512)] (by decide +kernel)
private theorem r35057 : OptReplay.Span certDb 35057 35058 :=
  OptReplay.advanceRup certDb 35057 [(23559,119), (1152,39), (1240,166), (35024,127), (32550,31), (26696,71), (35054,46), (1200,55), (7299,102), (6690,111), (1261,238), (35055,151), (35056,206), (33834,246), (32954,512)] (by decide +kernel)
private theorem r35058 : OptReplay.Span certDb 35058 35059 :=
  OptReplay.advanceRup certDb 35058 [(35051,204), (794,253), (35052,237), (7397,188), (6165,197), (6174,165), (6118,213), (1038,149), (1039,141), (7365,244), (929,221), (1152,39), (26696,71), (32550,31), (35024,127), (1240,166), (35053,79), (23559,119), (35057,86), (6969,55), (6972,7), (6971,23), (6710,111), (6970,47), (33811,512)] (by decide +kernel)
private theorem r35059 : OptReplay.Span certDb 35059 35060 :=
  OptReplay.advanceRup certDb 35059 [(221,445), (22433,413), (25859,468), (28557,493), (7548,436), (17098,512)] (by decide +kernel)
private theorem r35060 : OptReplay.Span certDb 35060 35061 :=
  OptReplay.advanceRup certDb 35060 [(221,445), (262,389), (19930,429), (27,509), (25671,493), (7563,512)] (by decide +kernel)
private theorem r35061 : OptReplay.Span certDb 35061 35062 :=
  OptReplay.advanceRup certDb 35061 [(26672,19), (1233,402), (32678,395), (18505,99), (27405,34), (23602,491), (31596,512)] (by decide +kernel)
private theorem r35062 : OptReplay.Span certDb 35062 35063 :=
  OptReplay.advanceRup certDb 35062 [(32449,257), (438,337), (32268,321), (431,369), (21378,258), (7502,322), (7522,370), (31826,265), (4055,267), (7460,512)] (by decide +kernel)
private theorem r35063 : OptReplay.Span certDb 35063 35064 :=
  OptReplay.advanceRup certDb 35063 [(99,483), (100,403), (1257,98), (25127,395), (21382,410), (1233,18), (6958,59), (31259,512)] (by decide +kernel)
private theorem r35064 : OptReplay.Span certDb 35064 35065 :=
  OptReplay.advanceRup certDb 35064 [(4881,315), (4875,323), (14108,512)] (by decide +kernel)
private theorem r35065 : OptReplay.Span certDb 35065 35066 :=
  OptReplay.advanceRup certDb 35065 [(32257,329), (7470,274), (7508,330), (4866,512)] (by decide +kernel)
private theorem r35066 : OptReplay.Span certDb 35066 35067 :=
  OptReplay.advanceRup certDb 35066 [(260,469), (28038,509), (26533,501), (8903,82), (1263,114), (20104,445), (6586,59), (1245,512)] (by decide +kernel)
private theorem r35067 : OptReplay.Span certDb 35067 35068 :=
  OptReplay.advanceRup certDb 35067 [(1121,75), (1126,43), (1105,19), (22040,27), (16922,82), (23669,59), (7287,50), (1100,512)] (by decide +kernel)
private theorem r35068 : OptReplay.Span certDb 35068 35069 :=
  OptReplay.advanceRup certDb 35068 [(33442,78), (22562,512)] (by decide +kernel)
private theorem r35069 : OptReplay.Span certDb 35069 35070 :=
  OptReplay.advanceRup certDb 35069 [(6845,35), (6836,59), (7298,512)] (by decide +kernel)
private theorem r35070 : OptReplay.Span certDb 35070 35071 :=
  OptReplay.advanceRup certDb 35070 [(17282,7), (6861,103), (7273,512)] (by decide +kernel)
private theorem r35071 : OptReplay.Span certDb 35071 35072 :=
  OptReplay.advanceRup certDb 35071 [(1121,75), (1126,43), (20467,91), (26333,115), (1065,59), (6383,35), (19510,99), (7298,66), (24257,19), (28439,83), (34335,512)] (by decide +kernel)
private theorem r35072 : OptReplay.Span certDb 35072 35073 :=
  OptReplay.advanceRup certDb 35072 [(26669,367), (20197,319), (17624,279), (23990,512)] (by decide +kernel)
private theorem r35073 : OptReplay.Span certDb 35073 35074 :=
  OptReplay.advanceRup certDb 35073 [(7270,26), (17080,512)] (by decide +kernel)
private theorem r35074 : OptReplay.Span certDb 35074 35075 :=
  OptReplay.advanceRup certDb 35074 [(1065,59), (7315,318), (20467,91), (3798,351), (457,295), (34955,327), (13969,34), (7319,66), (6377,512)] (by decide +kernel)
private theorem r35075 : OptReplay.Span certDb 35075 35076 :=
  OptReplay.advanceRup certDb 35075 [(34742,71), (30317,512)] (by decide +kernel)
private theorem r35076 : OptReplay.Span certDb 35076 35077 :=
  OptReplay.advanceRup certDb 35076 [(35071,11), (1066,43), (6374,75), (6381,27), (25274,512)] (by decide +kernel)
private theorem r35077 : OptReplay.Span certDb 35077 35078 :=
  OptReplay.advanceRup certDb 35077 [(1118,99), (6830,35), (32685,512)] (by decide +kernel)
private theorem r35078 : OptReplay.Span certDb 35078 35079 :=
  OptReplay.advanceRup certDb 35078 [(23669,74), (6818,512)] (by decide +kernel)
private theorem r35079 : OptReplay.Span certDb 35079 35080 :=
  OptReplay.advanceRup certDb 35079 [(34772,279), (20197,327), (382,359), (392,263), (34973,374), (20124,343), (32066,512)] (by decide +kernel)
private theorem r35080 : OptReplay.Span certDb 35080 35081 :=
  OptReplay.advanceRup certDb 35080 [(23910,343), (555,263), (25279,512)] (by decide +kernel)
private theorem r35081 : OptReplay.Span certDb 35081 35082 :=
  OptReplay.advanceRup certDb 35081 [(23511,507), (25713,512)] (by decide +kernel)
private theorem r35082 : OptReplay.Span certDb 35082 35083 :=
  OptReplay.advanceRup certDb 35082 [(797,249), (846,209), (14076,512)] (by decide +kernel)
private theorem r35083 : OptReplay.Span certDb 35083 35084 :=
  OptReplay.advanceRup certDb 35083 [(922,167), (863,151), (5777,231), (923,159), (1240,164), (1234,148), (1258,228), (1237,156), (5993,512)] (by decide +kernel)
private theorem r35084 : OptReplay.Span certDb 35084 35085 :=
  OptReplay.advanceRup certDb 35084 [(6860,31), (24583,512)] (by decide +kernel)
private theorem r35085 : OptReplay.Span certDb 35085 35086 :=
  OptReplay.advanceRup certDb 35085 [(819,223), (5578,175), (1255,94), (1243,46), (24027,79), (24965,7), (35084,71), (32980,110), (7272,86), (6695,512)] (by decide +kernel)
private theorem r35086 : OptReplay.Span certDb 35086 35087 :=
  OptReplay.advanceRup certDb 35086 [(33357,191), (1246,188), (814,151), (34017,231), (1234,148), (828,237), (991,197), (5702,165), (5670,229), (5700,173), (5680,221), (1258,102), (35085,167), (1240,38), (1131,71), (34850,7), (1132,55), (32980,110), (7272,86), (7288,30), (6691,95), (33609,512)] (by decide +kernel)
private theorem r35087 : OptReplay.Span certDb 35087 35088 :=
  OptReplay.advanceRup certDb 35087 [(27462,55), (1087,119), (6876,31), (6875,39), (33272,512)] (by decide +kernel)
private theorem r35088 : OptReplay.Span certDb 35088 35089 :=
  OptReplay.advanceRup certDb 35088 [(1087,119), (27462,55), (35087,103), (7299,38), (33469,78), (33391,30), (7072,512)] (by decide +kernel)
private theorem r35089 : OptReplay.Span certDb 35089 35090 :=
  OptReplay.advanceRup certDb 35089 [(7208,71), (34823,111), (32980,512)] (by decide +kernel)
private theorem r35090 : OptReplay.Span certDb 35090 35091 :=
  OptReplay.advanceRup certDb 35090 [(814,151), (33357,191), (34843,7), (35089,31), (7273,126), (8886,54), (1237,158), (6289,95), (6252,111), (7204,71), (29578,223), (1255,512)] (by decide +kernel)
private theorem r35091 : OptReplay.Span certDb 35091 35092 :=
  OptReplay.advanceRup certDb 35091 [(35086,22), (35088,87), (33357,191), (1246,188), (34017,231), (1258,228), (5669,157), (827,237), (831,165), (5666,197), (5658,221), (830,181), (5668,173), (35090,39), (1240,166), (819,223), (5578,175), (1255,94), (1243,46), (19061,127), (24876,118), (22088,7), (7273,30), (6532,512)] (by decide +kernel)
private theorem r35092 : OptReplay.Span certDb 35092 35093 :=
  OptReplay.advanceRup certDb 35092 [(23589,433), (1717,417), (1713,449), (25526,392), (34629,512)] (by decide +kernel)
private theorem r35093 : OptReplay.Span certDb 35093 35094 :=
  OptReplay.advanceRup certDb 35093 [(1445,421), (24358,445), (34305,477), (31448,453), (7555,512)] (by decide +kernel)
private theorem r35094 : OptReplay.Span certDb 35094 35095 :=
  OptReplay.advanceRup certDb 35094 [(31755,417), (1667,505), (2453,449), (27309,497), (32145,512)] (by decide +kernel)
private theorem r35095 : OptReplay.Span certDb 35095 35096 :=
  OptReplay.advanceRup certDb 35095 [(1257,98), (7567,490), (6915,91), (27829,475), (1254,512)] (by decide +kernel)
private theorem r35096 : OptReplay.Span certDb 35096 35097 :=
  OptReplay.advanceRup certDb 35096 [(1664,505), (362,385), (19326,512)] (by decide +kernel)
private theorem r35097 : OptReplay.Span certDb 35097 35098 :=
  OptReplay.advanceRup certDb 35097 [(690,275), (4055,267), (4017,347), (7470,402), (14098,458), (19932,512)] (by decide +kernel)
private theorem r35098 : OptReplay.Span certDb 35098 35099 :=
  OptReplay.advanceRup certDb 35098 [(16942,507), (148,491), (26809,475), (23291,18), (19937,91), (1254,512)] (by decide +kernel)
private theorem r35099 : OptReplay.Span certDb 35099 35100 :=
  OptReplay.advanceRup certDb 35099 [(18939,327), (7475,286), (7487,350), (593,512)] (by decide +kernel)
private theorem r35100 : OptReplay.Span certDb 35100 35101 :=
  OptReplay.advanceRup certDb 35100 [(27415,427), (103,475), (19984,459), (1242,42), (1254,90), (1248,74), (32485,115), (27585,419), (21507,512)] (by decide +kernel)
private theorem r35101 : OptReplay.Span certDb 35101 35102 :=
  OptReplay.advanceRup certDb 35101 [(1234,22), (6701,55), (6706,39), (1079,119), (8886,30), (32787,512)] (by decide +kernel)
private theorem r35102 : OptReplay.Span certDb 35102 35103 :=
  OptReplay.advanceRup certDb 35102 [(1106,79), (6706,23), (1132,55), (34845,47), (34253,118), (7288,30), (7308,86), (6505,512)] (by decide +kernel)
private theorem r35103 : OptReplay.Span certDb 35103 35104 :=
  OptReplay.advanceRup certDb 35103 [(1252,214), (34156,159), (1237,156), (929,221), (7424,244), (5697,165), (1240,166), (817,247), (5929,223), (8904,512)] (by decide +kernel)
private theorem r35104 : OptReplay.Span certDb 35104 35105 :=
  OptReplay.advanceRup certDb 35104 [(34721,7), (34827,54), (6260,512)] (by decide +kernel)
private theorem r35105 : OptReplay.Span certDb 35105 35106 :=
  OptReplay.advanceRup certDb 35105 [(5455,189), (957,197), (5456,157), (1246,190), (1237,158), (923,223), (5955,167), (8898,512)] (by decide +kernel)
private theorem r35106 : OptReplay.Span certDb 35106 35107 :=
  OptReplay.advanceRup certDb 35106 [(789,173), (786,221), (780,245), (1107,71), (1106,79), (6690,63), (35105,205), (1249,206), (890,159), (1237,156), (792,189), (784,229), (5464,181), (5465,149), (5459,197), (1246,190), (7413,236), (35040,140), (34114,512)] (by decide +kernel)
private theorem r35107 : OptReplay.Span certDb 35107 35108 :=
  OptReplay.advanceRup certDb 35107 [(1107,71), (1133,55), (6699,63), (33494,119), (32787,512)] (by decide +kernel)
private theorem r35108 : OptReplay.Span certDb 35108 35109 :=
  OptReplay.advanceRup certDb 35108 [(789,173), (786,221), (780,245), (1106,79), (35106,95), (7282,14), (1255,222), (17733,47), (1080,119), (1243,174), (1264,246), (5601,207), (5583,159), (1249,204), (1237,156), (5456,512)] (by decide +kernel)
private theorem r35109 : OptReplay.Span certDb 35109 35110 :=
  OptReplay.advanceRup certDb 35109 [(6699,63), (35107,38), (35102,512)] (by decide +kernel)
private theorem r35110 : OptReplay.Span certDb 35110 35111 :=
  OptReplay.advanceRup certDb 35110 [(6698,63), (35102,512)] (by decide +kernel)
private theorem r35111 : OptReplay.Span certDb 35111 35112 :=
  OptReplay.advanceRup certDb 35111 [(35109,31), (1079,23), (24062,512)] (by decide +kernel)
private theorem r35112 : OptReplay.Span certDb 35112 35113 :=
  OptReplay.advanceRup certDb 35112 [(7300,94), (7272,6), (17251,173), (24965,47), (1243,174), (17252,247), (950,207), (5944,159), (5943,167), (1264,244), (1249,204), (1237,156), (1240,164), (5697,512)] (by decide +kernel)
private theorem r35113 : OptReplay.Span certDb 35113 35114 :=
  OptReplay.advanceRup certDb 35113 [(5400,245), (792,189), (5467,197), (1264,246), (33359,512)] (by decide +kernel)
private theorem r35114 : OptReplay.Span certDb 35114 35115 :=
  OptReplay.advanceRup certDb 35114 [(35110,39), (1107,71), (7300,94), (35111,119), (35104,127), (26750,15), (6689,87), (35109,31), (1106,79), (35108,213), (1252,214), (35112,22), (6701,55), (33074,207), (1249,204), (35113,157), (1237,158), (5587,247), (5946,151), (5930,223), (1264,244), (33822,197), (5398,181), (8886,190), (5955,167), (1240,164), (8898,188), (5405,512)] (by decide +kernel)
private theorem r35115 : OptReplay.Span certDb 35115 35116 :=
  OptReplay.advanceRup certDb 35115 [(260,429), (23507,389), (258,453), (24112,445), (14047,512)] (by decide +kernel)
private theorem r35116 : OptReplay.Span certDb 35116 35117 :=
  OptReplay.advanceRup certDb 35116 [(941,201), (946,161), (848,241), (887,233), (21812,225), (21809,512)] (by decide +kernel)
private theorem r35117 : OptReplay.Span certDb 35117 35118 :=
  OptReplay.advanceRup certDb 35117 [(24077,424), (166,512)] (by decide +kernel)
private theorem r35118 : OptReplay.Span certDb 35118 35119 :=
  OptReplay.advanceRup certDb 35118 [(367,389), (366,397), (342,437), (2330,493), (3210,421), (27538,453), (27539,512)] (by decide +kernel)
private theorem r35119 : OptReplay.Span certDb 35119 35120 :=
  OptReplay.advanceRup certDb 35119 [(979,173), (958,213), (1043,149), (33417,245), (7424,252), (5468,189), (33735,512)] (by decide +kernel)
private theorem r35120 : OptReplay.Span certDb 35120 35121 :=
  OptReplay.advanceRup certDb 35120 [(987,199), (922,223), (1237,158), (5631,247), (774,255), (5955,231), (6160,207), (1264,118), (7425,214), (1258,102), (7414,238), (32667,87), (1046,127), (34164,512)] (by decide +kernel)
private theorem r35121 : OptReplay.Span certDb 35121 35122 :=
  OptReplay.advanceRup certDb 35121 [(922,223), (5617,247), (6114,151), (1234,22), (6320,127), (7096,87), (8904,512)] (by decide +kernel)
private theorem r35122 : OptReplay.Span certDb 35122 35123 :=
  OptReplay.advanceRup certDb 35122 [(999,183), (1002,175), (33494,70), (35121,215), (1252,86), (7398,206), (6504,103), (5948,231), (1258,512)] (by decide +kernel)
private theorem r35123 : OptReplay.Span certDb 35123 35124 :=
  OptReplay.advanceRup certDb 35123 [(1246,190), (1002,175), (1243,46), (35120,30), (35122,119), (1264,246), (33488,87), (5617,215), (1252,512)] (by decide +kernel)
private theorem r35124 : OptReplay.Span certDb 35124 35125 :=
  OptReplay.advanceRup certDb 35124 [(34111,55), (32550,95), (1264,246), (7299,102), (32787,111), (1052,127), (1135,7), (6896,47), (20453,79), (17274,512)] (by decide +kernel)
private theorem r35125 : OptReplay.Span certDb 35125 35126 :=
  OptReplay.advanceRup certDb 35125 [(35124,118), (6543,87), (6513,103), (1252,214), (1258,230), (5945,151), (5943,175), (1234,22), (1243,46), (6564,512)] (by decide +kernel)
private theorem r35126 : OptReplay.Span certDb 35126 35127 :=
  OptReplay.advanceRup certDb 35126 [(898,229), (958,213), (1057,127), (6512,103), (6541,87), (35103,231), (1258,512)] (by decide +kernel)
private theorem r35127 : OptReplay.Span certDb 35127 35128 :=
  OptReplay.advanceRup certDb 35127 [(980,157), (958,213), (898,229), (979,173), (5673,245), (6064,149), (6063,165), (1240,166), (6060,189), (5447,253), (35123,62), (35125,31), (1237,158), (35126,47), (1243,174), (6207,151), (5958,231), (1234,22), (1258,102), (26753,78), (6879,512)] (by decide +kernel)
private theorem r35128 : OptReplay.Span certDb 35128 35129 :=
  OptReplay.advanceRup certDb 35128 [(1243,174), (19362,238), (5578,512)] (by decide +kernel)
private theorem r35129 : OptReplay.Span certDb 35129 35130 :=
  OptReplay.advanceRup certDb 35129 [(32268,345), (7427,350), (587,271), (4512,359), (4766,295), (7431,352), (14008,296), (3674,512)] (by decide +kernel)
private theorem r35130 : OptReplay.Span certDb 35130 35131 :=
  OptReplay.advanceRup certDb 35130 [(3682,297), (3664,345), (14008,294), (7427,350), (4766,512)] (by decide +kernel)
private theorem r35131 : OptReplay.Span certDb 35131 35132 :=
  OptReplay.advanceRup certDb 35131 [(33604,336), (3649,512)] (by decide +kernel)
private theorem r35132 : OptReplay.Span certDb 35132 35133 :=
  OptReplay.advanceRup certDb 35132 [(31172,257), (7360,264), (35130,353), (7503,360), (35131,512)] (by decide +kernel)
private theorem r35133 : OptReplay.Span certDb 35133 35134 :=
  OptReplay.advanceRup certDb 35133 [(31172,257), (7347,262), (35129,321), (35132,270), (739,295), (587,351), (14040,312), (7427,344), (25226,512)] (by decide +kernel)
private theorem r35134 : OptReplay.Span certDb 35134 35135 :=
  OptReplay.advanceRup certDb 35134 [(28468,321), (14040,312), (28685,359), (4697,353), (7431,512)] (by decide +kernel)
private theorem r35135 : OptReplay.Span certDb 35135 35136 :=
  OptReplay.advanceRup certDb 35135 [(587,351), (32220,263), (7427,344), (7347,256), (28468,321), (35134,294), (34515,359), (5093,311), (7431,352), (7401,304), (4736,273), (7370,278), (13996,342), (4945,512)] (by decide +kernel)
private theorem r35136 : OptReplay.Span certDb 35136 35137 :=
  OptReplay.advanceRup certDb 35136 [(24790,345), (25752,305), (24653,273), (7427,350), (7401,310), (7370,278), (3294,512)] (by decide +kernel)
private theorem r35137 : OptReplay.Span certDb 35137 35138 :=
  OptReplay.advanceRup certDb 35137 [(7416,334), (35133,377), (7443,382), (35135,271), (7360,264), (35136,257), (7347,262), (3322,311), (3288,351), (7401,304), (7427,344), (29560,512)] (by decide +kernel)
private theorem r35138 : OptReplay.Span certDb 35138 35139 :=
  OptReplay.advanceRup certDb 35138 [(7360,264), (29417,321), (29571,305), (677,297), (35136,257), (7401,310), (14008,294), (7347,262), (3339,512)] (by decide +kernel)
private theorem r35139 : OptReplay.Span certDb 35139 35140 :=
  OptReplay.advanceRup certDb 35139 [(392,287), (383,359), (739,295), (3300,351), (32347,375), (7431,352), (7427,344), (18949,319), (574,321), (32640,313), (34212,512)] (by decide +kernel)
private theorem r35140 : OptReplay.Span certDb 35140 35141 :=
  OptReplay.advanceRup certDb 35140 [(7370,278), (13996,342), (633,311), (3309,319), (3246,367), (31256,512)] (by decide +kernel)
private theorem r35141 : OptReplay.Span certDb 35141 35142 :=
  OptReplay.advanceRup certDb 35141 [(35138,270), (35135,335), (35139,263), (7347,256), (29419,321), (35140,272), (4915,345), (4719,353), (7427,350), (7431,358), (384,343), (3264,311), (3283,303), (7496,512)] (by decide +kernel)
private theorem r35142 : OptReplay.Span certDb 35142 35143 :=
  OptReplay.advanceRup certDb 35142 [(32449,345), (446,281), (3630,369), (34693,361), (23305,512)] (by decide +kernel)
private theorem r35143 : OptReplay.Span certDb 35143 35144 :=
  OptReplay.advanceRup certDb 35143 [(32449,345), (34914,353), (7427,350), (7431,358), (35142,305), (7401,310), (4516,319), (4556,303), (7497,366), (19460,512)] (by decide +kernel)
private theorem r35144 : OptReplay.Span certDb 35144 35145 :=
  OptReplay.advanceRup certDb 35144 [(1131,71), (6908,31), (6899,63), (8898,166), (35120,191), (1246,512)] (by decide +kernel)
private theorem r35145 : OptReplay.Span certDb 35145 35146 :=
  OptReplay.advanceRup certDb 35145 [(7234,15), (6567,119), (8883,238), (1264,246), (34017,512)] (by decide +kernel)
private theorem r35146 : OptReplay.Span certDb 35146 35147 :=
  OptReplay.advanceRup certDb 35146 [(817,167), (5594,175), (7356,512)] (by decide +kernel)
private theorem r35147 : OptReplay.Span certDb 35147 35148 :=
  OptReplay.advanceRup certDb 35147 [(6060,189), (1246,190), (898,229), (1258,230), (980,157), (5595,159), (33168,46), (1237,30), (7260,512)] (by decide +kernel)
private theorem r35148 : OptReplay.Span certDb 35148 35149 :=
  OptReplay.advanceRup certDb 35148 [(6064,149), (5447,253), (6060,189), (930,141), (928,197), (5673,245), (980,157), (898,229), (958,213), (1234,22), (35144,103), (1258,230), (35145,63), (1246,190), (35147,247), (1264,118), (6562,71), (6576,31), (8898,166), (35120,512)] (by decide +kernel)
private theorem r35149 : OptReplay.Span certDb 35149 35150 :=
  OptReplay.advanceRup certDb 35149 [(1264,118), (7425,214), (6566,63), (6229,127), (35043,70), (8904,86), (6539,512)] (by decide +kernel)
private theorem r35150 : OptReplay.Span certDb 35150 35151 :=
  OptReplay.advanceRup certDb 35150 [(34070,159), (1237,30), (35149,246), (23605,174), (21806,512)] (by decide +kernel)
private theorem r35151 : OptReplay.Span certDb 35151 35152 :=
  OptReplay.advanceRup certDb 35151 [(35148,150), (6060,189), (979,173), (5447,253), (7397,236), (928,197), (5673,245), (980,157), (898,229), (958,213), (1258,102), (35110,111), (1131,71), (34845,47), (27225,7), (35144,23), (1243,174), (7272,86), (21804,239), (6266,127), (30186,31), (8889,190), (19362,167), (1237,158), (1000,183), (5629,247), (7388,512)] (by decide +kernel)
private theorem r35152 : OptReplay.Span certDb 35152 35153 :=
  OptReplay.advanceRup certDb 35152 [(5447,253), (6060,189), (928,197), (5673,245), (980,157), (958,213), (35148,150), (35151,230), (34070,159), (35150,254), (1237,30), (5358,215), (5365,191), (760,247), (1252,86), (1246,62), (1264,118), (6539,71), (6480,111), (30312,512)] (by decide +kernel)
private theorem r35153 : OptReplay.Span certDb 35153 35154 :=
  OptReplay.advanceRup certDb 35153 [(1243,174), (818,215), (5606,191), (5564,239), (1252,86), (1246,62), (8889,126), (6304,512)] (by decide +kernel)
private theorem r35154 : OptReplay.Span certDb 35154 35155 :=
  OptReplay.advanceRup certDb 35154 [(35110,111), (34845,47), (27225,7), (35153,247), (1264,118), (1090,15), (1046,127), (25084,63), (7309,512)] (by decide +kernel)
private theorem r35155 : OptReplay.Span certDb 35155 35156 :=
  OptReplay.advanceRup certDb 35155 [(819,167), (1240,38), (35154,103), (1152,95), (1201,55), (1193,71), (34627,7), (7087,23), (35153,46), (21520,15), (24260,30), (23558,512)] (by decide +kernel)
private theorem r35156 : OptReplay.Span certDb 35156 35157 :=
  OptReplay.advanceRup certDb 35156 [(6063,165), (5447,253), (6060,189), (5673,245), (979,173), (958,213), (35155,247), (1264,118), (35127,38), (6542,512)] (by decide +kernel)
private theorem r35157 : OptReplay.Span certDb 35157 35158 :=
  OptReplay.advanceRup certDb 35157 [(6064,149), (5447,253), (6060,189), (5673,245), (980,157), (979,173), (898,229), (958,213), (35156,87), (1252,214), (818,247), (1264,118), (35127,38), (6567,23), (6566,31), (35154,103), (1234,150), (1237,158), (1258,230), (5946,512)] (by decide +kernel)
private theorem r35158 : OptReplay.Span certDb 35158 35159 :=
  OptReplay.advanceRup certDb 35158 [(312,401), (23597,505), (19320,432), (19457,512)] (by decide +kernel)
private theorem r35159 : OptReplay.Span certDb 35159 35160 :=
  OptReplay.advanceRup certDb 35159 [(98,501), (34712,445), (373,389), (27632,509), (27629,493), (7563,512)] (by decide +kernel)
private theorem r35160 : OptReplay.Span certDb 35160 35161 :=
  OptReplay.advanceRup certDb 35160 [(26597,90), (27746,512)] (by decide +kernel)
private theorem r35161 : OptReplay.Span certDb 35161 35162 :=
  OptReplay.advanceRup certDb 35161 [(27344,451), (32586,395), (1161,67), (332,403), (34672,483), (7540,490), (1257,98), (21384,418), (6768,107), (2377,459), (8900,512)] (by decide +kernel)
private theorem r35162 : OptReplay.Span certDb 35162 35163 :=
  OptReplay.advanceRup certDb 35162 [(27307,27), (1236,410), (1161,67), (1257,98), (6921,51), (6768,107), (8885,402), (8900,458), (1260,490), (2382,512)] (by decide +kernel)
private theorem r35163 : OptReplay.Span certDb 35163 35164 :=
  OptReplay.advanceRup certDb 35163 [(27307,27), (6921,51), (6768,107), (18151,491), (1260,512)] (by decide +kernel)
private theorem r35164 : OptReplay.Span certDb 35164 35165 :=
  OptReplay.advanceRup certDb 35164 [(86,493), (31437,75), (27307,27), (1161,67), (23437,115), (1236,410), (35161,443), (35162,482), (35163,99), (34519,43), (7320,106), (26507,19), (25771,512)] (by decide +kernel)
private theorem r35165 : OptReplay.Span certDb 35165 35166 :=
  OptReplay.advanceRup certDb 35165 [(34818,466), (2591,512)] (by decide +kernel)
private theorem r35166 : OptReplay.Span certDb 35166 35167 :=
  OptReplay.advanceRup certDb 35166 [(2334,491), (32769,512)] (by decide +kernel)
private theorem r35167 : OptReplay.Span certDb 35167 35168 :=
  OptReplay.advanceRup certDb 35167 [(1254,474), (35165,411), (1236,26), (21383,402), (1211,19), (1208,51), (35166,467), (1251,82), (21306,115), (7297,98), (34780,43), (1138,75), (18505,107), (34482,10), (33437,512)] (by decide +kernel)
private theorem r35168 : OptReplay.Span certDb 35168 35169 :=
  OptReplay.advanceRup certDb 35168 [(1254,474), (27344,451), (35167,483), (1257,98), (21382,410), (21384,418), (25713,459), (24402,403), (2808,427), (1242,42), (25770,114), (34528,512)] (by decide +kernel)
private theorem r35169 : OptReplay.Span certDb 35169 35170 :=
  OptReplay.advanceRup certDb 35169 [(21284,499), (16942,507), (1961,445), (86,493), (94,469), (35164,91), (1254,474), (35168,442), (31663,75), (26809,459), (234,419), (34530,106), (21384,482), (34993,410), (34672,512)] (by decide +kernel)
private theorem r35170 : OptReplay.Span certDb 35170 35171 :=
  OptReplay.advanceRup certDb 35170 [(1124,43), (26780,512)] (by decide +kernel)
private theorem r35171 : OptReplay.Span certDb 35171 35172 :=
  OptReplay.advanceRup certDb 35171 [(21284,499), (86,493), (94,469), (35169,34), (1163,91), (1254,474), (35170,107), (1260,490), (31772,459), (22407,466), (27415,427), (2334,483), (1242,42), (1257,98), (23571,512)] (by decide +kernel)
private theorem r35172 : OptReplay.Span certDb 35172 35173 :=
  OptReplay.advanceRup certDb 35172 [(27884,296), (539,512)] (by decide +kernel)
private theorem r35173 : OptReplay.Span certDb 35173 35174 :=
  OptReplay.advanceRup certDb 35173 [(572,291), (4632,331), (4640,267), (7508,328), (31048,512)] (by decide +kernel)
private theorem r35174 : OptReplay.Span certDb 35174 35175 :=
  OptReplay.advanceRup certDb 35174 [(445,297), (31172,328), (27489,321), (32449,345), (35142,305), (7391,302), (7409,326), (7427,350), (7401,310), (695,319), (719,295), (4206,367), (34499,287), (3292,383), (32528,512)] (by decide +kernel)
private theorem r35175 : OptReplay.Span certDb 35175 35176 :=
  OptReplay.advanceRup certDb 35175 [(7409,326), (23534,305), (584,351), (7401,310), (34544,294), (32561,512)] (by decide +kernel)
private theorem r35176 : OptReplay.Span certDb 35176 35177 :=
  OptReplay.advanceRup certDb 35176 [(32268,345), (7516,346), (35173,355), (35065,272), (7518,352), (3675,512)] (by decide +kernel)
private theorem r35177 : OptReplay.Span certDb 35177 35178 :=
  OptReplay.advanceRup certDb 35177 [(24480,259), (418,283), (7267,262), (7291,286), (392,512)] (by decide +kernel)
private theorem r35178 : OptReplay.Span certDb 35178 35179 :=
  OptReplay.advanceRup certDb 35178 [(33489,107), (1157,67), (22980,512)] (by decide +kernel)
private theorem r35179 : OptReplay.Span certDb 35179 35180 :=
  OptReplay.advanceRup certDb 35179 [(89,421), (1911,389), (7532,512)] (by decide +kernel)
private theorem r35180 : OptReplay.Span certDb 35180 35181 :=
  OptReplay.advanceRup certDb 35180 [(19059,496), (2125,465), (312,401), (32464,408), (2154,512)] (by decide +kernel)
private theorem r35181 : OptReplay.Span certDb 35181 35182 :=
  OptReplay.advanceRup certDb 35181 [(23528,505), (19059,496), (34856,424), (23752,512)] (by decide +kernel)
private theorem r35182 : OptReplay.Span certDb 35182 35183 :=
  OptReplay.advanceRup certDb 35182 [(35159,397), (23624,445), (1486,509), (7563,492), (19571,469), (24368,512)] (by decide +kernel)
private theorem r35183 : OptReplay.Span certDb 35183 35184 :=
  OptReplay.advanceRup certDb 35183 [(1015,145), (32823,512)] (by decide +kernel)
private theorem r35184 : OptReplay.Span certDb 35184 35185 :=
  OptReplay.advanceRup certDb 35184 [(958,213), (7365,140), (7354,132), (35119,512)] (by decide +kernel)
private theorem r35185 : OptReplay.Span certDb 35185 35186 :=
  OptReplay.advanceRup certDb 35185 [(5447,221), (5468,189), (5398,245), (33735,141), (7365,148), (6167,197), (8531,165), (7387,512)] (by decide +kernel)
private theorem r35186 : OptReplay.Span certDb 35186 35187 :=
  OptReplay.advanceRup certDb 35186 [(35158,393), (35180,512)] (by decide +kernel)
private theorem r35187 : OptReplay.Span certDb 35187 35188 :=
  OptReplay.advanceRup certDb 35187 [(884,169), (800,249), (7390,428), (14075,508), (28004,512)] (by decide +kernel)
private theorem r35188 : OptReplay.Span certDb 35188 35189 :=
  OptReplay.advanceRup certDb 35188 [(7359,392), (3138,425), (3142,385), (14002,512)] (by decide +kernel)
private theorem r35189 : OptReplay.Span certDb 35189 35190 :=
  OptReplay.advanceRup certDb 35189 [(28486,451), (33876,394), (32586,411), (33475,491), (17775,512)] (by decide +kernel)
private theorem r35190 : OptReplay.Span certDb 35190 35191 :=
  OptReplay.advanceRup certDb 35190 [(28486,451), (94,501), (19571,493), (17098,437), (7554,484), (261,453), (1248,74), (27708,35), (1239,418), (102,499), (1263,114), (35189,467), (21381,402), (23230,491), (2622,411), (17775,512)] (by decide +kernel)
private theorem r35191 : OptReplay.Span certDb 35191 35192 :=
  OptReplay.advanceRup certDb 35191 [(94,501), (19571,493), (17098,437), (7554,484), (2535,389), (7532,428), (23828,445), (260,461), (35190,458), (28338,114), (24205,419), (27944,411), (1239,34), (1236,26), (6676,512)] (by decide +kernel)
private theorem r35192 : OptReplay.Span certDb 35192 35193 :=
  OptReplay.advanceRup certDb 35192 [(94,501), (19571,493), (17098,437), (7554,484), (2535,389), (7532,428), (23828,445), (35191,506), (22389,458), (22399,402), (28597,418), (28338,114), (148,491), (2622,411), (1260,106), (17775,75), (23669,512)] (by decide +kernel)
private theorem r35193 : OptReplay.Span certDb 35193 35194 :=
  OptReplay.advanceRup certDb 35193 [(24325,396), (27629,512)] (by decide +kernel)
private theorem r35194 : OptReplay.Span certDb 35194 35195 :=
  OptReplay.advanceRup certDb 35194 [(24508,404), (2925,512)] (by decide +kernel)
private theorem r35195 : OptReplay.Span certDb 35195 35196 :=
  OptReplay.advanceRup certDb 35195 [(27,509), (35194,429), (7563,444), (35159,405), (221,453), (24534,512)] (by decide +kernel)
private theorem r35196 : OptReplay.Span certDb 35196 35197 :=
  OptReplay.advanceRup certDb 35196 [(1124,43), (23669,74), (6590,35), (6796,91), (28367,98), (34291,512)] (by decide +kernel)
private theorem r35197 : OptReplay.Span certDb 35197 35198 :=
  OptReplay.advanceRup certDb 35197 [(7542,404), (2923,413), (35196,107), (1260,490), (24647,499), (34245,507), (261,453), (7554,484), (34664,461), (28426,427), (2377,443), (19839,35), (20398,99), (31646,123), (16475,42), (20168,50), (1206,512)] (by decide +kernel)
private theorem r35198 : OptReplay.Span certDb 35198 35199 :=
  OptReplay.advanceRup certDb 35198 [(7542,404), (2923,413), (35196,107), (1260,490), (24647,499), (35197,419), (21384,512)] (by decide +kernel)
private theorem r35199 : OptReplay.Span certDb 35199 35200 :=
  OptReplay.advanceRup certDb 35199 [(7542,404), (2923,413), (35198,115), (28338,512)] (by decide +kernel)
private theorem r35200 : OptReplay.Span certDb 35200 35201 :=
  OptReplay.advanceRup certDb 35200 [(1248,74), (22389,507), (7542,404), (1263,498), (27717,443), (28347,107), (24858,27), (27345,91), (27801,66), (34574,98), (16475,42), (19706,512)] (by decide +kernel)
private theorem r35201 : OptReplay.Span certDb 35201 35202 :=
  OptReplay.advanceRup certDb 35201 [(7554,484), (2535,389), (35193,493), (35195,397), (7532,428), (7542,404), (2923,413), (261,453), (23828,445), (34664,461), (27,509), (35199,459), (22389,507), (1248,74), (27708,35), (21382,410), (18523,123), (1239,418), (34957,451), (7567,490), (32586,395), (28426,427), (27829,475), (35200,114), (35196,107), (17958,27), (8900,66), (6669,11), (1161,91), (16463,512)] (by decide +kernel)
private theorem r35202 : OptReplay.Span certDb 35202 35203 :=
  OptReplay.advanceRup certDb 35202 [(7554,484), (2535,389), (35193,493), (35195,397), (7532,428), (7542,404), (2923,413), (35201,482), (35192,512)] (by decide +kernel)
private theorem r35203 : OptReplay.Span certDb 35203 35204 :=
  OptReplay.advanceRup certDb 35203 [(1245,442), (20086,411), (23355,114), (1236,26), (24864,75), (1248,458), (148,491), (26809,475), (2607,419), (1260,106), (8897,66), (1239,34), (23780,512)] (by decide +kernel)
private theorem r35204 : OptReplay.Span certDb 35204 35205 :=
  OptReplay.advanceRup certDb 35204 [(1245,442), (24864,75), (1248,458), (31299,411), (23491,499), (21382,506), (1236,26), (21384,418), (34245,491), (25321,50), (1260,106), (1102,35), (6829,67), (32039,512)] (by decide +kernel)
private theorem r35205 : OptReplay.Span certDb 35205 35206 :=
  OptReplay.advanceRup certDb 35205 [(35202,59), (7554,484), (2535,389), (35193,493), (19930,404), (260,461), (23828,445), (35194,397), (261,453), (2923,413), (1245,442), (35203,483), (35204,115), (1263,498), (28338,459), (33965,10), (20393,66), (25311,419), (1248,74), (7175,35), (1239,512)] (by decide +kernel)
private theorem r35206 : OptReplay.Span certDb 35206 35207 :=
  OptReplay.advanceRup certDb 35206 [(7174,27), (1158,91), (7175,11), (24633,19), (20259,512)] (by decide +kernel)
private theorem r35207 : OptReplay.Span certDb 35207 35208 :=
  OptReplay.advanceRup certDb 35207 [(843,137), (5715,201), (5724,153), (7362,512)] (by decide +kernel)
private theorem r35208 : OptReplay.Span certDb 35208 35209 :=
  OptReplay.advanceRup certDb 35208 [(7382,224), (23537,137), (914,153), (877,201), (7362,512)] (by decide +kernel)
private theorem r35209 : OptReplay.Span certDb 35209 35210 :=
  OptReplay.advanceRup certDb 35209 [(5507,249), (6146,209), (7421,512)] (by decide +kernel)
private theorem r35210 : OptReplay.Span certDb 35210 35211 :=
  OptReplay.advanceRup certDb 35210 [(1012,185), (5920,193), (7383,512)] (by decide +kernel)
private theorem r35211 : OptReplay.Span certDb 35211 35212 :=
  OptReplay.advanceRup certDb 35211 [(7346,128), (996,193), (5927,145), (14004,512)] (by decide +kernel)
private theorem r35212 : OptReplay.Span certDb 35212 35213 :=
  OptReplay.advanceRup certDb 35212 [(582,281), (26338,329), (27458,336), (4903,345), (742,265), (7462,512)] (by decide +kernel)
private theorem r35213 : OptReplay.Span certDb 35213 35214 :=
  OptReplay.advanceRup certDb 35213 [(16942,507), (23190,35), (1239,418), (102,483), (27585,91), (1257,98), (24608,512)] (by decide +kernel)
private theorem r35214 : OptReplay.Span certDb 35214 35215 :=
  OptReplay.advanceRup certDb 35214 [(7563,444), (7534,412), (224,512)] (by decide +kernel)
private theorem r35215 : OptReplay.Span certDb 35215 35216 :=
  OptReplay.advanceRup certDb 35215 [(1025,141), (837,245), (21633,252), (7365,148), (5475,512)] (by decide +kernel)
private theorem r35216 : OptReplay.Span certDb 35216 35217 :=
  OptReplay.advanceRup certDb 35216 [(20104,461), (221,453), (7568,512)] (by decide +kernel)
private theorem r35217 : OptReplay.Span certDb 35217 35218 :=
  OptReplay.advanceRup certDb 35217 [(19786,485), (20,501), (35216,445), (29,413), (16942,507), (218,461), (222,421), (7562,436), (35213,19), (22266,405), (1233,402), (22942,443), (100,491), (1245,58), (34564,419), (7561,426), (23509,459), (27558,75), (1248,512)] (by decide +kernel)
private theorem r35218 : OptReplay.Span certDb 35218 35219 :=
  OptReplay.advanceRup certDb 35218 [(19786,485), (22266,437), (22942,443), (100,491), (1245,58), (34564,419), (1260,106), (34512,467), (23509,459), (1124,43), (1251,82), (22407,35), (24194,115), (31814,3), (18196,75), (7268,10), (28409,27), (18184,512)] (by decide +kernel)
private theorem r35219 : OptReplay.Span certDb 35219 35220 :=
  OptReplay.advanceRup certDb 35219 [(26812,481), (31483,440), (7528,504), (23528,512)] (by decide +kernel)
private theorem r35220 : OptReplay.Span certDb 35220 35221 :=
  OptReplay.advanceRup certDb 35220 [(8565,205), (8564,213), (7396,512)] (by decide +kernel)
private theorem r35221 : OptReplay.Span certDb 35221 35222 :=
  OptReplay.advanceRup certDb 35221 [(3571,315), (3511,363), (14116,512)] (by decide +kernel)
private theorem r35222 : OptReplay.Span certDb 35222 35223 :=
  OptReplay.advanceRup certDb 35222 [(32730,345), (7511,368), (678,265), (24841,272), (7447,288), (5251,321), (22747,512)] (by decide +kernel)
private theorem r35223 : OptReplay.Span certDb 35223 35224 :=
  OptReplay.advanceRup certDb 35223 [(7096,31), (1169,79), (1237,156), (1249,204), (982,512)] (by decide +kernel)
private theorem r35224 : OptReplay.Span certDb 35224 35225 :=
  OptReplay.advanceRup certDb 35224 [(1243,46), (829,237), (840,149), (1234,22), (35223,87), (1252,212), (780,253), (7397,188), (5690,157), (1237,30), (1225,7), (32063,55), (6335,127), (7160,79), (8877,132), (33781,204), (8568,512)] (by decide +kernel)
private theorem r35225 : OptReplay.Span certDb 35225 35226 :=
  OptReplay.advanceRup certDb 35225 [(832,221), (1237,30), (7366,204), (6763,111), (957,197), (5660,229), (5641,237), (8901,70), (1258,102), (6892,512)] (by decide +kernel)
private theorem r35226 : OptReplay.Span certDb 35226 35227 :=
  OptReplay.advanceRup certDb 35226 [(836,149), (1234,22), (35225,156), (5663,229), (5685,205), (5690,189), (1258,102), (1249,78), (1246,62), (6879,512)] (by decide +kernel)
private theorem r35227 : OptReplay.Span certDb 35227 35228 :=
  OptReplay.advanceRup certDb 35227 [(5698,149), (5400,253), (899,229), (5647,237), (1234,22), (1258,102), (7397,188), (1170,71), (6696,111), (6165,197), (8901,512)] (by decide +kernel)
private theorem r35228 : OptReplay.Span certDb 35228 35229 :=
  OptReplay.advanceRup certDb 35228 [(1243,46), (35224,141), (35226,213), (1252,86), (1169,79), (1249,204), (35227,157), (1237,30), (7096,23), (6874,103), (7085,63), (1234,148), (1258,228), (1246,188), (5670,512)] (by decide +kernel)
private theorem r35229 : OptReplay.Span certDb 35229 35230 :=
  OptReplay.advanceRup certDb 35229 [(1169,79), (1172,55), (6541,63), (6504,103), (1087,23), (1246,188), (1258,228), (1234,148), (32814,512)] (by decide +kernel)
private theorem r35230 : OptReplay.Span certDb 35230 35231 :=
  OptReplay.advanceRup certDb 35230 [(5977,157), (5435,253), (5970,205), (1237,30), (1249,78), (1148,95), (7159,39), (7161,7), (6318,127), (20453,63), (33606,55), (28600,103), (34222,512)] (by decide +kernel)
private theorem r35231 : OptReplay.Span certDb 35231 35232 :=
  OptReplay.advanceRup certDb 35231 [(963,181), (7386,164), (1258,102), (6129,189), (6512,63), (1246,512)] (by decide +kernel)
private theorem r35232 : OptReplay.Span certDb 35232 35233 :=
  OptReplay.advanceRup certDb 35232 [(35231,228), (5970,205), (35230,22), (1249,78), (6556,512)] (by decide +kernel)
private theorem r35233 : OptReplay.Span certDb 35233 35234 :=
  OptReplay.advanceRup certDb 35233 [(1243,46), (35228,245), (1264,118), (35229,87), (1252,212), (35232,149), (1234,22), (6564,63), (6227,127), (6575,7), (6556,79), (1246,188), (1249,204), (34610,237), (5455,253), (958,181), (6117,165), (7365,140), (8877,132), (7386,228), (8645,512)] (by decide +kernel)
private theorem r35234 : OptReplay.Span certDb 35234 35235 :=
  OptReplay.advanceRup certDb 35234 [(5662,245), (5975,157), (1264,118), (1237,30), (6558,512)] (by decide +kernel)
private theorem r35235 : OptReplay.Span certDb 35235 35236 :=
  OptReplay.advanceRup certDb 35235 [(964,133), (789,253), (35234,229), (1258,102), (7355,156), (6879,63), (6127,189), (1246,512)] (by decide +kernel)
private theorem r35236 : OptReplay.Span certDb 35236 35237 :=
  OptReplay.advanceRup certDb 35236 [(959,205), (1249,78), (35235,23), (1234,148), (6130,165), (960,197), (836,245), (6131,157), (6128,189), (1264,118), (1237,30), (1246,62), (7387,220), (6485,111), (6536,87), (33606,55), (6557,39), (6213,127), (6513,103), (7149,47), (7134,71), (33708,512)] (by decide +kernel)
private theorem r35237 : OptReplay.Span certDb 35237 35238 :=
  OptReplay.advanceRup certDb 35237 [(1169,47), (7068,63), (6536,119), (24483,103), (31830,512)] (by decide +kernel)
private theorem r35238 : OptReplay.Span certDb 35238 35239 :=
  OptReplay.advanceRup certDb 35238 [(6030,215), (823,247), (999,191), (893,231), (6039,207), (6047,159), (921,199), (7414,238), (5825,151), (1016,175), (35233,172), (35236,213), (1252,86), (5370,255), (1169,47), (1168,55), (35237,31), (1237,156), (7288,62), (33431,189), (21801,237), (5478,253), (6724,111), (6297,127), (16477,512)] (by decide +kernel)
private theorem r35239 : OptReplay.Span certDb 35239 35240 :=
  OptReplay.advanceRup certDb 35239 [(6176,157), (5696,245), (6173,189), (1237,30), (1264,118), (1246,62), (6543,512)] (by decide +kernel)
private theorem r35240 : OptReplay.Span certDb 35240 35241 :=
  OptReplay.advanceRup certDb 35240 [(6030,215), (823,247), (999,191), (893,231), (6039,207), (6047,159), (921,199), (7414,238), (5825,151), (1016,175), (35233,172), (35236,213), (1252,86), (35239,205), (1249,78), (35237,31), (35238,22), (7069,63), (1087,119), (33392,512)] (by decide +kernel)
private theorem r35241 : OptReplay.Span certDb 35241 35242 :=
  OptReplay.advanceRup certDb 35241 [(6030,215), (823,247), (999,191), (893,231), (6039,207), (6047,159), (921,199), (7414,238), (5825,151), (1016,175), (35233,172), (35236,213), (1252,86), (35240,149), (1234,22), (1087,119), (35237,31), (7069,63), (33392,512)] (by decide +kernel)
private theorem r35242 : OptReplay.Span certDb 35242 35243 :=
  OptReplay.advanceRup certDb 35242 [(1016,175), (893,231), (999,191), (823,247), (921,199), (6039,207), (6047,159), (6030,215), (7414,238), (5825,151), (35233,172), (35236,213), (1252,86), (35240,149), (1234,22), (1175,7), (1087,119), (1170,71), (1264,244), (35241,79), (1249,204), (869,237), (5399,253), (5664,229), (1258,102), (6876,31), (6267,127), (6696,111), (1237,156), (8877,132), (8901,196), (8571,512)] (by decide +kernel)
private theorem r35243 : OptReplay.Span certDb 35243 35244 :=
  OptReplay.advanceRup certDb 35243 [(35242,223), (823,247), (7368,142), (1249,204), (33816,238), (5813,215), (5350,255), (7425,512)] (by decide +kernel)
private theorem r35244 : OptReplay.Span certDb 35244 35245 :=
  OptReplay.advanceRup certDb 35244 [(35018,133), (8877,252), (783,512)] (by decide +kernel)
private theorem r35245 : OptReplay.Span certDb 35245 35246 :=
  OptReplay.advanceRup certDb 35245 [(1016,175), (1237,156), (35243,206), (949,215), (5817,239), (1261,236), (5647,205), (5654,181), (8894,512)] (by decide +kernel)
private theorem r35246 : OptReplay.Span certDb 35246 35247 :=
  OptReplay.advanceRup certDb 35246 [(35227,172), (929,221), (6172,189), (1255,94), (1246,62), (6971,512)] (by decide +kernel)
private theorem r35247 : OptReplay.Span certDb 35247 35248 :=
  OptReplay.advanceRup certDb 35247 [(823,247), (1264,244), (34439,71), (35242,223), (893,231), (999,191), (27462,55), (34842,39), (7299,102), (6696,111), (35245,158), (1017,151), (976,207), (1249,204), (35246,157), (8886,180), (5692,197), (5645,237), (8901,512)] (by decide +kernel)
private theorem r35248 : OptReplay.Span certDb 35248 35249 :=
  OptReplay.advanceRup certDb 35248 [(1017,151), (976,207), (1234,148), (1249,204), (5696,173), (5698,157), (838,181), (1243,46), (8886,54), (1172,512)] (by decide +kernel)
private theorem r35249 : OptReplay.Span certDb 35249 35250 :=
  OptReplay.advanceRup certDb 35249 [(35242,223), (893,231), (7368,142), (1249,204), (1031,135), (929,221), (899,229), (5647,237), (7358,254), (1255,94), (1258,102), (5348,239), (6689,111), (1261,512)] (by decide +kernel)
private theorem r35250 : OptReplay.Span certDb 35250 35251 :=
  OptReplay.advanceRup certDb 35250 [(929,221), (899,229), (5647,237), (1255,94), (1258,102), (1261,110), (6689,512)] (by decide +kernel)
private theorem r35251 : OptReplay.Span certDb 35251 35252 :=
  OptReplay.advanceRup certDb 35251 [(6689,95), (6695,47), (6694,55), (1255,220), (1243,172), (8894,180), (5681,512)] (by decide +kernel)
private theorem r35252 : OptReplay.Span certDb 35252 35253 :=
  OptReplay.advanceRup certDb 35252 [(830,181), (5672,149), (33109,221), (5669,189), (8894,54), (1255,94), (1246,62), (6969,512)] (by decide +kernel)
private theorem r35253 : OptReplay.Span certDb 35253 35254 :=
  OptReplay.advanceRup certDb 35253 [(35242,223), (1016,175), (893,231), (999,191), (823,247), (1264,244), (35247,23), (35248,159), (1237,156), (35249,206), (949,215), (5817,239), (35250,205), (35252,229), (1258,102), (35251,111), (1261,236), (5640,221), (5654,181), (1255,94), (8894,54), (6852,512)] (by decide +kernel)
private theorem r35254 : OptReplay.Span certDb 35254 35255 :=
  OptReplay.advanceRup certDb 35254 [(976,159), (5817,239), (1237,156), (1261,236), (5858,512)] (by decide +kernel)
private theorem r35255 : OptReplay.Span certDb 35255 35256 :=
  OptReplay.advanceRup certDb 35255 [(35242,223), (1016,175), (893,231), (34439,71), (35253,118), (34619,95), (19266,102), (32667,62), (1255,220), (6512,47), (6480,111), (1243,172), (35254,207), (1249,204), (928,197), (869,237), (8901,512)] (by decide +kernel)
private theorem r35256 : OptReplay.Span certDb 35256 35257 :=
  OptReplay.advanceRup certDb 35256 [(24374,7), (7282,14), (1090,39), (29161,103), (32408,70), (1258,228), (6560,63), (33956,148), (5980,189), (1246,512)] (by decide +kernel)
private theorem r35257 : OptReplay.Span certDb 35257 35258 :=
  OptReplay.advanceRup certDb 35257 [(35256,94), (1047,127), (23559,63), (33281,189), (1246,512)] (by decide +kernel)
private theorem r35258 : OptReplay.Span certDb 35258 35259 :=
  OptReplay.advanceRup certDb 35258 [(1047,127), (1258,228), (7273,6), (5978,173), (6531,47), (1243,512)] (by decide +kernel)
private theorem r35259 : OptReplay.Span certDb 35259 35260 :=
  OptReplay.advanceRup certDb 35259 [(897,197), (866,237), (8901,512)] (by decide +kernel)
private theorem r35260 : OptReplay.Span certDb 35260 35261 :=
  OptReplay.advanceRup certDb 35260 [(990,165), (6163,181), (33822,245), (7386,512)] (by decide +kernel)
private theorem r35261 : OptReplay.Span certDb 35261 35262 :=
  OptReplay.advanceRup certDb 35261 [(1249,204), (35257,221), (1255,94), (1047,127), (23559,63), (1246,188), (35258,102), (25983,71), (35111,111), (35259,229), (35260,197), (8901,236), (782,253), (34610,244), (5641,213), (8904,512)] (by decide +kernel)
private theorem r35262 : OptReplay.Span certDb 35262 35263 :=
  OptReplay.advanceRup certDb 35262 [(5641,213), (828,149), (777,253), (5647,157), (5645,181), (1234,22), (8904,126), (8886,54), (6290,512)] (by decide +kernel)
private theorem r35263 : OptReplay.Span certDb 35263 35264 :=
  OptReplay.advanceRup certDb 35263 [(33032,214), (954,151), (35262,237), (8901,196), (33822,126), (5692,181), (35024,63), (6260,55), (1246,188), (8886,156), (6165,512)] (by decide +kernel)
private theorem r35264 : OptReplay.Span certDb 35264 35265 :=
  OptReplay.advanceRup certDb 35264 [(5685,213), (5400,253), (8904,512)] (by decide +kernel)
private theorem r35265 : OptReplay.Span certDb 35265 35266 :=
  OptReplay.advanceRup certDb 35265 [(35110,39), (6690,63), (35104,127), (1246,188), (33282,181), (35264,157), (1237,158), (1017,151), (35101,148), (836,213), (5406,253), (8904,512)] (by decide +kernel)
private theorem r35266 : OptReplay.Span certDb 35266 35267 :=
  OptReplay.advanceRup certDb 35266 [(35242,223), (893,231), (999,191), (823,247), (35265,111), (35263,70), (26696,63), (24583,22), (1131,39), (6273,127), (6890,55), (1246,188), (33816,238), (33282,181), (35264,157), (8886,150), (5825,512)] (by decide +kernel)
private theorem r35267 : OptReplay.Span certDb 35267 35268 :=
  OptReplay.advanceRup certDb 35267 [(823,247), (1264,244), (35242,223), (1016,175), (893,231), (35266,103), (1258,228), (5664,173), (778,253), (5660,213), (1243,46), (8904,126), (6291,39), (17721,22), (24876,512)] (by decide +kernel)
private theorem r35268 : OptReplay.Span certDb 35268 35269 :=
  OptReplay.advanceRup certDb 35268 [(35255,87), (35242,223), (1016,175), (893,231), (999,191), (823,247), (1249,204), (35261,119), (1264,244), (35267,95), (1255,220), (7330,126), (5656,229), (5674,173), (1258,102), (1243,46), (33558,512)] (by decide +kernel)
private theorem r35269 : OptReplay.Span certDb 35269 35270 :=
  OptReplay.advanceRup certDb 35269 [(1252,212), (832,221), (5685,205), (5690,189), (5663,229), (1255,94), (33781,54), (1246,62), (1258,102), (6862,512)] (by decide +kernel)
private theorem r35270 : OptReplay.Span certDb 35270 35271 :=
  OptReplay.advanceRup certDb 35270 [(823,247), (999,191), (893,231), (1016,175), (35242,223), (35255,87), (35268,206), (949,215), (976,159), (1237,156), (35269,245), (1264,118), (1252,212), (1047,127), (23559,63), (1246,188), (33087,54), (792,253), (6127,173), (6529,47), (32946,512)] (by decide +kernel)
private theorem r35271 : OptReplay.Span certDb 35271 35272 :=
  OptReplay.advanceRup certDb 35271 [(35242,223), (1016,175), (893,231), (999,191), (823,247), (35255,87), (35268,206), (976,159), (949,215), (1237,156), (1252,212), (35269,245), (1264,118), (35270,95), (1255,220), (7282,14), (5962,229), (29161,103), (1258,512)] (by decide +kernel)
private theorem r35272 : OptReplay.Span certDb 35272 35273 :=
  OptReplay.advanceRup certDb 35272 [(934,189), (5962,229), (1246,62), (1258,102), (6513,512)] (by decide +kernel)
private theorem r35273 : OptReplay.Span certDb 35273 35274 :=
  OptReplay.advanceRup certDb 35273 [(926,205), (1081,55), (6513,63), (8894,180), (1246,188), (6051,512)] (by decide +kernel)
private theorem r35274 : OptReplay.Span certDb 35274 35275 :=
  OptReplay.advanceRup certDb 35274 [(926,205), (35273,103), (1258,228), (5960,181), (5829,237), (8894,54), (1261,110), (6492,512)] (by decide +kernel)
private theorem r35275 : OptReplay.Span certDb 35275 35276 :=
  OptReplay.advanceRup certDb 35275 [(949,215), (35274,213), (1252,86), (6543,63), (1086,55), (6505,103), (1246,188), (1258,228), (32812,204), (5963,512)] (by decide +kernel)
private theorem r35276 : OptReplay.Span certDb 35276 35277 :=
  OptReplay.advanceRup certDb 35276 [(976,159), (35275,221), (1255,94), (32550,63), (1055,127), (6477,111), (6533,7), (6500,103), (1246,188), (1261,236), (30854,512)] (by decide +kernel)
private theorem r35277 : OptReplay.Span certDb 35277 35278 :=
  OptReplay.advanceRup certDb 35277 [(35271,30), (28972,71), (32550,63), (31830,46), (7321,110), (6721,512)] (by decide +kernel)
private theorem r35278 : OptReplay.Span certDb 35278 35279 :=
  OptReplay.advanceRup certDb 35278 [(823,247), (999,191), (893,231), (1016,175), (35242,223), (35271,30), (5817,239), (35276,119), (1264,244), (949,215), (32550,63), (1055,127), (28972,71), (35277,102), (35109,111), (6865,39), (1133,55), (6854,87), (33848,205), (33781,512)] (by decide +kernel)
private theorem r35279 : OptReplay.Span certDb 35279 35280 :=
  OptReplay.advanceRup certDb 35279 [(33939,7), (33537,127), (35109,111), (1133,55), (33609,39), (6871,71), (6876,23), (6874,47), (33767,512)] (by decide +kernel)
private theorem r35280 : OptReplay.Span certDb 35280 35281 :=
  OptReplay.advanceRup certDb 35280 [(35271,30), (35242,223), (1016,175), (893,231), (999,191), (823,247), (976,159), (949,215), (5817,239), (35276,119), (1264,244), (35278,95), (1255,220), (832,213), (779,253), (1252,86), (33537,127), (33939,7), (35279,103), (1258,228), (827,237), (5658,189), (32847,173), (7397,512)] (by decide +kernel)
private theorem r35281 : OptReplay.Span certDb 35281 35282 :=
  OptReplay.advanceRup certDb 35281 [(1264,244), (1255,220), (929,157), (5656,229), (5673,181), (5675,149), (1258,102), (7374,188), (1052,127), (35279,87), (33281,512)] (by decide +kernel)
private theorem r35282 : OptReplay.Span certDb 35282 35283 :=
  OptReplay.advanceRup certDb 35282 [(35280,207), (1249,204), (35271,30), (35242,223), (893,231), (823,247), (1264,244), (35281,94), (1055,127), (28972,71), (35277,102), (35109,111), (6854,87), (33822,197), (8901,236), (5641,213), (777,253), (8904,512)] (by decide +kernel)
private theorem r35283 : OptReplay.Span certDb 35283 35284 :=
  OptReplay.advanceRup certDb 35283 [(35282,118), (35280,207), (1249,204), (35271,30), (893,231), (999,191), (32550,63), (6532,23), (6477,111), (6500,103), (1246,188), (1258,228), (5980,149), (866,237), (1234,150), (1261,238), (5825,512)] (by decide +kernel)
private theorem r35284 : OptReplay.Span certDb 35284 35285 :=
  OptReplay.advanceRup certDb 35284 [(926,213), (5963,189), (5429,253), (1246,62), (6543,87), (17720,127), (8904,512)] (by decide +kernel)
private theorem r35285 : OptReplay.Span certDb 35285 35286 :=
  OptReplay.advanceRup certDb 35285 [(35242,223), (893,231), (999,191), (823,247), (35271,30), (35280,207), (1249,204), (35282,118), (35283,95), (1255,220), (35284,229), (1258,102), (1046,127), (6505,87), (6513,63), (33281,189), (1246,512)] (by decide +kernel)
private theorem r35286 : OptReplay.Span certDb 35286 35287 :=
  OptReplay.advanceRup certDb 35286 [(23546,6), (1135,512)] (by decide +kernel)
private theorem r35287 : OptReplay.Span certDb 35287 35288 :=
  OptReplay.advanceRup certDb 35287 [(35285,78), (35286,103), (6557,39), (6485,111), (6536,87), (6213,127), (33606,55), (35242,223), (1255,220), (893,231), (823,247), (29335,15), (23810,47), (7145,71), (33702,238), (33711,206), (5817,512)] (by decide +kernel)
private theorem r35288 : OptReplay.Span certDb 35288 35289 :=
  OptReplay.advanceRup certDb 35288 [(35242,223), (1255,220), (35285,78), (999,191), (823,247), (33606,55), (6213,127), (6536,87), (6485,111), (6558,23), (6557,39), (35286,103), (35287,7), (20453,63), (32408,70), (1246,188), (6553,15), (787,253), (8904,212), (34223,149), (34219,151), (1234,512)] (by decide +kernel)
private theorem r35289 : OptReplay.Span certDb 35289 35290 :=
  OptReplay.advanceRup certDb 35289 [(893,231), (1258,228), (35288,31), (35242,223), (1255,220), (35285,78), (1016,175), (999,191), (7273,126), (1048,87), (1045,111), (6212,47), (6210,71), (1243,172), (32408,38), (7272,22), (35254,207), (6567,63), (1246,188), (5830,237), (931,197), (8901,512)] (by decide +kernel)
private theorem r35290 : OptReplay.Span certDb 35290 35291 :=
  OptReplay.advanceRup certDb 35290 [(35289,6), (893,231), (1258,228), (35288,31), (35242,223), (1255,220), (35285,78), (1016,175), (999,191), (1048,87), (1045,111), (6212,47), (6210,71), (6233,23), (6211,55), (6214,15), (1243,172), (35254,207), (33704,213), (1252,214), (954,151), (6108,199), (1234,148), (7414,238), (33646,157), (5813,143), (34343,512)] (by decide +kernel)
private theorem r35291 : OptReplay.Span certDb 35291 35292 :=
  OptReplay.advanceRup certDb 35291 [(35242,223), (1016,175), (893,231), (999,191), (823,247), (1243,172), (17538,237), (1261,238), (17540,254), (5348,512)] (by decide +kernel)
private theorem r35292 : OptReplay.Span certDb 35292 35293 :=
  OptReplay.advanceRup certDb 35292 [(17538,237), (33704,213), (8901,196), (8904,252), (5449,512)] (by decide +kernel)
private theorem r35293 : OptReplay.Span certDb 35293 35294 :=
  OptReplay.advanceRup certDb 35293 [(19345,181), (35259,205), (35292,173), (7396,212), (927,197), (5829,237), (8901,512)] (by decide +kernel)
private theorem r35294 : OptReplay.Span certDb 35294 35295 :=
  OptReplay.advanceRup certDb 35294 [(976,159), (949,215), (1237,156), (1252,212), (5962,512)] (by decide +kernel)
private theorem r35295 : OptReplay.Span certDb 35295 35296 :=
  OptReplay.advanceRup certDb 35295 [(1255,220), (34909,71), (35293,512)] (by decide +kernel)
private theorem r35296 : OptReplay.Span certDb 35296 35297 :=
  OptReplay.advanceRup certDb 35296 [(35290,127), (35285,78), (35289,6), (32498,62), (893,231), (1258,228), (35288,31), (35242,223), (1255,220), (1016,175), (999,191), (823,247), (19345,181), (35294,207), (35295,110), (1109,47), (1079,23), (6483,55), (6734,39), (34350,151), (1243,172), (1234,148), (17552,213), (8886,156), (34337,214), (34342,512)] (by decide +kernel)
private theorem r35297 : OptReplay.Span certDb 35297 35298 :=
  OptReplay.advanceRup certDb 35297 [(35242,223), (1255,220), (1016,175), (893,231), (999,191), (33629,238), (934,189), (788,253), (5832,237), (5348,255), (16477,512)] (by decide +kernel)
private theorem r35298 : OptReplay.Span certDb 35298 35299 :=
  OptReplay.advanceRup certDb 35298 [(35288,31), (35242,223), (1255,220), (35285,78), (1016,175), (893,231), (999,191), (1258,228), (35289,6), (35290,127), (35296,86), (34439,71), (1087,23), (1086,55), (26561,47), (6478,111), (1243,172), (35254,207), (35297,157), (1237,158), (1017,151), (5395,255), (1234,148), (8886,180), (17540,236), (5879,512)] (by decide +kernel)
private theorem r35299 : OptReplay.Span certDb 35299 35300 :=
  OptReplay.advanceRup certDb 35299 [(35285,78), (35242,223), (1016,175), (893,231), (999,191), (823,247), (1255,220), (35288,31), (35298,102), (6507,23), (1046,127), (6506,47), (1128,71), (1129,55), (1106,111), (6502,87), (1243,172), (35254,207), (17538,237), (1261,238), (8901,196), (5825,151), (34211,149), (1234,512)] (by decide +kernel)
private theorem r35300 : OptReplay.Span certDb 35300 35301 :=
  OptReplay.advanceRup certDb 35300 [(893,231), (35285,78), (35299,94), (6497,103), (1258,228), (1016,175), (6521,47), (1243,172), (6473,111), (1147,71), (1047,127), (1148,31), (34619,87), (35254,207), (35291,512)] (by decide +kernel)
private theorem r35301 : OptReplay.Span certDb 35301 35302 :=
  OptReplay.advanceRup certDb 35301 [(35259,205), (33704,213), (32943,149), (1252,214), (1234,150), (954,512)] (by decide +kernel)
private theorem r35302 : OptReplay.Span certDb 35302 35303 :=
  OptReplay.advanceRup certDb 35302 [(35285,78), (1016,175), (893,231), (35299,94), (6522,23), (34619,87), (1148,31), (6521,47), (6497,103), (1147,71), (6473,111), (1243,172), (1258,228), (35300,221), (35301,206), (976,159), (5817,239), (1237,156), (1261,236), (5844,512)] (by decide +kernel)
private theorem r35303 : OptReplay.Span certDb 35303 35304 :=
  OptReplay.advanceRup certDb 35303 [(823,247), (35302,119), (1264,244), (976,159), (5817,239), (1237,156), (1261,236), (5652,512)] (by decide +kernel)
private theorem r35304 : OptReplay.Span certDb 35304 35305 :=
  OptReplay.advanceRup certDb 35304 [(35285,78), (35242,223), (1255,94), (32530,15), (1147,71), (1148,31), (823,247), (35302,119), (1264,244), (893,231), (999,191), (7281,22), (6986,63), (1246,188), (35303,207), (35267,205), (33812,237), (8901,196), (5686,213), (5666,229), (33782,126), (1258,102), (6261,39), (32527,512)] (by decide +kernel)
private theorem r35305 : OptReplay.Span certDb 35305 35306 :=
  OptReplay.advanceRup certDb 35305 [(35302,119), (35285,78), (35242,223), (1255,94), (35304,110), (1109,47), (1106,103), (6714,63), (31830,512)] (by decide +kernel)
private theorem r35306 : OptReplay.Span certDb 35306 35307 :=
  OptReplay.advanceRup certDb 35306 [(35302,119), (35285,78), (1109,47), (1106,103), (1050,63), (31830,512)] (by decide +kernel)
private theorem r35307 : OptReplay.Span certDb 35307 35308 :=
  OptReplay.advanceRup certDb 35307 [(5638,237), (5658,229), (931,197), (1258,102), (8901,70), (1128,512)] (by decide +kernel)
private theorem r35308 : OptReplay.Span certDb 35308 35309 :=
  OptReplay.advanceRup certDb 35308 [(823,247), (35302,119), (1264,244), (35285,78), (35242,223), (893,231), (999,191), (35305,220), (832,213), (779,253), (1252,214), (8904,126), (954,151), (949,207), (35306,111), (35307,189), (1246,62), (28826,103), (23623,7), (24962,55), (1258,228), (20453,31), (34206,149), (33109,512)] (by decide +kernel)
private theorem r35309 : OptReplay.Span certDb 35309 35310 :=
  OptReplay.advanceRup certDb 35309 [(823,247), (999,191), (1016,175), (35242,223), (35285,78), (35302,119), (1264,244), (35308,86), (1169,47), (1145,95), (1168,55), (35237,31), (34844,39), (1243,172), (1255,220), (33256,62), (5679,189), (5639,237), (779,253), (6724,111), (6297,127), (1261,238), (16477,254), (5348,512)] (by decide +kernel)
private theorem r35310 : OptReplay.Span certDb 35310 35311 :=
  OptReplay.advanceRup certDb 35310 [(29589,238), (5639,173), (828,149), (1243,174), (1234,150), (21804,222), (5806,512)] (by decide +kernel)
private theorem r35311 : OptReplay.Span certDb 35311 35312 :=
  OptReplay.advanceRup certDb 35311 [(922,191), (1261,238), (5340,255), (5806,151), (5804,175), (1234,148), (1243,172), (5410,253), (34086,512)] (by decide +kernel)
private theorem r35312 : OptReplay.Span certDb 35312 35313 :=
  OptReplay.advanceRup certDb 35312 [(427,299), (34781,283), (23631,363), (7305,42), (7291,26), (7339,106), (7057,51), (18505,99), (6803,35), (21514,115), (7297,512)] (by decide +kernel)
private theorem r35313 : OptReplay.Span certDb 35313 35314 :=
  OptReplay.advanceRup certDb 35313 [(1066,123), (18505,99), (34971,512)] (by decide +kernel)
private theorem r35314 : OptReplay.Span certDb 35314 35315 :=
  OptReplay.advanceRup certDb 35314 [(3611,291), (3612,275), (7296,34), (7286,18), (6805,512)] (by decide +kernel)
private theorem r35315 : OptReplay.Span certDb 35315 35316 :=
  OptReplay.advanceRup certDb 35315 [(417,363), (7339,106), (35314,283), (7291,26), (6806,19), (6800,67), (7286,274), (7319,322), (3597,512)] (by decide +kernel)
private theorem r35316 : OptReplay.Span certDb 35316 35317 :=
  OptReplay.advanceRup certDb 35316 [(1163,59), (25633,115), (28466,99), (24435,512)] (by decide +kernel)
private theorem r35317 : OptReplay.Span certDb 35317 35318 :=
  OptReplay.advanceRup certDb 35317 [(23671,371), (5035,339), (7512,512)] (by decide +kernel)
private theorem r35318 : OptReplay.Span certDb 35318 35319 :=
  OptReplay.advanceRup certDb 35318 [(652,339), (4067,371), (7512,512)] (by decide +kernel)
private theorem r35319 : OptReplay.Span certDb 35319 35320 :=
  OptReplay.advanceRup certDb 35319 [(34709,343), (7497,302), (7515,374), (33555,311), (3848,279), (7475,512)] (by decide +kernel)
private theorem r35320 : OptReplay.Span certDb 35320 35321 :=
  OptReplay.advanceRup certDb 35320 [(34781,283), (23631,363), (690,323), (7291,26), (7339,106), (7319,66), (6800,512)] (by decide +kernel)
private theorem r35321 : OptReplay.Span certDb 35321 35322 :=
  OptReplay.advanceRup certDb 35321 [(7409,320), (14010,336), (4469,361), (23739,313), (14055,512)] (by decide +kernel)
private theorem r35322 : OptReplay.Span certDb 35322 35323 :=
  OptReplay.advanceRup certDb 35322 [(7296,290), (723,299), (17188,259), (13942,512)] (by decide +kernel)
private theorem r35323 : OptReplay.Span certDb 35323 35324 :=
  OptReplay.advanceRup certDb 35323 [(33933,427), (21534,482), (1242,428), (102,499), (1959,501), (1263,512)] (by decide +kernel)
private theorem r35324 : OptReplay.Span certDb 35324 35325 :=
  OptReplay.advanceRup certDb 35324 [(27317,451), (21380,394), (1242,428), (32586,411), (3163,413), (1236,512)] (by decide +kernel)
private theorem r35325 : OptReplay.Span certDb 35325 35326 :=
  OptReplay.advanceRup certDb 35325 [(20047,74), (6414,512)] (by decide +kernel)
private theorem r35326 : OptReplay.Span certDb 35326 35327 :=
  OptReplay.advanceRup certDb 35326 [(26583,99), (7307,106), (21534,482), (102,499), (1263,500), (21535,443), (1245,444), (33933,427), (35323,397), (20088,402), (31578,490), (2350,512)] (by decide +kernel)
private theorem r35327 : OptReplay.Span certDb 35327 35328 :=
  OptReplay.advanceRup certDb 35327 [(21380,394), (1242,428), (35324,397), (32586,411), (25396,493), (1236,412), (326,405), (7542,500), (1233,402), (111,499), (158,491), (31578,512)] (by decide +kernel)
private theorem r35328 : OptReplay.Span certDb 35328 35329 :=
  OptReplay.advanceRup certDb 35328 [(28597,507), (27328,493), (21,509), (25337,413), (1236,410), (27944,459), (32153,428), (1248,460), (260,512)] (by decide +kernel)
private theorem r35329 : OptReplay.Span certDb 35329 35330 :=
  OptReplay.advanceRup certDb 35329 [(28486,451), (35327,426), (27415,467), (1251,468), (21381,402), (35328,501), (1263,498), (25628,459), (2013,411), (1248,460), (1236,412), (260,429), (23507,389), (24112,512)] (by decide +kernel)
private theorem r35330 : OptReplay.Span certDb 35330 35331 :=
  OptReplay.advanceRup certDb 35330 [(2047,459), (1248,460), (260,429), (23507,389), (7532,396), (18155,508), (1461,512)] (by decide +kernel)
private theorem r35331 : OptReplay.Span certDb 35331 35332 :=
  OptReplay.advanceRup certDb 35331 [(1251,468), (35330,403), (1233,404), (21381,450), (25436,461), (34948,459), (1248,512)] (by decide +kernel)
private theorem r35332 : OptReplay.Span certDb 35332 35333 :=
  OptReplay.advanceRup certDb 35332 [(28597,507), (21531,421), (35329,483), (1257,484), (21382,410), (21384,498), (27421,467), (1251,468), (35331,500), (1904,429), (26226,512)] (by decide +kernel)
private theorem r35333 : OptReplay.Span certDb 35333 35334 :=
  OptReplay.advanceRup certDb 35333 [(28597,507), (7306,50), (21382,410), (21384,498), (27421,467), (25127,395), (1251,468), (21380,426), (31259,58), (1163,35), (6921,99), (25450,404), (1239,420), (21325,459), (1257,484), (1458,509), (22429,476), (24343,461), (1248,512)] (by decide +kernel)
private theorem r35334 : OptReplay.Span certDb 35334 35335 :=
  OptReplay.advanceRup certDb 35334 [(28486,451), (7329,90), (20086,58), (32586,395), (1163,35), (6921,99), (7051,11), (25448,501), (28547,499), (1263,512)] (by decide +kernel)
private theorem r35335 : OptReplay.Span certDb 35335 35336 :=
  OptReplay.advanceRup certDb 35335 [(7270,2), (21564,11), (1163,35), (25448,512)] (by decide +kernel)
private theorem r35336 : OptReplay.Span certDb 35336 35337 :=
  OptReplay.advanceRup certDb 35336 [(1263,500), (1251,468), (7571,474), (25271,389), (21,509), (27224,477), (28644,429), (17174,460), (26531,512)] (by decide +kernel)
private theorem r35337 : OptReplay.Span certDb 35337 35338 :=
  OptReplay.advanceRup certDb 35337 [(28038,509), (26221,512)] (by decide +kernel)
private theorem r35338 : OptReplay.Span certDb 35338 35339 :=
  OptReplay.advanceRup certDb 35338 [(1263,500), (7306,50), (7329,90), (7270,2), (21564,11), (7279,106), (35335,59), (1245,442), (35336,466), (27415,427), (1242,428), (28644,469), (35337,461), (1248,458), (25438,405), (2608,403), (1233,512)] (by decide +kernel)
private theorem r35339 : OptReplay.Span certDb 35339 35340 :=
  OptReplay.advanceRup certDb 35339 [(6921,59), (26583,35), (21532,512)] (by decide +kernel)
private theorem r35340 : OptReplay.Span certDb 35340 35341 :=
  OptReplay.advanceRup certDb 35340 [(28597,507), (7306,50), (7329,90), (35333,482), (35334,411), (1236,412), (35339,99), (35338,498), (23351,402), (99,491), (25628,459), (24885,443), (34512,467), (1248,460), (1245,58), (1251,468), (290,397), (181,485), (25437,501), (288,437), (1163,35), (25450,404), (7554,420), (28594,492), (23697,512)] (by decide +kernel)
private theorem r35341 : OptReplay.Span certDb 35341 35342 :=
  OptReplay.advanceRup certDb 35341 [(21531,421), (7306,50), (7329,90), (1163,35), (35335,501), (25450,404), (1239,418), (324,437), (102,483), (7554,484), (18261,512)] (by decide +kernel)
private theorem r35342 : OptReplay.Span certDb 35342 35343 :=
  OptReplay.advanceRup certDb 35342 [(21534,482), (102,512)] (by decide +kernel)
private theorem r35343 : OptReplay.Span certDb 35343 35344 :=
  OptReplay.advanceRup certDb 35343 [(7306,50), (21531,421), (35341,59), (35342,419), (35332,35), (1239,512)] (by decide +kernel)
private theorem r35344 : OptReplay.Span certDb 35344 35345 :=
  OptReplay.advanceRup certDb 35344 [(7306,50), (6921,59), (23247,106), (6923,11), (26583,35), (1239,420), (325,429), (18268,485), (22664,501), (1242,426), (19952,397), (27415,467), (17168,459), (1251,468), (19509,492), (1248,460), (23693,512)] (by decide +kernel)
private theorem r35345 : OptReplay.Span certDb 35345 35346 :=
  OptReplay.advanceRup certDb 35345 [(102,483), (25127,395), (325,429), (22664,501), (1242,426), (34965,459), (28426,491), (34372,512)] (by decide +kernel)
private theorem r35346 : OptReplay.Span certDb 35346 35347 :=
  OptReplay.advanceRup certDb 35346 [(102,483), (34957,451), (34965,459), (7554,436), (7567,490), (324,405), (100,403), (1233,512)] (by decide +kernel)
private theorem r35347 : OptReplay.Span certDb 35347 35348 :=
  OptReplay.advanceRup certDb 35347 [(7306,50), (7329,90), (35343,98), (6921,59), (35344,418), (102,483), (25311,443), (18265,485), (35345,421), (35346,500), (21284,509), (31996,428), (1958,405), (1233,402), (100,491), (32032,468), (17852,512)] (by decide +kernel)
private theorem r35348 : OptReplay.Span certDb 35348 35349 :=
  OptReplay.advanceRup certDb 35348 [(33436,106), (7306,50), (6781,99), (102,483), (33933,427), (1257,484), (1242,428), (25087,459), (2575,389), (2568,453), (32,509), (1904,501), (1248,460), (32003,476), (20104,512)] (by decide +kernel)
private theorem r35349 : OptReplay.Span certDb 35349 35350 :=
  OptReplay.advanceRup certDb 35349 [(1242,426), (27415,467), (28387,475), (16485,512)] (by decide +kernel)
private theorem r35350 : OptReplay.Span certDb 35350 35351 :=
  OptReplay.advanceRup certDb 35350 [(1496,405), (23601,512)] (by decide +kernel)
private theorem r35351 : OptReplay.Span certDb 35351 35352 :=
  OptReplay.advanceRup certDb 35351 [(7306,50), (7329,90), (35347,18), (26507,59), (33436,106), (6805,35), (6781,99), (35073,2), (35348,419), (28597,507), (1239,420), (25132,477), (325,429), (1242,426), (27415,467), (1251,468), (35350,509), (35349,500), (1961,405), (89,485), (34853,460), (33428,512)] (by decide +kernel)
private theorem r35352 : OptReplay.Span certDb 35352 35353 :=
  OptReplay.advanceRup certDb 35352 [(325,429), (18268,485), (1242,426), (1257,482), (27415,467), (99,491), (2008,443), (1251,468), (8888,508), (35350,512)] (by decide +kernel)
private theorem r35353 : OptReplay.Span certDb 35353 35354 :=
  OptReplay.advanceRup certDb 35353 [(102,483), (25127,395), (2044,459), (28426,491), (34372,512)] (by decide +kernel)
private theorem r35354 : OptReplay.Span certDb 35354 35355 :=
  OptReplay.advanceRup certDb 35354 [(33758,204), (33766,512)] (by decide +kernel)
private theorem r35355 : OptReplay.Span certDb 35355 35356 :=
  OptReplay.advanceRup certDb 35355 [(918,207), (34924,512)] (by decide +kernel)
private theorem r35356 : OptReplay.Span certDb 35356 35357 :=
  OptReplay.advanceRup certDb 35356 [(17269,228), (17258,512)] (by decide +kernel)
private theorem r35357 : OptReplay.Span certDb 35357 35358 :=
  OptReplay.advanceRup certDb 35357 [(17277,172), (35356,512)] (by decide +kernel)
private theorem r35358 : OptReplay.Span certDb 35358 35359 :=
  OptReplay.advanceRup certDb 35358 [(934,189), (1246,62), (929,205), (788,253), (6070,181), (35018,133), (6057,213), (8894,54), (8877,126), (1252,86), (6303,512)] (by decide +kernel)
private theorem r35359 : OptReplay.Span certDb 35359 35360 :=
  OptReplay.advanceRup certDb 35359 [(1237,156), (1255,220), (24374,7), (7282,14), (788,253), (934,189), (1246,62), (35358,173), (1243,46), (7397,236), (6565,119), (5640,245), (1264,512)] (by decide +kernel)
private theorem r35360 : OptReplay.Span certDb 35360 35361 :=
  OptReplay.advanceRup certDb 35360 [(1152,39), (1237,156), (35058,133), (35024,127), (23559,119), (32946,46), (7004,7), (6970,87), (1200,55), (7003,15), (8877,230), (7273,102), (23547,111), (817,247), (23606,175), (33742,239), (5939,215), (1264,244), (33781,204), (33832,512)] (by decide +kernel)
private theorem r35361 : OptReplay.Span certDb 35361 35362 :=
  OptReplay.advanceRup certDb 35361 [(817,247), (23606,175), (5939,215), (1264,244), (1243,46), (780,213), (6970,87), (1252,512)] (by decide +kernel)
private theorem r35362 : OptReplay.Span certDb 35362 35363 :=
  OptReplay.advanceRup certDb 35362 [(1152,39), (26696,71), (35024,127), (23559,119), (6970,87), (7003,15), (1252,212), (780,245), (5456,205), (5464,181), (1264,246), (33194,239), (33831,512)] (by decide +kernel)
private theorem r35363 : OptReplay.Span certDb 35363 35364 :=
  OptReplay.advanceRup certDb 35363 [(1152,39), (26696,71), (35024,127), (23559,119), (7308,86), (33811,22), (6971,512)] (by decide +kernel)
private theorem r35364 : OptReplay.Span certDb 35364 35365 :=
  OptReplay.advanceRup certDb 35364 [(35309,183), (1237,156), (23559,119), (35360,252), (784,229), (35361,231), (1258,102), (6862,55), (6690,111), (6863,7), (35363,46), (35362,214), (6101,191), (5611,247), (7375,150), (1264,244), (5809,239), (777,237), (1261,512)] (by decide +kernel)
private theorem r35365 : OptReplay.Span certDb 35365 35366 :=
  OptReplay.advanceRup certDb 35365 [(5426,181), (5422,205), (8894,512)] (by decide +kernel)
private theorem r35366 : OptReplay.Span certDb 35366 35367 :=
  OptReplay.advanceRup certDb 35366 [(1237,156), (792,189), (1246,190), (7288,22), (35365,237), (1261,110), (6712,87), (6717,71), (26750,15), (1051,127), (33089,247), (33284,512)] (by decide +kernel)
private theorem r35367 : OptReplay.Span certDb 35367 35368 :=
  OptReplay.advanceRup certDb 35367 [(1243,46), (34845,39), (1237,156), (792,189), (1246,190), (784,229), (35366,54), (6864,15), (6852,87), (6260,127), (6859,71), (28592,111), (32953,149), (1252,212), (1261,236), (780,245), (5456,205), (5464,181), (5459,197), (34114,141), (35040,512)] (by decide +kernel)
private theorem r35368 : OptReplay.Span certDb 35368 35369 :=
  OptReplay.advanceRup certDb 35368 [(6705,111), (6902,55), (1261,236), (35365,512)] (by decide +kernel)
private theorem r35369 : OptReplay.Span certDb 35369 35370 :=
  OptReplay.advanceRup certDb 35369 [(1237,156), (792,189), (784,229), (1246,190), (1002,175), (5816,239), (6101,215), (5948,231), (1243,46), (1258,102), (35368,7), (35367,118), (6476,111), (6529,55), (1261,236), (35365,512)] (by decide +kernel)
private theorem r35370 : OptReplay.Span certDb 35370 35371 :=
  OptReplay.advanceRup certDb 35370 [(35051,204), (5863,512)] (by decide +kernel)
private theorem r35371 : OptReplay.Span certDb 35371 35372 :=
  OptReplay.advanceRup certDb 35371 [(5536,249), (21599,185), (5894,233), (8654,169), (7393,512)] (by decide +kernel)
private theorem r35372 : OptReplay.Span certDb 35372 35373 :=
  OptReplay.advanceRup certDb 35372 [(32646,290), (3501,512)] (by decide +kernel)
private theorem r35373 : OptReplay.Span certDb 35373 35374 :=
  OptReplay.advanceRup certDb 35373 [(281,385), (279,433), (21378,258), (21379,306), (35372,512)] (by decide +kernel)
private theorem r35374 : OptReplay.Span certDb 35374 35375 :=
  OptReplay.advanceRup certDb 35374 [(357,385), (345,433), (21378,258), (21379,306), (35372,512)] (by decide +kernel)
private theorem r35375 : OptReplay.Span certDb 35375 35376 :=
  OptReplay.advanceRup certDb 35375 [(7380,416), (345,433), (1691,481), (14037,512)] (by decide +kernel)
private theorem r35376 : OptReplay.Span certDb 35376 35377 :=
  OptReplay.advanceRup certDb 35376 [(28004,509), (352,389), (34779,413), (2570,485), (7534,512)] (by decide +kernel)
private theorem r35377 : OptReplay.Span certDb 35377 35378 :=
  OptReplay.advanceRup certDb 35377 [(7380,416), (14037,432), (345,512)] (by decide +kernel)
private theorem r35378 : OptReplay.Span certDb 35378 35379 :=
  OptReplay.advanceRup certDb 35378 [(34951,310), (32478,512)] (by decide +kernel)
private theorem r35379 : OptReplay.Span certDb 35379 35380 :=
  OptReplay.advanceRup certDb 35379 [(7377,280), (5069,265), (4900,345), (14028,512)] (by decide +kernel)
private theorem r35380 : OptReplay.Span certDb 35380 35381 :=
  OptReplay.advanceRup certDb 35380 [(1041,153), (1044,137), (7362,216), (21816,241), (1029,161), (5924,233), (8654,225), (21809,512)] (by decide +kernel)
private theorem r35381 : OptReplay.Span certDb 35381 35382 :=
  OptReplay.advanceRup certDb 35381 [(1636,417), (1638,393), (67,441), (7380,420), (24310,433), (7359,396), (2327,437), (7400,512)] (by decide +kernel)
private theorem r35382 : OptReplay.Span certDb 35382 35383 :=
  OptReplay.advanceRup certDb 35382 [(24340,444), (2320,512)] (by decide +kernel)
private theorem r35383 : OptReplay.Span certDb 35383 35384 :=
  OptReplay.advanceRup certDb 35383 [(31448,453), (20064,512)] (by decide +kernel)
private theorem r35384 : OptReplay.Span certDb 35384 35385 :=
  OptReplay.advanceRup certDb 35384 [(25396,445), (260,469), (18629,389), (31435,421), (25653,477), (7572,512)] (by decide +kernel)
private theorem r35385 : OptReplay.Span certDb 35385 35386 :=
  OptReplay.advanceRup certDb 35385 [(34292,477), (34295,512)] (by decide +kernel)
private theorem r35386 : OptReplay.Span certDb 35386 35387 :=
  OptReplay.advanceRup certDb 35386 [(5690,189), (829,237), (7397,512)] (by decide +kernel)
private theorem r35387 : OptReplay.Span certDb 35387 35388 :=
  OptReplay.advanceRup certDb 35387 [(35386,245), (936,221), (7397,236), (32959,228), (5848,512)] (by decide +kernel)
private theorem r35388 : OptReplay.Span certDb 35388 35389 :=
  OptReplay.advanceRup certDb 35388 [(1636,497), (1704,473), (14075,512)] (by decide +kernel)
private theorem r35389 : OptReplay.Span certDb 35389 35390 :=
  OptReplay.advanceRup certDb 35389 [(971,169), (6136,185), (5909,233), (7393,512)] (by decide +kernel)
private theorem r35390 : OptReplay.Span certDb 35390 35391 :=
  OptReplay.advanceRup certDb 35390 [(5542,185), (804,217), (7383,512)] (by decide +kernel)
private theorem r35391 : OptReplay.Span certDb 35391 35392 :=
  OptReplay.advanceRup certDb 35391 [(35172,361), (574,321), (14073,512)] (by decide +kernel)
private theorem r35392 : OptReplay.Span certDb 35392 35393 :=
  OptReplay.advanceRup certDb 35392 [(6101,215), (922,223), (825,247), (5387,255), (7425,512)] (by decide +kernel)
private theorem r35393 : OptReplay.Span certDb 35393 35394 :=
  OptReplay.advanceRup certDb 35393 [(5690,213), (5669,229), (1252,86), (1258,102), (6689,512)] (by decide +kernel)
private theorem r35394 : OptReplay.Span certDb 35394 35395 :=
  OptReplay.advanceRup certDb 35394 [(934,221), (792,253), (1255,94), (35393,245), (7424,212), (1264,118), (6127,173), (6476,47), (1243,512)] (by decide +kernel)
private theorem r35395 : OptReplay.Span certDb 35395 35396 :=
  OptReplay.advanceRup certDb 35395 [(6476,47), (35111,103), (1243,172), (1258,228), (5975,512)] (by decide +kernel)
private theorem r35396 : OptReplay.Span certDb 35396 35397 :=
  OptReplay.advanceRup certDb 35396 [(5816,239), (1261,110), (6160,159), (5948,231), (6101,215), (1002,175), (922,223), (21802,149), (7365,140), (936,221), (1255,94), (35395,119), (1264,246), (5330,255), (5632,151), (1234,22), (6723,31), (1114,63), (6716,79), (35088,87), (6238,127), (16486,252), (789,173), (35369,512)] (by decide +kernel)
private theorem r35397 : OptReplay.Span certDb 35397 35398 :=
  OptReplay.advanceRup certDb 35397 [(1255,94), (7424,252), (6689,103), (784,229), (1258,512)] (by decide +kernel)
private theorem r35398 : OptReplay.Span certDb 35398 35399 :=
  OptReplay.advanceRup certDb 35398 [(26750,15), (34619,119), (1264,246), (8883,150), (5632,512)] (by decide +kernel)
private theorem r35399 : OptReplay.Span certDb 35399 35400 :=
  OptReplay.advanceRup certDb 35399 [(8883,14), (17282,7), (34722,127), (8877,512)] (by decide +kernel)
private theorem r35400 : OptReplay.Span certDb 35400 35401 :=
  OptReplay.advanceRup certDb 35400 [(1045,127), (6482,7), (8877,512)] (by decide +kernel)
private theorem r35401 : OptReplay.Span certDb 35401 35402 :=
  OptReplay.advanceRup certDb 35401 [(5816,239), (1261,110), (6160,159), (5948,231), (6101,215), (922,223), (35396,213), (1252,86), (35397,220), (788,253), (936,141), (7397,172), (35016,133), (35400,119), (1264,246), (35399,150), (5632,512)] (by decide +kernel)
private theorem r35402 : OptReplay.Span certDb 35402 35403 :=
  OptReplay.advanceRup certDb 35402 [(929,205), (832,213), (5659,229), (1252,86), (1258,102), (1106,79), (35251,512)] (by decide +kernel)
private theorem r35403 : OptReplay.Span certDb 35403 35404 :=
  OptReplay.advanceRup certDb 35403 [(828,237), (838,181), (5698,157), (5696,173), (5665,229), (5675,221), (1243,174), (1255,222), (858,239), (918,159), (33178,102), (1261,110), (1237,30), (35109,512)] (by decide +kernel)
private theorem r35404 : OptReplay.Span certDb 35404 35405 :=
  OptReplay.advanceRup certDb 35404 [(7374,188), (1237,158), (918,223), (33090,191), (1255,220), (33923,512)] (by decide +kernel)
private theorem r35405 : OptReplay.Span certDb 35405 35406 :=
  OptReplay.advanceRup certDb 35405 [(5400,253), (5697,165), (929,221), (1240,166), (1255,222), (32946,172), (5932,231), (922,191), (6049,159), (35018,133), (8877,512)] (by decide +kernel)
private theorem r35406 : OptReplay.Span certDb 35406 35407 :=
  OptReplay.advanceRup certDb 35406 [(20463,7), (35403,149), (35109,31), (35110,39), (6696,23), (26616,127), (33802,239), (1234,150), (35405,157), (1237,158), (35404,180), (918,223), (33090,191), (33324,512)] (by decide +kernel)
private theorem r35407 : OptReplay.Span certDb 35407 35408 :=
  OptReplay.advanceRup certDb 35407 [(858,175), (33763,151), (1243,172), (1234,22), (5674,221), (959,213), (5695,165), (1255,222), (915,215), (5799,167), (1252,86), (1240,38), (6875,512)] (by decide +kernel)
private theorem r35408 : OptReplay.Span certDb 35408 35409 :=
  OptReplay.advanceRup certDb 35408 [(777,253), (869,173), (5636,221), (5646,165), (5641,213), (1243,174), (1255,222), (6037,191), (950,215), (6041,167), (8889,126), (1252,86), (1240,38), (6266,512)] (by decide +kernel)
private theorem r35409 : OptReplay.Span certDb 35409 35410 :=
  OptReplay.advanceRup certDb 35409 [(35403,149), (35407,239), (35408,237), (1261,110), (1106,79), (35406,87), (7308,512)] (by decide +kernel)
private theorem r35410 : OptReplay.Span certDb 35410 35411 :=
  OptReplay.advanceRup certDb 35410 [(1086,119), (23600,63), (1168,79), (27462,23), (34737,15), (20160,38), (6241,127), (6727,71), (34627,7), (33372,512)] (by decide +kernel)
private theorem r35411 : OptReplay.Span certDb 35411 35412 :=
  OptReplay.advanceRup certDb 35411 [(438,345), (3667,305), (27420,321), (27887,264), (3710,289), (7480,512)] (by decide +kernel)
private theorem r35412 : OptReplay.Span certDb 35412 35413 :=
  OptReplay.advanceRup certDb 35412 [(35309,183), (7398,174), (7414,230), (5958,512)] (by decide +kernel)
private theorem r35413 : OptReplay.Span certDb 35413 35414 :=
  OptReplay.advanceRup certDb 35413 [(1114,23), (1234,148), (6724,79), (6480,119), (6710,95), (6730,55), (1249,204), (1255,220), (929,157), (6064,181), (930,141), (5675,245), (8886,30), (8883,14), (6754,512)] (by decide +kernel)
private theorem r35414 : OptReplay.Span certDb 35414 35415 :=
  OptReplay.advanceRup certDb 35414 [(28772,71), (1114,23), (1234,148), (35413,87), (1252,212), (7272,6), (6753,39), (6756,15), (1240,164), (23547,103), (5976,229), (1258,512)] (by decide +kernel)
private theorem r35415 : OptReplay.Span certDb 35415 35416 :=
  OptReplay.advanceRup certDb 35415 [(6053,221), (6119,205), (6129,165), (1255,94), (1249,78), (1240,38), (6715,512)] (by decide +kernel)
private theorem r35416 : OptReplay.Span certDb 35416 35417 :=
  OptReplay.advanceRup certDb 35416 [(35110,103), (34823,31), (20440,71), (6722,95), (6759,55), (1258,228), (1255,220), (5960,181), (33404,157), (8886,512)] (by decide +kernel)
private theorem r35417 : OptReplay.Span certDb 35417 35418 :=
  OptReplay.advanceRup certDb 35417 [(933,221), (6117,205), (1255,94), (1249,78), (6716,512)] (by decide +kernel)
private theorem r35418 : OptReplay.Span certDb 35418 35419 :=
  OptReplay.advanceRup certDb 35418 [(1246,188), (35415,149), (1234,22), (35417,165), (35088,87), (1240,38), (35416,512)] (by decide +kernel)
private theorem r35419 : OptReplay.Span certDb 35419 35420 :=
  OptReplay.advanceRup certDb 35419 [(1007,181), (35110,103), (1258,228), (5670,245), (5980,205), (5443,253), (1249,78), (7396,172), (7424,220), (6478,119), (7070,15), (32829,512)] (by decide +kernel)
private theorem r35420 : OptReplay.Span certDb 35420 35421 :=
  OptReplay.advanceRup certDb 35420 [(35414,63), (1246,188), (35418,213), (1252,86), (35088,23), (1234,148), (35419,39), (32738,119), (22803,47), (1240,164), (34311,15), (7271,6), (5990,229), (20463,103), (1258,512)] (by decide +kernel)
private theorem r35421 : OptReplay.Span certDb 35421 35422 :=
  OptReplay.advanceRup certDb 35421 [(1246,188), (35088,23), (874,149), (1234,512)] (by decide +kernel)
private theorem r35422 : OptReplay.Span certDb 35422 35423 :=
  OptReplay.advanceRup certDb 35422 [(27462,55), (1170,71), (7087,39), (6971,95), (7086,47), (6305,127), (7069,79), (24637,31), (1240,164), (35356,173), (17276,512)] (by decide +kernel)
private theorem r35423 : OptReplay.Span certDb 35423 35424 :=
  OptReplay.advanceRup certDb 35423 [(5862,205), (5851,221), (5836,229), (1249,78), (1255,94), (1258,102), (6856,512)] (by decide +kernel)
private theorem r35424 : OptReplay.Span certDb 35424 35425 :=
  OptReplay.advanceRup certDb 35424 [(6986,95), (6879,103), (1255,220), (1258,228), (5829,512)] (by decide +kernel)
private theorem r35425 : OptReplay.Span certDb 35425 35426 :=
  OptReplay.advanceRup certDb 35425 [(1261,236), (35423,149), (1234,22), (35422,87), (35424,79), (1249,204), (870,141), (866,229), (5641,245), (926,221), (1258,102), (1255,94), (6499,119), (31853,15), (8883,512)] (by decide +kernel)
private theorem r35426 : OptReplay.Span certDb 35426 35427 :=
  OptReplay.advanceRup certDb 35426 [(874,149), (5849,221), (5866,181), (5861,205), (5643,245), (1234,22), (1255,94), (1249,78), (1148,31), (32530,15), (6522,119), (6988,55), (8886,156), (8883,140), (19228,229), (8612,165), (7386,512)] (by decide +kernel)
private theorem r35427 : OptReplay.Span certDb 35427 35428 :=
  OptReplay.advanceRup certDb 35427 [(35426,189), (1246,62), (35414,111), (35425,512)] (by decide +kernel)
private theorem r35428 : OptReplay.Span certDb 35428 35429 :=
  OptReplay.advanceRup certDb 35428 [(1249,204), (32167,7), (866,229), (5854,221), (1258,102), (1255,94), (6854,31), (6852,55), (6499,119), (34982,71), (6853,39), (1053,127), (6970,47), (33811,512)] (by decide +kernel)
private theorem r35429 : OptReplay.Span certDb 35429 35430 :=
  OptReplay.advanceRup certDb 35429 [(35420,111), (1261,236), (35427,213), (1252,86), (35421,62), (35422,23), (1234,148), (35428,78), (7067,39), (1145,95), (1240,164), (1255,220), (5859,512)] (by decide +kernel)
private theorem r35430 : OptReplay.Span certDb 35430 35431 :=
  OptReplay.advanceRup certDb 35430 [(26664,345), (23595,512)] (by decide +kernel)
private theorem r35431 : OptReplay.Span certDb 35431 35432 :=
  OptReplay.advanceRup certDb 35431 [(5378,255), (6109,175), (987,191), (7399,512)] (by decide +kernel)
private theorem r35432 : OptReplay.Span certDb 35432 35433 :=
  OptReplay.advanceRup certDb 35432 [(7399,254), (14008,134), (772,512)] (by decide +kernel)
private theorem r35433 : OptReplay.Span certDb 35433 35434 :=
  OptReplay.advanceRup certDb 35433 [(5619,247), (1022,143), (7367,512)] (by decide +kernel)
private theorem r35434 : OptReplay.Span certDb 35434 35435 :=
  OptReplay.advanceRup certDb 35434 [(35433,175), (14008,134), (35432,190), (1031,143), (5617,247), (7367,512)] (by decide +kernel)
private theorem r35435 : OptReplay.Span certDb 35435 35436 :=
  OptReplay.advanceRup certDb 35435 [(35434,150), (6114,191), (6115,175), (35432,512)] (by decide +kernel)
private theorem r35436 : OptReplay.Span certDb 35436 35437 :=
  OptReplay.advanceRup certDb 35436 [(34515,335), (554,263), (19460,318), (32381,286), (23773,512)] (by decide +kernel)
private theorem r35437 : OptReplay.Span certDb 35437 35438 :=
  OptReplay.advanceRup certDb 35437 [(383,263), (504,327), (27532,512)] (by decide +kernel)
private theorem r35438 : OptReplay.Span certDb 35438 35439 :=
  OptReplay.advanceRup certDb 35438 [(35433,150), (6115,512)] (by decide +kernel)
private theorem r35439 : OptReplay.Span certDb 35439 35440 :=
  OptReplay.advanceRup certDb 35439 [(555,287), (4186,319), (7475,512)] (by decide +kernel)
private theorem r35440 : OptReplay.Span certDb 35440 35441 :=
  OptReplay.advanceRup certDb 35440 [(1024,143), (989,151), (7367,246), (892,231), (8560,191), (8558,223), (8559,207), (35429,512)] (by decide +kernel)
private theorem r35441 : OptReplay.Span certDb 35441 35442 :=
  OptReplay.advanceRup certDb 35441 [(944,217), (1011,177), (994,193), (7427,222), (7401,182), (7409,198), (6042,512)] (by decide +kernel)
private theorem r35442 : OptReplay.Span certDb 35442 35443 :=
  OptReplay.advanceRup certDb 35442 [(828,245), (21801,157), (1264,118), (1237,30), (6543,512)] (by decide +kernel)
private theorem r35443 : OptReplay.Span certDb 35443 35444 :=
  OptReplay.advanceRup certDb 35443 [(35442,149), (1234,22), (7069,79), (7086,47), (1249,204), (1243,172), (869,512)] (by decide +kernel)
private theorem r35444 : OptReplay.Span certDb 35444 35445 :=
  OptReplay.advanceRup certDb 35444 [(27462,55), (1087,119), (1264,244), (827,229), (1258,102), (24483,79), (34253,39), (6876,31), (33276,512)] (by decide +kernel)
private theorem r35445 : OptReplay.Span certDb 35445 35446 :=
  OptReplay.advanceRup certDb 35445 [(920,223), (1261,236), (35443,63), (35444,23), (1234,148), (828,245), (874,189), (872,197), (1264,118), (8898,70), (34619,95), (6539,39), (19306,512)] (by decide +kernel)
private theorem r35446 : OptReplay.Span certDb 35446 35447 :=
  OptReplay.advanceRup certDb 35446 [(828,245), (874,189), (872,197), (1264,118), (8898,70), (6479,512)] (by decide +kernel)
private theorem r35447 : OptReplay.Span certDb 35447 35448 :=
  OptReplay.advanceRup certDb 35447 [(6712,95), (6242,127), (27462,55), (1170,71), (7300,38), (34727,512)] (by decide +kernel)
private theorem r35448 : OptReplay.Span certDb 35448 35449 :=
  OptReplay.advanceRup certDb 35448 [(35447,23), (1234,148), (35110,103), (35419,189), (1258,228), (8898,196), (993,133), (5667,245), (5440,253), (1264,118), (35400,512)] (by decide +kernel)
private theorem r35449 : OptReplay.Span certDb 35449 35450 :=
  OptReplay.advanceRup certDb 35449 [(32738,119), (22803,47), (1240,164), (1264,244), (1243,172), (5703,512)] (by decide +kernel)
private theorem r35450 : OptReplay.Span certDb 35450 35451 :=
  OptReplay.advanceRup certDb 35450 [(35447,23), (1234,148), (35449,38), (35110,103), (35448,70), (34439,30), (6539,119), (6743,55), (7209,15), (1151,95), (7142,79), (7080,47), (6321,127), (33728,512)] (by decide +kernel)
private theorem r35451 : OptReplay.Span certDb 35451 35452 :=
  OptReplay.advanceRup certDb 35451 [(35450,62), (6724,79), (6480,119), (6710,95), (1114,23), (1249,204), (1264,244), (1255,220), (1234,148), (5675,512)] (by decide +kernel)
private theorem r35452 : OptReplay.Span certDb 35452 35453 :=
  OptReplay.advanceRup certDb 35452 [(920,223), (1252,86), (35445,110), (35451,512)] (by decide +kernel)
private theorem r35453 : OptReplay.Span certDb 35453 35454 :=
  OptReplay.advanceRup certDb 35453 [(6724,79), (6710,95), (1249,204), (1255,220), (926,512)] (by decide +kernel)
private theorem r35454 : OptReplay.Span certDb 35454 35455 :=
  OptReplay.advanceRup certDb 35454 [(35453,63), (35447,23), (1234,148), (836,245), (960,197), (35415,189), (1264,118), (8898,70), (6479,512)] (by decide +kernel)
private theorem r35455 : OptReplay.Span certDb 35455 35456 :=
  OptReplay.advanceRup certDb 35455 [(35309,167), (836,245), (960,197), (35415,189), (1264,118), (8898,70), (20440,39), (6474,95), (30384,221), (1255,512)] (by decide +kernel)
private theorem r35456 : OptReplay.Span certDb 35456 35457 :=
  OptReplay.advanceRup certDb 35456 [(1079,119), (1264,244), (832,221), (1255,94), (6722,39), (6723,31), (6716,79), (1240,164), (1237,156), (1249,204), (5697,512)] (by decide +kernel)
private theorem r35457 : OptReplay.Span certDb 35457 35458 :=
  OptReplay.advanceRup certDb 35457 [(1000,159), (1001,151), (35309,167), (35454,87), (35456,23), (1234,148), (836,245), (35455,62), (1264,118), (28772,71), (35423,237), (6490,39), (6475,95), (21802,157), (32462,31), (1237,512)] (by decide +kernel)
private theorem r35458 : OptReplay.Span certDb 35458 35459 :=
  OptReplay.advanceRup certDb 35458 [(836,245), (960,197), (35423,63), (874,189), (5851,221), (5836,229), (1264,118), (8898,70), (1255,94), (1258,102), (6510,23), (35084,512)] (by decide +kernel)
private theorem r35459 : OptReplay.Span certDb 35459 35460 :=
  OptReplay.advanceRup certDb 35459 [(1089,55), (1087,87), (6528,63), (6522,79), (6524,71), (1249,204), (19272,197), (8898,188), (5861,512)] (by decide +kernel)
private theorem r35460 : OptReplay.Span certDb 35460 35461 :=
  OptReplay.advanceRup certDb 35460 [(35459,95), (1255,220), (926,205), (5829,229), (5850,173), (1249,78), (1258,102), (1243,46), (6506,512)] (by decide +kernel)
private theorem r35461 : OptReplay.Span certDb 35461 35462 :=
  OptReplay.advanceRup certDb 35461 [(832,221), (835,181), (780,253), (5641,205), (827,229), (5643,189), (5644,173), (1255,94), (1258,102), (1246,62), (35022,79), (6862,55), (33859,512)] (by decide +kernel)
private theorem r35462 : OptReplay.Span certDb 35462 35463 :=
  OptReplay.advanceRup certDb 35462 [(1089,55), (6528,63), (6522,79), (6532,31), (1246,188), (1237,156), (33087,512)] (by decide +kernel)
private theorem r35463 : OptReplay.Span certDb 35463 35464 :=
  OptReplay.advanceRup certDb 35463 [(917,223), (1087,87), (35462,95), (1255,220), (19053,229), (5849,189), (5850,173), (1258,102), (1246,62), (1243,46), (6512,512)] (by decide +kernel)
private theorem r35464 : OptReplay.Span certDb 35464 35465 :=
  OptReplay.advanceRup certDb 35464 [(917,223), (35461,245), (1264,118), (35463,23), (1234,148), (963,181), (874,189), (876,141), (5862,205), (5851,221), (5867,173), (5420,253), (1246,62), (35026,95), (1255,512)] (by decide +kernel)
private theorem r35465 : OptReplay.Span certDb 35465 35466 :=
  OptReplay.advanceRup certDb 35465 [(1261,110), (1079,23), (1234,148), (21802,157), (1237,30), (6485,79), (35276,512)] (by decide +kernel)
private theorem r35466 : OptReplay.Span certDb 35466 35467 :=
  OptReplay.advanceRup certDb 35466 [(917,223), (7399,254), (5323,247), (35464,237), (1261,110), (35465,119), (1264,244), (836,149), (832,221), (1234,22), (1255,94), (6712,87), (6723,31), (6716,79), (1237,156), (35269,512)] (by decide +kernel)
private theorem r35467 : OptReplay.Span certDb 35467 35468 :=
  OptReplay.advanceRup certDb 35467 [(1114,63), (35447,512)] (by decide +kernel)
private theorem r35468 : OptReplay.Span certDb 35468 35469 :=
  OptReplay.advanceRup certDb 35468 [(1175,7), (35467,111), (1261,236), (777,253), (827,229), (1258,102), (6875,39), (6267,127), (6876,31), (1240,164), (8877,132), (1237,156), (5705,512)] (by decide +kernel)
private theorem r35469 : OptReplay.Span certDb 35469 35470 :=
  OptReplay.advanceRup certDb 35469 [(35402,221), (5672,229), (1255,94), (1258,102), (6689,512)] (by decide +kernel)
private theorem r35470 : OptReplay.Span certDb 35470 35471 :=
  OptReplay.advanceRup certDb 35470 [(35468,23), (1234,148), (828,237), (1261,110), (35469,157), (1237,30), (35109,103), (33537,127), (33939,7), (1258,228), (5670,189), (32948,220), (778,253), (7397,172), (32847,512)] (by decide +kernel)
private theorem r35471 : OptReplay.Span certDb 35471 35472 :=
  OptReplay.advanceRup certDb 35471 [(7414,206), (7388,182), (6157,191), (919,223), (7389,512)] (by decide +kernel)
private theorem r35472 : OptReplay.Span certDb 35472 35473 :=
  OptReplay.advanceRup certDb 35472 [(25626,281), (3675,273), (3673,313), (7471,512)] (by decide +kernel)
private theorem r35473 : OptReplay.Span certDb 35473 35474 :=
  OptReplay.advanceRup certDb 35473 [(430,369), (433,361), (7360,264), (16665,272), (3684,512)] (by decide +kernel)
private theorem r35474 : OptReplay.Span certDb 35474 35475 :=
  OptReplay.advanceRup certDb 35474 [(5771,145), (5756,209), (21807,193), (1030,129), (7349,512)] (by decide +kernel)
private theorem r35475 : OptReplay.Span certDb 35475 35476 :=
  OptReplay.advanceRup certDb 35475 [(35467,23), (1234,148), (35228,172), (5696,205), (5700,189), (1249,78), (1246,62), (6724,512)] (by decide +kernel)
private theorem r35476 : OptReplay.Span certDb 35476 35477 :=
  OptReplay.advanceRup certDb 35476 [(35474,137), (5771,145), (5747,217), (14010,192), (7347,128), (6178,201), (8591,153), (7362,512)] (by decide +kernel)
private theorem r35477 : OptReplay.Span certDb 35477 35478 :=
  OptReplay.advanceRup certDb 35477 [(35309,167), (1001,191), (989,199), (7399,254), (7389,222), (5371,512)] (by decide +kernel)
private theorem r35478 : OptReplay.Span certDb 35478 35479 :=
  OptReplay.advanceRup certDb 35478 [(836,149), (35228,172), (1234,22), (959,205), (35235,79), (1249,512)] (by decide +kernel)
private theorem r35479 : OptReplay.Span certDb 35479 35480 :=
  OptReplay.advanceRup certDb 35479 [(1249,204), (26753,46), (5861,189), (23557,63), (1246,512)] (by decide +kernel)
private theorem r35480 : OptReplay.Span certDb 35480 35481 :=
  OptReplay.advanceRup certDb 35480 [(5867,173), (5836,229), (1243,46), (35231,512)] (by decide +kernel)
private theorem r35481 : OptReplay.Span certDb 35481 35482 :=
  OptReplay.advanceRup certDb 35481 [(1087,23), (1234,148), (35239,205), (1249,78), (6478,111), (6536,31), (6502,103), (1167,71), (1237,156), (1258,228), (33646,512)] (by decide +kernel)
private theorem r35482 : OptReplay.Span certDb 35482 35483 :=
  OptReplay.advanceRup certDb 35482 [(35239,205), (5703,165), (5700,189), (1249,78), (1240,38), (1246,62), (7067,512)] (by decide +kernel)
private theorem r35483 : OptReplay.Span certDb 35483 35484 :=
  OptReplay.advanceRup certDb 35483 [(7072,31), (7069,63), (33392,512)] (by decide +kernel)
private theorem r35484 : OptReplay.Span certDb 35484 35485 :=
  OptReplay.advanceRup certDb 35484 [(35309,183), (5804,175), (7398,512)] (by decide +kernel)
private theorem r35485 : OptReplay.Span certDb 35485 35486 :=
  OptReplay.advanceRup certDb 35485 [(860,191), (856,231), (5802,159), (861,151), (5603,247), (35233,172), (35236,213), (1252,86), (35481,119), (1264,244), (35475,111), (35482,149), (1234,22), (1170,71), (35483,79), (1249,204), (7321,102), (5695,165), (6875,39), (1240,512)] (by decide +kernel)
private theorem r35486 : OptReplay.Span certDb 35486 35487 :=
  OptReplay.advanceRup certDb 35486 [(5799,207), (35484,512)] (by decide +kernel)
private theorem r35487 : OptReplay.Span certDb 35487 35488 :=
  OptReplay.advanceRup certDb 35487 [(26601,318), (588,512)] (by decide +kernel)
private theorem r35488 : OptReplay.Span certDb 35488 35489 :=
  OptReplay.advanceRup certDb 35488 [(35481,119), (1264,244), (35475,111), (35482,149), (1234,22), (1170,71), (35483,79), (1249,204), (7321,102), (35246,157), (6876,31), (1237,512)] (by decide +kernel)
private theorem r35489 : OptReplay.Span certDb 35489 35490 :=
  OptReplay.advanceRup certDb 35489 [(35488,87), (1252,212), (35478,245), (959,205), (1264,118), (1249,78), (35235,23), (1234,148), (6131,157), (6130,165), (6128,189), (1237,30), (1240,38), (1246,62), (6577,7), (20453,512)] (by decide +kernel)
private theorem r35490 : OptReplay.Span certDb 35490 35491 :=
  OptReplay.advanceRup certDb 35490 [(765,175), (5347,207), (5349,183), (7398,512)] (by decide +kernel)
private theorem r35491 : OptReplay.Span certDb 35491 35492 :=
  OptReplay.advanceRup certDb 35491 [(860,191), (861,151), (7375,512)] (by decide +kernel)
private theorem r35492 : OptReplay.Span certDb 35492 35493 :=
  OptReplay.advanceRup certDb 35492 [(35309,167), (857,207), (860,191), (856,231), (861,151), (5821,175), (7368,142), (815,247), (35489,173), (35233,512)] (by decide +kernel)
private theorem r35493 : OptReplay.Span certDb 35493 35494 :=
  OptReplay.advanceRup certDb 35493 [(35492,158), (5349,255), (5577,247), (7425,512)] (by decide +kernel)
private theorem r35494 : OptReplay.Span certDb 35494 35495 :=
  OptReplay.advanceRup certDb 35494 [(35485,223), (35493,512)] (by decide +kernel)
private theorem r35495 : OptReplay.Span certDb 35495 35496 :=
  OptReplay.advanceRup certDb 35495 [(35494,214), (5813,143), (952,135), (7356,512)] (by decide +kernel)
private theorem r35496 : OptReplay.Span certDb 35496 35497 :=
  OptReplay.advanceRup certDb 35496 [(35309,167), (857,207), (5821,175), (35495,512)] (by decide +kernel)
private theorem r35497 : OptReplay.Span certDb 35497 35498 :=
  OptReplay.advanceRup certDb 35497 [(1264,244), (5703,165), (5696,205), (5700,189), (35482,87), (1240,38), (1249,78), (1246,62), (1201,55), (7151,31), (28826,103), (34206,229), (1258,512)] (by decide +kernel)
private theorem r35498 : OptReplay.Span certDb 35498 35499 :=
  OptReplay.advanceRup certDb 35498 [(1152,95), (7153,15), (28826,103), (6734,111), (1193,71), (33626,237), (1258,228), (8901,196), (33109,221), (8566,141), (8882,512)] (by decide +kernel)
private theorem r35499 : OptReplay.Span certDb 35499 35500 :=
  OptReplay.advanceRup certDb 35499 [(34843,7), (35498,63), (1246,188), (5679,221), (791,253), (35014,133), (5668,229), (7354,196), (8877,126), (1258,102), (8573,141), (6282,15), (6258,95), (8882,512)] (by decide +kernel)
private theorem r35500 : OptReplay.Span certDb 35500 35501 :=
  OptReplay.advanceRup certDb 35500 [(35499,39), (1240,164), (24109,127), (5701,189), (7330,94), (1246,62), (6986,512)] (by decide +kernel)
private theorem r35501 : OptReplay.Span certDb 35501 35502 :=
  OptReplay.advanceRup certDb 35501 [(35500,157), (1237,30), (1225,7), (6739,111), (24439,126), (7144,71), (20453,63), (1052,103), (1246,188), (22858,236), (873,512)] (by decide +kernel)
private theorem r35502 : OptReplay.Span certDb 35502 35503 :=
  OptReplay.advanceRup certDb 35502 [(1249,204), (5664,229), (5695,165), (1258,102), (1240,38), (1132,55), (6899,63), (34253,512)] (by decide +kernel)
private theorem r35503 : OptReplay.Span certDb 35503 35504 :=
  OptReplay.advanceRup certDb 35503 [(1264,244), (35497,149), (1234,22), (35502,78), (35483,87), (35501,512)] (by decide +kernel)
private theorem r35504 : OptReplay.Span certDb 35504 35505 :=
  OptReplay.advanceRup certDb 35504 [(1089,55), (1079,111), (6558,31), (6552,71), (6556,47), (6507,103), (1237,156), (1258,228), (17519,237), (17540,126), (5988,189), (6221,63), (1246,512)] (by decide +kernel)
private theorem r35505 : OptReplay.Span certDb 35505 35506 :=
  OptReplay.advanceRup certDb 35505 [(1234,22), (35504,79), (1249,204), (26753,46), (869,237), (981,141), (6574,39), (7365,244), (1240,164), (5695,512)] (by decide +kernel)
private theorem r35506 : OptReplay.Span certDb 35506 35507 :=
  OptReplay.advanceRup certDb 35506 [(1249,204), (6173,189), (6176,157), (1246,62), (1237,30), (23559,95), (6566,39), (6568,15), (6513,103), (34011,229), (1258,512)] (by decide +kernel)
private theorem r35507 : OptReplay.Span certDb 35507 35508 :=
  OptReplay.advanceRup certDb 35507 [(6208,157), (6198,197), (5881,237), (1008,189), (1237,30), (1246,62), (6485,111), (7134,71), (8901,512)] (by decide +kernel)
private theorem r35508 : OptReplay.Span certDb 35508 35509 :=
  OptReplay.advanceRup certDb 35508 [(35236,213), (35503,118), (35481,87), (35505,148), (35506,78), (35504,23), (35507,165), (1240,38), (26727,103), (1088,55), (6484,111), (6555,47), (6551,71), (1090,15), (6557,31), (1258,228), (32079,127), (1237,156), (5844,237), (17540,512)] (by decide +kernel)
private theorem r35509 : OptReplay.Span certDb 35509 35510 :=
  OptReplay.advanceRup certDb 35509 [(6556,23), (6521,95), (6555,39), (6506,103), (1185,55), (1258,228), (34355,62), (34338,30), (7149,512)] (by decide +kernel)
private theorem r35510 : OptReplay.Span certDb 35510 35511 :=
  OptReplay.advanceRup certDb 35510 [(1240,164), (5845,237), (5980,189), (1246,62), (7397,252), (23559,95), (6543,87), (34111,55), (6568,15), (34015,512)] (by decide +kernel)
private theorem r35511 : OptReplay.Span certDb 35511 35512 :=
  OptReplay.advanceRup certDb 35511 [(1249,204), (35510,229), (1258,102), (6512,63), (6500,95), (6505,87), (29161,15), (1246,188), (6062,221), (34388,141), (8882,512)] (by decide +kernel)
private theorem r35512 : OptReplay.Span certDb 35512 35513 :=
  OptReplay.advanceRup certDb 35512 [(1009,189), (899,229), (1246,62), (1258,102), (6512,512)] (by decide +kernel)
private theorem r35513 : OptReplay.Span certDb 35513 35514 :=
  OptReplay.advanceRup certDb 35513 [(35509,79), (1249,204), (35512,157), (1237,30), (35511,38), (34845,103), (6566,63), (1258,228), (1246,188), (5980,512)] (by decide +kernel)
private theorem r35514 : OptReplay.Span certDb 35514 35515 :=
  OptReplay.advanceRup certDb 35514 [(35513,149), (1234,22), (1079,111), (6564,63), (6556,79), (6574,39), (1246,188), (1249,204), (1240,164), (5869,237), (990,197), (5979,229), (8901,70), (1258,102), (6510,512)] (by decide +kernel)
private theorem r35515 : OptReplay.Span certDb 35515 35516 :=
  OptReplay.advanceRup certDb 35515 [(1234,22), (34845,39), (1240,164), (837,181), (5646,237), (5697,157), (5693,197), (1237,30), (35101,111), (8901,70), (6892,512)] (by decide +kernel)
private theorem r35516 : OptReplay.Span certDb 35516 35517 :=
  OptReplay.advanceRup certDb 35516 [(1234,22), (1249,204), (35515,103), (24876,38), (34842,30), (7260,512)] (by decide +kernel)
private theorem r35517 : OptReplay.Span certDb 35517 35518 :=
  OptReplay.advanceRup certDb 35517 [(1234,22), (35516,78), (7150,63), (7160,31), (1246,188), (1237,156), (5690,213), (5669,229), (1006,181), (7396,204), (1258,102), (35515,512)] (by decide +kernel)
private theorem r35518 : OptReplay.Span certDb 35518 35519 :=
  OptReplay.advanceRup certDb 35518 [(35514,119), (1264,244), (35517,148), (836,213), (838,181), (7396,204), (5665,229), (5698,157), (1258,102), (1237,30), (6874,87), (6896,63), (6704,111), (1052,127), (28958,71), (33487,512)] (by decide +kernel)
private theorem r35519 : OptReplay.Span certDb 35519 35520 :=
  OptReplay.advanceRup certDb 35519 [(35496,199), (35309,167), (5781,231), (5812,191), (821,247), (954,151), (5344,255), (7389,222), (6031,159), (35508,173), (1243,46), (35518,512)] (by decide +kernel)
private theorem r35520 : OptReplay.Span certDb 35520 35521 :=
  OptReplay.advanceRup certDb 35520 [(836,213), (838,181), (1252,86), (7396,204), (5665,229), (5698,157), (1258,102), (1237,30), (6874,512)] (by decide +kernel)
private theorem r35521 : OptReplay.Span certDb 35521 35522 :=
  OptReplay.advanceRup certDb 35521 [(34845,39), (34409,30), (5684,213), (6874,87), (1252,512)] (by decide +kernel)
private theorem r35522 : OptReplay.Span certDb 35522 35523 :=
  OptReplay.advanceRup certDb 35522 [(34845,39), (1240,164), (837,181), (35521,205), (1249,78), (7396,212), (23484,22), (7150,63), (5689,189), (1246,512)] (by decide +kernel)
private theorem r35523 : OptReplay.Span certDb 35523 35524 :=
  OptReplay.advanceRup certDb 35523 [(1264,244), (35520,149), (35522,103), (1258,228), (831,165), (778,253), (33109,221), (827,237), (1240,38), (7397,188), (1216,15), (5669,157), (1237,30), (7159,79), (7260,23), (7013,95), (1249,204), (33413,212), (5660,512)] (by decide +kernel)
private theorem r35524 : OptReplay.Span certDb 35524 35525 :=
  OptReplay.advanceRup certDb 35524 [(831,165), (5660,213), (1240,38), (1252,86), (6544,512)] (by decide +kernel)
private theorem r35525 : OptReplay.Span certDb 35525 35526 :=
  OptReplay.advanceRup certDb 35525 [(6544,39), (6541,63), (1240,164), (1246,188), (5979,512)] (by decide +kernel)
private theorem r35526 : OptReplay.Span certDb 35526 35527 :=
  OptReplay.advanceRup certDb 35526 [(866,237), (898,181), (899,157), (35524,245), (35525,87), (1252,212), (35232,149), (5433,253), (5969,165), (7374,188), (7365,140), (1240,38), (8645,133), (1217,7), (6226,127), (8877,512)] (by decide +kernel)
private theorem r35527 : OptReplay.Span certDb 35527 35528 :=
  OptReplay.advanceRup certDb 35527 [(35526,205), (1249,78), (1169,87), (1109,111), (6521,95), (6555,39), (6212,127), (1252,212), (1240,164), (5434,253), (900,197), (904,133), (8877,6), (32498,62), (7161,31), (7141,71), (6565,15), (1237,156), (8901,236), (33630,512)] (by decide +kernel)
private theorem r35528 : OptReplay.Span certDb 35528 35529 :=
  OptReplay.advanceRup certDb 35528 [(35527,229), (1258,102), (6512,63), (6504,87), (34845,39), (6506,79), (1246,188), (1252,212), (1240,164), (1249,204), (6117,512)] (by decide +kernel)
private theorem r35529 : OptReplay.Span certDb 35529 35530 :=
  OptReplay.advanceRup certDb 35529 [(35523,118), (35528,512)] (by decide +kernel)
private theorem r35530 : OptReplay.Span certDb 35530 35531 :=
  OptReplay.advanceRup certDb 35530 [(1243,46), (35233,150), (35529,512)] (by decide +kernel)
private theorem r35531 : OptReplay.Span certDb 35531 35532 :=
  OptReplay.advanceRup certDb 35531 [(35229,87), (1252,212), (35232,149), (1234,22), (6564,63), (6556,79), (6574,39), (1246,188), (1249,204), (1240,164), (6117,512)] (by decide +kernel)
private theorem r35532 : OptReplay.Span certDb 35532 35533 :=
  OptReplay.advanceRup certDb 35532 [(5969,229), (6117,189), (1258,102), (1246,62), (1057,127), (6896,31), (6897,7), (1237,156), (5456,253), (8877,132), (7397,236), (5863,512)] (by decide +kernel)
private theorem r35533 : OptReplay.Span certDb 35533 35534 :=
  OptReplay.advanceRup certDb 35533 [(926,221), (957,197), (958,181), (35532,165), (1240,38), (7387,188), (7386,228), (1212,55), (5980,149), (33513,30), (1234,22), (7260,512)] (by decide +kernel)
private theorem r35534 : OptReplay.Span certDb 35534 35535 :=
  OptReplay.advanceRup certDb 35534 [(26561,7), (1172,55), (1056,127), (34845,103), (1216,15), (7095,23), (6976,95), (7080,71), (7273,30), (1234,148), (23558,63), (33118,512)] (by decide +kernel)
private theorem r35535 : OptReplay.Span certDb 35535 35536 :=
  OptReplay.advanceRup certDb 35535 [(35228,245), (1243,46), (35533,213), (1252,86), (1169,79), (1172,55), (35534,39), (1240,164), (22803,111), (7299,102), (6874,31), (6870,71), (1237,156), (929,221), (6170,197), (7424,252), (8901,236), (35365,512)] (by decide +kernel)
private theorem r35536 : OptReplay.Span certDb 35536 35537 :=
  OptReplay.advanceRup certDb 35536 [(1243,46), (35530,246), (814,151), (35228,245), (35531,119), (35535,205), (1249,78), (1169,87), (1109,111), (1185,55), (23484,22), (1252,212), (7160,31), (7140,71), (7162,7), (7150,63), (1237,156), (1246,188), (6123,197), (792,253), (1006,181), (8901,236), (19228,229), (1258,102), (7386,164), (6269,127), (8613,133), (8877,512)] (by decide +kernel)
private theorem r35537 : OptReplay.Span certDb 35537 35538 :=
  OptReplay.advanceRup certDb 35537 [(1185,55), (1169,87), (6556,23), (6555,39), (6506,103), (1234,148), (1258,228), (34162,512)] (by decide +kernel)
private theorem r35538 : OptReplay.Span certDb 35538 35539 :=
  OptReplay.advanceRup certDb 35538 [(1169,87), (1252,212), (1185,55), (35537,119), (1264,244), (23484,22), (835,181), (7150,63), (8886,156), (1246,188), (5690,512)] (by decide +kernel)
private theorem r35539 : OptReplay.Span certDb 35539 35540 :=
  OptReplay.advanceRup certDb 35539 [(1249,78), (1169,87), (1185,55), (1252,212), (35538,30), (7161,7), (7159,39), (6318,127), (7160,23), (1148,95), (20453,63), (1240,164), (1234,148), (28600,103), (21605,253), (34222,512)] (by decide +kernel)
private theorem r35540 : OptReplay.Span certDb 35540 35541 :=
  OptReplay.advanceRup certDb 35540 [(6117,165), (6119,149), (1240,38), (1234,22), (7260,512)] (by decide +kernel)
private theorem r35541 : OptReplay.Span certDb 35541 35542 :=
  OptReplay.advanceRup certDb 35541 [(926,221), (957,197), (35540,189), (1246,62), (7387,164), (6896,103), (5969,229), (1258,512)] (by decide +kernel)
private theorem r35542 : OptReplay.Span certDb 35542 35543 :=
  OptReplay.advanceRup certDb 35542 [(35541,213), (1252,86), (35229,119), (35534,39), (7085,63), (33488,512)] (by decide +kernel)
private theorem r35543 : OptReplay.Span certDb 35543 35544 :=
  OptReplay.advanceRup certDb 35543 [(35542,31), (1252,86), (35229,119), (35534,39), (34439,71), (1264,244), (1240,164), (22803,111), (5646,237), (5693,197), (29578,512)] (by decide +kernel)
private theorem r35544 : OptReplay.Span certDb 35544 35545 :=
  OptReplay.advanceRup certDb 35544 [(5969,229), (5684,245), (6117,189), (1258,102), (1264,118), (1246,62), (6512,512)] (by decide +kernel)
private theorem r35545 : OptReplay.Span certDb 35545 35546 :=
  OptReplay.advanceRup certDb 35545 [(35496,199), (35309,167), (7389,222), (35519,215), (1243,46), (35536,158), (1017,151), (5577,247), (35539,204), (35542,31), (35543,212), (926,221), (957,197), (35544,165), (1240,38), (7387,188), (1212,55), (33513,512)] (by decide +kernel)
private theorem r35546 : OptReplay.Span certDb 35546 35547 :=
  OptReplay.advanceRup certDb 35546 [(959,213), (1252,86), (1172,55), (979,181), (35542,31), (35229,119), (8886,156), (35534,39), (6175,165), (1240,512)] (by decide +kernel)
private theorem r35547 : OptReplay.Span certDb 35547 35548 :=
  OptReplay.advanceRup certDb 35547 [(35545,172), (35496,199), (35309,167), (7389,222), (35519,215), (35546,150), (824,247), (5807,159), (35528,119), (1264,244), (5695,165), (5664,229), (1240,38), (1258,102), (34845,512)] (by decide +kernel)
private theorem r35548 : OptReplay.Span certDb 35548 35549 :=
  OptReplay.advanceRup certDb 35548 [(1169,87), (1252,212), (35496,199), (35309,167), (7389,222), (824,247), (5807,159), (35528,119), (35235,23), (23484,512)] (by decide +kernel)
private theorem r35549 : OptReplay.Span certDb 35549 35550 :=
  OptReplay.advanceRup certDb 35549 [(7160,31), (7150,63), (1237,156), (1246,188), (6127,512)] (by decide +kernel)
private theorem r35550 : OptReplay.Span certDb 35550 35551 :=
  OptReplay.advanceRup certDb 35550 [(35545,172), (35519,215), (35496,199), (35309,167), (35547,205), (1249,78), (1169,87), (1252,212), (35548,151), (7357,134), (35539,246), (5579,159), (35549,23), (1234,148), (23484,118), (836,245), (35232,512)] (by decide +kernel)
private theorem r35551 : OptReplay.Span certDb 35551 35552 :=
  OptReplay.advanceRup certDb 35551 [(6131,157), (6130,165), (1237,30), (1240,38), (6557,512)] (by decide +kernel)
private theorem r35552 : OptReplay.Span certDb 35552 35553 :=
  OptReplay.advanceRup certDb 35552 [(35551,149), (1234,22), (1079,111), (6552,71), (6507,103), (33704,229), (1258,512)] (by decide +kernel)
private theorem r35553 : OptReplay.Span certDb 35553 35554 :=
  OptReplay.advanceRup certDb 35553 [(35550,47), (35545,172), (35496,199), (35309,167), (7389,222), (35519,215), (814,151), (759,255), (5565,159), (35552,213), (1252,86), (1168,55), (6536,31), (6535,39), (6502,103), (1167,71), (6478,111), (1145,95), (1087,23), (1048,127), (1240,164), (17527,237), (21631,253), (1234,148), (34086,512)] (by decide +kernel)
private theorem r35554 : OptReplay.Span certDb 35554 35555 :=
  OptReplay.advanceRup certDb 35554 [(6536,31), (6535,39), (6502,103), (1237,156), (1240,164), (1258,228), (5992,512)] (by decide +kernel)
private theorem r35555 : OptReplay.Span certDb 35555 35556 :=
  OptReplay.advanceRup certDb 35555 [(34144,38), (5975,157), (6557,31), (1237,512)] (by decide +kernel)
private theorem r35556 : OptReplay.Span certDb 35556 35557 :=
  OptReplay.advanceRup certDb 35556 [(35554,87), (1252,212), (964,133), (789,253), (35552,150), (35235,23), (5341,255), (35555,229), (1258,102), (7355,156), (1046,127), (29161,15), (24027,95), (1106,111), (6127,189), (33620,244), (33626,237), (16477,512)] (by decide +kernel)
private theorem r35557 : OptReplay.Span certDb 35557 35558 :=
  OptReplay.advanceRup certDb 35557 [(1081,55), (26727,39), (6507,23), (35286,31), (1240,164), (1234,148), (8886,156), (6208,512)] (by decide +kernel)
private theorem r35558 : OptReplay.Span certDb 35558 35559 :=
  OptReplay.advanceRup certDb 35558 [(962,181), (35557,103), (1258,228), (5974,165), (1240,38), (6551,71), (6484,111), (33704,512)] (by decide +kernel)
private theorem r35559 : OptReplay.Span certDb 35559 35560 :=
  OptReplay.advanceRup certDb 35559 [(35550,47), (35545,172), (35496,199), (35309,167), (7389,222), (35519,215), (35553,247), (35556,158), (1017,151), (35558,213), (1252,86), (6535,39), (6502,103), (1167,71), (6478,111), (1087,23), (1048,127), (1240,164), (1234,148), (34887,236), (5881,512)] (by decide +kernel)
private theorem r35560 : OptReplay.Span certDb 35560 35561 :=
  OptReplay.advanceRup certDb 35560 [(35483,23), (1234,148), (5700,189), (5703,165), (1246,62), (1240,38), (7067,512)] (by decide +kernel)
private theorem r35561 : OptReplay.Span certDb 35561 35562 :=
  OptReplay.advanceRup certDb 35561 [(35309,167), (1017,151), (5577,247), (1264,244), (35560,87), (1252,212), (5662,229), (5688,189), (1258,102), (1246,62), (28826,512)] (by decide +kernel)
private theorem r35562 : OptReplay.Span certDb 35562 35563 :=
  OptReplay.advanceRup certDb 35562 [(5662,229), (5688,189), (1258,102), (1246,62), (28826,512)] (by decide +kernel)
private theorem r35563 : OptReplay.Span certDb 35563 35564 :=
  OptReplay.advanceRup certDb 35563 [(28826,103), (1258,228), (5974,165), (5975,157), (1240,38), (1237,30), (7151,512)] (by decide +kernel)
private theorem r35564 : OptReplay.Span certDb 35564 35565 :=
  OptReplay.advanceRup certDb 35564 [(962,181), (35563,63), (1246,188), (873,237), (6128,149), (1008,165), (6052,221), (6122,197), (6127,157), (1234,22), (1240,38), (1237,30), (35090,102), (6908,512)] (by decide +kernel)
private theorem r35565 : OptReplay.Span certDb 35565 35566 :=
  OptReplay.advanceRup certDb 35565 [(35564,86), (1167,71), (35483,23), (1234,148), (960,197), (5867,237), (6128,189), (8901,110), (1246,62), (6724,512)] (by decide +kernel)
private theorem r35566 : OptReplay.Span certDb 35566 35567 :=
  OptReplay.advanceRup certDb 35566 [(35236,246), (35565,512)] (by decide +kernel)
private theorem r35567 : OptReplay.Span certDb 35567 35568 :=
  OptReplay.advanceRup certDb 35567 [(35496,199), (35309,167), (7389,222), (35566,150), (824,247), (1264,244), (5662,229), (5691,165), (35562,86), (1258,102), (1240,38), (6866,512)] (by decide +kernel)
private theorem r35568 : OptReplay.Span certDb 35568 35569 :=
  OptReplay.advanceRup certDb 35568 [(1106,111), (6263,127), (6866,39), (1240,164), (1008,189), (5655,237), (5409,253), (16477,512)] (by decide +kernel)
private theorem r35569 : OptReplay.Span certDb 35569 35570 :=
  OptReplay.advanceRup certDb 35569 [(1168,55), (35496,199), (35309,167), (7389,222), (824,247), (5341,255), (1264,244), (35568,103), (1258,228), (7299,38), (5668,189), (7067,63), (1246,512)] (by decide +kernel)
private theorem r35570 : OptReplay.Span certDb 35570 35571 :=
  OptReplay.advanceRup certDb 35570 [(1168,55), (1258,228), (7299,38), (32943,220), (34627,7), (34844,30), (7067,63), (33537,127), (1246,188), (32791,512)] (by decide +kernel)
private theorem r35571 : OptReplay.Span certDb 35571 35572 :=
  OptReplay.advanceRup certDb 35571 [(35550,47), (35545,172), (35519,215), (35309,167), (1249,78), (35559,119), (35561,159), (35567,213), (1252,86), (35483,23), (35569,151), (1234,148), (35570,102), (20463,7), (6866,39), (24483,62), (20453,31), (1240,164), (1237,156), (6208,512)] (by decide +kernel)
private theorem r35572 : OptReplay.Span certDb 35572 35573 :=
  OptReplay.advanceRup certDb 35572 [(959,213), (1252,86), (35561,159), (35483,23), (35569,151), (1234,148), (6173,189), (6176,157), (1246,62), (1237,30), (7068,512)] (by decide +kernel)
private theorem r35573 : OptReplay.Span certDb 35573 35574 :=
  OptReplay.advanceRup certDb 35573 [(6173,189), (6176,157), (1237,30), (33537,127), (33939,7), (32550,95), (34386,229), (35279,103), (1258,512)] (by decide +kernel)
private theorem r35574 : OptReplay.Span certDb 35574 35575 :=
  OptReplay.advanceRup certDb 35574 [(35502,23), (5696,149), (1234,512)] (by decide +kernel)
private theorem r35575 : OptReplay.Span certDb 35575 35576 :=
  OptReplay.advanceRup certDb 35575 [(981,141), (869,237), (1264,246), (7365,148), (5565,159), (6173,189), (35573,63), (1246,512)] (by decide +kernel)
private theorem r35576 : OptReplay.Span certDb 35576 35577 :=
  OptReplay.advanceRup certDb 35576 [(35519,215), (35545,172), (35571,204), (959,213), (1252,86), (869,237), (35550,47), (35496,199), (35309,167), (7389,222), (35572,79), (35575,244), (5695,165), (5664,229), (5399,253), (35574,150), (1240,38), (1258,102), (5807,159), (5341,255), (35110,111), (1131,71), (6266,127), (30186,31), (8901,196), (16477,188), (1237,156), (6165,512)] (by decide +kernel)
private theorem r35577 : OptReplay.Span certDb 35577 35578 :=
  OptReplay.advanceRup certDb 35577 [(34619,95), (981,141), (869,237), (35496,199), (35309,167), (7389,222), (824,247), (5807,159), (35239,149), (7365,244), (5695,165), (5674,221), (1240,38), (8882,14), (1090,512)] (by decide +kernel)
private theorem r35578 : OptReplay.Span certDb 35578 35579 :=
  OptReplay.advanceRup certDb 35578 [(35519,215), (35545,172), (35571,204), (959,213), (979,181), (1252,86), (35576,118), (1087,23), (1086,55), (35577,151), (1234,148), (6173,189), (6176,157), (1246,62), (8886,30), (6543,512)] (by decide +kernel)
private theorem r35579 : OptReplay.Span certDb 35579 35580 :=
  OptReplay.advanceRup certDb 35579 [(959,213), (869,237), (981,141), (1252,86), (35239,149), (1234,22), (7365,244), (1087,119), (1170,71), (35483,79), (35467,111), (5695,165), (7321,102), (1240,38), (6875,512)] (by decide +kernel)
private theorem r35580 : OptReplay.Span certDb 35580 35581 :=
  OptReplay.advanceRup certDb 35580 [(1264,244), (35560,87), (1252,212), (962,181), (5662,229), (5691,165), (5688,189), (1240,38), (1246,62), (1201,55), (28826,103), (8895,512)] (by decide +kernel)
private theorem r35581 : OptReplay.Span certDb 35581 35582 :=
  OptReplay.advanceRup certDb 35581 [(962,181), (35551,149), (35557,103), (1234,22), (1089,55), (35234,229), (8895,512)] (by decide +kernel)
private theorem r35582 : OptReplay.Span certDb 35582 35583 :=
  OptReplay.advanceRup certDb 35582 [(35579,205), (1249,78), (35580,118), (35581,213), (1252,86), (6536,31), (6535,39), (1087,23), (1237,156), (1240,164), (1234,148), (6208,512)] (by decide +kernel)
private theorem r35583 : OptReplay.Span certDb 35583 35584 :=
  OptReplay.advanceRup certDb 35583 [(1185,55), (1169,87), (6556,23), (6506,103), (1234,148), (35230,229), (963,181), (8895,512)] (by decide +kernel)
private theorem r35584 : OptReplay.Span certDb 35584 35585 :=
  OptReplay.advanceRup certDb 35584 [(1169,87), (1252,212), (35583,119), (1264,244), (23484,22), (7160,31), (7150,63), (1237,156), (1246,188), (5690,512)] (by decide +kernel)
private theorem r35585 : OptReplay.Span certDb 35585 35586 :=
  OptReplay.advanceRup certDb 35585 [(926,221), (957,197), (5684,165), (5685,157), (7387,188), (1237,30), (35540,512)] (by decide +kernel)
private theorem r35586 : OptReplay.Span certDb 35586 35587 :=
  OptReplay.advanceRup certDb 35586 [(1264,244), (35585,213), (1252,86), (1172,55), (35534,39), (1240,164), (7299,102), (5697,157), (6874,31), (1237,512)] (by decide +kernel)
private theorem r35587 : OptReplay.Span certDb 35587 35588 :=
  OptReplay.advanceRup certDb 35587 [(1086,55), (6544,39), (6541,63), (35525,229), (6504,103), (1240,164), (1246,188), (8895,180), (1005,512)] (by decide +kernel)
private theorem r35588 : OptReplay.Span certDb 35588 35589 :=
  OptReplay.advanceRup certDb 35588 [(958,181), (5969,229), (6117,189), (1246,62), (1200,55), (6512,103), (8895,512)] (by decide +kernel)
private theorem r35589 : OptReplay.Span certDb 35589 35590 :=
  OptReplay.advanceRup certDb 35589 [(35584,79), (1249,204), (35586,118), (35587,87), (1252,212), (926,221), (957,197), (35588,165), (1240,38), (7387,188), (1212,55), (33513,30), (35540,512)] (by decide +kernel)
private theorem r35590 : OptReplay.Span certDb 35590 35591 :=
  OptReplay.advanceRup certDb 35590 [(35519,215), (35309,167), (35578,230), (894,159), (816,247), (5788,151), (35582,173), (1243,46), (35589,512)] (by decide +kernel)
private theorem r35591 : OptReplay.Span certDb 35591 35592 :=
  OptReplay.advanceRup certDb 35591 [(957,197), (926,221), (1240,38), (7387,188), (1217,7), (34845,103), (6226,127), (35540,31), (7273,512)] (by decide +kernel)
private theorem r35592 : OptReplay.Span certDb 35592 35593 :=
  OptReplay.advanceRup certDb 35592 [(7397,236), (8877,132), (5863,512)] (by decide +kernel)
private theorem r35593 : OptReplay.Span certDb 35593 35594 :=
  OptReplay.advanceRup certDb 35593 [(35586,118), (1252,212), (958,181), (35583,79), (35591,164), (5969,229), (6117,189), (1258,102), (1046,127), (6516,7), (29161,15), (35592,252), (5456,157), (1237,30), (7374,148), (6500,95), (23756,141), (34379,512)] (by decide +kernel)
private theorem r35594 : OptReplay.Span certDb 35594 35595 :=
  OptReplay.advanceRup certDb 35594 [(35586,118), (35593,86), (34619,95), (6544,39), (6504,103), (6545,15), (1240,164), (1258,228), (5964,221), (5982,141), (8882,512)] (by decide +kernel)
private theorem r35595 : OptReplay.Span certDb 35595 35596 :=
  OptReplay.advanceRup certDb 35595 [(35594,205), (1249,78), (1169,87), (1252,212), (35583,119), (1264,244), (23484,22), (35224,141), (780,253), (832,221), (7162,7), (7366,156), (5690,189), (5663,229), (7397,236), (1258,102), (5642,197), (35021,133), (6269,127), (8877,512)] (by decide +kernel)
private theorem r35596 : OptReplay.Span certDb 35596 35597 :=
  OptReplay.advanceRup certDb 35596 [(1169,87), (1252,212), (35552,119), (1264,244), (5662,229), (5691,165), (1258,102), (1240,38), (34845,512)] (by decide +kernel)
private theorem r35597 : OptReplay.Span certDb 35597 35598 :=
  OptReplay.advanceRup certDb 35597 [(35596,79), (1249,204), (959,213), (981,141), (35586,118), (1252,86), (34619,95), (6544,39), (6545,15), (1240,164), (8882,220), (6065,512)] (by decide +kernel)
private theorem r35598 : OptReplay.Span certDb 35598 35599 :=
  OptReplay.advanceRup certDb 35598 [(35595,172), (35597,512)] (by decide +kernel)
private theorem r35599 : OptReplay.Span certDb 35599 35600 :=
  OptReplay.advanceRup certDb 35599 [(863,151), (35554,79), (1087,23), (1086,55), (1048,127), (1234,148), (6176,157), (1237,30), (6505,103), (33939,7), (6543,63), (34552,512)] (by decide +kernel)
private theorem r35600 : OptReplay.Span certDb 35600 35601 :=
  OptReplay.advanceRup certDb 35600 [(764,255), (7425,222), (863,151), (959,213), (1252,86), (35599,119), (1264,244), (5696,149), (35574,78), (1234,22), (35483,512)] (by decide +kernel)
private theorem r35601 : OptReplay.Span certDb 35601 35602 :=
  OptReplay.advanceRup certDb 35601 [(1168,55), (1145,95), (35483,23), (1234,148), (5703,165), (1240,38), (6866,103), (34627,7), (34844,30), (1258,228), (33106,220), (33537,127), (32847,512)] (by decide +kernel)
private theorem r35602 : OptReplay.Span certDb 35602 35603 :=
  OptReplay.advanceRup certDb 35602 [(1249,78), (1264,244), (35601,87), (1252,212), (964,133), (789,253), (5662,229), (5691,165), (5644,237), (836,149), (832,221), (7355,156), (1258,102), (7413,196), (1240,38), (1234,22), (6883,15), (8569,141), (6857,95), (8882,512)] (by decide +kernel)
private theorem r35603 : OptReplay.Span certDb 35603 35604 :=
  OptReplay.advanceRup certDb 35603 [(35496,199), (35309,167), (35519,215), (35590,190), (764,255), (863,151), (5574,247), (1000,159), (7357,134), (7425,222), (23753,231), (35598,47), (1243,172), (35600,205), (1249,78), (35602,118), (35554,87), (35552,213), (1252,512)] (by decide +kernel)
private theorem r35604 : OptReplay.Span certDb 35604 35605 :=
  OptReplay.advanceRup certDb 35604 [(1243,172), (35579,205), (962,181), (35581,79), (8894,54), (26753,23), (1088,39), (1234,148), (1240,164), (6130,512)] (by decide +kernel)
private theorem r35605 : OptReplay.Span certDb 35605 35606 :=
  OptReplay.advanceRup certDb 35605 [(1243,172), (35579,205), (35604,213), (1252,86), (35554,79), (1087,23), (1086,55), (33138,189), (1234,148), (8894,180), (1246,62), (32817,220), (6070,157), (6543,31), (1237,512)] (by decide +kernel)
private theorem r35606 : OptReplay.Span certDb 35606 35607 :=
  OptReplay.advanceRup certDb 35606 [(5700,189), (5703,165), (838,181), (1246,62), (1240,38), (8894,54), (1201,512)] (by decide +kernel)
private theorem r35607 : OptReplay.Span certDb 35607 35608 :=
  OptReplay.advanceRup certDb 35607 [(1243,172), (27462,55), (1170,71), (35467,111), (8894,180), (33138,189), (7321,102), (5407,253), (5653,237), (6267,127), (16477,512)] (by decide +kernel)
private theorem r35608 : OptReplay.Span certDb 35608 35609 :=
  OptReplay.advanceRup certDb 35608 [(1243,172), (35579,205), (35605,119), (1264,244), (35580,79), (35606,149), (1234,22), (35607,87), (1252,212), (33781,54), (5691,165), (26755,39), (1240,512)] (by decide +kernel)
private theorem r35609 : OptReplay.Span certDb 35609 35610 :=
  OptReplay.advanceRup certDb 35609 [(1172,87), (1212,39), (1252,212), (1240,164), (5691,512)] (by decide +kernel)
private theorem r35610 : OptReplay.Span certDb 35610 35611 :=
  OptReplay.advanceRup certDb 35610 [(1264,244), (35580,79), (35606,149), (1234,22), (35609,55), (8894,180), (33781,86), (1004,189), (7086,63), (1246,512)] (by decide +kernel)
private theorem r35611 : OptReplay.Span certDb 35611 35612 :=
  OptReplay.advanceRup certDb 35611 [(35579,205), (35610,118), (35229,87), (1252,212), (964,133), (789,253), (962,181), (35581,79), (8894,54), (6223,127), (6570,7), (8877,512)] (by decide +kernel)
private theorem r35612 : OptReplay.Span certDb 35612 35613 :=
  OptReplay.advanceRup certDb 35612 [(1081,103), (1212,39), (1089,23), (1258,228), (1240,164), (1234,148), (5976,512)] (by decide +kernel)
private theorem r35613 : OptReplay.Span certDb 35613 35614 :=
  OptReplay.advanceRup certDb 35613 [(35229,87), (1252,212), (35612,55), (35520,245), (963,181), (35533,205), (35231,228), (8894,78), (5976,165), (6555,39), (1240,512)] (by decide +kernel)
private theorem r35614 : OptReplay.Span certDb 35614 35615 :=
  OptReplay.advanceRup certDb 35614 [(35229,87), (1252,212), (35612,55), (35613,149), (1234,22), (6556,79), (35462,95), (6564,63), (6574,39), (6227,127), (6575,7), (34859,15), (7300,70), (34021,229), (6510,103), (1258,512)] (by decide +kernel)
private theorem r35615 : OptReplay.Span certDb 35615 35616 :=
  OptReplay.advanceRup certDb 35615 [(35538,30), (7160,512)] (by decide +kernel)
private theorem r35616 : OptReplay.Span certDb 35616 35617 :=
  OptReplay.advanceRup certDb 35616 [(33781,86), (8894,180), (7095,39), (837,165), (1240,512)] (by decide +kernel)
private theorem r35617 : OptReplay.Span certDb 35617 35618 :=
  OptReplay.advanceRup certDb 35617 [(35585,213), (1252,86), (7096,31), (7086,63), (7095,39), (1237,156), (1246,188), (1240,164), (6174,512)] (by decide +kernel)
private theorem r35618 : OptReplay.Span certDb 35618 35619 :=
  OptReplay.advanceRup certDb 35618 [(35496,199), (35309,167), (35603,206), (949,215), (33742,231), (5570,247), (5818,151), (5815,191), (976,159), (7389,222), (5339,255), (35608,46), (35611,173), (35614,119), (1264,244), (35520,149), (1234,22), (35615,79), (35617,205), (35616,54), (1172,87), (1212,39), (1200,63), (1252,212), (1240,164), (1246,188), (5689,512)] (by decide +kernel)
private theorem r35619 : OptReplay.Span certDb 35619 35620 :=
  OptReplay.advanceRup certDb 35619 [(1249,204), (26755,39), (5684,165), (1240,512)] (by decide +kernel)
private theorem r35620 : OptReplay.Span certDb 35620 35621 :=
  OptReplay.advanceRup certDb 35620 [(35618,174), (35496,199), (35309,167), (862,191), (7389,222), (5564,247), (953,215), (858,207), (1089,119), (27462,87), (1264,244), (1252,212), (35619,78), (24102,38), (33606,31), (1201,63), (22848,189), (1246,512)] (by decide +kernel)
private theorem r35621 : OptReplay.Span certDb 35621 35622 :=
  OptReplay.advanceRup certDb 35621 [(1168,87), (33606,31), (1129,103), (1252,212), (1237,156), (1258,228), (5977,512)] (by decide +kernel)
private theorem r35622 : OptReplay.Span certDb 35622 35623 :=
  OptReplay.advanceRup certDb 35622 [(836,245), (5970,229), (1264,118), (1258,102), (1081,512)] (by decide +kernel)
private theorem r35623 : OptReplay.Span certDb 35623 35624 :=
  OptReplay.advanceRup certDb 35623 [(35618,174), (35496,199), (35309,167), (862,191), (7389,222), (5564,247), (5787,231), (5824,151), (5823,159), (953,215), (858,207), (35620,23), (1234,148), (35621,79), (1249,204), (35622,213), (1252,86), (1086,119), (1264,244), (5665,229), (5698,157), (1258,102), (1237,30), (1133,512)] (by decide +kernel)
private theorem r35624 : OptReplay.Span certDb 35624 35625 :=
  OptReplay.advanceRup certDb 35624 [(7308,86), (34410,157), (1237,30), (6854,95), (35279,512)] (by decide +kernel)
private theorem r35625 : OptReplay.Span certDb 35625 35626 :=
  OptReplay.advanceRup certDb 35625 [(7308,86), (1249,204), (20463,7), (35624,118), (34619,95), (1048,127), (6505,31), (6503,71), (18587,14), (1237,156), (1080,111), (35227,245), (5873,237), (34926,512)] (by decide +kernel)
private theorem r35626 : OptReplay.Span certDb 35626 35627 :=
  OptReplay.advanceRup certDb 35626 [(1249,204), (7308,86), (35625,103), (1258,228), (899,157), (5980,189), (5665,245), (1237,30), (1246,62), (1264,118), (6543,512)] (by decide +kernel)
private theorem r35627 : OptReplay.Span certDb 35627 35628 :=
  OptReplay.advanceRup certDb 35627 [(1167,71), (6536,31), (6478,111), (1237,156), (33646,512)] (by decide +kernel)
private theorem r35628 : OptReplay.Span certDb 35628 35629 :=
  OptReplay.advanceRup certDb 35628 [(35627,119), (1264,244), (836,213), (838,181), (5665,205), (7396,512)] (by decide +kernel)
private theorem r35629 : OptReplay.Span certDb 35629 35630 :=
  OptReplay.advanceRup certDb 35629 [(35628,229), (1258,102), (6502,119), (6866,39), (24483,62), (1264,244), (1240,164), (7068,31), (5704,157), (1237,512)] (by decide +kernel)
private theorem r35630 : OptReplay.Span certDb 35630 35631 :=
  OptReplay.advanceRup certDb 35630 [(1258,102), (7386,164), (1128,71), (24027,95), (1106,111), (29161,15), (34078,237), (8901,512)] (by decide +kernel)
private theorem r35631 : OptReplay.Span certDb 35631 35632 :=
  OptReplay.advanceRup certDb 35631 [(35623,55), (35309,167), (35618,174), (858,207), (953,215), (862,191), (5823,159), (5824,151), (35496,199), (7389,222), (5564,247), (35589,47), (35582,173), (5787,231), (1234,148), (35626,78), (35629,87), (1252,212), (836,245), (963,181), (960,197), (1264,118), (35630,228), (33706,38), (5836,237), (6551,71), (6484,111), (34904,512)] (by decide +kernel)
private theorem r35632 : OptReplay.Span certDb 35632 35633 :=
  OptReplay.advanceRup certDb 35632 [(6552,71), (6558,31), (6522,95), (1079,111), (1237,156), (5962,221), (5973,197), (8901,236), (19228,189), (5848,141), (1246,62), (8882,14), (7153,512)] (by decide +kernel)
private theorem r35633 : OptReplay.Span certDb 35633 35634 :=
  OptReplay.advanceRup certDb 35633 [(35632,119), (1264,244), (33243,30), (827,237), (5661,197), (7144,71), (6739,111), (34904,512)] (by decide +kernel)
private theorem r35634 : OptReplay.Span certDb 35634 35635 :=
  OptReplay.advanceRup certDb 35634 [(35631,22), (35623,55), (35309,167), (35618,174), (858,207), (953,215), (862,191), (5823,159), (5824,151), (35496,199), (7389,222), (5564,247), (35589,47), (5787,231), (1252,212), (35633,229), (1258,102), (6507,119), (6884,7), (6883,15), (6879,63), (7271,38), (1246,188), (6908,31), (22848,512)] (by decide +kernel)
private theorem r35635 : OptReplay.Span certDb 35635 35636 :=
  OptReplay.advanceRup certDb 35635 [(35631,22), (35634,86), (1087,119), (35483,512)] (by decide +kernel)
private theorem r35636 : OptReplay.Span certDb 35636 35637 :=
  OptReplay.advanceRup certDb 35636 [(35309,167), (35496,199), (35618,174), (858,207), (953,215), (862,191), (5823,159), (5824,151), (5787,231), (7389,222), (5564,247), (35582,173), (35589,47), (35623,55), (35631,22), (35635,79), (1249,204), (26753,119), (7308,86), (1264,244), (1170,71), (35467,111), (35227,157), (7321,102), (1237,30), (6876,512)] (by decide +kernel)
private theorem r35637 : OptReplay.Span certDb 35637 35638 :=
  OptReplay.advanceRup certDb 35637 [(35636,183), (7368,222), (7375,150), (34409,512)] (by decide +kernel)
private theorem r35638 : OptReplay.Span certDb 35638 35639 :=
  OptReplay.advanceRup certDb 35638 [(1170,71), (35467,111), (7321,102), (6876,31), (6875,39), (1087,119), (35636,183), (7398,174), (1249,204), (864,143), (862,191), (765,255), (35637,158), (5805,223), (7425,246), (35088,62), (5578,167), (35422,512)] (by decide +kernel)
private theorem r35639 : OptReplay.Span certDb 35639 35640 :=
  OptReplay.advanceRup certDb 35639 [(35490,255), (918,223), (5572,247), (7425,512)] (by decide +kernel)
private theorem r35640 : OptReplay.Span certDb 35640 35641 :=
  OptReplay.advanceRup certDb 35640 [(4967,295), (4970,271), (14008,512)] (by decide +kernel)
private theorem r35641 : OptReplay.Span certDb 35641 35642 :=
  OptReplay.advanceRup certDb 35641 [(1170,71), (35467,111), (7321,102), (6876,31), (6875,39), (27462,55), (35088,62), (7086,47), (6971,95), (1243,172), (35356,512)] (by decide +kernel)
private theorem r35642 : OptReplay.Span certDb 35642 35643 :=
  OptReplay.advanceRup certDb 35642 [(35467,111), (7086,47), (6971,95), (1243,172), (1255,220), (779,253), (5639,237), (5679,189), (16477,512)] (by decide +kernel)
private theorem r35643 : OptReplay.Span certDb 35643 35644 :=
  OptReplay.advanceRup certDb 35643 [(547,335), (4549,271), (4547,287), (7469,512)] (by decide +kernel)
private theorem r35644 : OptReplay.Span certDb 35644 35645 :=
  OptReplay.advanceRup certDb 35644 [(35643,327), (450,375), (17709,383), (7515,342), (633,512)] (by decide +kernel)
private theorem r35645 : OptReplay.Span certDb 35645 35646 :=
  OptReplay.advanceRup certDb 35645 [(1502,509), (2925,429), (7563,512)] (by decide +kernel)
private theorem r35646 : OptReplay.Span certDb 35646 35647 :=
  OptReplay.advanceRup certDb 35646 [(7369,400), (20273,421), (22862,432), (2446,457), (7380,416), (23350,512)] (by decide +kernel)
private theorem r35647 : OptReplay.Span certDb 35647 35648 :=
  OptReplay.advanceRup certDb 35647 [(35646,404), (35645,397), (7359,392), (362,417), (371,409), (7380,420), (7376,412), (23696,512)] (by decide +kernel)
private theorem r35648 : OptReplay.Span certDb 35648 35649 :=
  OptReplay.advanceRup certDb 35648 [(169,401), (168,425), (19286,473), (7527,448), (23590,497), (7570,504), (7426,476), (1658,417), (34268,421), (7380,512)] (by decide +kernel)
private theorem r35649 : OptReplay.Span certDb 35649 35650 :=
  OptReplay.advanceRup certDb 35649 [(7434,488), (35647,385), (35648,393), (7359,396), (35645,405), (7369,400), (22865,433), (22898,409), (7400,436), (7376,412), (27583,509), (27576,512)] (by decide +kernel)
private theorem r35650 : OptReplay.Span certDb 35650 35651 :=
  OptReplay.advanceRup certDb 35650 [(35383,509), (23506,485), (7442,504), (7430,480), (60,409), (7376,412), (27576,437), (366,405), (7400,432), (7369,400), (1690,512)] (by decide +kernel)
private theorem r35651 : OptReplay.Span certDb 35651 35652 :=
  OptReplay.advanceRup certDb 35651 [(125,497), (27380,385), (34933,448), (25783,504), (34935,481), (1699,473), (7430,484), (7426,476), (28557,512)] (by decide +kernel)
private theorem r35652 : OptReplay.Span certDb 35652 35653 :=
  OptReplay.advanceRup certDb 35652 [(27583,509), (31181,485), (7442,504), (7430,480), (1694,512)] (by decide +kernel)
private theorem r35653 : OptReplay.Span certDb 35653 35654 :=
  OptReplay.advanceRup certDb 35653 [(369,409), (7376,412), (35652,437), (7400,432), (34935,481), (35651,404), (7430,484), (2273,512)] (by decide +kernel)
private theorem r35654 : OptReplay.Span certDb 35654 35655 :=
  OptReplay.advanceRup certDb 35654 [(94,501), (27806,509), (19571,412), (2273,485), (27266,477), (7442,504), (7430,480), (7426,472), (1674,512)] (by decide +kernel)
private theorem r35655 : OptReplay.Span certDb 35655 35656 :=
  OptReplay.advanceRup certDb 35655 [(7419,468), (35649,492), (35650,397), (7359,392), (35654,405), (7369,400), (125,497), (35653,440), (1741,505), (2846,473), (7570,512)] (by decide +kernel)
private theorem r35656 : OptReplay.Span certDb 35656 35657 :=
  OptReplay.advanceRup certDb 35656 [(369,409), (280,433), (7376,412), (7400,436), (35652,512)] (by decide +kernel)
private theorem r35657 : OptReplay.Span certDb 35657 35658 :=
  OptReplay.advanceRup certDb 35657 [(367,389), (35654,493), (94,501), (2923,429), (28594,421), (7532,512)] (by decide +kernel)
private theorem r35658 : OptReplay.Span certDb 35658 35659 :=
  OptReplay.advanceRup certDb 35658 [(1654,505), (31805,512)] (by decide +kernel)
private theorem r35659 : OptReplay.Span certDb 35659 35660 :=
  OptReplay.advanceRup certDb 35659 [(342,437), (367,389), (7400,432), (35657,469), (35658,489), (7434,492), (86,501), (2330,429), (1446,509), (31661,421), (7572,476), (25672,512)] (by decide +kernel)
private theorem r35660 : OptReplay.Span certDb 35660 35661 :=
  OptReplay.advanceRup certDb 35660 [(7359,392), (35656,401), (7369,404), (35659,413), (7376,408), (1723,505), (2971,433), (248,473), (7442,508), (7400,436), (7426,476), (1482,512)] (by decide +kernel)
private theorem r35661 : OptReplay.Span certDb 35661 35662 :=
  OptReplay.advanceRup certDb 35661 [(1473,485), (27632,477), (7430,480), (7426,472), (2395,512)] (by decide +kernel)
private theorem r35662 : OptReplay.Span certDb 35662 35663 :=
  OptReplay.advanceRup certDb 35662 [(366,413), (7376,408), (35661,509), (7442,504), (7563,428), (1662,433), (3195,437), (7400,512)] (by decide +kernel)
private theorem r35663 : OptReplay.Span certDb 35663 35664 :=
  OptReplay.advanceRup certDb 35663 [(35655,464), (35660,396), (35650,493), (7434,488), (35662,405), (7369,400), (2420,473), (280,433), (2402,481), (7426,476), (7400,436), (7430,484), (35059,453), (25154,512)] (by decide +kernel)
private theorem r35664 : OptReplay.Span certDb 35664 35665 :=
  OptReplay.advanceRup certDb 35664 [(280,433), (7400,436), (324,405), (2319,493), (7434,488), (2420,473), (2402,481), (7426,476), (7430,484), (221,453), (25154,512)] (by decide +kernel)
private theorem r35665 : OptReplay.Span certDb 35665 35666 :=
  OptReplay.advanceRup certDb 35665 [(98,501), (34712,512)] (by decide +kernel)
private theorem r35666 : OptReplay.Span certDb 35666 35667 :=
  OptReplay.advanceRup certDb 35666 [(22898,409), (7376,412), (323,437), (33,509), (7400,432), (7442,504), (22865,384), (1748,512)] (by decide +kernel)
private theorem r35667 : OptReplay.Span certDb 35667 35668 :=
  OptReplay.advanceRup certDb 35667 [(35665,405), (7369,400), (35664,465), (7419,468), (35666,489), (7434,492), (35383,509), (24597,477), (2322,413), (7442,504), (7426,472), (7376,408), (31211,512)] (by decide +kernel)
private theorem r35668 : OptReplay.Span certDb 35668 35669 :=
  OptReplay.advanceRup certDb 35668 [(169,489), (7434,492), (24358,509), (35653,440), (7442,504), (1741,512)] (by decide +kernel)
private theorem r35669 : OptReplay.Span certDb 35669 35670 :=
  OptReplay.advanceRup certDb 35669 [(35663,444), (35667,397), (7359,392), (35660,465), (7419,468), (35668,401), (7369,404), (324,437), (326,413), (35654,493), (7400,432), (7376,408), (7434,488), (35094,512)] (by decide +kernel)
private theorem r35670 : OptReplay.Span certDb 35670 35671 :=
  OptReplay.advanceRup certDb 35670 [(27380,385), (369,409), (35656,465), (7376,412), (7419,468), (35652,437), (35657,405), (7400,432), (34935,481), (7430,484), (7528,504), (22433,477), (1707,473), (7426,512)] (by decide +kernel)
private theorem r35671 : OptReplay.Span certDb 35671 35672 :=
  OptReplay.advanceRup certDb 35671 [(25,509), (2586,421), (7442,504), (7380,416), (1721,512)] (by decide +kernel)
private theorem r35672 : OptReplay.Span certDb 35672 35673 :=
  OptReplay.advanceRup certDb 35672 [(35657,469), (367,389), (7419,464), (35671,485), (35118,429), (7532,420), (2778,477), (3126,453), (7426,472), (7408,448), (62,505), (28467,512)] (by decide +kernel)
private theorem r35673 : OptReplay.Span certDb 35673 35674 :=
  OptReplay.advanceRup certDb 35673 [(60,505), (2104,497), (7442,508), (32145,433), (1482,437), (7400,512)] (by decide +kernel)
private theorem r35674 : OptReplay.Span certDb 35674 35675 :=
  OptReplay.advanceRup certDb 35674 [(1469,437), (27,469), (7400,432), (7419,464), (2971,512)] (by decide +kernel)
private theorem r35675 : OptReplay.Span certDb 35675 35676 :=
  OptReplay.advanceRup certDb 35675 [(7359,392), (35670,401), (7369,404), (35672,413), (7376,408), (248,473), (7426,476), (35673,481), (7430,484), (35674,509), (7442,504), (1753,417), (1723,465), (7380,420), (7419,468), (89,501), (33878,512)] (by decide +kernel)
private theorem r35676 : OptReplay.Span certDb 35676 35677 :=
  OptReplay.advanceRup certDb 35676 [(366,413), (35665,445), (7376,408), (35650,493), (35645,469), (7419,464), (35662,489), (23415,505), (7442,508), (1473,485), (27632,477), (7430,480), (7426,472), (2627,512)] (by decide +kernel)
private theorem r35677 : OptReplay.Span certDb 35677 35678 :=
  OptReplay.advanceRup certDb 35677 [(60,505), (2679,417), (2649,465), (7442,508), (7380,420), (7419,468), (1497,512)] (by decide +kernel)
private theorem r35678 : OptReplay.Span certDb 35678 35679 :=
  OptReplay.advanceRup certDb 35678 [(346,433), (7400,436), (35677,481), (7430,484), (184,421), (7380,416), (3150,449), (2856,473), (7408,452), (7426,476), (35059,512)] (by decide +kernel)
private theorem r35679 : OptReplay.Span certDb 35679 35680 :=
  OptReplay.advanceRup certDb 35679 [(35675,396), (35676,405), (7369,400), (35678,409), (7376,412), (31434,509), (7442,504), (27576,437), (7400,432), (280,465), (1690,481), (7419,468), (7430,484), (2910,453), (22433,477), (7408,448), (7426,472), (1699,512)] (by decide +kernel)
private theorem r35680 : OptReplay.Span certDb 35680 35681 :=
  OptReplay.advanceRup certDb 35680 [(35467,111), (1170,71), (27462,55), (35246,157), (8886,180), (5692,197), (5645,237), (8901,512)] (by decide +kernel)
private theorem r35681 : OptReplay.Span certDb 35681 35682 :=
  OptReplay.advanceRup certDb 35681 [(5692,197), (5645,237), (33253,512)] (by decide +kernel)
private theorem r35682 : OptReplay.Span certDb 35682 35683 :=
  OptReplay.advanceRup certDb 35682 [(280,465), (1690,505), (34935,393), (201,417), (7419,468), (7442,508), (7359,396), (7380,420), (33885,512)] (by decide +kernel)
private theorem r35683 : OptReplay.Span certDb 35683 35684 :=
  OptReplay.advanceRup certDb 35683 [(342,413), (2581,397), (184,421), (1469,509), (7376,408), (7359,392), (7380,416), (7442,504), (1723,465), (31755,512)] (by decide +kernel)
private theorem r35684 : OptReplay.Span certDb 35684 35685 :=
  OptReplay.advanceRup certDb 35684 [(7376,408), (2971,465), (7419,468), (31755,417), (94,501), (1458,509), (7380,420), (33878,512)] (by decide +kernel)
private theorem r35685 : OptReplay.Span certDb 35685 35686 :=
  OptReplay.advanceRup certDb 35685 [(35684,412), (326,445), (25,509), (2273,493), (1909,501), (2571,453), (2586,421), (35671,465), (7563,428), (7555,476), (7419,468), (35205,512)] (by decide +kernel)
private theorem r35686 : OptReplay.Span certDb 35686 35687 :=
  OptReplay.advanceRup certDb 35686 [(115,497), (7359,396), (16954,472), (7538,488), (366,413), (2398,409), (7376,512)] (by decide +kernel)
private theorem r35687 : OptReplay.Span certDb 35687 35688 :=
  OptReplay.advanceRup certDb 35687 [(350,429), (31451,461), (34706,469), (3199,437), (7562,512)] (by decide +kernel)
private theorem r35688 : OptReplay.Span certDb 35688 35689 :=
  OptReplay.advanceRup certDb 35688 [(2971,409), (279,425), (7376,412), (7390,428), (35118,512)] (by decide +kernel)
private theorem r35689 : OptReplay.Span certDb 35689 35690 :=
  OptReplay.advanceRup certDb 35689 [(35686,392), (35688,465), (7419,468), (19407,448), (33818,504), (1684,425), (2665,409), (7390,428), (7376,412), (2923,512)] (by decide +kernel)
private theorem r35690 : OptReplay.Span certDb 35690 35691 :=
  OptReplay.advanceRup certDb 35690 [(7390,424), (7369,404), (7430,480), (35689,433), (23609,489), (7400,436), (7434,492), (324,445), (342,413), (35650,397), (19571,469), (1443,509), (32742,461), (2326,421), (24368,389), (25672,477), (7543,512)] (by decide +kernel)
private theorem r35691 : OptReplay.Span certDb 35691 35692 :=
  OptReplay.advanceRup certDb 35691 [(7369,404), (7390,424), (35690,484), (35683,437), (7400,432), (35685,393), (345,417), (7359,396), (7380,420), (2588,512)] (by decide +kernel)
private theorem r35692 : OptReplay.Span certDb 35692 35693 :=
  OptReplay.advanceRup certDb 35692 [(35683,437), (7400,432), (35685,393), (7359,396), (366,413), (35665,445), (1473,509), (35650,493), (7376,408), (7442,504), (7434,488), (1662,512)] (by decide +kernel)
private theorem r35693 : OptReplay.Span certDb 35693 35694 :=
  OptReplay.advanceRup certDb 35693 [(7369,404), (35691,428), (35692,485), (7430,480), (35118,413), (7376,408), (27950,509), (60,505), (7442,512)] (by decide +kernel)
private theorem r35694 : OptReplay.Span certDb 35694 35695 :=
  OptReplay.advanceRup certDb 35694 [(35682,433), (7400,436), (35677,409), (7376,412), (35652,393), (27583,509), (7359,396), (27576,512)] (by decide +kernel)
private theorem r35695 : OptReplay.Span certDb 35695 35696 :=
  OptReplay.advanceRup certDb 35695 [(31181,437), (25,509), (7400,432), (7442,504), (1748,385), (22865,489), (7434,492), (2274,397), (2269,429), (7359,392), (7390,424), (1752,512)] (by decide +kernel)
private theorem r35696 : OptReplay.Span certDb 35696 35697 :=
  OptReplay.advanceRup certDb 35696 [(35693,400), (35694,481), (7430,484), (35695,413), (7376,408), (369,393), (346,433), (7359,396), (7400,436), (2579,429), (184,421), (7390,424), (7380,416), (3212,512)] (by decide +kernel)
private theorem r35697 : OptReplay.Span certDb 35697 35698 :=
  OptReplay.advanceRup certDb 35697 [(21868,507), (35100,512)] (by decide +kernel)
private theorem r35698 : OptReplay.Span certDb 35698 35699 :=
  OptReplay.advanceRup certDb 35698 [(7419,468), (1458,509), (19571,493), (7442,504), (7434,488), (24397,385), (1659,449), (7527,512)] (by decide +kernel)
private theorem r35699 : OptReplay.Span certDb 35699 35700 :=
  OptReplay.advanceRup certDb 35699 [(653,275), (649,323), (21387,512)] (by decide +kernel)
private theorem r35700 : OptReplay.Span certDb 35700 35701 :=
  OptReplay.advanceRup certDb 35700 [(5651,237), (990,197), (8901,512)] (by decide +kernel)
private theorem r35701 : OptReplay.Span certDb 35701 35702 :=
  OptReplay.advanceRup certDb 35701 [(28461,480), (61,512)] (by decide +kernel)
private theorem r35702 : OptReplay.Span certDb 35702 35703 :=
  OptReplay.advanceRup certDb 35702 [(61,481), (1748,433), (27379,416), (19931,512)] (by decide +kernel)
private theorem r35703 : OptReplay.Span certDb 35703 35704 :=
  OptReplay.advanceRup certDb 35703 [(27460,417), (61,481), (31200,497), (19480,457), (7538,392), (7566,448), (2842,512)] (by decide +kernel)
private theorem r35704 : OptReplay.Span certDb 35704 35705 :=
  OptReplay.advanceRup certDb 35704 [(863,239), (988,199), (7414,512)] (by decide +kernel)
private theorem r35705 : OptReplay.Span certDb 35705 35706 :=
  OptReplay.advanceRup certDb 35705 [(1183,43), (34678,75), (31433,123), (1157,91), (31686,59), (28439,11), (7280,26), (7307,106), (6834,512)] (by decide +kernel)
private theorem r35706 : OptReplay.Span certDb 35706 35707 :=
  OptReplay.advanceRup certDb 35706 [(1248,458), (21564,11), (21322,122), (1077,27), (1076,43), (25274,512)] (by decide +kernel)
private theorem r35707 : OptReplay.Span certDb 35707 35708 :=
  OptReplay.advanceRup certDb 35707 [(7329,114), (33914,418), (33909,512)] (by decide +kernel)
private theorem r35708 : OptReplay.Span certDb 35708 35709 :=
  OptReplay.advanceRup certDb 35708 [(17733,94), (6476,512)] (by decide +kernel)
private theorem r35709 : OptReplay.Span certDb 35709 35710 :=
  OptReplay.advanceRup certDb 35709 [(382,383), (4553,319), (4561,303), (7497,512)] (by decide +kernel)
private theorem r35710 : OptReplay.Span certDb 35710 35711 :=
  OptReplay.advanceRup certDb 35710 [(672,331), (34781,259), (26663,512)] (by decide +kernel)
private theorem r35711 : OptReplay.Span certDb 35711 35712 :=
  OptReplay.advanceRup certDb 35711 [(1189,43), (1121,107), (7179,59), (7307,512)] (by decide +kernel)
private theorem r35712 : OptReplay.Span certDb 35712 35713 :=
  OptReplay.advanceRup certDb 35712 [(1013,177), (885,233), (7401,182), (7435,238), (35636,512)] (by decide +kernel)
private theorem r35713 : OptReplay.Span certDb 35713 35714 :=
  OptReplay.advanceRup certDb 35713 [(1089,23), (1234,148), (874,237), (1009,157), (1261,110), (1237,30), (6492,512)] (by decide +kernel)
private theorem r35714 : OptReplay.Span certDb 35714 35715 :=
  OptReplay.advanceRup certDb 35714 [(33606,79), (34111,63), (6757,47), (1249,204), (33377,23), (1243,172), (1234,148), (6173,512)] (by decide +kernel)
private theorem r35715 : OptReplay.Span certDb 35715 35716 :=
  OptReplay.advanceRup certDb 35715 [(35714,31), (1237,156), (34330,39), (5701,165), (1240,512)] (by decide +kernel)
private theorem r35716 : OptReplay.Span certDb 35716 35717 :=
  OptReplay.advanceRup certDb 35716 [(35713,119), (1264,244), (35715,111), (1261,236), (873,173), (5651,165), (1243,46), (1240,38), (1212,512)] (by decide +kernel)
private theorem r35717 : OptReplay.Span certDb 35717 35718 :=
  OptReplay.advanceRup certDb 35717 [(5650,181), (5651,165), (8895,102), (1240,38), (34845,512)] (by decide +kernel)
private theorem r35718 : OptReplay.Span certDb 35718 35719 :=
  OptReplay.advanceRup certDb 35718 [(873,173), (871,197), (874,149), (35426,213), (1243,46), (1234,22), (7354,132), (5840,229), (35717,245), (1264,118), (34610,205), (6556,79), (1249,512)] (by decide +kernel)
private theorem r35719 : OptReplay.Span certDb 35719 35720 :=
  OptReplay.advanceRup certDb 35719 [(1079,23), (1234,148), (33431,30), (6485,79), (6477,95), (1249,204), (1255,220), (6062,512)] (by decide +kernel)
private theorem r35720 : OptReplay.Span certDb 35720 35721 :=
  OptReplay.advanceRup certDb 35720 [(1007,181), (33431,30), (5670,229), (35109,103), (8895,512)] (by decide +kernel)
private theorem r35721 : OptReplay.Span certDb 35721 35722 :=
  OptReplay.advanceRup certDb 35721 [(1114,63), (6739,79), (32787,38), (33398,512)] (by decide +kernel)
private theorem r35722 : OptReplay.Span certDb 35722 35723 :=
  OptReplay.advanceRup certDb 35722 [(35716,55), (35718,237), (1261,110), (35719,119), (1264,244), (35720,149), (1234,22), (35721,31), (1237,156), (5701,165), (5669,229), (1006,181), (1240,38), (8895,102), (35110,512)] (by decide +kernel)
private theorem r35723 : OptReplay.Span certDb 35723 35724 :=
  OptReplay.advanceRup certDb 35723 [(35413,87), (1114,23), (28772,71), (1234,148), (7272,6), (6753,39), (25742,15), (6755,31), (1240,164), (23547,103), (1237,156), (6208,173), (6074,221), (7299,118), (1243,46), (1255,94), (6527,512)] (by decide +kernel)
private theorem r35724 : OptReplay.Span certDb 35724 35725 :=
  OptReplay.advanceRup certDb 35724 [(5882,173), (5860,221), (5873,205), (1243,46), (1255,94), (1249,78), (6521,512)] (by decide +kernel)
private theorem r35725 : OptReplay.Span certDb 35725 35726 :=
  OptReplay.advanceRup certDb 35725 [(35724,157), (1237,30), (6566,39), (32550,95), (6568,15), (1240,164), (34078,512)] (by decide +kernel)
private theorem r35726 : OptReplay.Span certDb 35726 35727 :=
  OptReplay.advanceRup certDb 35726 [(35722,189), (1246,62), (35723,111), (1261,236), (35725,149), (1234,22), (6567,39), (6514,103), (6221,127), (6564,47), (17595,512)] (by decide +kernel)
private theorem r35727 : OptReplay.Span certDb 35727 35728 :=
  OptReplay.advanceRup certDb 35727 [(1240,164), (7299,102), (5646,205), (6879,79), (1249,512)] (by decide +kernel)
private theorem r35728 : OptReplay.Span certDb 35728 35729 :=
  OptReplay.advanceRup certDb 35728 [(35722,189), (1246,62), (35723,111), (1261,236), (35726,119), (1264,244), (828,149), (1234,22), (35727,38), (34843,7), (6899,103), (1193,71), (17629,157), (7321,78), (1237,30), (20453,512)] (by decide +kernel)
private theorem r35729 : OptReplay.Span certDb 35729 35730 :=
  OptReplay.advanceRup certDb 35729 [(35722,189), (1246,62), (35728,54), (1200,47), (1201,39), (34111,31), (1243,172), (1240,164), (1237,156), (5992,229), (17266,221), (6208,149), (6175,205), (1255,94), (1234,22), (1249,78), (6988,512)] (by decide +kernel)
private theorem r35730 : OptReplay.Span certDb 35730 35731 :=
  OptReplay.advanceRup certDb 35730 [(7375,182), (35729,246), (821,215), (816,231), (35429,512)] (by decide +kernel)
private theorem r35731 : OptReplay.Span certDb 35731 35732 :=
  OptReplay.advanceRup certDb 35731 [(6145,209), (8550,129), (13996,512)] (by decide +kernel)
private theorem r35732 : OptReplay.Span certDb 35732 35733 :=
  OptReplay.advanceRup certDb 35732 [(35730,190), (5363,231), (7414,198), (6105,215), (35452,212), (35457,111), (1261,236), (35458,149), (1234,22), (35460,119), (1264,244), (5643,189), (827,229), (832,221), (835,181), (5644,173), (5642,197), (5641,205), (1255,94), (7387,164), (7374,156), (1243,46), (1249,78), (35028,63), (7140,71), (33078,512)] (by decide +kernel)
private theorem r35733 : OptReplay.Span certDb 35733 35734 :=
  OptReplay.advanceRup certDb 35733 [(35731,185), (14065,232), (5908,209), (5927,129), (13996,512)] (by decide +kernel)
private theorem r35734 : OptReplay.Span certDb 35734 35735 :=
  OptReplay.advanceRup certDb 35734 [(850,241), (6003,225), (7382,512)] (by decide +kernel)
private theorem r35735 : OptReplay.Span certDb 35735 35736 :=
  OptReplay.advanceRup certDb 35735 [(35636,183), (856,231), (5567,247), (7388,512)] (by decide +kernel)
private theorem r35736 : OptReplay.Span certDb 35736 35737 :=
  OptReplay.advanceRup certDb 35736 [(35309,183), (7398,214), (35431,199), (7414,230), (5357,255), (5955,191), (7399,512)] (by decide +kernel)
private theorem r35737 : OptReplay.Span certDb 35737 35738 :=
  OptReplay.advanceRup certDb 35737 [(6013,225), (21778,137), (7431,230), (7360,142), (34884,512)] (by decide +kernel)
private theorem r35738 : OptReplay.Span certDb 35738 35739 :=
  OptReplay.advanceRup certDb 35738 [(978,143), (5625,247), (7367,512)] (by decide +kernel)
private theorem r35739 : OptReplay.Span certDb 35739 35740 :=
  OptReplay.advanceRup certDb 35739 [(5508,177), (801,169), (5501,209), (7392,512)] (by decide +kernel)
private theorem r35740 : OptReplay.Span certDb 35740 35741 :=
  OptReplay.advanceRup certDb 35740 [(7443,248), (35739,233), (14065,184), (1013,177), (809,169), (5544,209), (7392,512)] (by decide +kernel)
private theorem r35741 : OptReplay.Span certDb 35741 35742 :=
  OptReplay.advanceRup certDb 35741 [(7503,352), (19542,305), (7435,238), (7401,182), (35636,512)] (by decide +kernel)
private theorem r35742 : OptReplay.Span certDb 35742 35743 :=
  OptReplay.advanceRup certDb 35742 [(35636,183), (764,191), (5347,159), (7375,512)] (by decide +kernel)
private theorem r35743 : OptReplay.Span certDb 35743 35744 :=
  OptReplay.advanceRup certDb 35743 [(5896,161), (5894,177), (7381,166), (7401,182), (35309,512)] (by decide +kernel)
private theorem r35744 : OptReplay.Span certDb 35744 35745 :=
  OptReplay.advanceRup certDb 35744 [(1087,87), (6564,63), (1089,55), (6556,79), (1252,212), (1246,188), (1249,204), (35541,31), (33513,512)] (by decide +kernel)
private theorem r35745 : OptReplay.Span certDb 35745 35746 :=
  OptReplay.advanceRup certDb 35745 [(1249,204), (33469,39), (6117,165), (1240,512)] (by decide +kernel)
private theorem r35746 : OptReplay.Span certDb 35746 35747 :=
  OptReplay.advanceRup certDb 35746 [(1185,55), (1246,188), (34845,103), (6989,95), (1258,228), (22849,236), (19228,512)] (by decide +kernel)
private theorem r35747 : OptReplay.Span certDb 35747 35748 :=
  OptReplay.advanceRup certDb 35747 [(35744,119), (1246,188), (35418,111), (35745,78), (7160,31), (7140,71), (35746,39), (1240,164), (20166,127), (35700,245), (933,221), (5461,253), (16486,512)] (by decide +kernel)
private theorem r35748 : OptReplay.Span certDb 35748 35749 :=
  OptReplay.advanceRup certDb 35748 [(862,191), (35744,119), (35636,183), (7388,246), (35747,62), (1200,55), (23557,94), (1057,127), (7150,79), (7004,7), (1114,111), (1152,39), (26696,71), (32550,31), (1249,204), (32979,245), (33837,512)] (by decide +kernel)
private theorem r35749 : OptReplay.Span certDb 35749 35750 :=
  OptReplay.advanceRup certDb 35749 [(35638,78), (35483,512)] (by decide +kernel)
private theorem r35750 : OptReplay.Span certDb 35750 35751 :=
  OptReplay.advanceRup certDb 35750 [(862,191), (35744,119), (35749,87), (1252,212), (35748,512)] (by decide +kernel)
private theorem r35751 : OptReplay.Span certDb 35751 35752 :=
  OptReplay.advanceRup certDb 35751 [(1114,111), (6986,95), (35424,237), (6879,103), (7330,126), (1255,220), (26757,38), (1258,228), (6312,71), (6315,55), (33221,30), (927,197), (35089,512)] (by decide +kernel)
private theorem r35752 : OptReplay.Span certDb 35752 35753 :=
  OptReplay.advanceRup certDb 35752 [(34277,71), (6908,103), (7015,95), (1258,228), (1255,220), (33675,237), (927,197), (35089,512)] (by decide +kernel)
private theorem r35753 : OptReplay.Span certDb 35753 35754 :=
  OptReplay.advanceRup certDb 35753 [(1255,220), (22849,236), (5849,512)] (by decide +kernel)
private theorem r35754 : OptReplay.Span certDb 35754 35755 :=
  OptReplay.advanceRup certDb 35754 [(1246,188), (35753,94), (6857,103), (7011,55), (1258,228), (19228,237), (32980,196), (6123,157), (5971,181), (8886,512)] (by decide +kernel)
private theorem r35755 : OptReplay.Span certDb 35755 35756 :=
  OptReplay.advanceRup certDb 35755 [(35754,70), (1147,95), (1131,103), (7137,55), (1255,220), (1258,228), (5962,157), (5960,181), (8886,512)] (by decide +kernel)
private theorem r35756 : OptReplay.Span certDb 35756 35757 :=
  OptReplay.advanceRup certDb 35756 [(35636,183), (7388,246), (862,191), (7375,158), (35751,63), (35418,111), (7309,126), (24109,38), (35752,31), (35755,512)] (by decide +kernel)
private theorem r35757 : OptReplay.Span certDb 35757 35758 :=
  OptReplay.advanceRup certDb 35757 [(35756,79), (1249,204), (7308,54), (926,221), (26755,39), (1255,94), (1240,164), (23556,15), (5969,229), (7271,6), (1258,102), (6904,512)] (by decide +kernel)
private theorem r35758 : OptReplay.Span certDb 35758 35759 :=
  OptReplay.advanceRup certDb 35758 [(35749,87), (1252,212), (35757,512)] (by decide +kernel)
private theorem r35759 : OptReplay.Span certDb 35759 35760 :=
  OptReplay.advanceRup certDb 35759 [(35636,183), (7388,246), (862,191), (7375,158), (35750,47), (35758,118), (1087,87), (1079,111), (1089,55), (26753,78), (1252,212), (6507,103), (6522,95), (6552,71), (6558,31), (1258,228), (1255,220), (33221,236), (5829,512)] (by decide +kernel)
private theorem r35760 : OptReplay.Span certDb 35760 35761 :=
  OptReplay.advanceRup certDb 35760 [(5851,237), (786,253), (6053,189), (7397,512)] (by decide +kernel)
private theorem r35761 : OptReplay.Span certDb 35761 35762 :=
  OptReplay.advanceRup certDb 35761 [(35558,173), (35760,221), (1255,94), (6520,55), (1047,127), (1148,31), (6497,103), (22562,39), (1258,228), (34337,512)] (by decide +kernel)
private theorem r35762 : OptReplay.Span certDb 35762 35763 :=
  OptReplay.advanceRup certDb 35762 [(6119,189), (926,221), (5970,229), (1246,62), (1255,94), (1258,102), (6499,512)] (by decide +kernel)
private theorem r35763 : OptReplay.Span certDb 35763 35764 :=
  OptReplay.advanceRup certDb 35763 [(35762,205), (1249,78), (35558,173), (35761,86), (35760,221), (34619,95), (1255,512)] (by decide +kernel)
private theorem r35764 : OptReplay.Span certDb 35764 35765 :=
  OptReplay.advanceRup certDb 35764 [(1086,55), (6502,103), (6478,111), (6536,31), (6535,39), (1167,71), (1258,228), (1240,164), (33221,236), (5831,512)] (by decide +kernel)
private theorem r35765 : OptReplay.Span certDb 35765 35766 :=
  OptReplay.advanceRup certDb 35765 [(35763,213), (1252,86), (1086,55), (34619,95), (1255,220), (35764,79), (1249,204), (929,157), (6062,189), (6064,181), (1246,62), (8886,30), (6543,512)] (by decide +kernel)
private theorem r35766 : OptReplay.Span certDb 35766 35767 :=
  OptReplay.advanceRup certDb 35766 [(27312,307), (29138,512)] (by decide +kernel)
private theorem r35767 : OptReplay.Span certDb 35767 35768 :=
  OptReplay.advanceRup certDb 35767 [(25186,426), (2015,459), (27828,491), (35353,419), (7508,456), (7520,488), (7478,416), (2068,512)] (by decide +kernel)
private theorem r35768 : OptReplay.Span certDb 35768 35769 :=
  OptReplay.advanceRup certDb 35768 [(23487,99), (21536,51), (7336,354), (7312,306), (24878,512)] (by decide +kernel)
private theorem r35769 : OptReplay.Span certDb 35769 35770 :=
  OptReplay.advanceRup certDb 35769 [(1245,442), (1263,498), (31654,468), (24935,452), (24256,475), (261,405), (35060,477), (1254,512)] (by decide +kernel)
private theorem r35770 : OptReplay.Span certDb 35770 35771 :=
  OptReplay.advanceRup certDb 35770 [(6969,55), (31793,7), (32550,31), (6710,111), (35363,512)] (by decide +kernel)
private theorem r35771 : OptReplay.Span certDb 35771 35772 :=
  OptReplay.advanceRup certDb 35771 [(24611,71), (1053,127), (35770,63), (7309,110), (32819,229), (6689,103), (1258,512)] (by decide +kernel)
private theorem r35772 : OptReplay.Span certDb 35772 35773 :=
  OptReplay.advanceRup certDb 35772 [(35636,183), (814,247), (5826,167), (7388,512)] (by decide +kernel)
private theorem r35773 : OptReplay.Span certDb 35773 35774 :=
  OptReplay.advanceRup certDb 35773 [(1249,204), (959,173), (5660,229), (780,253), (5641,237), (5685,157), (5684,165), (7355,132), (7397,188), (1237,30), (1240,38), (8568,141), (32550,95), (7232,15), (34379,512)] (by decide +kernel)
private theorem r35774 : OptReplay.Span certDb 35774 35775 :=
  OptReplay.advanceRup certDb 35774 [(7281,110), (7282,30), (6730,55), (6731,7), (1050,127), (23547,103), (7085,47), (33862,512)] (by decide +kernel)
private theorem r35775 : OptReplay.Span certDb 35775 35776 :=
  OptReplay.advanceRup certDb 35775 [(35279,103), (18449,512)] (by decide +kernel)
private theorem r35776 : OptReplay.Span certDb 35776 35777 :=
  OptReplay.advanceRup certDb 35776 [(2439,457), (27702,401), (2074,497), (24377,512)] (by decide +kernel)
private theorem r35777 : OptReplay.Span certDb 35777 35778 :=
  OptReplay.advanceRup certDb 35777 [(23136,477), (23128,512)] (by decide +kernel)
private theorem r35778 : OptReplay.Span certDb 35778 35779 :=
  OptReplay.advanceRup certDb 35778 [(13939,2), (23488,11), (1076,43), (6461,59), (6467,51), (33940,35), (7298,512)] (by decide +kernel)
private theorem r35779 : OptReplay.Span certDb 35779 35780 :=
  OptReplay.advanceRup certDb 35779 [(1101,115), (25150,11), (1211,27), (28106,512)] (by decide +kernel)
private theorem r35780 : OptReplay.Span certDb 35780 35781 :=
  OptReplay.advanceRup certDb 35780 [(34781,283), (31791,307), (13959,512)] (by decide +kernel)
private theorem r35781 : OptReplay.Span certDb 35781 35782 :=
  OptReplay.advanceRup certDb 35781 [(13939,2), (1068,99), (6387,107), (6427,91), (1199,67), (35778,512)] (by decide +kernel)
private theorem r35782 : OptReplay.Span certDb 35782 35783 :=
  OptReplay.advanceRup certDb 35782 [(1068,99), (23488,11), (1076,43), (6467,51), (6387,107), (6427,91), (1199,67), (6461,59), (7298,34), (33940,512)] (by decide +kernel)
private theorem r35783 : OptReplay.Span certDb 35783 35784 :=
  OptReplay.advanceRup certDb 35783 [(31791,307), (3529,363), (7312,50), (7339,106), (35076,512)] (by decide +kernel)
private theorem r35784 : OptReplay.Span certDb 35784 35785 :=
  OptReplay.advanceRup certDb 35784 [(325,421), (321,437), (25834,484), (26064,412), (2574,512)] (by decide +kernel)
private theorem r35785 : OptReplay.Span certDb 35785 35786 :=
  OptReplay.advanceRup certDb 35785 [(7279,114), (22672,501), (7287,58), (34567,499), (34536,509), (35784,429), (1242,426), (32745,405), (27415,467), (28426,491), (1233,402), (1251,468), (34466,411), (1260,492), (32777,484), (1236,412), (2263,512)] (by decide +kernel)
private theorem r35786 : OptReplay.Span certDb 35786 35787 :=
  OptReplay.advanceRup certDb 35786 [(34536,509), (7279,114), (22672,501), (35785,460), (32746,436), (21317,512)] (by decide +kernel)
private theorem r35787 : OptReplay.Span certDb 35787 35788 :=
  OptReplay.advanceRup certDb 35787 [(21868,507), (27415,427), (7524,504), (7488,424), (67,512)] (by decide +kernel)
private theorem r35788 : OptReplay.Span certDb 35788 35789 :=
  OptReplay.advanceRup certDb 35788 [(708,315), (723,299), (7492,512)] (by decide +kernel)
private theorem r35789 : OptReplay.Span certDb 35789 35790 :=
  OptReplay.advanceRup certDb 35789 [(1072,43), (35071,11), (6369,75), (25274,512)] (by decide +kernel)
private theorem r35790 : OptReplay.Span certDb 35790 35791 :=
  OptReplay.advanceRup certDb 35790 [(31433,67), (6401,99), (34984,512)] (by decide +kernel)
private theorem r35791 : OptReplay.Span certDb 35791 35792 :=
  OptReplay.advanceRup certDb 35791 [(1070,59), (31613,512)] (by decide +kernel)
private theorem r35792 : OptReplay.Span certDb 35792 35793 :=
  OptReplay.advanceRup certDb 35792 [(35791,91), (1063,115), (1072,43), (1068,99), (23488,11), (34678,75), (34362,512)] (by decide +kernel)
private theorem r35793 : OptReplay.Span certDb 35793 35794 :=
  OptReplay.advanceRup certDb 35793 [(34431,38), (33537,31), (33532,512)] (by decide +kernel)
private theorem r35794 : OptReplay.Span certDb 35794 35795 :=
  OptReplay.advanceRup certDb 35794 [(7286,274), (13954,370), (3504,512)] (by decide +kernel)
private theorem r35795 : OptReplay.Span certDb 35795 35796 :=
  OptReplay.advanceRup certDb 35795 [(34957,451), (35353,499), (28426,491), (7502,448), (7522,496), (7520,488), (23590,512)] (by decide +kernel)
private theorem r35796 : OptReplay.Span certDb 35796 35797 :=
  OptReplay.advanceRup certDb 35796 [(28597,507), (1239,420), (31435,461), (350,397), (1248,458), (7359,392), (23233,491), (35658,489), (7520,512)] (by decide +kernel)
private theorem r35797 : OptReplay.Span certDb 35797 35798 :=
  OptReplay.advanceRup certDb 35797 [(814,247), (1086,55), (35587,47), (6505,103), (6547,15), (7309,110), (34556,70), (25642,512)] (by decide +kernel)
private theorem r35798 : OptReplay.Span certDb 35798 35799 :=
  OptReplay.advanceRup certDb 35798 [(35797,31), (32667,512)] (by decide +kernel)
private theorem r35799 : OptReplay.Span certDb 35799 35800 :=
  OptReplay.advanceRup certDb 35799 [(1048,127), (35798,512)] (by decide +kernel)
private theorem r35800 : OptReplay.Span certDb 35800 35801 :=
  OptReplay.advanceRup certDb 35800 [(35792,83), (1076,43), (6376,75), (35076,51), (7306,512)] (by decide +kernel)
private theorem r35801 : OptReplay.Span certDb 35801 35802 :=
  OptReplay.advanceRup certDb 35801 [(23488,123), (21536,51), (21564,74), (22115,114), (1221,43), (7312,306), (1121,107), (1105,19), (7307,58), (7339,362), (7286,274), (7183,35), (4420,291), (7296,512)] (by decide +kernel)
private theorem r35802 : OptReplay.Span certDb 35802 35803 :=
  OptReplay.advanceRup certDb 35802 [(535,267), (3509,347), (28379,512)] (by decide +kernel)
private theorem r35803 : OptReplay.Span certDb 35803 35804 :=
  OptReplay.advanceRup certDb 35803 [(1184,83), (6850,43), (6826,75), (7306,512)] (by decide +kernel)
private theorem r35804 : OptReplay.Span certDb 35804 35805 :=
  OptReplay.advanceRup certDb 35804 [(7296,290), (35322,346), (31822,512)] (by decide +kernel)
private theorem r35805 : OptReplay.Span certDb 35805 35806 :=
  OptReplay.advanceRup certDb 35805 [(35332,445), (35340,512)] (by decide +kernel)
private theorem r35806 : OptReplay.Span certDb 35806 35807 :=
  OptReplay.advanceRup certDb 35806 [(1214,43), (1141,99), (7124,83), (7257,27), (7259,19), (1102,115), (6838,59), (7280,90), (35326,419), (35805,512)] (by decide +kernel)
private theorem r35807 : OptReplay.Span certDb 35807 35808 :=
  OptReplay.advanceRup certDb 35807 [(3518,363), (32916,512)] (by decide +kernel)
private theorem r35808 : OptReplay.Span certDb 35808 35809 :=
  OptReplay.advanceRup certDb 35808 [(5684,245), (1264,118), (26753,46), (35588,512)] (by decide +kernel)
private theorem r35809 : OptReplay.Span certDb 35809 35810 :=
  OptReplay.advanceRup certDb 35809 [(34833,31), (34842,512)] (by decide +kernel)
private theorem r35810 : OptReplay.Span certDb 35810 35811 :=
  OptReplay.advanceRup certDb 35810 [(26755,55), (35809,512)] (by decide +kernel)
private theorem r35811 : OptReplay.Span certDb 35811 35812 :=
  OptReplay.advanceRup certDb 35811 [(35808,165), (1240,38), (35810,512)] (by decide +kernel)
private theorem r35812 : OptReplay.Span certDb 35812 35813 :=
  OptReplay.advanceRup certDb 35812 [(33606,55), (6576,119), (1224,15), (6739,111), (7151,63), (7142,71), (7015,95), (7160,47), (6908,103), (33674,512)] (by decide +kernel)
private theorem r35813 : OptReplay.Span certDb 35813 35814 :=
  OptReplay.advanceRup certDb 35813 [(1087,119), (35483,512)] (by decide +kernel)
private theorem r35814 : OptReplay.Span certDb 35814 35815 :=
  OptReplay.advanceRup certDb 35814 [(35813,87), (1240,164), (24102,55), (7299,102), (5689,189), (28826,63), (1246,512)] (by decide +kernel)
private theorem r35815 : OptReplay.Span certDb 35815 35816 :=
  OptReplay.advanceRup certDb 35815 [(35813,87), (1264,244), (835,181), (35814,38), (35812,31), (1237,156), (22848,189), (5663,229), (1246,62), (6879,103), (1201,55), (8895,512)] (by decide +kernel)
private theorem r35816 : OptReplay.Span certDb 35816 35817 :=
  OptReplay.advanceRup certDb 35816 [(1246,188), (1006,181), (934,221), (6123,197), (8895,228), (16480,164), (21600,512)] (by decide +kernel)
private theorem r35817 : OptReplay.Span certDb 35817 35818 :=
  OptReplay.advanceRup certDb 35817 [(5826,167), (5814,215), (5827,159), (21804,222), (814,247), (861,199), (35813,87), (1252,212), (35815,118), (1079,111), (1089,55), (6556,47), (6507,103), (6522,95), (6552,71), (6558,31), (1237,156), (35816,62), (7153,15), (6567,39), (6221,127), (34088,237), (34054,512)] (by decide +kernel)
private theorem r35818 : OptReplay.Span certDb 35818 35819 :=
  OptReplay.advanceRup certDb 35818 [(7336,354), (3546,323), (3540,339), (7328,82), (28434,363), (1177,75), (13987,512)] (by decide +kernel)
private theorem r35819 : OptReplay.Span certDb 35819 35820 :=
  OptReplay.advanceRup certDb 35819 [(18505,27), (6775,3), (24489,512)] (by decide +kernel)
private theorem r35820 : OptReplay.Span certDb 35820 35821 :=
  OptReplay.advanceRup certDb 35820 [(35076,123), (7345,378), (35818,98), (1118,67), (19885,35), (6776,59), (7296,290), (7298,90), (35819,83), (7328,338), (3583,283), (3575,323), (24023,307), (13959,18), (6781,512)] (by decide +kernel)
private theorem r35821 : OptReplay.Span certDb 35821 35822 :=
  OptReplay.advanceRup certDb 35821 [(35818,98), (35802,307), (3514,339), (3527,283), (1095,115), (7328,82), (28434,355), (1182,19), (7279,10), (13959,58), (21536,3), (6405,123), (13940,512)] (by decide +kernel)
private theorem r35822 : OptReplay.Span certDb 35822 35823 :=
  OptReplay.advanceRup certDb 35822 [(1141,35), (6405,59), (7296,290), (13983,298), (4423,512)] (by decide +kernel)
private theorem r35823 : OptReplay.Span certDb 35823 35824 :=
  OptReplay.advanceRup certDb 35823 [(35820,107), (7339,362), (535,267), (35821,379), (7345,122), (35822,99), (7336,354), (4364,283), (4362,291), (4350,339), (7450,298), (7296,34), (7328,82), (4419,307), (6436,59), (1182,19), (13959,512)] (by decide +kernel)
private theorem r35824 : OptReplay.Span certDb 35824 35825 :=
  OptReplay.advanceRup certDb 35824 [(651,339), (724,283), (7345,122), (7452,354), (31147,267), (35791,91), (24878,323), (29321,291), (23648,298), (7296,34), (4419,363), (6440,11), (7339,106), (20412,99), (6369,75), (34365,512)] (by decide +kernel)
private theorem r35825 : OptReplay.Span certDb 35825 35826 :=
  OptReplay.advanceRup certDb 35825 [(3546,323), (20431,512)] (by decide +kernel)
private theorem r35826 : OptReplay.Span certDb 35826 35827 :=
  OptReplay.advanceRup certDb 35826 [(7273,6), (35823,51), (7312,306), (724,283), (651,339), (7328,82), (35824,378), (35802,363), (7339,106), (35825,355), (7336,98), (18505,27), (6775,3), (35789,123), (13940,512)] (by decide +kernel)
private theorem r35827 : OptReplay.Span certDb 35827 35828 :=
  OptReplay.advanceRup certDb 35827 [(6935,35), (6774,107), (7296,290), (7339,362), (3519,512)] (by decide +kernel)
private theorem r35828 : OptReplay.Span certDb 35828 35829 :=
  OptReplay.advanceRup certDb 35828 [(35827,83), (7328,338), (3575,291), (3512,363), (7296,34), (7339,106), (19885,512)] (by decide +kernel)
private theorem r35829 : OptReplay.Span certDb 35829 35830 :=
  OptReplay.advanceRup certDb 35829 [(31790,322), (35828,99), (7336,354), (23638,299), (3537,339), (28434,363), (13981,74), (7328,82), (7339,106), (34678,3), (6369,123), (6824,27), (7270,512)] (by decide +kernel)
private theorem r35830 : OptReplay.Span certDb 35830 35831 :=
  OptReplay.advanceRup certDb 35830 [(23638,299), (29321,291), (7450,266), (29172,338), (25619,323), (23352,314), (35781,82), (4412,363), (7339,106), (6385,27), (35789,512)] (by decide +kernel)
private theorem r35831 : OptReplay.Span certDb 35831 35832 :=
  OptReplay.advanceRup certDb 35831 [(6935,35), (35791,91), (24608,512)] (by decide +kernel)
private theorem r35832 : OptReplay.Span certDb 35832 35833 :=
  OptReplay.advanceRup certDb 35832 [(7312,306), (35829,379), (7345,122), (35830,355), (7336,98), (35831,83), (7328,338), (35781,322), (25618,512)] (by decide +kernel)
private theorem r35833 : OptReplay.Span certDb 35833 35834 :=
  OptReplay.advanceRup certDb 35833 [(1182,83), (35076,107), (6409,99), (35781,322), (7339,362), (7336,354), (526,512)] (by decide +kernel)
private theorem r35834 : OptReplay.Span certDb 35834 35835 :=
  OptReplay.advanceRup certDb 35834 [(1182,83), (3539,291), (3537,323), (7296,34), (13939,2), (7259,512)] (by decide +kernel)
private theorem r35835 : OptReplay.Span certDb 35835 35836 :=
  OptReplay.advanceRup certDb 35835 [(35832,50), (1182,83), (7328,338), (35833,123), (7345,378), (35834,355), (7336,98), (6963,3), (35828,323), (13939,512)] (by decide +kernel)
private theorem r35836 : OptReplay.Span certDb 35836 35837 :=
  OptReplay.advanceRup certDb 35836 [(35826,275), (7286,18), (35835,512)] (by decide +kernel)
private theorem r35837 : OptReplay.Span certDb 35837 35838 :=
  OptReplay.advanceRup certDb 35837 [(7328,338), (32265,512)] (by decide +kernel)
private theorem r35838 : OptReplay.Span certDb 35838 35839 :=
  OptReplay.advanceRup certDb 35838 [(1063,115), (1067,27), (26562,35), (35789,107), (7296,290), (7339,362), (4427,512)] (by decide +kernel)
private theorem r35839 : OptReplay.Span certDb 35839 35840 :=
  OptReplay.advanceRup certDb 35839 [(7345,378), (34781,283), (24480,355), (13940,512)] (by decide +kernel)
private theorem r35840 : OptReplay.Span certDb 35840 35841 :=
  OptReplay.advanceRup certDb 35840 [(28439,67), (34984,512)] (by decide +kernel)
private theorem r35841 : OptReplay.Span certDb 35841 35842 :=
  OptReplay.advanceRup certDb 35841 [(724,283), (7345,378), (13940,354), (35825,512)] (by decide +kernel)
private theorem r35842 : OptReplay.Span certDb 35842 35843 :=
  OptReplay.advanceRup certDb 35842 [(16942,507), (27802,500), (23233,491), (21,469), (28465,493), (1260,512)] (by decide +kernel)
private theorem r35843 : OptReplay.Span certDb 35843 35844 :=
  OptReplay.advanceRup certDb 35843 [(1192,75), (7320,66), (28458,512)] (by decide +kernel)
private theorem r35844 : OptReplay.Span certDb 35844 35845 :=
  OptReplay.advanceRup certDb 35844 [(26606,428), (260,512)] (by decide +kernel)
private theorem r35845 : OptReplay.Span certDb 35845 35846 :=
  OptReplay.advanceRup certDb 35845 [(4387,323), (4392,275), (13939,512)] (by decide +kernel)
private theorem r35846 : OptReplay.Span certDb 35846 35847 :=
  OptReplay.advanceRup certDb 35846 [(3512,323), (3514,275), (13939,512)] (by decide +kernel)
private theorem r35847 : OptReplay.Span certDb 35847 35848 :=
  OptReplay.advanceRup certDb 35847 [(35071,123), (26203,91), (35067,115), (7329,512)] (by decide +kernel)
private theorem r35848 : OptReplay.Span certDb 35848 35849 :=
  OptReplay.advanceRup certDb 35848 [(1245,442), (35769,500), (34084,499), (34060,512)] (by decide +kernel)
private theorem r35849 : OptReplay.Span certDb 35849 35850 :=
  OptReplay.advanceRup certDb 35849 [(34084,499), (34060,501), (1263,512)] (by decide +kernel)
private theorem r35850 : OptReplay.Span certDb 35850 35851 :=
  OptReplay.advanceRup certDb 35850 [(35071,123), (1227,27), (6774,99), (7270,512)] (by decide +kernel)
private theorem r35851 : OptReplay.Span certDb 35851 35852 :=
  OptReplay.advanceRup certDb 35851 [(25076,283), (3555,355), (13940,512)] (by decide +kernel)
private theorem r35852 : OptReplay.Span certDb 35852 35853 :=
  OptReplay.advanceRup certDb 35852 [(3514,339), (3527,283), (28434,355), (13940,512)] (by decide +kernel)
private theorem r35853 : OptReplay.Span certDb 35853 35854 :=
  OptReplay.advanceRup certDb 35853 [(3515,267), (35846,2), (7278,10), (21564,512)] (by decide +kernel)
private theorem r35854 : OptReplay.Span certDb 35854 35855 :=
  OptReplay.advanceRup certDb 35854 [(35779,59), (7032,91), (7307,42), (24249,512)] (by decide +kernel)
private theorem r35855 : OptReplay.Span certDb 35855 35856 :=
  OptReplay.advanceRup certDb 35855 [(17282,7), (7143,71), (7272,512)] (by decide +kernel)
private theorem r35856 : OptReplay.Span certDb 35856 35857 :=
  OptReplay.advanceRup certDb 35856 [(35855,15), (7281,110), (1108,71), (6738,7), (7272,512)] (by decide +kernel)
private theorem r35857 : OptReplay.Span certDb 35857 35858 :=
  OptReplay.advanceRup certDb 35857 [(35801,11), (1076,43), (1077,27), (35782,19), (25274,74), (7287,50), (6450,512)] (by decide +kernel)
private theorem r35858 : OptReplay.Span certDb 35858 35859 :=
  OptReplay.advanceRup certDb 35858 [(24540,267), (486,371), (26815,346), (13971,290), (4891,512)] (by decide +kernel)
private theorem r35859 : OptReplay.Span certDb 35859 35860 :=
  OptReplay.advanceRup certDb 35859 [(3508,347), (3525,267), (28379,307), (7278,10), (7312,50), (25387,512)] (by decide +kernel)
private theorem r35860 : OptReplay.Span certDb 35860 35861 :=
  OptReplay.advanceRup certDb 35860 [(1061,115), (26562,512)] (by decide +kernel)
private theorem r35861 : OptReplay.Span certDb 35861 35862 :=
  OptReplay.advanceRup certDb 35861 [(4685,267), (4362,363), (7278,10), (7339,106), (35071,512)] (by decide +kernel)
private theorem r35862 : OptReplay.Span certDb 35862 35863 :=
  OptReplay.advanceRup certDb 35862 [(1065,59), (20467,91), (19510,512)] (by decide +kernel)
private theorem r35863 : OptReplay.Span certDb 35863 35864 :=
  OptReplay.advanceRup certDb 35863 [(5624,247), (977,143), (14026,512)] (by decide +kernel)
private theorem r35864 : OptReplay.Span certDb 35864 35865 :=
  OptReplay.advanceRup certDb 35864 [(865,143), (814,247), (14026,512)] (by decide +kernel)
private theorem r35865 : OptReplay.Span certDb 35865 35866 :=
  OptReplay.advanceRup certDb 35865 [(1109,47), (6484,119), (6734,63), (1243,172), (1264,244), (1246,188), (5668,512)] (by decide +kernel)
private theorem r35866 : OptReplay.Span certDb 35866 35867 :=
  OptReplay.advanceRup certDb 35866 [(1264,244), (830,181), (8894,204), (899,157), (5660,213), (33548,221), (5664,173), (1237,30), (1252,86), (1255,94), (1243,46), (6977,512)] (by decide +kernel)
private theorem r35867 : OptReplay.Span certDb 35867 35868 :=
  OptReplay.advanceRup certDb 35867 [(6490,63), (6493,47), (1246,188), (1243,172), (32869,512)] (by decide +kernel)
private theorem r35868 : OptReplay.Span certDb 35868 35869 :=
  OptReplay.advanceRup certDb 35868 [(863,191), (814,247), (858,175), (33742,231), (1258,228), (35865,79), (35810,23), (5800,223), (5809,215), (5820,159), (35867,119), (1264,244), (35866,14), (830,181), (26750,95), (1216,47), (8894,204), (33763,512)] (by decide +kernel)
private theorem r35869 : OptReplay.Span certDb 35869 35870 :=
  OptReplay.advanceRup certDb 35869 [(35868,54), (1212,47), (34330,30), (7010,95), (35410,87), (34823,512)] (by decide +kernel)
private theorem r35870 : OptReplay.Span certDb 35870 35871 :=
  OptReplay.advanceRup certDb 35870 [(34916,31), (20160,87), (33718,512)] (by decide +kernel)
private theorem r35871 : OptReplay.Span certDb 35871 35872 :=
  OptReplay.advanceRup certDb 35871 [(1252,212), (33718,30), (5662,245), (6530,119), (1264,512)] (by decide +kernel)
private theorem r35872 : OptReplay.Span certDb 35872 35873 :=
  OptReplay.advanceRup certDb 35872 [(858,175), (1243,172), (33742,231), (1258,228), (34737,15), (7271,6), (35870,94), (35871,86), (23600,63), (6974,31), (1246,188), (1237,156), (35394,512)] (by decide +kernel)
private theorem r35873 : OptReplay.Span certDb 35873 35874 :=
  OptReplay.advanceRup certDb 35873 [(35869,39), (5800,223), (5809,215), (5820,159), (814,247), (861,199), (863,191), (35872,55), (7299,118), (1079,23), (34350,79), (25642,71), (30712,30), (7308,86), (25151,512)] (by decide +kernel)
private theorem r35874 : OptReplay.Span certDb 35874 35875 :=
  OptReplay.advanceRup certDb 35874 [(1051,127), (22803,87), (1109,79), (7299,118), (23915,63), (6476,95), (6494,7), (34197,512)] (by decide +kernel)
private theorem r35875 : OptReplay.Span certDb 35875 35876 :=
  OptReplay.advanceRup certDb 35875 [(5809,215), (5820,159), (33742,231), (814,247), (35869,39), (35873,46), (22803,87), (1252,212), (35874,54), (6757,31), (1200,63), (6491,119), (1237,156), (1264,244), (33061,512)] (by decide +kernel)
private theorem r35876 : OptReplay.Span certDb 35876 35877 :=
  OptReplay.advanceRup certDb 35876 [(5800,223), (858,175), (5809,215), (5820,159), (33742,231), (814,247), (863,191), (35875,102), (1106,79), (35109,31), (1237,156), (35359,94), (35394,189), (6690,63), (1246,512)] (by decide +kernel)
private theorem r35877 : OptReplay.Span certDb 35877 35878 :=
  OptReplay.advanceRup certDb 35877 [(1081,119), (6852,87), (1264,244), (35269,512)] (by decide +kernel)
private theorem r35878 : OptReplay.Span certDb 35878 35879 :=
  OptReplay.advanceRup certDb 35878 [(31822,347), (17188,512)] (by decide +kernel)
private theorem r35879 : OptReplay.Span certDb 35879 35880 :=
  OptReplay.advanceRup certDb 35879 [(33450,118), (35286,512)] (by decide +kernel)
private theorem r35880 : OptReplay.Span certDb 35880 35881 :=
  OptReplay.advanceRup certDb 35880 [(35273,221), (6500,95), (1255,512)] (by decide +kernel)
private theorem r35881 : OptReplay.Span certDb 35881 35882 :=
  OptReplay.advanceRup certDb 35881 [(6814,83), (6841,11), (7328,338), (7278,266), (3582,512)] (by decide +kernel)
private theorem r35882 : OptReplay.Span certDb 35882 35883 :=
  OptReplay.advanceRup certDb 35882 [(814,247), (34111,55), (6513,119), (32550,95), (6896,47), (1264,244), (35409,205), (33569,512)] (by decide +kernel)
private theorem r35883 : OptReplay.Span certDb 35883 35884 :=
  OptReplay.advanceRup certDb 35883 [(35876,111), (5800,223), (858,175), (5809,215), (5820,159), (33742,231), (814,247), (863,191), (35882,31), (35359,94), (23559,119), (6862,55), (6863,7), (1264,244), (35363,46), (33833,86), (6970,512)] (by decide +kernel)
private theorem r35884 : OptReplay.Span certDb 35884 35885 :=
  OptReplay.advanceRup certDb 35884 [(35018,133), (6057,213), (788,253), (1252,86), (8877,6), (20463,512)] (by decide +kernel)
private theorem r35885 : OptReplay.Span certDb 35885 35886 :=
  OptReplay.advanceRup certDb 35885 [(1148,95), (33606,55), (1258,228), (7151,39), (7068,87), (7134,71), (33605,127), (34146,252), (33987,512)] (by decide +kernel)
private theorem r35886 : OptReplay.Span certDb 35886 35887 :=
  OptReplay.advanceRup certDb 35886 [(1258,228), (814,247), (863,191), (1243,172), (35885,63), (1246,188), (7309,126), (5668,245), (6213,119), (1264,512)] (by decide +kernel)
private theorem r35887 : OptReplay.Span certDb 35887 35888 :=
  OptReplay.advanceRup certDb 35887 [(33606,55), (1148,95), (1255,220), (35886,46), (7161,7), (6318,127), (7149,63), (1169,87), (7159,39), (34197,512)] (by decide +kernel)
private theorem r35888 : OptReplay.Span certDb 35888 35889 :=
  OptReplay.advanceRup certDb 35888 [(1169,87), (1252,212), (5962,221), (5663,245), (1255,94), (1264,118), (6521,512)] (by decide +kernel)
private theorem r35889 : OptReplay.Span certDb 35889 35890 :=
  OptReplay.advanceRup certDb 35889 [(33742,231), (1258,228), (35876,111), (5800,223), (858,175), (5809,215), (5820,159), (814,247), (863,191), (35636,183), (35887,31), (1237,156), (903,181), (784,253), (35888,47), (1243,172), (5988,189), (5975,213), (5992,165), (1246,62), (1252,86), (35009,95), (1168,55), (7067,39), (1255,220), (16471,244), (5659,512)] (by decide +kernel)
private theorem r35890 : OptReplay.Span certDb 35890 35891 :=
  OptReplay.advanceRup certDb 35890 [(35800,3), (35071,11), (1065,59), (35076,51), (7267,258), (7278,266), (7315,314), (7312,306), (5271,512)] (by decide +kernel)
private theorem r35891 : OptReplay.Span certDb 35891 35892 :=
  OptReplay.advanceRup certDb 35891 [(6268,127), (6877,47), (6856,95), (1243,172), (1255,220), (35884,157), (1237,30), (1135,7), (20453,512)] (by decide +kernel)
private theorem r35892 : OptReplay.Span certDb 35892 35893 :=
  OptReplay.advanceRup certDb 35892 [(1255,220), (28600,47), (6052,173), (1243,512)] (by decide +kernel)
private theorem r35893 : OptReplay.Span certDb 35893 35894 :=
  OptReplay.advanceRup certDb 35893 [(782,253), (873,173), (5643,245), (1264,246), (33835,132), (33077,156), (35370,512)] (by decide +kernel)
private theorem r35894 : OptReplay.Span certDb 35894 35895 :=
  OptReplay.advanceRup certDb 35894 [(5602,223), (5624,175), (822,215), (1106,111), (1128,71), (24483,87), (1261,236), (1252,212), (35892,94), (5849,221), (1148,31), (6497,119), (6857,39), (6858,7), (6258,127), (35893,512)] (by decide +kernel)
private theorem r35895 : OptReplay.Span certDb 35895 35896 :=
  OptReplay.advanceRup certDb 35895 [(1148,31), (1145,87), (1237,156), (1252,212), (6127,173), (5839,237), (1243,46), (1261,110), (1109,512)] (by decide +kernel)
private theorem r35896 : OptReplay.Span certDb 35896 35897 :=
  OptReplay.advanceRup certDb 35896 [(5589,231), (5602,223), (5626,159), (5624,175), (822,215), (35894,103), (1258,228), (35895,95), (1255,220), (934,157), (5830,237), (1237,30), (1261,110), (6245,127), (6740,7), (33606,55), (1109,47), (1108,71), (6485,119), (6739,23), (32492,15), (33355,512)] (by decide +kernel)
private theorem r35897 : OptReplay.Span certDb 35897 35898 :=
  OptReplay.advanceRup certDb 35897 [(1255,220), (33290,205), (934,157), (5830,237), (5967,181), (1237,30), (1261,110), (8894,54), (34916,7), (6757,47), (6744,71), (35410,87), (33549,39), (32408,512)] (by decide +kernel)
private theorem r35898 : OptReplay.Span certDb 35898 35899 :=
  OptReplay.advanceRup certDb 35898 [(25132,421), (34535,501), (26327,512)] (by decide +kernel)
private theorem r35899 : OptReplay.Span certDb 35899 35900 :=
  OptReplay.advanceRup certDb 35899 [(24979,449), (242,393), (7502,450), (7460,394), (22749,512)] (by decide +kernel)
private theorem r35900 : OptReplay.Span certDb 35900 35901 :=
  OptReplay.advanceRup certDb 35900 [(34780,43), (1138,75), (33437,512)] (by decide +kernel)
private theorem r35901 : OptReplay.Span certDb 35901 35902 :=
  OptReplay.advanceRup certDb 35901 [(27317,426), (27415,467), (27344,498), (34043,419), (28486,483), (232,475), (34084,114), (23491,459), (22942,403), (34250,491), (1099,91), (26022,75), (18187,512)] (by decide +kernel)
private theorem r35902 : OptReplay.Span certDb 35902 35903 :=
  OptReplay.advanceRup certDb 35902 [(196,481), (19275,385), (7528,512)] (by decide +kernel)
private theorem r35903 : OptReplay.Span certDb 35903 35904 :=
  OptReplay.advanceRup certDb 35903 [(243,473), (312,401), (35186,417), (7426,476), (7369,404), (7380,420), (25673,512)] (by decide +kernel)
private theorem r35904 : OptReplay.Span certDb 35904 35905 :=
  OptReplay.advanceRup certDb 35904 [(29,509), (24221,501), (17797,461), (7438,496), (7415,456), (2140,512)] (by decide +kernel)
private theorem r35905 : OptReplay.Span certDb 35905 35906 :=
  OptReplay.advanceRup certDb 35905 [(2112,497), (32053,424), (32096,512)] (by decide +kernel)
private theorem r35906 : OptReplay.Span certDb 35906 35907 :=
  OptReplay.advanceRup certDb 35906 [(24979,457), (244,417), (23599,505), (7415,460), (7380,420), (288,437), (1950,501), (7400,432), (7438,496), (22420,481), (2117,409), (2112,385), (7528,512)] (by decide +kernel)
private theorem r35907 : OptReplay.Span certDb 35907 35908 :=
  OptReplay.advanceRup certDb 35907 [(224,445), (29,509), (288,437), (181,485), (34369,501), (17797,421), (7554,512)] (by decide +kernel)
private theorem r35908 : OptReplay.Span certDb 35908 35909 :=
  OptReplay.advanceRup certDb 35908 [(24221,501), (34445,469), (25132,445), (31661,508), (27726,493), (27729,512)] (by decide +kernel)
private theorem r35909 : OptReplay.Span certDb 35909 35910 :=
  OptReplay.advanceRup certDb 35909 [(242,457), (2841,401), (2837,425), (119,497), (7415,460), (7369,404), (7390,428), (7438,500), (1949,512)] (by decide +kernel)
private theorem r35910 : OptReplay.Span certDb 35910 35911 :=
  OptReplay.advanceRup certDb 35910 [(6689,87), (35109,31), (1252,212), (1237,156), (33087,54), (6127,173), (6700,47), (1243,512)] (by decide +kernel)
private theorem r35911 : OptReplay.Span certDb 35911 35912 :=
  OptReplay.advanceRup certDb 35911 [(1261,236), (871,197), (1006,181), (5839,229), (5870,205), (8894,54), (16483,70), (1081,119), (6260,127), (31332,512)] (by decide +kernel)
private theorem r35912 : OptReplay.Span certDb 35912 35913 :=
  OptReplay.advanceRup certDb 35912 [(32550,95), (34111,55), (35891,79), (6896,47), (6513,119), (7308,86), (35279,512)] (by decide +kernel)
private theorem r35913 : OptReplay.Span certDb 35913 35914 :=
  OptReplay.advanceRup certDb 35913 [(5589,231), (5602,223), (5626,159), (5624,175), (822,215), (34111,55), (32550,95), (35912,103), (1258,228), (5829,213), (1252,86), (33939,7), (33537,127), (7085,47), (7068,79), (33864,512)] (by decide +kernel)
private theorem r35914 : OptReplay.Span certDb 35914 35915 :=
  OptReplay.advanceRup certDb 35914 [(5632,191), (5589,231), (5602,223), (5626,159), (5624,175), (822,215), (35913,31), (1237,156), (29611,46), (788,253), (929,205), (5858,173), (5832,229), (5860,149), (1200,55), (1258,102), (35891,79), (34982,71), (34845,39), (6897,7), (35002,87), (35364,95), (32408,512)] (by decide +kernel)
private theorem r35915 : OptReplay.Span certDb 35915 35916 :=
  OptReplay.advanceRup certDb 35915 [(1050,127), (822,215), (788,253), (934,189), (7397,172), (6057,213), (35018,133), (1252,86), (33835,6), (6731,512)] (by decide +kernel)
private theorem r35916 : OptReplay.Span certDb 35916 35917 :=
  OptReplay.advanceRup certDb 35916 [(5632,191), (5589,231), (5602,223), (5626,159), (5624,175), (822,215), (35914,237), (1261,110), (1050,127), (28772,71), (35915,157), (1237,30), (34111,55), (32550,95), (35912,103), (6735,79), (6755,7), (23558,47), (33864,512)] (by decide +kernel)
private theorem r35917 : OptReplay.Span certDb 35917 35918 :=
  OptReplay.advanceRup certDb 35917 [(32550,31), (1237,156), (6690,103), (6714,79), (6710,87), (1258,228), (35364,172), (1252,212), (5975,512)] (by decide +kernel)
private theorem r35918 : OptReplay.Span certDb 35918 35919 :=
  OptReplay.advanceRup certDb 35918 [(7273,6), (7321,78), (33293,46), (6990,512)] (by decide +kernel)
private theorem r35919 : OptReplay.Span certDb 35919 35920 :=
  OptReplay.advanceRup certDb 35919 [(800,249), (5884,217), (5890,177), (5891,161), (841,241), (13998,128), (35208,512)] (by decide +kernel)
private theorem r35920 : OptReplay.Span certDb 35920 35921 :=
  OptReplay.advanceRup certDb 35920 [(16693,182), (7381,166), (35309,512)] (by decide +kernel)
private theorem r35921 : OptReplay.Span certDb 35921 35922 :=
  OptReplay.advanceRup certDb 35921 [(1255,94), (32550,31), (1237,156), (35024,127), (35891,79), (6499,119), (6862,55), (6863,7), (1264,244), (35365,253), (8877,132), (5649,197), (35021,512)] (by decide +kernel)
private theorem r35922 : OptReplay.Span certDb 35922 35923 :=
  OptReplay.advanceRup certDb 35922 [(1255,94), (32550,31), (1237,156), (26696,71), (1261,236), (35921,103), (1258,228), (7321,78), (781,253), (5844,173), (35022,512)] (by decide +kernel)
private theorem r35923 : OptReplay.Span certDb 35923 35924 :=
  OptReplay.advanceRup certDb 35923 [(1255,94), (32550,31), (1152,39), (1237,156), (1240,164), (35922,110), (6714,79), (6475,119), (6710,87), (1264,244), (35269,512)] (by decide +kernel)
private theorem r35924 : OptReplay.Span certDb 35924 35925 :=
  OptReplay.advanceRup certDb 35924 [(32550,31), (6690,103), (6710,87), (35294,229), (1258,512)] (by decide +kernel)
private theorem r35925 : OptReplay.Span certDb 35925 35926 :=
  OptReplay.advanceRup certDb 35925 [(1114,23), (6733,55), (35891,103), (6734,39), (7299,118), (34350,512)] (by decide +kernel)
private theorem r35926 : OptReplay.Span certDb 35926 35927 :=
  OptReplay.advanceRup certDb 35926 [(35309,167), (954,215), (1001,191), (6040,223), (975,175), (35923,220), (7389,198), (1114,23), (35924,95), (35925,79), (35359,30), (35276,119), (34111,55), (35912,103), (6754,15), (33548,205), (1264,244), (33570,512)] (by decide +kernel)
private theorem r35927 : OptReplay.Span certDb 35927 35928 :=
  OptReplay.advanceRup certDb 35927 [(35912,103), (1258,228), (19053,86), (827,245), (6543,119), (1264,512)] (by decide +kernel)
private theorem r35928 : OptReplay.Span certDb 35928 35929 :=
  OptReplay.advanceRup certDb 35928 [(35927,31), (35359,78), (1237,156), (35891,103), (5832,229), (1258,512)] (by decide +kernel)
private theorem r35929 : OptReplay.Span certDb 35929 35930 :=
  OptReplay.advanceRup certDb 35929 [(6040,223), (35309,167), (1001,191), (7389,198), (975,175), (954,215), (35923,220), (35926,111), (1261,236), (35928,94), (32550,31), (1152,39), (1237,156), (1240,164), (788,253), (929,205), (936,141), (5858,173), (5640,245), (6071,181), (35026,512)] (by decide +kernel)
private theorem r35930 : OptReplay.Span certDb 35930 35931 :=
  OptReplay.advanceRup certDb 35930 [(873,173), (1237,156), (1006,181), (5652,245), (5839,229), (5870,205), (7396,212), (1264,118), (1258,102), (35463,23), (24062,512)] (by decide +kernel)
private theorem r35931 : OptReplay.Span certDb 35931 35932 :=
  OptReplay.advanceRup certDb 35931 [(1264,118), (34390,205), (6492,55), (6485,79), (33138,46), (8894,180), (6481,87), (6051,213), (1252,512)] (by decide +kernel)
private theorem r35932 : OptReplay.Span certDb 35932 35933 :=
  OptReplay.advanceRup certDb 35932 [(26249,428), (28038,512)] (by decide +kernel)
private theorem r35933 : OptReplay.Span certDb 35933 35934 :=
  OptReplay.advanceRup certDb 35933 [(258,469), (31666,508), (1515,512)] (by decide +kernel)
private theorem r35934 : OptReplay.Span certDb 35934 35935 :=
  OptReplay.advanceRup certDb 35934 [(1005,181), (1008,173), (7396,204), (990,197), (34388,149), (1032,133), (7354,512)] (by decide +kernel)
private theorem r35935 : OptReplay.Span certDb 35935 35936 :=
  OptReplay.advanceRup certDb 35935 [(1255,222), (5602,207), (5599,159), (8882,512)] (by decide +kernel)
private theorem r35936 : OptReplay.Span certDb 35936 35937 :=
  OptReplay.advanceRup certDb 35936 [(7282,30), (35810,23), (7079,55), (6539,119), (7080,47), (33862,512)] (by decide +kernel)
private theorem r35937 : OptReplay.Span certDb 35937 35938 :=
  OptReplay.advanceRup certDb 35937 [(22850,191), (1255,222), (33624,159), (34999,207), (8882,512)] (by decide +kernel)
private theorem r35938 : OptReplay.Span certDb 35938 35939 :=
  OptReplay.advanceRup certDb 35938 [(35810,23), (34850,7), (35935,247), (1255,222), (35793,127), (35936,71), (35937,46), (1172,55), (33178,207), (33665,512)] (by decide +kernel)
private theorem r35939 : OptReplay.Span certDb 35939 35940 :=
  OptReplay.advanceRup certDb 35939 [(5946,159), (5940,207), (8882,512)] (by decide +kernel)
private theorem r35940 : OptReplay.Span certDb 35940 35941 :=
  OptReplay.advanceRup certDb 35940 [(7424,252), (1264,118), (35114,103), (1086,55), (33654,512)] (by decide +kernel)
private theorem r35941 : OptReplay.Span certDb 35941 35942 :=
  OptReplay.advanceRup certDb 35941 [(933,221), (35934,141), (35939,215), (1252,86), (1005,181), (1008,173), (7396,204), (5869,237), (5793,239), (1261,110), (35467,23), (1034,143), (35935,247), (5979,229), (35793,127), (35940,244), (5405,253), (5702,149), (35937,46), (16464,118), (6481,512)] (by decide +kernel)
private theorem r35942 : OptReplay.Span certDb 35942 35943 :=
  OptReplay.advanceRup certDb 35942 [(933,221), (35934,141), (35939,215), (1252,86), (1005,181), (1008,173), (7396,204), (5979,229), (5869,237), (5793,239), (1261,110), (35941,62), (6730,55), (23547,103), (33654,512)] (by decide +kernel)
private theorem r35943 : OptReplay.Span certDb 35943 35944 :=
  OptReplay.advanceRup certDb 35943 [(933,221), (1255,222), (35934,141), (1005,181), (1008,173), (7396,204), (5979,229), (5869,237), (6174,157), (35935,247), (35939,215), (1252,86), (35942,159), (1237,30), (8882,206), (33742,239), (5932,167), (1261,110), (35109,103), (8895,54), (6757,47), (35410,512)] (by decide +kernel)
private theorem r35944 : OptReplay.Span certDb 35944 35945 :=
  OptReplay.advanceRup certDb 35944 [(5800,239), (918,159), (1261,110), (1237,30), (35109,512)] (by decide +kernel)
private theorem r35945 : OptReplay.Span certDb 35945 35946 :=
  OptReplay.advanceRup certDb 35945 [(1008,173), (1005,181), (7396,204), (5979,229), (5869,237), (6174,157), (933,221), (1255,222), (35934,141), (35943,231), (1258,102), (35944,207), (8882,158), (1017,183), (6049,167), (5610,247), (7388,512)] (by decide +kernel)
private theorem r35946 : OptReplay.Span certDb 35946 35947 :=
  OptReplay.advanceRup certDb 35946 [(20463,7), (1056,127), (6874,31), (18587,512)] (by decide +kernel)
private theorem r35947 : OptReplay.Span certDb 35947 35948 :=
  OptReplay.advanceRup certDb 35947 [(20463,7), (35946,47), (7271,38), (33609,31), (34527,512)] (by decide +kernel)
private theorem r35948 : OptReplay.Span certDb 35948 35949 :=
  OptReplay.advanceRup certDb 35948 [(1255,222), (7282,78), (34439,71), (34844,39), (7300,62), (6724,111), (874,237), (34888,158), (29578,512)] (by decide +kernel)
private theorem r35949 : OptReplay.Span certDb 35949 35950 :=
  OptReplay.advanceRup certDb 35949 [(7282,78), (34439,71), (34844,39), (7300,62), (6297,127), (6724,111), (1168,55), (35813,23), (1169,47), (933,221), (990,197), (1255,222), (35948,149), (1234,150), (35945,212), (21722,159), (6117,205), (5461,253), (1237,156), (7413,236), (35937,140), (8612,512)] (by decide +kernel)
private theorem r35950 : OptReplay.Span certDb 35950 35951 :=
  OptReplay.advanceRup certDb 35950 [(1237,156), (7282,78), (34439,71), (34844,39), (7300,62), (6297,127), (6724,111), (1168,55), (1169,47), (34143,253), (34178,238), (34908,167), (33742,207), (34346,512)] (by decide +kernel)
private theorem r35951 : OptReplay.Span certDb 35951 35952 :=
  OptReplay.advanceRup certDb 35951 [(7354,132), (794,253), (35021,245), (7424,512)] (by decide +kernel)
private theorem r35952 : OptReplay.Span certDb 35952 35953 :=
  OptReplay.advanceRup certDb 35952 [(5876,181), (868,205), (7396,512)] (by decide +kernel)
private theorem r35953 : OptReplay.Span certDb 35953 35954 :=
  OptReplay.advanceRup certDb 35953 [(7282,78), (1168,55), (34844,39), (1169,47), (34439,71), (7300,62), (6297,127), (6724,111), (1255,222), (21722,159), (1237,156), (35950,213), (35952,197), (21801,149), (35951,512)] (by decide +kernel)
private theorem r35954 : OptReplay.Span certDb 35954 35955 :=
  OptReplay.advanceRup certDb 35954 [(35949,189), (7282,78), (34439,71), (34844,39), (7300,62), (6297,127), (6724,111), (1168,55), (1169,47), (1255,222), (21722,159), (1237,156), (35953,237), (7397,252), (34888,149), (5472,197), (794,133), (34140,213), (7354,512)] (by decide +kernel)
private theorem r35955 : OptReplay.Span certDb 35955 35956 :=
  OptReplay.advanceRup certDb 35955 [(5476,253), (21633,512)] (by decide +kernel)
private theorem r35956 : OptReplay.Span certDb 35956 35957 :=
  OptReplay.advanceRup certDb 35956 [(1237,156), (1261,238), (35636,183), (865,143), (814,247), (35889,207), (7368,222), (5806,167), (7388,230), (17533,174), (35955,181), (8895,228), (784,253), (21600,189), (5992,173), (7397,512)] (by decide +kernel)
private theorem r35957 : OptReplay.Span certDb 35957 35958 :=
  OptReplay.advanceRup certDb 35957 [(1237,156), (7282,78), (34439,71), (34844,39), (7300,62), (6297,127), (1169,47), (19082,191), (5832,221), (5844,173), (784,253), (5848,141), (34999,207), (8882,512)] (by decide +kernel)
private theorem r35958 : OptReplay.Span certDb 35958 35959 :=
  OptReplay.advanceRup certDb 35958 [(21801,149), (1258,230), (35954,220), (35952,197), (929,205), (6071,181), (7354,132), (35042,512)] (by decide +kernel)
private theorem r35959 : OptReplay.Span certDb 35959 35960 :=
  OptReplay.advanceRup certDb 35959 [(1258,230), (1237,156), (35950,213), (21801,149), (35958,172), (5655,245), (875,141), (35004,512)] (by decide +kernel)
private theorem r35960 : OptReplay.Span certDb 35960 35961 :=
  OptReplay.advanceRup certDb 35960 [(7282,78), (1237,156), (34439,71), (34844,39), (1169,47), (35813,23), (7300,62), (6724,111), (6297,127), (35959,151), (1234,148), (6074,221), (34890,223), (1255,512)] (by decide +kernel)
private theorem r35961 : OptReplay.Span certDb 35961 35962 :=
  OptReplay.advanceRup certDb 35961 [(22850,191), (8882,206), (7375,182), (889,512)] (by decide +kernel)
private theorem r35962 : OptReplay.Span certDb 35962 35963 :=
  OptReplay.advanceRup certDb 35962 [(33742,239), (5580,247), (919,143), (7367,512)] (by decide +kernel)
private theorem r35963 : OptReplay.Span certDb 35963 35964 :=
  OptReplay.advanceRup certDb 35963 [(839,245), (1025,173), (1264,118), (1243,46), (6556,512)] (by decide +kernel)
private theorem r35964 : OptReplay.Span certDb 35964 35965 :=
  OptReplay.advanceRup certDb 35964 [(1109,111), (1212,55), (6226,119), (7150,63), (7140,71), (1261,236), (33662,512)] (by decide +kernel)
private theorem r35965 : OptReplay.Span certDb 35965 35966 :=
  OptReplay.advanceRup certDb 35965 [(1255,222), (7367,142), (925,159), (1258,230), (35961,140), (5937,183), (7375,190), (6045,175), (924,167), (35962,207), (1237,156), (7282,78), (1037,149), (1234,22), (35963,165), (1240,38), (33212,126), (35964,47), (1243,172), (875,237), (1261,110), (6484,119), (6737,55), (1264,244), (33244,512)] (by decide +kernel)
private theorem r35966 : OptReplay.Span certDb 35966 35967 :=
  OptReplay.advanceRup certDb 35966 [(1225,7), (7271,38), (6908,103), (35810,78), (6576,119), (7208,71), (7151,63), (7072,87), (35812,231), (6739,111), (1264,244), (32447,173), (1258,228), (778,253), (1243,174), (827,237), (7397,188), (34904,196), (5666,512)] (by decide +kernel)
private theorem r35967 : OptReplay.Span certDb 35967 35968 :=
  OptReplay.advanceRup certDb 35967 [(35309,183), (922,191), (7375,512)] (by decide +kernel)
private theorem r35968 : OptReplay.Span certDb 35968 35969 :=
  OptReplay.advanceRup certDb 35968 [(35967,167), (7375,182), (35636,239), (7367,142), (919,207), (5937,231), (7414,198), (6043,175), (916,215), (35582,173), (1243,46), (7159,79), (35542,205), (1249,512)] (by decide +kernel)
private theorem r35969 : OptReplay.Span certDb 35969 35970 :=
  OptReplay.advanceRup certDb 35969 [(920,199), (35636,239), (5936,231), (7414,512)] (by decide +kernel)
private theorem r35970 : OptReplay.Span certDb 35970 35971 :=
  OptReplay.advanceRup certDb 35970 [(1255,222), (5777,239), (7260,23), (1234,148), (876,237), (32889,118), (1261,110), (6493,512)] (by decide +kernel)
private theorem r35971 : OptReplay.Span certDb 35971 35972 :=
  OptReplay.advanceRup certDb 35971 [(1255,222), (35967,167), (35968,190), (34655,207), (8882,140), (35969,183), (7388,230), (5777,239), (7367,142), (6045,175), (35970,47), (35966,23), (1243,172), (1234,148), (875,237), (981,205), (32889,118), (1261,110), (1249,78), (6485,512)] (by decide +kernel)
private theorem r35972 : OptReplay.Span certDb 35972 35973 :=
  OptReplay.advanceRup certDb 35972 [(839,245), (1264,118), (1032,133), (1037,157), (876,237), (1261,110), (35109,103), (6485,79), (34916,7), (23493,55), (1249,204), (5982,229), (34388,189), (8895,180), (7355,252), (33736,512)] (by decide +kernel)
private theorem r35973 : OptReplay.Span certDb 35973 35974 :=
  OptReplay.advanceRup certDb 35973 [(1255,222), (35967,167), (35971,39), (1240,164), (34655,207), (8882,140), (35969,183), (839,245), (1025,173), (7388,230), (1264,118), (5777,239), (7367,142), (6045,175), (1243,46), (35972,149), (1234,22), (35963,79), (6763,111), (32063,55), (6517,103), (1261,236), (34042,512)] (by decide +kernel)
private theorem r35974 : OptReplay.Span certDb 35974 35975 :=
  OptReplay.advanceRup certDb 35974 [(1255,222), (35967,167), (35971,39), (1240,164), (35973,191), (7375,182), (35636,239), (7367,142), (919,207), (5937,231), (8882,140), (7414,198), (839,245), (1025,173), (6043,175), (916,215), (1264,118), (1243,46), (35613,149), (35744,23), (1234,512)] (by decide +kernel)
private theorem r35975 : OptReplay.Span certDb 35975 35976 :=
  OptReplay.advanceRup certDb 35975 [(35974,31), (1237,156), (1255,222), (35967,167), (7375,182), (35636,239), (7367,142), (919,207), (5937,231), (8882,140), (7414,198), (1037,149), (6043,175), (916,215), (1234,22), (35582,173), (35228,245), (1243,46), (1264,118), (35744,512)] (by decide +kernel)
private theorem r35976 : OptReplay.Span certDb 35976 35977 :=
  OptReplay.advanceRup certDb 35976 [(34843,7), (18587,126), (7282,78), (34845,103), (34825,111), (6555,119), (35964,228), (1261,236), (1264,244), (827,512)] (by decide +kernel)
private theorem r35977 : OptReplay.Span certDb 35977 35978 :=
  OptReplay.advanceRup certDb 35977 [(1255,222), (35967,167), (35974,31), (1237,156), (7282,78), (35975,190), (34655,207), (8882,140), (35969,183), (1037,149), (7388,230), (1234,22), (5777,239), (7367,142), (6045,175), (35963,165), (1240,38), (35976,47), (1243,172), (875,237), (1261,110), (1106,103), (1114,63), (6737,55), (35965,228), (903,181), (5988,189), (16468,512)] (by decide +kernel)
private theorem r35978 : OptReplay.Span certDb 35978 35979 :=
  OptReplay.advanceRup certDb 35978 [(27738,111), (1224,31), (1261,236), (1237,156), (869,205), (1249,78), (6883,103), (7156,55), (17519,512)] (by decide +kernel)
private theorem r35979 : OptReplay.Span certDb 35979 35980 :=
  OptReplay.advanceRup certDb 35979 [(32859,244), (6208,165), (5698,205), (5882,237), (1240,38), (1249,78), (1261,110), (7143,71), (22561,126), (23564,512)] (by decide +kernel)
private theorem r35980 : OptReplay.Span certDb 35980 35981 :=
  OptReplay.advanceRup certDb 35980 [(29335,7), (33951,55), (1255,222), (30015,71), (35109,103), (1080,119), (6754,63), (32492,79), (32914,512)] (by decide +kernel)
private theorem r35981 : OptReplay.Span certDb 35981 35982 :=
  OptReplay.advanceRup certDb 35981 [(1255,222), (35967,167), (34655,207), (35969,183), (7388,230), (5777,239), (7367,142), (6045,175), (35977,14), (1243,172), (35978,23), (1234,148), (35979,157), (1237,30), (35980,111), (1261,236), (876,141), (869,205), (7366,512)] (by decide +kernel)
private theorem r35982 : OptReplay.Span certDb 35982 35983 :=
  OptReplay.advanceRup certDb 35982 [(1216,39), (1240,164), (1255,222), (1237,30), (33951,55), (6336,127), (6907,103), (35972,141), (34739,111), (7366,204), (1261,236), (21606,253), (5862,213), (21634,512)] (by decide +kernel)
private theorem r35983 : OptReplay.Span certDb 35983 35984 :=
  OptReplay.advanceRup certDb 35983 [(35977,14), (1255,222), (35967,167), (34655,207), (35969,183), (7388,230), (5777,239), (7367,142), (6045,175), (7398,214), (35981,46), (1216,39), (1240,164), (34859,23), (1234,148), (35982,156), (1019,181), (5993,229), (5704,245), (1264,118), (6515,103), (6569,55), (8895,512)] (by decide +kernel)
private theorem r35984 : OptReplay.Span certDb 35984 35985 :=
  OptReplay.advanceRup certDb 35984 [(1255,222), (35967,167), (35983,191), (7375,182), (35636,239), (7367,142), (919,207), (5937,231), (7414,198), (6043,175), (916,215), (35582,173), (35228,245), (1243,46), (1264,118), (35744,23), (35613,149), (1234,512)] (by decide +kernel)
private theorem r35985 : OptReplay.Span certDb 35985 35986 :=
  OptReplay.advanceRup certDb 35985 [(25752,265), (35142,329), (27347,512)] (by decide +kernel)
private theorem r35986 : OptReplay.Span certDb 35986 35987 :=
  OptReplay.advanceRup certDb 35986 [(505,367), (7475,286), (23990,302), (3323,512)] (by decide +kernel)
private theorem r35987 : OptReplay.Span certDb 35987 35988 :=
  OptReplay.advanceRup certDb 35987 [(25752,265), (35985,377), (27315,321), (7443,382), (7409,326), (391,303), (20197,319), (681,295), (18939,512)] (by decide +kernel)
private theorem r35988 : OptReplay.Span certDb 35988 35989 :=
  OptReplay.advanceRup certDb 35988 [(392,287), (682,279), (20197,319), (7475,512)] (by decide +kernel)
private theorem r35989 : OptReplay.Span certDb 35989 35990 :=
  OptReplay.advanceRup certDb 35989 [(887,145), (5891,185), (8619,153), (7371,512)] (by decide +kernel)
private theorem r35990 : OptReplay.Span certDb 35990 35991 :=
  OptReplay.advanceRup certDb 35990 [(32175,295), (729,271), (14008,512)] (by decide +kernel)
private theorem r35991 : OptReplay.Span certDb 35991 35992 :=
  OptReplay.advanceRup certDb 35991 [(290,461), (34774,437), (2910,469), (7562,512)] (by decide +kernel)
private theorem r35992 : OptReplay.Span certDb 35992 35993 :=
  OptReplay.advanceRup certDb 35992 [(5883,217), (5887,177), (841,241), (32904,161), (35208,512)] (by decide +kernel)
private theorem r35993 : OptReplay.Span certDb 35993 35994 :=
  OptReplay.advanceRup certDb 35993 [(1463,485), (27950,512)] (by decide +kernel)
private theorem r35994 : OptReplay.Span certDb 35994 35995 :=
  OptReplay.advanceRup certDb 35994 [(841,241), (799,249), (7421,216), (878,193), (887,145), (23763,129), (7349,512)] (by decide +kernel)
private theorem r35995 : OptReplay.Span certDb 35995 35996 :=
  OptReplay.advanceRup certDb 35995 [(306,389), (261,469), (13995,512)] (by decide +kernel)
private theorem r35996 : OptReplay.Span certDb 35996 35997 :=
  OptReplay.advanceRup certDb 35996 [(16942,507), (35213,19), (1233,402), (22942,443), (100,491), (1245,58), (1260,106), (34564,419), (1239,34), (23509,459), (6819,75), (1248,512)] (by decide +kernel)
private theorem r35997 : OptReplay.Span certDb 35997 35998 :=
  OptReplay.advanceRup certDb 35997 [(1260,490), (1101,19), (26022,75), (25944,43), (1233,402), (21946,458), (1242,426), (32679,512)] (by decide +kernel)
private theorem r35998 : OptReplay.Span certDb 35998 35999 :=
  OptReplay.advanceRup certDb 35998 [(27578,419), (148,483), (21384,512)] (by decide +kernel)
private theorem r35999 : OptReplay.Span certDb 35999 36000 :=
  OptReplay.advanceRup certDb 35999 [(1239,34), (27416,467), (7553,474), (6938,99), (1102,51), (6666,27), (34475,426), (33931,512)] (by decide +kernel)
private theorem r36000 : OptReplay.Span certDb 36000 36001 :=
  OptReplay.advanceRup certDb 36000 [(1263,114), (27344,451), (7554,436), (31269,445), (16942,507), (35998,459), (1248,74), (22447,443), (1245,58), (35095,482), (35999,418), (23230,466), (33475,395), (33876,512)] (by decide +kernel)
private theorem r36001 : OptReplay.Span certDb 36001 36002 :=
  OptReplay.advanceRup certDb 36001 [(1120,43), (6590,35), (34689,27), (1242,426), (1239,418), (1236,410), (2620,512)] (by decide +kernel)
private theorem r36002 : OptReplay.Span certDb 36002 36003 :=
  OptReplay.advanceRup certDb 36002 [(841,241), (799,249), (7421,216), (877,201), (5894,177), (8617,169), (7392,512)] (by decide +kernel)
private theorem r36003 : OptReplay.Span certDb 36003 36004 :=
  OptReplay.advanceRup certDb 36003 [(413,371), (24480,355), (7522,368), (7518,352), (430,512)] (by decide +kernel)
private theorem r36004 : OptReplay.Span certDb 36004 36005 :=
  OptReplay.advanceRup certDb 36004 [(2817,473), (2976,393), (14024,512)] (by decide +kernel)
private theorem r36005 : OptReplay.Span certDb 36005 36006 :=
  OptReplay.advanceRup certDb 36005 [(7572,476), (7554,484), (31654,114), (34672,483), (35204,58), (35196,107), (1260,490), (34250,466), (26607,475), (26683,499), (2387,395), (27421,418), (2377,459), (1248,74), (26022,83), (18241,123), (8903,512)] (by decide +kernel)
private theorem r36006 : OptReplay.Span certDb 36006 36007 :=
  OptReplay.advanceRup certDb 36006 [(27415,427), (21868,507), (1245,58), (1263,114), (20398,99), (19839,35), (27426,83), (18415,50), (8903,122), (6457,3), (23551,512)] (by decide +kernel)
private theorem r36007 : OptReplay.Span certDb 36007 36008 :=
  OptReplay.advanceRup certDb 36007 [(18241,115), (6399,99), (34577,512)] (by decide +kernel)
private theorem r36008 : OptReplay.Span certDb 36008 36009 :=
  OptReplay.advanceRup certDb 36008 [(24858,27), (7329,82), (24860,512)] (by decide +kernel)
private theorem r36009 : OptReplay.Span certDb 36009 36010 :=
  OptReplay.advanceRup certDb 36009 [(34512,490), (32123,395), (27415,427), (21868,507), (1245,58), (7572,476), (7554,484), (36006,498), (19984,459), (100,403), (1248,74), (34581,91), (36007,123), (36008,114), (20398,99), (35196,107), (19839,35), (28377,43), (17750,512)] (by decide +kernel)
private theorem r36010 : OptReplay.Span certDb 36010 36011 :=
  OptReplay.advanceRup certDb 36010 [(27421,418), (36005,443), (34512,490), (27415,427), (1245,58), (36009,482), (102,499), (148,459), (1263,114), (1248,74), (20398,99), (35196,107), (20106,43), (27710,123), (24241,512)] (by decide +kernel)
private theorem r36011 : OptReplay.Span certDb 36011 36012 :=
  OptReplay.advanceRup certDb 36011 [(36005,443), (1245,58), (21868,507), (27415,427), (34512,490), (27421,418), (36010,474), (31772,459), (27828,499), (1248,74), (1263,114), (20398,99), (35196,107), (19839,35), (28377,43), (27710,123), (24241,512)] (by decide +kernel)
private theorem r36012 : OptReplay.Span certDb 36012 36013 :=
  OptReplay.advanceRup certDb 36012 [(1245,58), (20398,99), (27426,512)] (by decide +kernel)
private theorem r36013 : OptReplay.Span certDb 36013 36014 :=
  OptReplay.advanceRup certDb 36013 [(36005,443), (1245,58), (36011,467), (1251,82), (36012,115), (28338,459), (24858,27), (1248,74), (24860,512)] (by decide +kernel)
private theorem r36014 : OptReplay.Span certDb 36014 36015 :=
  OptReplay.advanceRup certDb 36014 [(31654,443), (24858,59), (1245,512)] (by decide +kernel)
private theorem r36015 : OptReplay.Span certDb 36015 36016 :=
  OptReplay.advanceRup certDb 36015 [(1236,26), (1245,58), (21383,402), (36012,83), (1075,123), (32032,512)] (by decide +kernel)
private theorem r36016 : OptReplay.Span certDb 36016 36017 :=
  OptReplay.advanceRup certDb 36016 [(1075,123), (1208,51), (1211,19), (6676,35), (35196,107), (6621,99), (17738,82), (27426,512)] (by decide +kernel)
private theorem r36017 : OptReplay.Span certDb 36017 36018 :=
  OptReplay.advanceRup certDb 36017 [(427,299), (3561,323), (3569,275), (7488,296), (7502,320), (7470,272), (3725,512)] (by decide +kernel)
private theorem r36018 : OptReplay.Span certDb 36018 36019 :=
  OptReplay.advanceRup certDb 36018 [(143,493), (306,389), (34779,429), (35991,397), (3126,421), (27538,512)] (by decide +kernel)
private theorem r36019 : OptReplay.Span certDb 36019 36020 :=
  OptReplay.advanceRup certDb 36019 [(32449,257), (30923,305), (32268,321), (431,369), (21378,258), (21379,306), (7502,322), (7522,370), (3489,379), (24063,298), (4062,512)] (by decide +kernel)
private theorem r36020 : OptReplay.Span certDb 36020 36021 :=
  OptReplay.advanceRup certDb 36020 [(392,287), (27356,294), (33613,512)] (by decide +kernel)
private theorem r36021 : OptReplay.Span certDb 36021 36022 :=
  OptReplay.advanceRup certDb 36021 [(1242,42), (7488,298), (723,291), (7296,34), (1220,512)] (by decide +kernel)
private theorem r36022 : OptReplay.Span certDb 36022 36023 :=
  OptReplay.advanceRup certDb 36022 [(547,335), (3773,343), (450,311), (7496,302), (32551,286), (3783,319), (4562,271), (7405,312), (7360,264), (3730,512)] (by decide +kernel)
private theorem r36023 : OptReplay.Span certDb 36023 36024 :=
  OptReplay.advanceRup certDb 36023 [(16942,507), (35213,19), (26567,475), (1254,90), (27585,419), (1157,67), (1239,34), (1163,59), (35316,43), (25633,115), (26583,99), (26209,512)] (by decide +kernel)
private theorem r36024 : OptReplay.Span certDb 36024 36025 :=
  OptReplay.advanceRup certDb 36024 [(382,287), (547,335), (450,311), (32529,512)] (by decide +kernel)
private theorem r36025 : OptReplay.Span certDb 36025 36026 :=
  OptReplay.advanceRup certDb 36025 [(3822,311), (3216,287), (3215,303), (35072,512)] (by decide +kernel)
private theorem r36026 : OptReplay.Span certDb 36026 36027 :=
  OptReplay.advanceRup certDb 36026 [(25202,296), (34719,512)] (by decide +kernel)
private theorem r36027 : OptReplay.Span certDb 36027 36028 :=
  OptReplay.advanceRup certDb 36027 [(547,359), (36026,273), (7370,278), (27705,312), (5085,271), (5083,287), (7360,264), (14012,256), (23734,512)] (by decide +kernel)
private theorem r36028 : OptReplay.Span certDb 36028 36029 :=
  OptReplay.advanceRup certDb 36028 [(7391,296), (4113,369), (4734,305), (20215,329), (14053,512)] (by decide +kernel)
private theorem r36029 : OptReplay.Span certDb 36029 36030 :=
  OptReplay.advanceRup certDb 36029 [(7391,296), (22758,344), (3679,305), (3661,329), (14053,512)] (by decide +kernel)
private theorem r36030 : OptReplay.Span certDb 36030 36031 :=
  OptReplay.advanceRup certDb 36030 [(369,409), (27380,385), (1741,441), (14030,432), (34933,512)] (by decide +kernel)
private theorem r36031 : OptReplay.Span certDb 36031 36032 :=
  OptReplay.advanceRup certDb 36031 [(505,367), (5083,279), (33499,271), (7468,512)] (by decide +kernel)
private theorem r36032 : OptReplay.Span certDb 36032 36033 :=
  OptReplay.advanceRup certDb 36032 [(17729,311), (7360,264), (7486,294), (24790,345), (25752,305), (589,351), (20215,329), (16667,512)] (by decide +kernel)
private theorem r36033 : OptReplay.Span certDb 36033 36034 :=
  OptReplay.advanceRup certDb 36033 [(1148,31), (6988,55), (8886,512)] (by decide +kernel)
private theorem r36034 : OptReplay.Span certDb 36034 36035 :=
  OptReplay.advanceRup certDb 36034 [(6971,63), (35088,512)] (by decide +kernel)
private theorem r36035 : OptReplay.Span certDb 36035 36036 :=
  OptReplay.advanceRup certDb 36035 [(866,229), (5861,189), (5641,245), (1258,102), (1246,62), (1114,111), (6514,119), (7005,15), (33788,512)] (by decide +kernel)
private theorem r36036 : OptReplay.Span certDb 36036 36037 :=
  OptReplay.advanceRup certDb 36036 [(1002,191), (35309,183), (7375,158), (5958,231), (5619,215), (5578,239), (36034,87), (1252,212), (959,173), (36035,237), (1261,110), (1114,63), (6238,127), (6723,31), (1246,188), (33513,54), (5455,253), (23795,47), (8889,512)] (by decide +kernel)
private theorem r36037 : OptReplay.Span certDb 36037 36038 :=
  OptReplay.advanceRup certDb 36037 [(1234,22), (1079,119), (6238,127), (1264,244), (33282,181), (35264,157), (35101,103), (1258,228), (24876,47), (5436,253), (5978,173), (5660,213), (35054,512)] (by decide +kernel)
private theorem r36038 : OptReplay.Span certDb 36038 36039 :=
  OptReplay.advanceRup certDb 36038 [(1255,94), (8904,126), (7424,244), (19061,102), (1055,31), (6290,55), (6259,71), (35262,237), (8901,196), (6165,157), (6163,181), (8886,512)] (by decide +kernel)
private theorem r36039 : OptReplay.Span certDb 36039 36040 :=
  OptReplay.advanceRup certDb 36039 [(792,157), (5468,181), (5436,229), (782,237), (5466,197), (1258,102), (34904,70), (6890,55), (6892,31), (8886,512)] (by decide +kernel)
private theorem r36040 : OptReplay.Span certDb 36040 36041 :=
  OptReplay.advanceRup certDb 36040 [(1234,22), (1002,191), (35309,183), (7375,158), (6048,223), (1255,94), (36036,247), (6161,207), (5958,231), (36037,111), (36039,253), (36038,212), (958,181), (957,197), (6118,157), (5861,237), (34904,70), (6998,31), (6995,55), (8886,512)] (by decide +kernel)
private theorem r36041 : OptReplay.Span certDb 36041 36042 :=
  OptReplay.advanceRup certDb 36041 [(1087,119), (6981,31), (1264,244), (35680,512)] (by decide +kernel)
private theorem r36042 : OptReplay.Span certDb 36042 36043 :=
  OptReplay.advanceRup certDb 36042 [(1234,22), (35810,39), (35309,183), (1002,191), (7375,158), (5958,231), (6048,223), (6161,207), (1255,94), (1249,204), (36036,247), (36041,87), (36040,189), (1246,62), (1114,111), (19062,127), (32550,31), (26696,71), (6528,119), (1264,244), (33822,197), (35262,237), (34904,512)] (by decide +kernel)
private theorem r36043 : OptReplay.Span certDb 36043 36044 :=
  OptReplay.advanceRup certDb 36043 [(1114,111), (32550,31), (26696,71), (6528,119), (17281,245), (1264,512)] (by decide +kernel)
private theorem r36044 : OptReplay.Span certDb 36044 36045 :=
  OptReplay.advanceRup certDb 36044 [(1234,22), (1237,156), (980,181), (6170,197), (16468,54), (8898,70), (6995,512)] (by decide +kernel)
private theorem r36045 : OptReplay.Span certDb 36045 36046 :=
  OptReplay.advanceRup certDb 36045 [(1234,22), (35810,39), (1240,164), (1246,190), (773,255), (862,239), (998,183), (7425,214), (6112,159), (36044,30), (1055,127), (6723,111), (6532,119), (6998,71), (1264,244), (33848,512)] (by decide +kernel)
private theorem r36046 : OptReplay.Span certDb 36046 36047 :=
  OptReplay.advanceRup certDb 36046 [(1008,173), (5869,237), (6117,213), (1252,214), (35934,141), (953,183), (7365,244), (7388,230), (33850,126), (17241,30), (1055,512)] (by decide +kernel)
private theorem r36047 : OptReplay.Span certDb 36047 36048 :=
  OptReplay.advanceRup certDb 36047 [(1234,22), (35810,39), (1240,164), (36046,189), (36045,62), (1114,111), (19062,127), (7005,15), (32550,31), (7006,7), (6528,119), (36043,206), (24308,55), (1264,244), (858,239), (33832,512)] (by decide +kernel)
private theorem r36048 : OptReplay.Span certDb 36048 36049 :=
  OptReplay.advanceRup certDb 36048 [(977,143), (858,239), (7367,512)] (by decide +kernel)
private theorem r36049 : OptReplay.Span certDb 36049 36050 :=
  OptReplay.advanceRup certDb 36049 [(1234,22), (35810,39), (1240,164), (36048,207), (1249,204), (36047,86), (6712,111), (1170,71), (1087,119), (6981,31), (1264,244), (17281,512)] (by decide +kernel)
private theorem r36050 : OptReplay.Span certDb 36050 36051 :=
  OptReplay.advanceRup certDb 36050 [(831,229), (5684,213), (5646,237), (837,181), (5697,157), (5695,173), (17241,231), (1252,214), (1258,102), (5569,239), (5616,191), (35101,111), (1261,512)] (by decide +kernel)
private theorem r36051 : OptReplay.Span certDb 36051 36052 :=
  OptReplay.advanceRup certDb 36051 [(6524,119), (7000,15), (33788,512)] (by decide +kernel)
private theorem r36052 : OptReplay.Span certDb 36052 36053 :=
  OptReplay.advanceRup certDb 36052 [(1261,236), (870,141), (36051,71), (19356,62), (7005,15), (6528,119), (8883,512)] (by decide +kernel)
private theorem r36053 : OptReplay.Span certDb 36053 36054 :=
  OptReplay.advanceRup certDb 36053 [(765,255), (5569,215), (34017,231), (35759,512)] (by decide +kernel)
private theorem r36054 : OptReplay.Span certDb 36054 36055 :=
  OptReplay.advanceRup certDb 36054 [(35745,189), (958,181), (7374,512)] (by decide +kernel)
private theorem r36055 : OptReplay.Span certDb 36055 36056 :=
  OptReplay.advanceRup certDb 36055 [(1234,22), (36049,246), (36053,239), (36034,87), (35810,39), (1240,164), (36052,110), (1114,63), (1079,119), (27738,15), (8883,140), (982,157), (36054,213), (1252,214), (35934,189), (5616,191), (1246,512)] (by decide +kernel)
private theorem r36056 : OptReplay.Span certDb 36056 36057 :=
  OptReplay.advanceRup certDb 36056 [(1234,22), (36049,246), (36034,87), (35810,39), (1240,164), (36053,239), (36055,244), (5646,237), (36050,30), (1261,110), (6723,512)] (by decide +kernel)
private theorem r36057 : OptReplay.Span certDb 36057 36058 :=
  OptReplay.advanceRup certDb 36057 [(1255,94), (1234,22), (36042,167), (36049,246), (36034,87), (35810,39), (1240,164), (36056,206), (950,215), (858,239), (5325,255), (1252,212), (958,181), (6117,189), (5684,245), (7374,156), (36052,110), (5456,253), (1079,119), (6238,127), (16486,512)] (by decide +kernel)
private theorem r36058 : OptReplay.Span certDb 36058 36059 :=
  OptReplay.advanceRup certDb 36058 [(1252,212), (16486,252), (8883,140), (34114,237), (5434,229), (5458,197), (7413,512)] (by decide +kernel)
private theorem r36059 : OptReplay.Span certDb 36059 36060 :=
  OptReplay.advanceRup certDb 36059 [(1252,212), (1255,94), (1234,22), (1114,63), (1079,119), (6238,127), (27738,15), (36058,244), (831,229), (33076,156), (1258,102), (33078,70), (1107,512)] (by decide +kernel)
private theorem r36060 : OptReplay.Span certDb 36060 36061 :=
  OptReplay.advanceRup certDb 36060 [(98,397), (86,493), (1955,421), (1407,509), (306,389), (1903,485), (27538,413), (7534,512)] (by decide +kernel)
private theorem r36061 : OptReplay.Span certDb 36061 36062 :=
  OptReplay.advanceRup certDb 36061 [(35665,397), (326,413), (221,477), (36060,501), (17708,461), (7543,512)] (by decide +kernel)
private theorem r36062 : OptReplay.Span certDb 36062 36063 :=
  OptReplay.advanceRup certDb 36062 [(27380,385), (2846,473), (3179,425), (7346,388), (7426,476), (7390,428), (25139,512)] (by decide +kernel)
private theorem r36063 : OptReplay.Span certDb 36063 36064 :=
  OptReplay.advanceRup certDb 36063 [(26412,485), (22438,443), (1245,58), (21306,115), (22505,499), (1263,512)] (by decide +kernel)
private theorem r36064 : OptReplay.Span certDb 36064 36065 :=
  OptReplay.advanceRup certDb 36064 [(1245,58), (21306,83), (1251,466), (27415,427), (34512,490), (32123,395), (1242,42), (21380,418), (34528,99), (1257,482), (34519,91), (24968,512)] (by decide +kernel)
private theorem r36065 : OptReplay.Span certDb 36065 36066 :=
  OptReplay.advanceRup certDb 36065 [(26412,485), (19377,123), (22438,443), (36063,83), (36064,115), (22518,512)] (by decide +kernel)
private theorem r36066 : OptReplay.Span certDb 36066 36067 :=
  OptReplay.advanceRup certDb 36066 [(32221,481), (7550,512)] (by decide +kernel)
private theorem r36067 : OptReplay.Span certDb 36067 36068 :=
  OptReplay.advanceRup certDb 36067 [(357,425), (2155,441), (19137,512)] (by decide +kernel)
private theorem r36068 : OptReplay.Span certDb 36068 36069 :=
  OptReplay.advanceRup certDb 36068 [(3494,379), (26553,512)] (by decide +kernel)
private theorem r36069 : OptReplay.Span certDb 36069 36070 :=
  OptReplay.advanceRup certDb 36069 [(676,281), (23672,361), (25732,273), (497,369), (32135,265), (7461,512)] (by decide +kernel)
private theorem r36070 : OptReplay.Span certDb 36070 36071 :=
  OptReplay.advanceRup certDb 36070 [(99,499), (2334,475), (14128,504), (7516,472), (35702,512)] (by decide +kernel)
private theorem r36071 : OptReplay.Span certDb 36071 36072 :=
  OptReplay.advanceRup certDb 36071 [(27415,427), (27317,451), (34717,481), (7518,482), (36070,491), (7520,488), (14123,456), (2446,512)] (by decide +kernel)
private theorem r36072 : OptReplay.Span certDb 36072 36073 :=
  OptReplay.advanceRup certDb 36072 [(7518,482), (21378,384), (27415,427), (27317,451), (34512,442), (14123,456), (34672,411), (34995,505), (21399,408), (23297,496), (31827,512)] (by decide +kernel)
private theorem r36073 : OptReplay.Span certDb 36073 36074 :=
  OptReplay.advanceRup certDb 36073 [(27415,427), (27317,451), (7518,482), (36072,490), (99,499), (2334,475), (7516,472), (14128,504), (1646,449), (1647,417), (58,441), (16800,418), (7500,442), (2342,512)] (by decide +kernel)
private theorem r36074 : OptReplay.Span certDb 36074 36075 :=
  OptReplay.advanceRup certDb 36074 [(99,499), (2334,475), (14128,512)] (by decide +kernel)
private theorem r36075 : OptReplay.Span certDb 36075 36076 :=
  OptReplay.advanceRup certDb 36075 [(1263,500), (1242,42), (28626,27), (32729,508), (1236,412), (20,477), (21,469), (28465,493), (1419,421), (31434,397), (35932,461), (33,445), (7555,452), (31307,512)] (by decide +kernel)
private theorem r36076 : OptReplay.Span certDb 36076 36077 :=
  OptReplay.advanceRup certDb 36076 [(1120,43), (26675,59), (1121,11), (1123,67), (6824,27), (6826,3), (24941,123), (26204,512)] (by decide +kernel)
private theorem r36077 : OptReplay.Span certDb 36077 36078 :=
  OptReplay.advanceRup certDb 36077 [(87,397), (85,485), (24503,477), (32654,437), (1233,18), (22834,99), (23042,58), (8893,50), (17994,512)] (by decide +kernel)
private theorem r36078 : OptReplay.Span certDb 36078 36079 :=
  OptReplay.advanceRup certDb 36078 [(1233,18), (1248,74), (36076,107), (1260,492), (18068,412), (36077,35), (23694,421), (1239,512)] (by decide +kernel)
private theorem r36079 : OptReplay.Span certDb 36079 36080 :=
  OptReplay.advanceRup certDb 36079 [(1233,18), (36078,460), (23079,493), (26412,485), (26533,477), (31435,421), (27862,437), (1260,106), (1239,34), (22993,512)] (by decide +kernel)
private theorem r36080 : OptReplay.Span certDb 36080 36081 :=
  OptReplay.advanceRup certDb 36080 [(1233,18), (36079,444), (27328,493), (1904,485), (321,437), (325,421), (1260,106), (1239,34), (22832,91), (22993,476), (27239,512)] (by decide +kernel)
private theorem r36081 : OptReplay.Span certDb 36081 36082 :=
  OptReplay.advanceRup certDb 36081 [(7330,94), (13992,350), (7345,382), (383,359), (3297,295), (3299,279), (3300,271), (25949,319), (7486,310), (7286,22), (7315,62), (34508,6), (7006,512)] (by decide +kernel)
private theorem r36082 : OptReplay.Span certDb 36082 36083 :=
  OptReplay.advanceRup certDb 36082 [(3299,279), (3300,271), (13944,326), (34634,512)] (by decide +kernel)
private theorem r36083 : OptReplay.Span certDb 36083 36084 :=
  OptReplay.advanceRup certDb 36083 [(383,359), (7336,102), (34721,7), (36082,351), (7333,94), (35024,63), (6261,39), (6260,55), (7315,318), (16600,294), (34848,512)] (by decide +kernel)
private theorem r36084 : OptReplay.Span certDb 36084 36085 :=
  OptReplay.advanceRup certDb 36084 [(7515,342), (7333,94), (24342,303), (631,327), (635,279), (35024,63), (7286,22), (13944,6), (13979,110), (6257,512)] (by decide +kernel)
private theorem r36085 : OptReplay.Span certDb 36085 36086 :=
  OptReplay.advanceRup certDb 36085 [(34721,103), (23623,63), (7336,358), (7315,318), (4517,512)] (by decide +kernel)
private theorem r36086 : OptReplay.Span certDb 36086 36087 :=
  OptReplay.advanceRup certDb 36086 [(588,327), (4781,279), (13944,512)] (by decide +kernel)
private theorem r36087 : OptReplay.Span certDb 36087 36088 :=
  OptReplay.advanceRup certDb 36087 [(36081,126), (36083,383), (36084,350), (36085,7), (34505,271), (36086,319), (7315,62), (1050,111), (13950,22), (6326,15), (6276,103), (24308,55), (7336,358), (7312,310), (24431,327), (4559,279), (13944,512)] (by decide +kernel)
private theorem r36088 : OptReplay.Span certDb 36088 36089 :=
  OptReplay.advanceRup certDb 36088 [(17282,15), (34721,103), (23623,63), (1059,31), (19080,71), (7315,318), (34912,94), (34620,39), (31792,54), (6295,23), (6285,79), (6288,47), (7286,278), (33429,206), (17249,229), (34772,287), (511,367), (34769,327), (1258,230), (890,159), (33742,239), (888,199), (1237,156), (7377,152), (7435,232), (7409,192), (33614,151), (5921,137), (1234,148), (7359,140), (1037,512)] (by decide +kernel)
private theorem r36089 : OptReplay.Span certDb 36089 36090 :=
  OptReplay.advanceRup certDb 36089 [(1234,148), (34274,212), (890,159), (33742,239), (836,245), (1237,156), (8883,140), (1037,512)] (by decide +kernel)
private theorem r36090 : OptReplay.Span certDb 36090 36091 :=
  OptReplay.advanceRup certDb 36090 [(982,157), (981,173), (840,245), (34388,189), (1237,158), (7376,152), (1243,174), (1264,246), (7404,184), (5790,239), (5597,143), (5598,135), (1012,177), (7435,232), (7360,136), (7347,128), (23537,512)] (by decide +kernel)
private theorem r36091 : OptReplay.Span certDb 36091 36092 :=
  OptReplay.advanceRup certDb 36091 [(1237,158), (7376,152), (894,183), (1042,129), (7347,134), (23535,239), (892,199), (7435,232), (7409,192), (5921,512)] (by decide +kernel)
private theorem r36092 : OptReplay.Span certDb 36092 36093 :=
  OptReplay.advanceRup certDb 36092 [(1234,148), (36089,207), (1249,204), (36090,141), (7359,136), (36091,156), (6176,173), (6120,213), (5698,245), (1243,174), (1252,214), (1264,246), (8883,238), (5569,512)] (by decide +kernel)
private theorem r36093 : OptReplay.Span certDb 36093 36094 :=
  OptReplay.advanceRup certDb 36093 [(863,191), (865,143), (5793,159), (35876,207), (35637,205), (1249,512)] (by decide +kernel)
private theorem r36094 : OptReplay.Span certDb 36094 36095 :=
  OptReplay.advanceRup certDb 36094 [(822,215), (23605,174), (5598,135), (5592,199), (7420,208), (7347,128), (7409,192), (970,512)] (by decide +kernel)
private theorem r36095 : OptReplay.Span certDb 36095 36096 :=
  OptReplay.advanceRup certDb 36095 [(7281,110), (36092,150), (36093,239), (7435,232), (36094,247), (1264,244), (7439,240), (33583,512)] (by decide +kernel)
private theorem r36096 : OptReplay.Span certDb 36096 36097 :=
  OptReplay.advanceRup certDb 36096 [(1264,244), (7439,240), (778,253), (831,165), (33583,233), (7442,248), (7380,160), (7435,238), (5484,193), (19021,512)] (by decide +kernel)
private theorem r36097 : OptReplay.Span certDb 36097 36098 :=
  OptReplay.advanceRup certDb 36097 [(36096,246), (822,215), (814,239), (826,143), (1252,212), (7435,232), (7360,136), (881,201), (7415,204), (5969,165), (959,173), (5433,253), (1240,166), (17517,512)] (by decide +kernel)
private theorem r36098 : OptReplay.Span certDb 36098 36099 :=
  OptReplay.advanceRup certDb 36098 [(7404,188), (7405,190), (5670,245), (32918,221), (32941,512)] (by decide +kernel)
private theorem r36099 : OptReplay.Span certDb 36099 36100 :=
  OptReplay.advanceRup certDb 36099 [(882,193), (800,249), (7408,196), (7442,252), (5440,512)] (by decide +kernel)
private theorem r36100 : OptReplay.Span certDb 36100 36101 :=
  OptReplay.advanceRup certDb 36100 [(36098,184), (36099,233), (7435,238), (815,143), (19021,192), (33603,223), (7360,136), (21745,153), (21747,201), (14028,512)] (by decide +kernel)
private theorem r36101 : OptReplay.Span certDb 36101 36102 :=
  OptReplay.advanceRup certDb 36101 [(36087,263), (7267,6), (17282,15), (36088,127), (7330,94), (13992,350), (7345,382), (34680,39), (33723,287), (18225,367), (384,343), (24328,319), (7315,62), (7006,23), (6863,103), (7004,47), (32550,31), (7281,110), (7286,278), (7336,358), (6714,79), (3294,311), (23688,327), (3262,335), (7496,302), (3344,271), (36095,231), (1258,228), (36097,151), (1234,148), (36100,247), (1264,244), (778,253), (836,213), (5665,205), (32964,207), (1249,512)] (by decide +kernel)
private theorem r36102 : OptReplay.Span certDb 36102 36103 :=
  OptReplay.advanceRup certDb 36102 [(23600,63), (27462,23), (7315,318), (35793,127), (7286,278), (7345,382), (3279,512)] (by decide +kernel)
private theorem r36103 : OptReplay.Span certDb 36103 36104 :=
  OptReplay.advanceRup certDb 36103 [(7336,358), (36102,55), (7299,38), (7312,310), (34627,7), (7267,262), (383,383), (4550,319), (7345,126), (7315,62), (6304,512)] (by decide +kernel)
private theorem r36104 : OptReplay.Span certDb 36104 36105 :=
  OptReplay.advanceRup certDb 36104 [(6853,95), (6875,23), (6266,127), (7333,350), (7286,278), (7345,382), (3299,512)] (by decide +kernel)
private theorem r36105 : OptReplay.Span certDb 36105 36106 :=
  OptReplay.advanceRup certDb 36105 [(7286,278), (755,271), (682,327), (3334,319), (13950,110), (13973,94), (6689,512)] (by decide +kernel)
private theorem r36106 : OptReplay.Span certDb 36106 36107 :=
  OptReplay.advanceRup certDb 36106 [(383,359), (36105,22), (27462,55), (16600,294), (7312,310), (3339,512)] (by decide +kernel)
private theorem r36107 : OptReplay.Span certDb 36107 36108 :=
  OptReplay.advanceRup certDb 36107 [(36101,86), (36103,102), (20463,7), (7267,262), (36104,39), (36106,383), (7345,126), (35793,62), (33537,31), (24111,23), (6303,55), (26616,111), (7286,278), (13950,270), (755,512)] (by decide +kernel)
private theorem r36108 : OptReplay.Span certDb 36108 36109 :=
  OptReplay.advanceRup certDb 36108 [(1087,23), (1086,55), (1048,127), (34619,95), (7286,278), (7312,310), (7345,382), (7333,350), (3294,512)] (by decide +kernel)
private theorem r36109 : OptReplay.Span certDb 36109 36110 :=
  OptReplay.advanceRup certDb 36109 [(32480,347), (4058,315), (3294,351), (698,319), (7333,94), (23103,126), (7315,62), (35024,512)] (by decide +kernel)
private theorem r36110 : OptReplay.Span certDb 36110 36111 :=
  OptReplay.advanceRup certDb 36110 [(26553,307), (32480,347), (4058,315), (477,363), (28555,259), (488,275), (29172,355), (33406,291), (36109,311), (7312,54), (1088,39), (1081,103), (7336,358), (383,263), (3279,319), (7267,6), (7315,62), (6225,127), (6526,95), (13992,350), (13973,326), (23688,512)] (by decide +kernel)
private theorem r36111 : OptReplay.Span certDb 36111 36112 :=
  OptReplay.advanceRup certDb 36111 [(25949,319), (3264,359), (7315,62), (7336,102), (6514,512)] (by decide +kernel)
private theorem r36112 : OptReplay.Span certDb 36112 36113 :=
  OptReplay.advanceRup certDb 36112 [(32480,347), (7333,94), (23103,126), (1047,512)] (by decide +kernel)
private theorem r36113 : OptReplay.Span certDb 36113 36114 :=
  OptReplay.advanceRup certDb 36113 [(36112,350), (4058,315), (488,275), (29172,355), (36110,279), (25949,319), (33723,287), (7286,22), (7475,310), (36111,512)] (by decide +kernel)
private theorem r36114 : OptReplay.Span certDb 36114 36115 :=
  OptReplay.advanceRup certDb 36114 [(6233,7), (6221,63), (7267,262), (36086,319), (7315,512)] (by decide +kernel)
private theorem r36115 : OptReplay.Span certDb 36115 36116 :=
  OptReplay.advanceRup certDb 36115 [(26553,307), (32480,347), (4058,315), (477,363), (28555,259), (488,275), (29172,355), (33406,291), (36107,118), (36108,87), (36112,350), (36113,383), (7345,126), (1047,95), (1045,111), (36114,23), (7286,278), (13950,270), (22897,327), (34505,6), (6230,39), (6225,55), (13973,318), (7312,310), (698,512)] (by decide +kernel)
private theorem r36116 : OptReplay.Span certDb 36116 36117 :=
  OptReplay.advanceRup certDb 36116 [(1047,95), (1046,103), (7333,350), (7336,358), (454,271), (3769,319), (450,311), (28166,63), (7315,512)] (by decide +kernel)
private theorem r36117 : OptReplay.Span certDb 36117 36118 :=
  OptReplay.advanceRup certDb 36117 [(6528,23), (6526,55), (7286,278), (7312,310), (27624,512)] (by decide +kernel)
private theorem r36118 : OptReplay.Span certDb 36118 36119 :=
  OptReplay.advanceRup certDb 36118 [(36116,127), (7345,382), (34628,343), (377,351), (7333,94), (36117,63), (7315,318), (3224,271), (20122,359), (23625,311), (7336,102), (7312,54), (1081,512)] (by decide +kernel)
private theorem r36119 : OptReplay.Span certDb 36119 36120 :=
  OptReplay.advanceRup certDb 36119 [(34628,343), (3223,279), (20197,327), (20122,359), (7286,22), (13944,6), (7336,102), (6904,512)] (by decide +kernel)
private theorem r36120 : OptReplay.Span certDb 36120 36121 :=
  OptReplay.advanceRup certDb 36120 [(7312,54), (36119,383), (7345,126), (6290,23), (6260,103), (7286,278), (7336,358), (3785,512)] (by decide +kernel)
private theorem r36121 : OptReplay.Span certDb 36121 36122 :=
  OptReplay.advanceRup certDb 36121 [(36120,310), (450,359), (27624,279), (34955,327), (7336,102), (13944,6), (23554,383), (34721,127), (7345,512)] (by decide +kernel)
private theorem r36122 : OptReplay.Span certDb 36122 36123 :=
  OptReplay.advanceRup certDb 36122 [(450,359), (3227,263), (7336,102), (7267,6), (6863,512)] (by decide +kernel)
private theorem r36123 : OptReplay.Span certDb 36123 36124 :=
  OptReplay.advanceRup certDb 36123 [(7333,94), (36121,319), (7315,62), (35024,127), (7345,382), (36122,311), (7312,54), (28828,103), (7336,358), (36024,327), (451,295), (7487,512)] (by decide +kernel)
private theorem r36124 : OptReplay.Span certDb 36124 36125 :=
  OptReplay.advanceRup certDb 36124 [(454,271), (23497,335), (24163,7), (7267,262), (34662,311), (32340,343), (3803,303), (7496,512)] (by decide +kernel)
private theorem r36125 : OptReplay.Span certDb 36125 36126 :=
  OptReplay.advanceRup certDb 36125 [(36123,350), (377,383), (7345,126), (36124,318), (3769,359), (3800,279), (588,327), (7336,102), (13944,6), (34721,512)] (by decide +kernel)
private theorem r36126 : OptReplay.Span certDb 36126 36127 :=
  OptReplay.advanceRup certDb 36126 [(1053,95), (24111,23), (7333,350), (7286,278), (3806,512)] (by decide +kernel)
private theorem r36127 : OptReplay.Span certDb 36127 36128 :=
  OptReplay.advanceRup certDb 36127 [(36125,86), (36103,102), (20463,7), (7267,262), (36104,39), (36126,127), (7345,382), (377,351), (3227,311), (7333,94), (7312,54), (6852,512)] (by decide +kernel)
private theorem r36128 : OptReplay.Span certDb 36128 36129 :=
  OptReplay.advanceRup certDb 36128 [(7510,466), (14128,474), (2590,419), (27415,427), (27317,451), (36074,491), (28552,394), (2793,403), (4058,315), (7500,442), (34672,411), (477,363), (488,275), (29172,355), (673,331), (7504,322), (26553,307), (32480,347), (23660,282), (28555,259), (1263,500), (36075,428), (36080,404), (1949,461), (1417,509), (1969,389), (1968,421), (36060,453), (98,397), (86,493), (94,469), (1958,445), (1248,74), (31062,476), (1239,34), (27677,91), (1260,106), (1120,43), (1121,11), (27281,59), (34473,413), (19510,99), (6823,3), (6821,51), (36076,19), (1236,26), (31308,123), (7174,67), (36115,374), (36118,119), (36127,512)] (by decide +kernel)
private theorem r36129 : OptReplay.Span certDb 36129 36130 :=
  OptReplay.advanceRup certDb 36129 [(7287,26), (23675,99), (7298,34), (31247,106), (6602,3), (35067,11), (36127,118), (36118,512)] (by decide +kernel)
private theorem r36130 : OptReplay.Span certDb 36130 36131 :=
  OptReplay.advanceRup certDb 36130 [(2590,419), (34672,411), (34750,106), (22665,501), (23658,75), (34752,476), (23780,35), (1248,460), (27298,493), (1239,420), (34323,508), (23690,485), (1482,437), (21720,512)] (by decide +kernel)
private theorem r36131 : OptReplay.Span certDb 36131 36132 :=
  OptReplay.advanceRup certDb 36131 [(27415,427), (27317,451), (28552,394), (2793,403), (1233,404), (2590,419), (7287,26), (36129,66), (28449,11), (36130,98), (1139,35), (1118,107), (1138,75), (1239,420), (1260,492), (20264,476), (1248,460), (25424,512)] (by decide +kernel)
private theorem r36132 : OptReplay.Span certDb 36132 36133 :=
  OptReplay.advanceRup certDb 36132 [(36131,50), (1095,99), (1102,35), (1100,83), (7298,66), (6670,3), (7270,26), (35073,107), (34750,512)] (by decide +kernel)
private theorem r36133 : OptReplay.Span certDb 36133 36134 :=
  OptReplay.advanceRup certDb 36133 [(27415,427), (27317,451), (28552,394), (2793,403), (1233,404), (26333,107), (1061,99), (1260,492), (34750,27), (1236,412), (7287,50), (2330,429), (1446,509), (23552,10), (1242,42), (33455,74), (1191,512)] (by decide +kernel)
private theorem r36134 : OptReplay.Span certDb 36134 36135 :=
  OptReplay.advanceRup certDb 36134 [(27415,427), (27317,451), (28552,394), (2793,403), (1233,404), (2590,419), (34672,411), (36133,123), (36132,90), (27222,75), (25633,35), (19941,27), (1248,460), (1239,420), (1236,412), (7287,50), (31435,429), (35907,477), (326,445), (19940,509), (19539,493), (7563,512)] (by decide +kernel)
private theorem r36135 : OptReplay.Span certDb 36135 36136 :=
  OptReplay.advanceRup certDb 36135 [(1206,43), (17994,429), (1242,512)] (by decide +kernel)
private theorem r36136 : OptReplay.Span certDb 36136 36137 :=
  OptReplay.advanceRup certDb 36136 [(27415,427), (34672,411), (27317,451), (28552,394), (2793,403), (2590,419), (36135,51), (27288,91), (34528,99), (1124,107), (18000,83), (34750,27), (34513,75), (33452,512)] (by decide +kernel)
private theorem r36137 : OptReplay.Span certDb 36137 36138 :=
  OptReplay.advanceRup certDb 36137 [(2330,493), (3210,421), (1260,106), (1239,34), (23669,74), (6590,512)] (by decide +kernel)
private theorem r36138 : OptReplay.Span certDb 36138 36139 :=
  OptReplay.advanceRup certDb 36138 [(6621,99), (34750,106), (23669,74), (34689,512)] (by decide +kernel)
private theorem r36139 : OptReplay.Span certDb 36139 36140 :=
  OptReplay.advanceRup certDb 36139 [(2590,419), (27415,427), (27317,451), (28552,394), (2793,403), (34672,411), (1233,404), (36134,58), (36138,27), (1236,412), (36137,429), (1242,42), (1074,123), (36136,512)] (by decide +kernel)
private theorem r36140 : OptReplay.Span certDb 36140 36141 :=
  OptReplay.advanceRup certDb 36140 [(31447,35), (1239,420), (1101,83), (1105,11), (26675,107), (1209,51), (1211,27), (27288,91), (23356,74), (1260,492), (24607,99), (32744,43), (23249,67), (34455,123), (1242,428), (34468,512)] (by decide +kernel)
private theorem r36141 : OptReplay.Span certDb 36141 36142 :=
  OptReplay.advanceRup certDb 36141 [(1236,412), (36140,59), (31447,35), (1239,420), (3210,405), (31435,461), (325,445), (350,397), (33874,485), (36080,501), (1248,74), (31182,98), (24511,477), (17820,512)] (by decide +kernel)
private theorem r36142 : OptReplay.Span certDb 36142 36143 :=
  OptReplay.advanceRup certDb 36142 [(1236,412), (36141,429), (1242,42), (32744,75), (1248,460), (32756,107), (33455,508), (1260,492), (1436,512)] (by decide +kernel)
private theorem r36143 : OptReplay.Span certDb 36143 36144 :=
  OptReplay.advanceRup certDb 36143 [(27415,427), (1105,11), (31447,35), (36140,59), (36142,26), (1228,3), (32039,66), (7268,42), (6618,99), (34865,512)] (by decide +kernel)
private theorem r36144 : OptReplay.Span certDb 36144 36145 :=
  OptReplay.advanceRup certDb 36144 [(36138,59), (34750,106), (6600,35), (32039,66), (27405,51), (36130,512)] (by decide +kernel)
private theorem r36145 : OptReplay.Span certDb 36145 36146 :=
  OptReplay.advanceRup certDb 36145 [(27415,427), (27317,451), (28552,394), (2793,403), (1233,404), (2590,419), (36144,98), (18505,107), (6966,11), (1260,492), (21450,476), (34749,512)] (by decide +kernel)
private theorem r36146 : OptReplay.Span certDb 36146 36147 :=
  OptReplay.advanceRup certDb 36146 [(36103,102), (1145,79), (20463,7), (6852,55), (7324,334), (7267,262), (7312,310), (3322,512)] (by decide +kernel)
private theorem r36147 : OptReplay.Span certDb 36147 36148 :=
  OptReplay.advanceRup certDb 36147 [(3340,279), (3330,319), (3322,335), (7286,22), (7315,62), (7324,78), (6986,512)] (by decide +kernel)
private theorem r36148 : OptReplay.Span certDb 36148 36149 :=
  OptReplay.advanceRup certDb 36148 [(383,359), (7336,102), (36147,311), (7312,54), (7486,294), (28828,63), (3332,319), (7315,512)] (by decide +kernel)
private theorem r36149 : OptReplay.Span certDb 36149 36150 :=
  OptReplay.advanceRup certDb 36149 [(7312,54), (6863,103), (7006,23), (7004,47), (6984,79), (7336,358), (7286,278), (7324,334), (3271,343), (3273,303), (16604,512)] (by decide +kernel)
private theorem r36150 : OptReplay.Span certDb 36150 36151 :=
  OptReplay.advanceRup certDb 36150 [(3272,335), (3279,279), (7324,78), (7286,22), (6988,512)] (by decide +kernel)
private theorem r36151 : OptReplay.Span certDb 36151 36152 :=
  OptReplay.advanceRup certDb 36151 [(7312,54), (36149,63), (7315,318), (34972,303), (36150,359), (7336,102), (20124,343), (6858,79), (6902,47), (16604,512)] (by decide +kernel)
private theorem r36152 : OptReplay.Span certDb 36152 36153 :=
  OptReplay.advanceRup certDb 36152 [(3320,335), (33468,79), (7324,512)] (by decide +kernel)
private theorem r36153 : OptReplay.Span certDb 36153 36154 :=
  OptReplay.advanceRup certDb 36153 [(7333,94), (36146,87), (36148,263), (7267,6), (36151,310), (36152,319), (7315,62), (6863,103), (7006,23), (7336,358), (7286,278), (35644,512)] (by decide +kernel)
private theorem r36154 : OptReplay.Span certDb 36154 36155 :=
  OptReplay.advanceRup certDb 36154 [(25949,319), (7315,62), (36146,87), (36148,263), (7267,6), (36151,310), (6863,103), (3264,359), (7336,512)] (by decide +kernel)
private theorem r36155 : OptReplay.Span certDb 36155 36156 :=
  OptReplay.advanceRup certDb 36155 [(3294,279), (3286,335), (3264,359), (7286,22), (7324,78), (7336,102), (35813,87), (28826,512)] (by decide +kernel)
private theorem r36156 : OptReplay.Span certDb 36156 36157 :=
  OptReplay.advanceRup certDb 36156 [(36153,350), (25949,319), (7315,62), (36154,95), (36155,311), (7312,54), (34920,263), (34111,31), (7267,6), (34912,86), (7084,512)] (by decide +kernel)
private theorem r36157 : OptReplay.Span certDb 36157 36158 :=
  OptReplay.advanceRup certDb 36157 [(6303,63), (35793,512)] (by decide +kernel)
private theorem r36158 : OptReplay.Span certDb 36158 36159 :=
  OptReplay.advanceRup certDb 36158 [(588,327), (22816,367), (25994,335), (7507,358), (7324,78), (4517,263), (6317,7), (7267,512)] (by decide +kernel)
private theorem r36159 : OptReplay.Span certDb 36159 36160 :=
  OptReplay.advanceRup certDb 36159 [(7267,6), (36088,512)] (by decide +kernel)
private theorem r36160 : OptReplay.Span certDb 36160 36161 :=
  OptReplay.advanceRup certDb 36160 [(7312,54), (36157,87), (36159,262), (36084,350), (34618,343), (36158,319), (36085,7), (31929,367), (7315,62), (34505,271), (24962,79), (31871,335), (7324,512)] (by decide +kernel)
private theorem r36161 : OptReplay.Span certDb 36161 36162 :=
  OptReplay.advanceRup certDb 36161 [(7267,262), (34505,271), (36086,319), (34510,335), (7315,62), (7324,78), (1050,111), (28826,103), (6316,15), (7281,22), (7336,358), (34754,327), (4559,279), (13944,512)] (by decide +kernel)
private theorem r36162 : OptReplay.Span certDb 36162 36163 :=
  OptReplay.advanceRup certDb 36162 [(7267,262), (36161,86), (36103,102), (6267,23), (35793,62), (6297,79), (7286,278), (7324,334), (4767,512)] (by decide +kernel)
private theorem r36163 : OptReplay.Span certDb 36163 36164 :=
  OptReplay.advanceRup certDb 36163 [(36162,6), (36085,263), (26813,87), (36088,512)] (by decide +kernel)
private theorem r36164 : OptReplay.Span certDb 36164 36165 :=
  OptReplay.advanceRup certDb 36164 [(36156,383), (7345,126), (36160,310), (36163,351), (7333,94), (7515,342), (1053,87), (33943,263), (36159,512)] (by decide +kernel)
private theorem r36165 : OptReplay.Span certDb 36165 36166 :=
  OptReplay.advanceRup certDb 36165 [(1047,95), (6225,55), (6230,39), (7312,310), (25266,303), (4516,319), (4188,367), (7497,512)] (by decide +kernel)
private theorem r36166 : OptReplay.Span certDb 36166 36167 :=
  OptReplay.advanceRup certDb 36166 [(36108,87), (7345,126), (1047,95), (1046,103), (7333,350), (7336,358), (36114,23), (7286,278), (36165,7), (7267,262), (36086,319), (7272,70), (7315,62), (6215,512)] (by decide +kernel)
private theorem r36167 : OptReplay.Span certDb 36167 36168 :=
  OptReplay.advanceRup certDb 36167 [(33723,287), (25949,319), (23658,75), (3264,311), (3262,335), (7475,278), (34768,512)] (by decide +kernel)
private theorem r36168 : OptReplay.Span certDb 36168 36169 :=
  OptReplay.advanceRup certDb 36168 [(1081,55), (6514,23), (7312,310), (7286,278), (3294,512)] (by decide +kernel)
private theorem r36169 : OptReplay.Span certDb 36169 36170 :=
  OptReplay.advanceRup certDb 36169 [(32784,99), (25949,319), (7315,62), (36168,103), (7336,358), (383,263), (36167,512)] (by decide +kernel)
private theorem r36170 : OptReplay.Span certDb 36170 36171 :=
  OptReplay.advanceRup certDb 36170 [(383,263), (7267,6), (36151,310), (6534,23), (35644,279), (7286,512)] (by decide +kernel)
private theorem r36171 : OptReplay.Span certDb 36171 36172 :=
  OptReplay.advanceRup certDb 36171 [(36170,359), (7336,102), (6497,79), (1081,55), (6501,7), (7324,334), (7312,310), (7267,262), (3322,512)] (by decide +kernel)
private theorem r36172 : OptReplay.Span certDb 36172 36173 :=
  OptReplay.advanceRup certDb 36172 [(27415,427), (27317,451), (28552,394), (2793,403), (34672,411), (2590,419), (36143,19), (1233,404), (36138,59), (19941,91), (36133,123), (36145,43), (1242,428), (7307,106), (22665,501), (23658,75), (34752,476), (32784,99), (1248,460), (16922,82), (20104,445), (34383,421), (27862,437), (1100,51), (6585,67), (1239,34), (25892,397), (6602,3), (36164,118), (36108,87), (36166,382), (36169,351), (7333,94), (36171,512)] (by decide +kernel)
private theorem r36173 : OptReplay.Span certDb 36173 36174 :=
  OptReplay.advanceRup certDb 36173 [(27415,427), (27317,451), (28552,394), (2793,403), (1233,404), (1236,412), (366,397), (2590,419), (36133,123), (7287,50), (1095,99), (1102,35), (7270,2), (1239,420), (21536,11), (3210,429), (1970,501), (34449,90), (1242,42), (17022,512)] (by decide +kernel)
private theorem r36174 : OptReplay.Span certDb 36174 36175 :=
  OptReplay.advanceRup certDb 36174 [(7510,466), (27415,427), (27317,451), (36074,491), (28552,394), (4058,315), (7500,442), (34672,411), (477,363), (488,275), (29172,355), (673,331), (7504,322), (26553,307), (32480,347), (23660,282), (28555,259), (33406,291), (14128,474), (2793,403), (2590,419), (36128,114), (36143,19), (1233,404), (36139,375), (36172,27), (1236,412), (36173,58), (36137,429), (1242,42), (1074,123), (36136,512)] (by decide +kernel)
private theorem r36175 : OptReplay.Span certDb 36175 36176 :=
  OptReplay.advanceRup certDb 36175 [(32480,347), (4058,315), (7510,466), (27415,427), (27317,451), (477,363), (33406,291), (36174,498), (103,475), (102,419), (16800,512)] (by decide +kernel)
private theorem r36176 : OptReplay.Span certDb 36176 36177 :=
  OptReplay.advanceRup certDb 36176 [(477,363), (28555,259), (21378,384), (32480,347), (4058,315), (673,331), (7510,466), (27415,427), (488,275), (29172,355), (33406,291), (22389,507), (36073,480), (200,449), (204,409), (61,505), (34600,393), (27885,457), (23529,441), (7500,442), (26756,417), (36175,483), (20426,499), (21384,418), (14128,474), (234,512)] (by decide +kernel)
private theorem r36177 : OptReplay.Span certDb 36177 36178 :=
  OptReplay.advanceRup certDb 36177 [(14095,394), (2358,475), (7516,472), (14128,504), (35703,512)] (by decide +kernel)
private theorem r36178 : OptReplay.Span certDb 36178 36179 :=
  OptReplay.advanceRup certDb 36178 [(24055,297), (36069,337), (7510,466), (27415,427), (7488,298), (32480,347), (4058,315), (477,363), (28555,259), (673,331), (488,275), (32583,379), (29172,355), (676,281), (575,353), (23665,313), (23305,257), (7490,376), (21378,384), (28524,321), (30923,345), (31223,265), (36071,401), (36176,489), (7520,490), (36177,498), (103,475), (99,483), (7516,472), (20426,443), (7518,480), (27481,457), (7500,440), (7558,432), (22557,512)] (by decide +kernel)
private theorem r36179 : OptReplay.Span certDb 36179 36180 :=
  OptReplay.advanceRup certDb 36179 [(27415,427), (27317,451), (1648,401), (1645,457), (7470,402), (14123,490), (2340,512)] (by decide +kernel)
private theorem r36180 : OptReplay.Span certDb 36180 36181 :=
  OptReplay.advanceRup certDb 36180 [(27415,427), (27486,481), (7518,482), (36179,489), (7520,490), (14116,440), (2340,403), (23530,401), (7470,512)] (by decide +kernel)
private theorem r36181 : OptReplay.Span certDb 36181 36182 :=
  OptReplay.advanceRup certDb 36181 [(27415,427), (27317,451), (2334,483), (2357,403), (7518,480), (7470,400), (14087,384), (34717,512)] (by decide +kernel)
private theorem r36182 : OptReplay.Span certDb 36182 36183 :=
  OptReplay.advanceRup certDb 36182 [(24055,297), (36069,337), (7510,466), (27415,427), (7488,298), (32480,347), (4058,315), (477,363), (28555,259), (673,331), (27317,451), (488,275), (32583,379), (29172,355), (575,353), (22389,507), (36178,368), (31091,273), (4118,345), (24840,256), (35985,377), (29419,321), (7524,504), (36180,473), (7516,474), (36181,491), (32769,403), (7470,400), (14087,384), (19995,512)] (by decide +kernel)
private theorem r36183 : OptReplay.Span certDb 36183 36184 :=
  OptReplay.advanceRup certDb 36183 [(27317,451), (7470,400), (14087,384), (19995,512)] (by decide +kernel)
private theorem r36184 : OptReplay.Span certDb 36184 36185 :=
  OptReplay.advanceRup certDb 36184 [(27415,427), (27317,451), (36181,491), (32769,512)] (by decide +kernel)
private theorem r36185 : OptReplay.Span certDb 36185 36186 :=
  OptReplay.advanceRup certDb 36185 [(27843,481), (24168,409), (1664,393), (19329,433), (14107,512)] (by decide +kernel)
private theorem r36186 : OptReplay.Span certDb 36186 36187 :=
  OptReplay.advanceRup certDb 36186 [(19995,385), (36185,489), (14116,440), (3183,393), (2670,481), (24211,433), (14107,512)] (by decide +kernel)
private theorem r36187 : OptReplay.Span certDb 36187 36188 :=
  OptReplay.advanceRup certDb 36187 [(36186,401), (27460,385), (23597,441), (36185,489), (14116,512)] (by decide +kernel)
private theorem r36188 : OptReplay.Span certDb 36188 36189 :=
  OptReplay.advanceRup certDb 36188 [(22942,499), (32613,419), (7478,416), (36187,512)] (by decide +kernel)
private theorem r36189 : OptReplay.Span certDb 36189 36190 :=
  OptReplay.advanceRup certDb 36189 [(24055,297), (36069,337), (32583,379), (676,281), (575,353), (477,363), (33406,291), (488,275), (22389,507), (7510,466), (29172,355), (27415,427), (27317,451), (7488,298), (28555,259), (4058,315), (26553,307), (36182,360), (34693,344), (538,321), (540,265), (30923,377), (32588,273), (4118,369), (31125,289), (7524,504), (23665,313), (36183,402), (36184,475), (36188,443), (31257,395), (34512,490), (7500,440), (32628,483), (100,499), (58,489), (7518,480), (14095,400), (1688,512)] (by decide +kernel)
private theorem r36190 : OptReplay.Span certDb 36190 36191 :=
  OptReplay.advanceRup certDb 36190 [(23230,419), (158,395), (23193,512)] (by decide +kernel)
private theorem r36191 : OptReplay.Span certDb 36191 36192 :=
  OptReplay.advanceRup certDb 36191 [(27344,451), (23331,385), (27415,467), (21381,402), (23193,418), (33474,473), (3211,411), (14110,416), (7476,408), (1736,512)] (by decide +kernel)
private theorem r36192 : OptReplay.Span certDb 36192 36193 :=
  OptReplay.advanceRup certDb 36192 [(27415,467), (27344,451), (21381,402), (22389,507), (23331,385), (36190,491), (7567,482), (36191,394), (32586,411), (2624,419), (7476,408), (7478,416), (1736,512)] (by decide +kernel)
private theorem r36193 : OptReplay.Span certDb 36193 36194 :=
  OptReplay.advanceRup certDb 36193 [(27415,467), (22389,507), (27344,451), (7571,474), (7502,448), (36192,442), (234,419), (2803,395), (7478,416), (23193,384), (33529,512)] (by decide +kernel)
private theorem r36194 : OptReplay.Span certDb 36194 36195 :=
  OptReplay.advanceRup certDb 36194 [(94,501), (326,413), (324,437), (32745,428), (31270,476), (33878,421), (35205,512)] (by decide +kernel)
private theorem r36195 : OptReplay.Span certDb 36195 36196 :=
  OptReplay.advanceRup certDb 36195 [(25396,493), (19930,477), (1260,106), (17125,512)] (by decide +kernel)
private theorem r36196 : OptReplay.Span certDb 36196 36197 :=
  OptReplay.advanceRup certDb 36196 [(1254,90), (24824,509), (36194,405), (1233,18), (31550,83), (22389,507), (17908,115), (6798,75), (6806,27), (17123,43), (23821,123), (35351,512)] (by decide +kernel)
private theorem r36197 : OptReplay.Span certDb 36197 36198 :=
  OptReplay.advanceRup certDb 36197 [(1047,127), (17706,6), (6525,71), (6531,47), (6533,31), (7319,326), (7305,302), (7291,286), (34972,319), (3251,367), (13983,512)] (by decide +kernel)
private theorem r36198 : OptReplay.Span certDb 36198 36199 :=
  OptReplay.advanceRup certDb 36198 [(13983,46), (7339,110), (6494,512)] (by decide +kernel)
private theorem r36199 : OptReplay.Span certDb 36199 36200 :=
  OptReplay.advanceRup certDb 36199 [(7319,70), (13973,38), (30111,512)] (by decide +kernel)
private theorem r36200 : OptReplay.Span certDb 36200 36201 :=
  OptReplay.advanceRup certDb 36200 [(7339,110), (36198,126), (1045,512)] (by decide +kernel)
private theorem r36201 : OptReplay.Span certDb 36201 36202 :=
  OptReplay.advanceRup certDb 36201 [(36199,326), (36200,366), (3251,287), (509,279), (505,335), (7291,30), (7475,310), (7469,270), (1225,23), (34916,111), (31045,55), (4217,343), (512,303), (32718,70), (13977,78), (7305,46), (7141,512)] (by decide +kernel)
private theorem r36202 : OptReplay.Span certDb 36202 36203 :=
  OptReplay.advanceRup certDb 36202 [(36201,318), (34972,303), (7305,46), (6570,55), (6494,111), (6575,23), (7312,310), (7339,366), (13950,270), (32354,263), (3277,359), (18956,335), (32515,512)] (by decide +kernel)
private theorem r36203 : OptReplay.Span certDb 36203 36204 :=
  OptReplay.advanceRup certDb 36203 [(7267,262), (17706,126), (391,303), (392,287), (36020,343), (7291,30), (32074,512)] (by decide +kernel)
private theorem r36204 : OptReplay.Span certDb 36204 36205 :=
  OptReplay.advanceRup certDb 36204 [(36203,6), (36197,95), (36202,512)] (by decide +kernel)
private theorem r36205 : OptReplay.Span certDb 36205 36206 :=
  OptReplay.advanceRup certDb 36205 [(34912,30), (7330,126), (1059,512)] (by decide +kernel)
private theorem r36206 : OptReplay.Span certDb 36206 36207 :=
  OptReplay.advanceRup certDb 36206 [(32343,71), (36205,86), (26813,127), (34627,39), (20463,103), (7300,62), (19361,512)] (by decide +kernel)
private theorem r36207 : OptReplay.Span certDb 36207 36208 :=
  OptReplay.advanceRup certDb 36207 [(36206,94), (17282,15), (33553,31), (1171,71), (34627,39), (26561,47), (7291,286), (7319,326), (7305,302), (23140,271), (392,263), (3341,295), (16546,512)] (by decide +kernel)
private theorem r36208 : OptReplay.Span certDb 36208 36209 :=
  OptReplay.advanceRup certDb 36208 [(392,263), (3251,367), (36031,335), (7339,110), (20475,343), (23663,279), (35781,22), (7468,270), (6765,47), (23140,512)] (by decide +kernel)
private theorem r36209 : OptReplay.Span certDb 36209 36210 :=
  OptReplay.advanceRup certDb 36209 [(477,363), (33406,291), (488,275), (7319,326), (36208,287), (7291,30), (1225,23), (7014,47), (7305,302), (391,263), (34972,319), (23114,271), (13939,342), (13983,366), (16546,294), (17728,311), (34278,512)] (by decide +kernel)
private theorem r36210 : OptReplay.Span certDb 36210 36211 :=
  OptReplay.advanceRup certDb 36210 [(36206,94), (26696,63), (28972,31), (1195,23), (6997,47), (7291,286), (7305,302), (34972,319), (3342,279), (3336,311), (16588,512)] (by decide +kernel)
private theorem r36211 : OptReplay.Span certDb 36211 36212 :=
  OptReplay.advanceRup certDb 36211 [(488,275), (36210,71), (36206,94), (17282,15), (477,363), (33406,291), (36207,87), (34680,39), (36209,512)] (by decide +kernel)
private theorem r36212 : OptReplay.Span certDb 36212 36213 :=
  OptReplay.advanceRup certDb 36212 [(36203,6), (477,363), (33406,291), (488,275), (36204,119), (36206,94), (36210,71), (7319,326), (36211,126), (1059,31), (34721,103), (6285,79), (7291,286), (382,359), (3251,367), (36031,335), (16619,512)] (by decide +kernel)
private theorem r36213 : OptReplay.Span certDb 36213 36214 :=
  OptReplay.advanceRup certDb 36213 [(384,343), (7319,326), (35781,262), (32420,271), (34634,512)] (by decide +kernel)
private theorem r36214 : OptReplay.Span certDb 36214 36215 :=
  OptReplay.advanceRup certDb 36214 [(477,363), (33406,291), (488,275), (36203,6), (36212,350), (25949,319), (33723,287), (384,343), (7291,30), (1225,23), (36213,70), (6999,95), (6749,111), (7205,55), (7145,79), (36199,326), (7339,366), (13977,302), (4206,512)] (by decide +kernel)
private theorem r36215 : OptReplay.Span certDb 36215 36216 :=
  OptReplay.advanceRup certDb 36215 [(1195,23), (30111,39), (6999,95), (6749,111), (7205,55), (7339,366), (13950,270), (7312,310), (23538,327), (4242,319), (13973,512)] (by decide +kernel)
private theorem r36216 : OptReplay.Span certDb 36216 36217 :=
  OptReplay.advanceRup certDb 36216 [(22137,15), (1195,23), (30111,39), (593,271), (13950,110), (6746,47), (7305,302), (4789,263), (4788,295), (16546,512)] (by decide +kernel)
private theorem r36217 : OptReplay.Span certDb 36217 36218 :=
  OptReplay.advanceRup certDb 36217 [(7291,286), (1195,23), (6746,47), (28772,63), (7305,302), (33838,311), (4957,319), (4968,279), (16588,512)] (by decide +kernel)
private theorem r36218 : OptReplay.Span certDb 36218 36219 :=
  OptReplay.advanceRup certDb 36218 [(1171,87), (1195,23), (19080,127), (22137,15), (36215,31), (7291,286), (36216,351), (7515,342), (36217,111), (7281,118), (34909,94), (6525,512)] (by decide +kernel)
private theorem r36219 : OptReplay.Span certDb 36219 36220 :=
  OptReplay.advanceRup certDb 36219 [(7339,366), (13950,270), (23538,512)] (by decide +kernel)
private theorem r36220 : OptReplay.Span certDb 36220 36221 :=
  OptReplay.advanceRup certDb 36220 [(22897,351), (32563,311), (7515,342), (33501,512)] (by decide +kernel)
private theorem r36221 : OptReplay.Span certDb 36221 36222 :=
  OptReplay.advanceRup certDb 36221 [(7291,286), (631,263), (4949,319), (25120,294), (28567,279), (32561,311), (7468,366), (7312,54), (16588,62), (4218,303), (1200,47), (7305,512)] (by decide +kernel)
private theorem r36222 : OptReplay.Span certDb 36222 36223 :=
  OptReplay.advanceRup certDb 36222 [(7291,286), (36220,271), (36221,343), (7515,350), (23621,295), (35781,262), (34499,311), (34506,512)] (by decide +kernel)
private theorem r36223 : OptReplay.Span certDb 36223 36224 :=
  OptReplay.advanceRup certDb 36223 [(589,295), (34499,311), (7486,358), (35487,278), (4547,512)] (by decide +kernel)
private theorem r36224 : OptReplay.Span certDb 36224 36225 :=
  OptReplay.advanceRup certDb 36224 [(7291,286), (36220,271), (36222,22), (36223,351), (7515,342), (631,263), (25120,294), (28567,279), (32561,311), (7468,366), (7312,54), (4218,303), (7247,47), (7305,512)] (by decide +kernel)
private theorem r36225 : OptReplay.Span certDb 36225 36226 :=
  OptReplay.advanceRup certDb 36225 [(7319,326), (631,263), (632,311), (4218,367), (4525,359), (24088,335), (16619,512)] (by decide +kernel)
private theorem r36226 : OptReplay.Span certDb 36226 36227 :=
  OptReplay.advanceRup certDb 36226 [(36218,71), (7319,326), (36224,30), (1225,23), (1135,103), (36219,110), (6764,47), (6740,79), (7305,302), (36225,343), (7515,350), (35781,262), (589,295), (22897,271), (36223,287), (4765,335), (4206,367), (24431,359), (34498,310), (31878,512)] (by decide +kernel)
private theorem r36227 : OptReplay.Span certDb 36227 36228 :=
  OptReplay.advanceRup certDb 36227 [(24431,359), (631,343), (681,295), (7515,350), (7486,310), (36223,287), (7291,30), (13946,126), (33780,303), (32074,512)] (by decide +kernel)
private theorem r36228 : OptReplay.Span certDb 36228 36229 :=
  OptReplay.advanceRup certDb 36228 [(20444,111), (13950,22), (7206,39), (6998,95), (13973,512)] (by decide +kernel)
private theorem r36229 : OptReplay.Span certDb 36229 36230 :=
  OptReplay.advanceRup certDb 36229 [(7305,46), (32074,127), (34626,295), (34503,271), (31855,366), (36228,318), (25994,335), (32566,287), (4183,359), (13946,512)] (by decide +kernel)
private theorem r36230 : OptReplay.Span certDb 36230 36231 :=
  OptReplay.advanceRup certDb 36230 [(23539,287), (4779,319), (4557,359), (33456,39), (13946,126), (13973,94), (1055,512)] (by decide +kernel)
private theorem r36231 : OptReplay.Span certDb 36231 36232 :=
  OptReplay.advanceRup certDb 36231 [(36230,303), (7305,46), (36229,342), (4746,319), (34911,271), (36228,512)] (by decide +kernel)
private theorem r36232 : OptReplay.Span certDb 36232 36233 :=
  OptReplay.advanceRup certDb 36232 [(36231,311), (7312,54), (34618,343), (6744,111), (31929,367), (7339,512)] (by decide +kernel)
private theorem r36233 : OptReplay.Span certDb 36233 36234 :=
  OptReplay.advanceRup certDb 36233 [(7319,70), (36232,351), (7515,342), (24342,303), (33943,311), (7305,46), (7312,54), (7008,95), (31214,319), (7203,39), (13973,512)] (by decide +kernel)
private theorem r36234 : OptReplay.Span certDb 36234 36235 :=
  OptReplay.advanceRup certDb 36234 [(7515,342), (33943,311), (4961,319), (7312,54), (6993,95), (1212,39), (13973,512)] (by decide +kernel)
private theorem r36235 : OptReplay.Span certDb 36235 36236 :=
  OptReplay.advanceRup certDb 36235 [(477,363), (33406,291), (488,275), (36214,383), (36226,7), (7267,262), (36227,327), (7319,70), (36233,31), (7291,286), (23539,303), (7305,46), (36234,350), (586,335), (4756,343), (593,271), (18506,319), (20444,111), (13950,22), (7140,79), (7201,55), (13977,512)] (by decide +kernel)
private theorem r36236 : OptReplay.Span certDb 36236 36237 :=
  OptReplay.advanceRup certDb 36236 [(3845,311), (3766,367), (23539,303), (7312,54), (7339,110), (7305,46), (6742,512)] (by decide +kernel)
private theorem r36237 : OptReplay.Span certDb 36237 36238 :=
  OptReplay.advanceRup certDb 36237 [(7291,286), (23540,279), (36236,263), (7267,6), (7458,342), (30111,39), (1195,23), (27627,311), (3815,319), (13973,94), (16588,62), (26696,512)] (by decide +kernel)
private theorem r36238 : OptReplay.Span certDb 36238 36239 :=
  OptReplay.advanceRup certDb 36238 [(6999,95), (6749,111), (7205,55), (36199,318), (7339,366), (7312,310), (3758,512)] (by decide +kernel)
private theorem r36239 : OptReplay.Span certDb 36239 36240 :=
  OptReplay.advanceRup certDb 36239 [(450,359), (27625,303), (13946,126), (33456,39), (1055,95), (32074,342), (13973,318), (4956,512)] (by decide +kernel)
private theorem r36240 : OptReplay.Span certDb 36240 36241 :=
  OptReplay.advanceRup certDb 36240 [(36237,30), (36238,7), (7267,262), (36236,287), (36239,311), (7312,54), (6994,95), (6744,111), (7079,87), (7203,39), (13973,318), (7339,366), (33712,358), (4186,512)] (by decide +kernel)
private theorem r36241 : OptReplay.Span certDb 36241 36242 :=
  OptReplay.advanceRup certDb 36241 [(31869,351), (33942,311), (23632,367), (7312,54), (7339,110), (6744,512)] (by decide +kernel)
private theorem r36242 : OptReplay.Span certDb 36242 36243 :=
  OptReplay.advanceRup certDb 36242 [(36241,263), (7267,6), (6749,111), (7205,55), (7339,366), (7312,310), (3761,303), (19279,512)] (by decide +kernel)
private theorem r36243 : OptReplay.Span certDb 36243 36244 :=
  OptReplay.advanceRup certDb 36243 [(7267,6), (22137,15), (30111,39), (457,295), (3226,383), (31892,367), (32563,271), (7339,110), (16546,46), (6746,512)] (by decide +kernel)
private theorem r36244 : OptReplay.Span certDb 36244 36245 :=
  OptReplay.advanceRup certDb 36244 [(36242,31), (7291,286), (7267,6), (30111,39), (1195,23), (19080,127), (22137,15), (36243,311), (7312,54), (7195,63), (7202,47), (7305,302), (23140,271), (16546,294), (3228,383), (32080,279), (3839,319), (16588,512)] (by decide +kernel)
private theorem r36245 : OptReplay.Span certDb 36245 36246 :=
  OptReplay.advanceRup certDb 36245 [(36240,326), (36242,31), (7291,286), (36244,262), (33942,311), (3766,367), (7312,54), (7339,110), (34684,319), (34737,15), (25251,127), (6742,47), (13983,512)] (by decide +kernel)
private theorem r36246 : OptReplay.Span certDb 36246 36247 :=
  OptReplay.advanceRup certDb 36246 [(7339,110), (7271,6), (13983,126), (34721,103), (6246,79), (16619,512)] (by decide +kernel)
private theorem r36247 : OptReplay.Span certDb 36247 36248 :=
  OptReplay.advanceRup certDb 36247 [(7291,286), (7319,326), (33942,311), (24431,359), (682,279), (3766,367), (392,383), (7312,54), (7339,110), (34684,319), (34737,15), (34330,39), (32565,302), (5100,335), (36246,46), (1200,63), (23493,6), (6765,23), (16588,512)] (by decide +kernel)
private theorem r36248 : OptReplay.Span certDb 36248 36249 :=
  OptReplay.advanceRup certDb 36248 [(7291,286), (1200,63), (7247,23), (13939,342), (24881,279), (28356,311), (3815,319), (16588,512)] (by decide +kernel)
private theorem r36249 : OptReplay.Span certDb 36249 36250 :=
  OptReplay.advanceRup certDb 36249 [(36248,55), (7312,310), (28356,343), (31892,367), (35781,22), (7339,110), (6765,512)] (by decide +kernel)
private theorem r36250 : OptReplay.Span certDb 36250 36251 :=
  OptReplay.advanceRup certDb 36250 [(28356,343), (31892,367), (34955,319), (35781,22), (13983,126), (34843,39), (24108,512)] (by decide +kernel)
private theorem r36251 : OptReplay.Span certDb 36251 36252 :=
  OptReplay.advanceRup certDb 36251 [(451,359), (3829,335), (3763,367), (3839,319), (36246,512)] (by decide +kernel)
private theorem r36252 : OptReplay.Span certDb 36252 36253 :=
  OptReplay.advanceRup certDb 36252 [(7319,326), (7291,286), (36247,263), (7267,6), (36249,47), (7305,302), (36250,311), (7312,54), (33950,39), (25129,15), (36251,295), (16546,270), (32522,367), (34968,319), (33499,335), (4562,359), (36246,512)] (by decide +kernel)
private theorem r36253 : OptReplay.Span certDb 36253 36254 :=
  OptReplay.advanceRup certDb 36253 [(7319,326), (7267,6), (1225,23), (1135,103), (13939,342), (34628,383), (3773,359), (28356,311), (7459,286), (7312,54), (3808,335), (3815,319), (33606,79), (16619,366), (32565,302), (3750,512)] (by decide +kernel)
private theorem r36254 : OptReplay.Span certDb 36254 36255 :=
  OptReplay.advanceRup certDb 36254 [(35353,419), (24824,509), (36194,405), (1233,18), (31550,83), (27415,467), (477,363), (33406,291), (488,275), (22389,507), (1254,90), (36196,107), (1260,492), (27328,501), (23575,461), (1248,74), (17914,59), (7037,51), (7041,3), (31036,11), (1158,67), (26608,115), (16485,122), (25623,27), (6389,99), (34938,43), (36235,374), (36245,71), (7319,326), (36252,30), (36253,262), (31869,351), (33942,311), (24431,359), (23632,367), (7312,54), (7339,110), (33606,79), (1133,103), (6251,127), (6757,47), (16619,334), (13983,318), (7305,302), (5072,512)] (by decide +kernel)
private theorem r36255 : OptReplay.Span certDb 36255 36256 :=
  OptReplay.advanceRup certDb 36255 [(31051,334), (5072,512)] (by decide +kernel)
private theorem r36256 : OptReplay.Span certDb 36256 36257 :=
  OptReplay.advanceRup certDb 36256 [(17251,173), (33614,157), (5949,191), (5940,215), (7390,168), (7376,152), (7405,184), (7420,208), (6143,512)] (by decide +kernel)
private theorem r36257 : OptReplay.Span certDb 36257 36258 :=
  OptReplay.advanceRup certDb 36257 [(31869,351), (33942,311), (24431,359), (631,343), (7333,94), (23632,367), (7312,54), (32550,63), (1055,127), (1148,79), (33503,15), (6974,87), (7008,47), (6530,119), (7010,39), (1133,103), (33377,23), (7309,110), (33395,205), (7305,302), (1249,206), (32930,221), (33394,149), (1234,150), (36255,319), (36256,231), (7431,224), (1258,228), (32947,245), (1264,246), (7438,240), (822,215), (32942,172), (841,233), (1252,212), (5835,237), (7434,512)] (by decide +kernel)
private theorem r36258 : OptReplay.Span certDb 36258 36259 :=
  OptReplay.advanceRup certDb 36258 [(36257,263), (7267,6), (29335,15), (1225,23), (34831,39), (13939,342), (34628,383), (3773,359), (28356,311), (7459,286), (23567,271), (7312,54), (3815,319), (7245,47), (32565,302), (16546,294), (3816,512)] (by decide +kernel)
private theorem r36259 : OptReplay.Span certDb 36259 36260 :=
  OptReplay.advanceRup certDb 36259 [(28356,311), (33501,271), (3816,295), (16546,512)] (by decide +kernel)
private theorem r36260 : OptReplay.Span certDb 36260 36261 :=
  OptReplay.advanceRup certDb 36260 [(13952,350), (16546,294), (589,512)] (by decide +kernel)
private theorem r36261 : OptReplay.Span certDb 36261 36262 :=
  OptReplay.advanceRup certDb 36261 [(1258,228), (35876,239), (32868,159), (1237,156), (784,253), (903,181), (34198,212), (7400,176), (5663,245), (844,241), (7438,512)] (by decide +kernel)
private theorem r36262 : OptReplay.Span certDb 36262 36263 :=
  OptReplay.advanceRup certDb 36262 [(1258,228), (36261,207), (35704,191), (1249,204), (1246,188), (899,157), (5979,165), (5978,173), (1237,158), (1240,166), (1243,174), (6207,512)] (by decide +kernel)
private theorem r36263 : OptReplay.Span certDb 36263 36264 :=
  OptReplay.advanceRup certDb 36263 [(899,157), (898,181), (866,237), (897,197), (7376,152), (7400,176), (7434,232), (7408,192), (5920,512)] (by decide +kernel)
private theorem r36264 : OptReplay.Span certDb 36264 36265 :=
  OptReplay.advanceRup certDb 36264 [(1237,158), (7376,152), (1015,185), (6026,161), (7405,190), (7381,166), (6160,512)] (by decide +kernel)
private theorem r36265 : OptReplay.Span certDb 36265 36266 :=
  OptReplay.advanceRup certDb 36265 [(7431,224), (1258,228), (36262,151), (7370,144), (36263,205), (1249,206), (36264,156), (903,181), (7400,176), (911,161), (1013,185), (972,209), (7381,166), (7405,190), (7420,214), (6101,512)] (by decide +kernel)
private theorem r36266 : OptReplay.Span certDb 36266 36267 :=
  OptReplay.advanceRup certDb 36266 [(889,183), (890,159), (888,199), (1237,156), (33614,151), (7370,144), (7375,190), (5948,167), (5947,175), (5359,255), (7381,160), (7443,248), (35740,200), (35733,512)] (by decide +kernel)
private theorem r36267 : OptReplay.Span certDb 36267 36268 :=
  OptReplay.advanceRup certDb 36267 [(35113,253), (35103,212), (959,173), (5685,245), (17252,247), (1264,512)] (by decide +kernel)
private theorem r36268 : OptReplay.Span certDb 36268 36269 :=
  OptReplay.advanceRup certDb 36268 [(26757,63), (23640,295), (36265,230), (36266,207), (1249,204), (36267,157), (1237,158), (7376,152), (766,255), (7443,248), (810,185), (7405,190), (5955,167), (5595,247), (32875,149), (923,223), (1240,164), (36054,213), (1264,244), (33850,189), (33094,512)] (by decide +kernel)
private theorem r36269 : OptReplay.Span certDb 36269 36270 :=
  OptReplay.advanceRup certDb 36269 [(7267,6), (7291,286), (25129,15), (36248,47), (33950,39), (36259,343), (35781,22), (1175,87), (24108,127), (1089,119), (24102,79), (6904,103), (22127,110), (36260,270), (743,279), (32522,367), (4562,359), (36268,382), (3343,512)] (by decide +kernel)
private theorem r36270 : OptReplay.Span certDb 36270 36271 :=
  OptReplay.advanceRup certDb 36270 [(3226,383), (28356,343), (32563,271), (3802,351), (35781,22), (7333,94), (13952,78), (6992,512)] (by decide +kernel)
private theorem r36271 : OptReplay.Span certDb 36271 36272 :=
  OptReplay.advanceRup certDb 36271 [(7291,286), (7267,6), (36270,311), (7312,54), (25129,15), (36248,47), (33950,39), (7305,302), (36259,343), (36269,318), (35781,22), (588,351), (34120,271), (24102,79), (13952,512)] (by decide +kernel)
private theorem r36272 : OptReplay.Span certDb 36272 36273 :=
  OptReplay.advanceRup certDb 36272 [(7319,326), (36258,31), (7291,286), (36271,262), (31869,351), (33942,311), (631,343), (682,279), (681,295), (3766,367), (7333,94), (7312,54), (27365,271), (34684,319), (13952,78), (6984,63), (6988,23), (16588,512)] (by decide +kernel)
private theorem r36273 : OptReplay.Span certDb 36273 36274 :=
  OptReplay.advanceRup certDb 36273 [(1147,95), (7333,350), (3805,263), (3802,311), (7267,6), (7312,54), (7138,512)] (by decide +kernel)
private theorem r36274 : OptReplay.Span certDb 36274 36275 :=
  OptReplay.advanceRup certDb 36274 [(7291,286), (7267,6), (30111,39), (1195,23), (22137,15), (24374,94), (26696,63), (6997,47), (7305,302), (36260,270), (743,279), (34968,319), (34107,311), (16588,512)] (by decide +kernel)
private theorem r36275 : OptReplay.Span certDb 36275 36276 :=
  OptReplay.advanceRup certDb 36275 [(7291,286), (36273,79), (36274,262), (31869,351), (631,343), (681,295), (13952,270), (27365,512)] (by decide +kernel)
private theorem r36276 : OptReplay.Span certDb 36276 36277 :=
  OptReplay.advanceRup certDb 36276 [(31869,351), (33942,311), (7333,94), (7312,54), (6994,512)] (by decide +kernel)
private theorem r36277 : OptReplay.Span certDb 36277 36278 :=
  OptReplay.advanceRup certDb 36277 [(36275,30), (36276,263), (7267,6), (6999,95), (7205,55), (7333,350), (7312,310), (22245,366), (32190,286), (3746,512)] (by decide +kernel)
private theorem r36278 : OptReplay.Span certDb 36278 36279 :=
  OptReplay.advanceRup certDb 36278 [(6999,95), (7205,55), (7333,350), (36199,318), (7312,310), (22245,366), (3744,512)] (by decide +kernel)
private theorem r36279 : OptReplay.Span certDb 36279 36280 :=
  OptReplay.advanceRup certDb 36279 [(3805,287), (3803,303), (3771,359), (36239,311), (13946,126), (34919,343), (32074,512)] (by decide +kernel)
private theorem r36280 : OptReplay.Span certDb 36280 36281 :=
  OptReplay.advanceRup certDb 36280 [(36278,7), (7267,262), (36279,351), (7333,94), (6994,55), (7312,310), (3845,287), (36239,512)] (by decide +kernel)
private theorem r36281 : OptReplay.Span certDb 36281 36282 :=
  OptReplay.advanceRup certDb 36281 [(36272,70), (36277,327), (36280,31), (7291,286), (17626,351), (36273,79), (13952,270), (32522,367), (33499,335), (7507,358), (451,295), (3784,319), (7487,512)] (by decide +kernel)
private theorem r36282 : OptReplay.Span certDb 36282 36283 :=
  OptReplay.advanceRup certDb 36282 [(7291,286), (7333,94), (26696,63), (1147,79), (13952,270), (743,279), (25330,311), (7312,54), (6993,47), (6995,23), (7305,302), (16588,318), (33500,343), (23649,512)] (by decide +kernel)
private theorem r36283 : OptReplay.Span certDb 36283 36284 :=
  OptReplay.advanceRup certDb 36283 [(7291,286), (36282,350), (36216,7), (586,335), (593,271), (7267,262), (23539,303), (18506,319), (4756,343), (7305,46), (20444,111), (13950,22), (7201,55), (7140,79), (13977,512)] (by decide +kernel)
private theorem r36284 : OptReplay.Span certDb 36284 36285 :=
  OptReplay.advanceRup certDb 36284 [(7291,286), (36283,326), (36223,351), (7333,94), (1147,79), (13952,270), (36220,382), (36203,6), (6525,119), (36210,512)] (by decide +kernel)
private theorem r36285 : OptReplay.Span certDb 36285 36286 :=
  OptReplay.advanceRup certDb 36285 [(1055,127), (6999,7), (17706,383), (7267,262), (36227,512)] (by decide +kernel)
private theorem r36286 : OptReplay.Span certDb 36286 36287 :=
  OptReplay.advanceRup certDb 36286 [(7267,262), (36203,383), (36227,512)] (by decide +kernel)
private theorem r36287 : OptReplay.Span certDb 36287 36288 :=
  OptReplay.advanceRup certDb 36287 [(36285,95), (7333,350), (584,343), (36286,6), (1195,23), (6749,111), (7205,55), (7145,79), (13950,270), (7312,310), (13977,302), (22897,382), (3292,512)] (by decide +kernel)
private theorem r36288 : OptReplay.Span certDb 36288 36289 :=
  OptReplay.advanceRup certDb 36288 [(30111,39), (1195,23), (6999,95), (6749,111), (7205,55), (13973,318), (7333,350), (13950,270), (7312,310), (21315,366), (4242,512)] (by decide +kernel)
private theorem r36289 : OptReplay.Span certDb 36289 36290 :=
  OptReplay.advanceRup certDb 36289 [(36231,311), (7312,54), (34919,343), (34111,63), (6994,95), (6744,111), (7203,39), (33377,23), (13950,270), (13973,318), (587,335), (32341,512)] (by decide +kernel)
private theorem r36290 : OptReplay.Span certDb 36290 36291 :=
  OptReplay.advanceRup certDb 36290 [(36284,30), (36287,327), (36288,7), (7267,262), (36203,383), (36289,351), (7333,94), (7515,342), (6994,55), (33943,311), (7312,512)] (by decide +kernel)
private theorem r36291 : OptReplay.Span certDb 36291 36292 :=
  OptReplay.advanceRup certDb 36291 [(18295,279), (4525,359), (4218,367), (7468,270), (34364,512)] (by decide +kernel)
private theorem r36292 : OptReplay.Span certDb 36292 36293 :=
  OptReplay.advanceRup certDb 36292 [(7515,382), (35781,262), (391,512)] (by decide +kernel)
private theorem r36293 : OptReplay.Span certDb 36293 36294 :=
  OptReplay.advanceRup certDb 36293 [(1225,23), (7333,94), (7014,47), (7305,302), (36292,342), (632,311), (36291,512)] (by decide +kernel)
private theorem r36294 : OptReplay.Span certDb 36294 36295 :=
  OptReplay.advanceRup certDb 36294 [(7319,326), (7329,122), (1225,23), (36293,350), (584,343), (36223,287), (36213,383), (35781,262), (22897,271), (34498,310), (13950,110), (33780,303), (6764,47), (7305,512)] (by decide +kernel)
private theorem r36295 : OptReplay.Span certDb 36295 36296 :=
  OptReplay.advanceRup certDb 36295 [(7502,450), (28486,483), (7488,426), (27415,467), (27850,395), (35353,419), (477,363), (33406,291), (488,275), (22389,507), (23619,468), (34250,491), (22942,403), (24256,475), (26432,444), (31550,83), (20087,453), (24824,509), (36194,405), (1233,18), (36195,429), (36254,476), (27224,501), (24597,493), (20104,461), (224,413), (34323,421), (17098,437), (24331,484), (22763,115), (7542,396), (35202,59), (1260,106), (1248,74), (20255,11), (1239,34), (1123,67), (6844,51), (6851,3), (19504,91), (1120,43), (6824,27), (20412,99), (7329,122), (36281,375), (36290,71), (7319,326), (36286,6), (36294,31), (7291,286), (36224,382), (36223,351), (392,263), (382,359), (3251,367), (34826,295), (7333,94), (7486,310), (20475,343), (3336,303), (35781,22), (7305,46), (34843,39), (6534,119), (24876,102), (33557,512)] (by decide +kernel)
private theorem r36296 : OptReplay.Span certDb 36296 36297 :=
  OptReplay.advanceRup certDb 36296 [(24055,297), (36189,338), (4037,299), (7488,426), (27415,467), (4029,331), (4039,283), (480,347), (483,307), (4032,323), (4041,259), (36069,337), (32583,379), (676,281), (575,353), (477,363), (33406,291), (488,275), (22389,507), (30923,377), (25378,265), (31210,321), (4118,369), (31125,289), (7524,504), (7449,256), (23665,313), (23305,360), (4915,273), (36193,498), (35353,419), (27850,395), (7478,416), (31113,497), (31112,473), (23193,384), (24397,409), (24071,441), (33529,449), (27460,400), (7502,450), (1748,433), (24147,489), (36295,443), (14103,402), (16796,474), (2017,512)] (by decide +kernel)
private theorem r36297 : OptReplay.Span certDb 36297 36298 :=
  OptReplay.advanceRup certDb 36297 [(36069,337), (35985,257), (31223,265), (21378,384), (14096,456), (24979,449), (27481,481), (23237,433), (21387,400), (19931,417), (2109,497), (7550,512)] (by decide +kernel)
private theorem r36298 : OptReplay.Span certDb 36298 36299 :=
  OptReplay.advanceRup certDb 36298 [(24055,297), (7488,426), (676,281), (7476,410), (23489,395), (34693,361), (27415,467), (36069,337), (7520,490), (2365,475), (23230,419), (7516,472), (36297,377), (7524,504), (7511,368), (25755,265), (499,289), (31112,512)] (by decide +kernel)
private theorem r36299 : OptReplay.Span certDb 36299 36300 :=
  OptReplay.advanceRup certDb 36299 [(7516,472), (14096,456), (1645,512)] (by decide +kernel)
private theorem r36300 : OptReplay.Span certDb 36300 36301 :=
  OptReplay.advanceRup certDb 36300 [(23489,395), (7524,504), (7511,368), (25755,265), (499,289), (36299,474), (2808,419), (7478,416), (14086,384), (27460,400), (24147,512)] (by decide +kernel)
private theorem r36301 : OptReplay.Span certDb 36301 36302 :=
  OptReplay.advanceRup certDb 36301 [(34995,457), (7558,432), (31159,472), (23743,401), (1646,449), (21387,512)] (by decide +kernel)
private theorem r36302 : OptReplay.Span certDb 36302 36303 :=
  OptReplay.advanceRup certDb 36302 [(2365,491), (14118,442), (332,403), (26811,512)] (by decide +kernel)
private theorem r36303 : OptReplay.Span certDb 36303 36304 :=
  OptReplay.advanceRup certDb 36303 [(676,281), (34693,361), (24055,297), (7488,426), (27415,467), (36069,337), (7476,410), (23489,395), (36298,488), (36300,376), (35985,257), (27490,321), (31223,265), (21378,384), (22096,313), (36301,505), (36302,475), (7516,472), (14096,456), (24979,449), (2446,401), (21387,512)] (by decide +kernel)
private theorem r36304 : OptReplay.Span certDb 36304 36305 :=
  OptReplay.advanceRup certDb 36304 [(21378,384), (21387,448), (32053,512)] (by decide +kernel)
private theorem r36305 : OptReplay.Span certDb 36305 36306 :=
  OptReplay.advanceRup certDb 36305 [(22898,401), (36304,256), (35985,377), (7524,504), (24397,385), (1659,449), (7527,512)] (by decide +kernel)
private theorem r36306 : OptReplay.Span certDb 36306 36307 :=
  OptReplay.advanceRup certDb 36306 [(27415,467), (23230,419), (7524,504), (7511,368), (25755,265), (24397,385), (31211,473), (499,289), (7516,474), (14086,394), (2365,411), (2338,483), (21382,512)] (by decide +kernel)
private theorem r36307 : OptReplay.Span certDb 36307 36308 :=
  OptReplay.advanceRup certDb 36307 [(36069,337), (676,281), (24055,297), (477,363), (33406,291), (488,275), (22389,507), (32583,379), (36189,338), (4041,259), (4032,323), (480,347), (4037,299), (4039,283), (4029,331), (7488,426), (27415,467), (36296,345), (34693,361), (36303,408), (36305,489), (7520,490), (36306,376), (35985,257), (21378,384), (36304,400), (370,512)] (by decide +kernel)
private theorem r36308 : OptReplay.Span certDb 36308 36309 :=
  OptReplay.advanceRup certDb 36308 [(23348,416), (22543,456), (2951,512)] (by decide +kernel)
private theorem r36309 : OptReplay.Span certDb 36309 36310 :=
  OptReplay.advanceRup certDb 36309 [(575,353), (676,281), (7449,256), (36069,337), (4915,345), (31091,369), (7511,512)] (by decide +kernel)
private theorem r36310 : OptReplay.Span certDb 36310 36311 :=
  OptReplay.advanceRup certDb 36310 [(34955,311), (3785,279), (3784,287), (547,335), (3773,343), (31783,512)] (by decide +kernel)
private theorem r36311 : OptReplay.Span certDb 36311 36312 :=
  OptReplay.advanceRup certDb 36311 [(31447,19), (1096,99), (7269,82), (7320,74), (26022,512)] (by decide +kernel)
private theorem r36312 : OptReplay.Span certDb 36312 36313 :=
  OptReplay.advanceRup certDb 36312 [(505,367), (682,279), (34753,374), (5073,319), (5100,303), (19516,512)] (by decide +kernel)
private theorem r36313 : OptReplay.Span certDb 36313 36314 :=
  OptReplay.advanceRup certDb 36313 [(6863,95), (1135,31), (24374,512)] (by decide +kernel)
private theorem r36314 : OptReplay.Span certDb 36314 36315 :=
  OptReplay.advanceRup certDb 36314 [(25298,339), (31822,307), (3565,299), (7491,512)] (by decide +kernel)
private theorem r36315 : OptReplay.Span certDb 36315 36316 :=
  OptReplay.advanceRup certDb 36315 [(1161,59), (6618,19), (23247,512)] (by decide +kernel)
private theorem r36316 : OptReplay.Span certDb 36316 36317 :=
  OptReplay.advanceRup certDb 36316 [(13952,10), (7291,26), (35843,512)] (by decide +kernel)
private theorem r36317 : OptReplay.Span certDb 36317 36318 :=
  OptReplay.advanceRup certDb 36317 [(32530,95), (1128,71), (6882,39), (7300,512)] (by decide +kernel)
private theorem r36318 : OptReplay.Span certDb 36318 36319 :=
  OptReplay.advanceRup certDb 36318 [(547,327), (17709,311), (3242,343), (28596,512)] (by decide +kernel)
private theorem r36319 : OptReplay.Span certDb 36319 36320 :=
  OptReplay.advanceRup certDb 36319 [(33537,87), (33538,55), (34827,38), (34823,512)] (by decide +kernel)
private theorem r36320 : OptReplay.Span certDb 36320 36321 :=
  OptReplay.advanceRup certDb 36320 [(20188,283), (612,315), (614,267), (25702,298), (7472,306), (723,512)] (by decide +kernel)
private theorem r36321 : OptReplay.Span certDb 36321 36322 :=
  OptReplay.advanceRup certDb 36321 [(1192,75), (6966,43), (33437,512)] (by decide +kernel)
private theorem r36322 : OptReplay.Span certDb 36322 36323 :=
  OptReplay.advanceRup certDb 36322 [(23289,35), (23276,123), (23437,91), (33436,19), (103,467), (25186,426), (2015,459), (24256,443), (35353,419), (1248,460), (21946,492), (1239,420), (25424,477), (23334,437), (34817,412), (31435,429), (34579,402), (27861,468), (26233,512)] (by decide +kernel)
private theorem r36323 : OptReplay.Span certDb 36323 36324 :=
  OptReplay.advanceRup certDb 36323 [(1095,51), (23289,35), (23276,123), (23437,91), (33436,19), (7269,82), (36322,475), (1254,476), (28397,492), (34305,509), (22105,413), (34301,429), (1236,410), (1242,426), (18155,403), (35353,419), (19486,512)] (by decide +kernel)
private theorem r36324 : OptReplay.Span certDb 36324 36325 :=
  OptReplay.advanceRup certDb 36324 [(27344,451), (23276,123), (23437,91), (21381,466), (7540,490), (27415,427), (27421,418), (1242,428), (34492,444), (32,509), (25396,493), (34300,512)] (by decide +kernel)
private theorem r36325 : OptReplay.Span certDb 36325 36326 :=
  OptReplay.advanceRup certDb 36325 [(23437,91), (1254,476), (27344,451), (31254,395), (36324,402), (28559,483), (21384,418), (34495,490), (34492,444), (2382,459), (20104,461), (1248,512)] (by decide +kernel)
private theorem r36326 : OptReplay.Span certDb 36326 36327 :=
  OptReplay.advanceRup certDb 36326 [(36323,499), (23276,123), (23437,91), (33436,19), (7269,82), (1254,476), (36325,411), (1236,412), (22105,493), (29,509), (34300,512)] (by decide +kernel)
private theorem r36327 : OptReplay.Span certDb 36327 36328 :=
  OptReplay.advanceRup certDb 36327 [(827,237), (5663,213), (5672,149), (33109,221), (5669,189), (1261,238), (1252,214), (1255,222), (1246,190), (5794,512)] (by decide +kernel)
private theorem r36328 : OptReplay.Span certDb 36328 36329 :=
  OptReplay.advanceRup certDb 36328 [(35636,183), (814,151), (5565,159), (5563,191), (7375,512)] (by decide +kernel)
private theorem r36329 : OptReplay.Span certDb 36329 36330 :=
  OptReplay.advanceRup certDb 36329 [(827,237), (5666,197), (5668,173), (8901,70), (1243,46), (7140,512)] (by decide +kernel)
private theorem r36330 : OptReplay.Span certDb 36330 36331 :=
  OptReplay.advanceRup certDb 36330 [(261,405), (35060,512)] (by decide +kernel)
private theorem r36331 : OptReplay.Span certDb 36331 36332 :=
  OptReplay.advanceRup certDb 36331 [(23589,480), (201,512)] (by decide +kernel)
private theorem r36332 : OptReplay.Span certDb 36332 36333 :=
  OptReplay.advanceRup certDb 36332 [(3196,405), (25139,512)] (by decide +kernel)
private theorem r36333 : OptReplay.Span certDb 36333 36334 :=
  OptReplay.advanceRup certDb 36333 [(5406,149), (5397,197), (7354,512)] (by decide +kernel)
private theorem r36334 : OptReplay.Span certDb 36334 36335 :=
  OptReplay.advanceRup certDb 36334 [(26201,114), (7307,58), (27720,75), (23437,512)] (by decide +kernel)
private theorem r36335 : OptReplay.Span certDb 36335 36336 :=
  OptReplay.advanceRup certDb 36335 [(1124,59), (1120,75), (1245,442), (1248,458), (32613,403), (19933,512)] (by decide +kernel)
private theorem r36336 : OptReplay.Span certDb 36336 36337 :=
  OptReplay.advanceRup certDb 36336 [(814,247), (5826,175), (5806,223), (1264,118), (1243,46), (1255,94), (6521,79), (6529,55), (6531,7), (1047,127), (33794,512)] (by decide +kernel)
private theorem r36337 : OptReplay.Span certDb 36337 36338 :=
  OptReplay.advanceRup certDb 36337 [(1234,22), (1249,206), (36042,175), (5799,223), (5571,247), (5816,191), (1243,46), (1255,94), (1264,118), (6529,55), (6532,31), (8886,512)] (by decide +kernel)
private theorem r36338 : OptReplay.Span certDb 36338 36339 :=
  OptReplay.advanceRup certDb 36338 [(1148,31), (6522,119), (36033,190), (1237,158), (1264,246), (5631,512)] (by decide +kernel)
private theorem r36339 : OptReplay.Span certDb 36339 36340 :=
  OptReplay.advanceRup certDb 36339 [(36336,151), (1234,22), (36337,78), (36338,95), (1255,222), (36328,247), (5804,175), (1264,118), (1243,46), (6556,512)] (by decide +kernel)
private theorem r36340 : OptReplay.Span certDb 36340 36341 :=
  OptReplay.advanceRup certDb 36340 [(1079,119), (1264,246), (819,223), (1255,94), (6723,31), (6716,79), (1237,158), (1249,206), (35738,150), (5626,512)] (by decide +kernel)
private theorem r36341 : OptReplay.Span certDb 36341 36342 :=
  OptReplay.advanceRup certDb 36341 [(5634,159), (5633,175), (33195,54), (1237,30), (1243,46), (7008,512)] (by decide +kernel)
private theorem r36342 : OptReplay.Span certDb 36342 36343 :=
  OptReplay.advanceRup certDb 36342 [(36341,247), (1264,118), (1047,127), (6476,47), (17517,512)] (by decide +kernel)
private theorem r36343 : OptReplay.Span certDb 36343 36344 :=
  OptReplay.advanceRup certDb 36343 [(1249,206), (36342,95), (1255,222), (819,247), (6035,215), (6041,175), (1264,118), (8894,54), (1243,46), (6491,512)] (by decide +kernel)
private theorem r36344 : OptReplay.Span certDb 36344 36345 :=
  OptReplay.advanceRup certDb 36344 [(36343,78), (1109,47), (1243,174), (17517,126), (6207,159), (6246,7), (36319,31), (1237,512)] (by decide +kernel)
private theorem r36345 : OptReplay.Span certDb 36345 36346 :=
  OptReplay.advanceRup certDb 36345 [(36339,239), (1261,110), (36340,23), (1234,150), (36344,512)] (by decide +kernel)
private theorem r36346 : OptReplay.Span certDb 36346 36347 :=
  OptReplay.advanceRup certDb 36346 [(1109,47), (1108,71), (6715,95), (6484,119), (6734,63), (1243,174), (1255,222), (1264,246), (35856,86), (5606,191), (5604,199), (35793,127), (33924,512)] (by decide +kernel)
private theorem r36347 : OptReplay.Span certDb 36347 36348 :=
  OptReplay.advanceRup certDb 36347 [(1243,174), (5624,247), (6159,191), (1264,118), (8889,126), (1045,512)] (by decide +kernel)
private theorem r36348 : OptReplay.Span certDb 36348 36349 :=
  OptReplay.advanceRup certDb 36348 [(36346,79), (1249,206), (36347,46), (6493,119), (34825,30), (33425,55), (1264,246), (33195,512)] (by decide +kernel)
private theorem r36349 : OptReplay.Span certDb 36349 36350 :=
  OptReplay.advanceRup certDb 36349 [(1261,110), (36348,22), (35467,87), (1079,119), (6722,95), (34823,31), (1264,246), (1255,222), (1237,158), (5610,512)] (by decide +kernel)
private theorem r36350 : OptReplay.Span certDb 36350 36351 :=
  OptReplay.advanceRup certDb 36350 [(36349,238), (863,191), (861,199), (814,247), (7389,222), (1264,118), (5807,159), (5800,207), (1237,30), (1249,78), (6557,512)] (by decide +kernel)
private theorem r36351 : OptReplay.Span certDb 36351 36352 :=
  OptReplay.advanceRup certDb 36351 [(1088,55), (6574,47), (6576,31), (1243,174), (8886,190), (862,512)] (by decide +kernel)
private theorem r36352 : OptReplay.Span certDb 36352 36353 :=
  OptReplay.advanceRup certDb 36352 [(35810,78), (36351,119), (1264,246), (36328,223), (1255,94), (1148,31), (36033,190), (1237,158), (5576,512)] (by decide +kernel)
private theorem r36353 : OptReplay.Span certDb 36353 36354 :=
  OptReplay.advanceRup certDb 36353 [(931,221), (991,149), (990,165), (871,237), (7396,212), (5686,245), (961,133), (5457,253), (6123,157), (7386,228), (36345,167), (1240,38), (36350,151), (1234,22), (35810,78), (36352,239), (1261,110), (1079,119), (6722,95), (6759,55), (6762,47), (6739,31), (1264,246), (1255,222), (1243,174), (8886,190), (5606,512)] (by decide +kernel)
private theorem r36354 : OptReplay.Span certDb 36354 36355 :=
  OptReplay.advanceRup certDb 36354 [(818,223), (1255,94), (6722,39), (6716,79), (1240,166), (1249,206), (5611,512)] (by decide +kernel)
private theorem r36355 : OptReplay.Span certDb 36355 36356 :=
  OptReplay.advanceRup certDb 36355 [(35467,87), (1255,94), (8904,126), (6238,512)] (by decide +kernel)
private theorem r36356 : OptReplay.Span certDb 36356 36357 :=
  OptReplay.advanceRup certDb 36356 [(1261,110), (35467,87), (1252,214), (36354,247), (7367,142), (36355,222), (924,167), (925,159), (1240,38), (35984,94), (6722,512)] (by decide +kernel)
private theorem r36357 : OptReplay.Span certDb 36357 36358 :=
  OptReplay.advanceRup certDb 36357 [(35636,183), (1240,38), (7388,230), (35810,78), (856,199), (23535,135), (7357,214), (5776,223), (1255,94), (6988,55), (6857,103), (8895,512)] (by decide +kernel)
private theorem r36358 : OptReplay.Span certDb 36358 36359 :=
  OptReplay.advanceRup certDb 36358 [(35665,445), (35159,477), (3025,453), (31438,421), (7555,512)] (by decide +kernel)
private theorem r36359 : OptReplay.Span certDb 36359 36360 :=
  OptReplay.advanceRup certDb 36359 [(1120,107), (1191,11), (32485,91), (1260,490), (27830,512)] (by decide +kernel)
private theorem r36360 : OptReplay.Span certDb 36360 36361 :=
  OptReplay.advanceRup certDb 36360 [(1254,474), (23043,443), (7280,26), (1245,58), (1208,51), (27854,99), (1124,107), (1257,482), (8893,418), (1260,490), (2336,512)] (by decide +kernel)
private theorem r36361 : OptReplay.Span certDb 36361 36362 :=
  OptReplay.advanceRup certDb 36361 [(1263,114), (25944,83), (27823,3), (26566,19), (7269,66), (36360,10), (6623,99), (28458,27), (7270,512)] (by decide +kernel)
private theorem r36362 : OptReplay.Span certDb 36362 36363 :=
  OptReplay.advanceRup certDb 36362 [(1263,114), (36359,75), (36361,90), (27638,27), (23437,59), (32117,3), (7270,98), (32784,107), (22980,66), (36315,512)] (by decide +kernel)
private theorem r36363 : OptReplay.Span certDb 36363 36364 :=
  OptReplay.advanceRup certDb 36363 [(24382,123), (27344,451), (1263,114), (36362,43), (1242,426), (27415,467), (7571,474), (34818,411), (1236,26), (27638,91), (22040,11), (23043,443), (19423,491), (1245,58), (1260,106), (6840,3), (6586,83), (31862,75), (23669,512)] (by decide +kernel)
private theorem r36364 : OptReplay.Span certDb 36364 36365 :=
  OptReplay.advanceRup certDb 36364 [(27828,491), (24256,443), (1260,106), (1245,58), (23669,512)] (by decide +kernel)
private theorem r36365 : OptReplay.Span certDb 36365 36366 :=
  OptReplay.advanceRup certDb 36365 [(36364,475), (1254,90), (27638,27), (23437,59), (1236,410), (1245,442), (34852,512)] (by decide +kernel)
private theorem r36366 : OptReplay.Span certDb 36366 36367 :=
  OptReplay.advanceRup certDb 36366 [(34851,58), (1158,67), (6796,107), (27801,512)] (by decide +kernel)
private theorem r36367 : OptReplay.Span certDb 36367 36368 :=
  OptReplay.advanceRup certDb 36367 [(36365,74), (36366,91), (1254,474), (27828,491), (1260,106), (35067,11), (36359,43), (34291,99), (27822,483), (1257,512)] (by decide +kernel)
private theorem r36368 : OptReplay.Span certDb 36368 36369 :=
  OptReplay.advanceRup certDb 36368 [(27832,445), (28347,107), (36366,91), (1260,490), (1254,474), (27828,512)] (by decide +kernel)
private theorem r36369 : OptReplay.Span certDb 36369 36370 :=
  OptReplay.advanceRup certDb 36369 [(1254,474), (27812,10), (27823,3), (27828,491), (24256,443), (19363,35), (1260,106), (1245,58), (26596,512)] (by decide +kernel)
private theorem r36370 : OptReplay.Span certDb 36370 36371 :=
  OptReplay.advanceRup certDb 36370 [(26203,11), (27809,19), (24934,443), (1245,58), (1124,43), (27307,27), (27650,419), (28106,83), (35340,512)] (by decide +kernel)
private theorem r36371 : OptReplay.Span certDb 36371 36372 :=
  OptReplay.advanceRup certDb 36371 [(24984,449), (2949,417), (163,489), (34629,512)] (by decide +kernel)
private theorem r36372 : OptReplay.Span certDb 36372 36373 :=
  OptReplay.advanceRup certDb 36372 [(23328,11), (7020,19), (6768,107), (7279,512)] (by decide +kernel)
private theorem r36373 : OptReplay.Span certDb 36373 36374 :=
  OptReplay.advanceRup certDb 36373 [(22518,82), (23491,443), (25628,483), (24647,491), (1245,58), (1257,98), (36372,91), (1254,474), (25186,426), (2015,512)] (by decide +kernel)
private theorem r36374 : OptReplay.Span certDb 36374 36375 :=
  OptReplay.advanceRup certDb 36374 [(35697,467), (36373,459), (22389,507), (1248,74), (34647,419), (21507,91), (1254,474), (27812,10), (27828,491), (24256,443), (17892,59), (1245,512)] (by decide +kernel)
private theorem r36375 : OptReplay.Span certDb 36375 36376 :=
  OptReplay.advanceRup certDb 36375 [(7563,492), (1254,474), (25186,426), (27828,491), (24256,443), (2015,459), (1245,58), (1248,74), (17892,11), (27822,483), (8880,410), (1257,98), (2025,403), (1095,51), (1061,123), (1138,27), (6939,19), (34528,43), (34579,512)] (by decide +kernel)
private theorem r36376 : OptReplay.Span certDb 36376 36377 :=
  OptReplay.advanceRup certDb 36376 [(27817,123), (19571,412), (23437,74), (23678,107), (1161,67), (27307,27), (32485,43), (23543,99), (7033,51), (7035,19), (27820,490), (34580,512)] (by decide +kernel)
private theorem r36377 : OptReplay.Span certDb 36377 36378 :=
  OptReplay.advanceRup certDb 36377 [(261,453), (36194,445), (94,501), (32768,461), (28558,477), (7555,420), (7563,492), (36374,114), (36375,90), (27811,35), (36376,59), (1245,442), (28332,75), (23491,459), (1248,512)] (by decide +kernel)
private theorem r36378 : OptReplay.Span certDb 36378 36379 :=
  OptReplay.advanceRup certDb 36378 [(1245,442), (23565,19), (34787,403), (23291,506), (22399,512)] (by decide +kernel)
private theorem r36379 : OptReplay.Span certDb 36379 36380 :=
  OptReplay.advanceRup certDb 36379 [(1245,442), (1248,458), (26809,475), (1099,11), (1095,51), (32762,107), (25321,419), (36315,67), (8897,512)] (by decide +kernel)
private theorem r36380 : OptReplay.Span certDb 36380 36381 :=
  OptReplay.advanceRup certDb 36380 [(28332,75), (1248,458), (31299,411), (36379,99), (34374,491), (36378,512)] (by decide +kernel)
private theorem r36381 : OptReplay.Span certDb 36381 36382 :=
  OptReplay.advanceRup certDb 36381 [(94,501), (1263,114), (27344,451), (19571,412), (342,437), (261,453), (36194,445), (27817,123), (36380,58), (23437,74), (32485,43), (23543,99), (7033,51), (27820,490), (27827,512)] (by decide +kernel)
private theorem r36382 : OptReplay.Span certDb 36382 36383 :=
  OptReplay.advanceRup certDb 36382 [(26022,83), (1061,123), (27821,3), (6939,19), (6617,67), (7269,512)] (by decide +kernel)
private theorem r36383 : OptReplay.Span certDb 36383 36384 :=
  OptReplay.advanceRup certDb 36383 [(1254,474), (32168,507), (27578,459), (2598,411), (31568,11), (34449,512)] (by decide +kernel)
private theorem r36384 : OptReplay.Span certDb 36384 36385 :=
  OptReplay.advanceRup certDb 36384 [(94,501), (32768,461), (36194,445), (7563,492), (28558,477), (36377,499), (36381,91), (1263,114), (261,453), (7555,420), (19571,412), (36382,99), (1257,482), (36383,419), (27818,50), (23550,2), (7179,11), (27819,122), (23552,512)] (by decide +kernel)
private theorem r36385 : OptReplay.Span certDb 36385 36386 :=
  OptReplay.advanceRup certDb 36385 [(94,501), (32768,461), (28558,477), (36194,445), (7563,492), (36377,499), (36381,91), (1254,474), (1263,114), (19571,412), (342,437), (36384,75), (1248,458), (27823,3), (23276,123), (26809,443), (31772,491), (34747,467), (23551,51), (8888,42), (8892,426), (34528,99), (31529,512)] (by decide +kernel)
private theorem r36386 : OptReplay.Span certDb 36386 36387 :=
  OptReplay.advanceRup certDb 36386 [(94,501), (36194,445), (32768,461), (7563,492), (28558,477), (36377,499), (1263,114), (36381,91), (1254,474), (36385,59), (1245,442), (23043,10), (26809,459), (1105,19), (35067,107), (1248,74), (23235,35), (27804,122), (32780,512)] (by decide +kernel)
private theorem r36387 : OptReplay.Span certDb 36387 36388 :=
  OptReplay.advanceRup certDb 36387 [(22634,474), (27373,459), (22665,107), (31610,123), (24194,466), (1260,490), (21311,83), (31519,403), (103,499), (2334,483), (32724,418), (1257,98), (8900,66), (17714,512)] (by decide +kernel)
private theorem r36388 : OptReplay.Span certDb 36388 36389 :=
  OptReplay.advanceRup certDb 36388 [(729,271), (35990,256), (7360,264), (27489,321), (18297,512)] (by decide +kernel)
private theorem r36389 : OptReplay.Span certDb 36389 36390 :=
  OptReplay.advanceRup certDb 36389 [(27489,321), (446,281), (18297,265), (7476,282), (7460,266), (751,512)] (by decide +kernel)
private theorem r36390 : OptReplay.Span certDb 36390 36391 :=
  OptReplay.advanceRup certDb 36390 [(540,361), (678,281), (25752,305), (7520,362), (7476,282), (21379,306), (31771,512)] (by decide +kernel)
private theorem r36391 : OptReplay.Span certDb 36391 36392 :=
  OptReplay.advanceRup certDb 36391 [(5887,209), (35994,512)] (by decide +kernel)
private theorem r36392 : OptReplay.Span certDb 36392 36393 :=
  OptReplay.advanceRup certDb 36392 [(35093,389), (24358,445), (7532,420), (7548,404), (2271,512)] (by decide +kernel)
private theorem r36393 : OptReplay.Span certDb 36393 36394 :=
  OptReplay.advanceRup certDb 36393 [(1263,114), (27426,83), (8903,122), (1075,27), (23276,74), (25693,512)] (by decide +kernel)
private theorem r36394 : OptReplay.Span certDb 36394 36395 :=
  OptReplay.advanceRup certDb 36394 [(23508,469), (24,509), (7572,476), (25396,445), (24647,499), (31772,475), (148,483), (1263,114), (21384,418), (24866,58), (34245,507), (27544,403), (2377,443), (23233,466), (36393,98), (1095,51), (19898,27), (8885,512)] (by decide +kernel)
private theorem r36395 : OptReplay.Span certDb 36395 36396 :=
  OptReplay.advanceRup certDb 36395 [(24,509), (34512,467), (1251,82), (1063,123), (26022,75), (1101,19), (1100,51), (27426,98), (31686,67), (23437,91), (23289,35), (24143,3), (34301,26), (19898,512)] (by decide +kernel)
private theorem r36396 : OptReplay.Span certDb 36396 36397 :=
  OptReplay.advanceRup certDb 36396 [(1095,51), (1096,35), (17779,75), (25321,419), (1239,512)] (by decide +kernel)
private theorem r36397 : OptReplay.Span certDb 36397 36398 :=
  OptReplay.advanceRup certDb 36397 [(25396,445), (7548,404), (34418,421), (24,509), (143,453), (19571,469), (24866,58), (34328,476), (36395,442), (36396,99), (27426,83), (8903,122), (1251,466), (23276,74), (1070,91), (6349,35), (1074,43), (6448,51), (34455,426), (27415,512)] (by decide +kernel)
private theorem r36398 : OptReplay.Span certDb 36398 36399 :=
  OptReplay.advanceRup certDb 36398 [(25396,445), (7548,404), (143,453), (34418,421), (19571,469), (24,509), (27344,451), (1263,114), (24866,58), (27716,107), (36397,474), (34747,467), (1251,82), (21381,402), (27426,98), (32760,411), (6621,27), (1236,512)] (by decide +kernel)
private theorem r36399 : OptReplay.Span certDb 36399 36400 :=
  OptReplay.advanceRup certDb 36399 [(103,467), (25186,426), (1251,82), (2015,459), (26022,75), (1248,512)] (by decide +kernel)
private theorem r36400 : OptReplay.Span certDb 36400 36401 :=
  OptReplay.advanceRup certDb 36400 [(19571,469), (36399,475), (24,509), (34328,476), (34418,421), (25396,445), (22389,507), (1248,74), (34564,419), (22462,403), (26022,83), (20075,67), (27568,91), (1239,34), (27282,107), (34749,27), (19486,99), (31447,19), (6349,123), (32747,43), (25692,512)] (by decide +kernel)
private theorem r36401 : OptReplay.Span certDb 36401 36402 :=
  OptReplay.advanceRup certDb 36401 [(25396,445), (7548,404), (34418,421), (7554,484), (143,453), (27652,397), (24,509), (34328,476), (19571,469), (24866,58), (36400,458), (19984,467), (27716,107), (1251,82), (31686,67), (1063,123), (26022,75), (1101,19), (1100,51), (27426,98), (23437,91), (23289,35), (24143,3), (34301,26), (6621,512)] (by decide +kernel)
private theorem r36402 : OptReplay.Span certDb 36402 36403 :=
  OptReplay.advanceRup certDb 36402 [(25396,445), (7548,404), (143,453), (27652,397), (24,509), (34328,476), (34418,421), (19571,469), (36401,115), (36014,27), (31654,443), (1236,410), (1245,58), (34512,467), (1251,82), (24860,75), (31814,3), (1248,458), (22110,34), (31506,123), (2047,403), (7270,98), (26011,50), (1141,512)] (by decide +kernel)
private theorem r36403 : OptReplay.Span certDb 36403 36404 :=
  OptReplay.advanceRup certDb 36403 [(25396,445), (7548,404), (19571,469), (34418,421), (36402,499), (27344,451), (1263,114), (36398,459), (7567,482), (1248,74), (22462,403), (26022,83), (23705,442), (21381,466), (34672,411), (27415,427), (1236,26), (18072,474), (34689,107), (1138,99), (34750,512)] (by decide +kernel)
private theorem r36404 : OptReplay.Span certDb 36404 36405 :=
  OptReplay.advanceRup certDb 36404 [(34689,107), (31247,58), (20120,91), (1211,19), (1208,51), (6676,35), (1192,11), (34450,512)] (by decide +kernel)
private theorem r36405 : OptReplay.Span certDb 36405 36406 :=
  OptReplay.advanceRup certDb 36405 [(887,145), (5496,193), (23757,129), (804,209), (7349,512)] (by decide +kernel)
private theorem r36406 : OptReplay.Span certDb 36406 36407 :=
  OptReplay.advanceRup certDb 36406 [(24358,509), (32745,512)] (by decide +kernel)
private theorem r36407 : OptReplay.Span certDb 36407 36408 :=
  OptReplay.advanceRup certDb 36407 [(86,501), (32768,461), (36406,445), (143,453), (25673,421), (22459,485), (35159,397), (27266,413), (28558,469), (22479,512)] (by decide +kernel)
private theorem r36408 : OptReplay.Span certDb 36408 36409 :=
  OptReplay.advanceRup certDb 36408 [(86,501), (36406,445), (143,453), (36407,477), (7572,468), (7555,420), (27675,397), (19571,412), (36386,484), (2586,512)] (by decide +kernel)
private theorem r36409 : OptReplay.Span certDb 36409 36410 :=
  OptReplay.advanceRup certDb 36409 [(970,193), (1033,161), (7383,512)] (by decide +kernel)
private theorem r36410 : OptReplay.Span certDb 36410 36411 :=
  OptReplay.advanceRup certDb 36410 [(930,205), (783,237), (793,133), (5449,197), (7413,228), (7354,148), (8521,512)] (by decide +kernel)
private theorem r36411 : OptReplay.Span certDb 36411 36412 :=
  OptReplay.advanceRup certDb 36411 [(930,205), (36410,173), (5431,181), (7396,512)] (by decide +kernel)
private theorem r36412 : OptReplay.Span certDb 36412 36413 :=
  OptReplay.advanceRup certDb 36412 [(7397,188), (7396,180), (5967,512)] (by decide +kernel)
private theorem r36413 : OptReplay.Span certDb 36413 36414 :=
  OptReplay.advanceRup certDb 36413 [(930,205), (5833,237), (36411,253), (36412,172), (1027,133), (5965,197), (8643,149), (7354,512)] (by decide +kernel)
private theorem r36414 : OptReplay.Span certDb 36414 36415 :=
  OptReplay.advanceRup certDb 36414 [(6202,177), (6184,201), (5540,209), (7392,512)] (by decide +kernel)
private theorem r36415 : OptReplay.Span certDb 36415 36416 :=
  OptReplay.advanceRup certDb 36415 [(19457,449), (23727,489), (14071,512)] (by decide +kernel)
private theorem r36416 : OptReplay.Span certDb 36416 36417 :=
  OptReplay.advanceRup certDb 36416 [(909,225), (1028,169), (1040,153), (36414,249), (7350,512)] (by decide +kernel)
private theorem r36417 : OptReplay.Span certDb 36417 36418 :=
  OptReplay.advanceRup certDb 36417 [(994,185), (1028,169), (5921,233), (5554,249), (7393,512)] (by decide +kernel)
private theorem r36418 : OptReplay.Span certDb 36418 36419 :=
  OptReplay.advanceRup certDb 36418 [(25788,449), (21858,488), (23533,512)] (by decide +kernel)
private theorem r36419 : OptReplay.Span certDb 36419 36420 :=
  OptReplay.advanceRup certDb 36419 [(5543,185), (5545,177), (7371,512)] (by decide +kernel)
private theorem r36420 : OptReplay.Span certDb 36420 36421 :=
  OptReplay.advanceRup certDb 36420 [(36417,193), (8538,233), (5539,201), (7410,512)] (by decide +kernel)
private theorem r36421 : OptReplay.Span certDb 36421 36422 :=
  OptReplay.advanceRup certDb 36421 [(5967,181), (930,205), (1027,173), (8637,213), (7396,512)] (by decide +kernel)
private theorem r36422 : OptReplay.Span certDb 36422 36423 :=
  OptReplay.advanceRup certDb 36422 [(18629,429), (373,397), (306,453), (3036,437), (367,413), (35182,477), (24096,508), (16942,507), (35093,493), (26100,469), (1423,501), (19386,35), (24389,58), (35160,512)] (by decide +kernel)
private theorem r36423 : OptReplay.Span certDb 36423 36424 :=
  OptReplay.advanceRup certDb 36423 [(23334,493), (23503,512)] (by decide +kernel)
private theorem r36424 : OptReplay.Span certDb 36424 36425 :=
  OptReplay.advanceRup certDb 36424 [(36423,437), (7548,412), (1950,501), (35,509), (28422,468), (23507,512)] (by decide +kernel)
private theorem r36425 : OptReplay.Span certDb 36425 36426 :=
  OptReplay.advanceRup certDb 36425 [(35,413), (24313,437), (7548,512)] (by decide +kernel)
private theorem r36426 : OptReplay.Span certDb 36426 36427 :=
  OptReplay.advanceRup certDb 36426 [(32613,443), (32032,82), (31996,42), (27426,98), (34528,512)] (by decide +kernel)
private theorem r36427 : OptReplay.Span certDb 36427 36428 :=
  OptReplay.advanceRup certDb 36427 [(34957,451), (7572,476), (31660,123), (36426,403), (21381,466), (25957,426), (27415,512)] (by decide +kernel)
private theorem r36428 : OptReplay.Span certDb 36428 36429 :=
  OptReplay.advanceRup certDb 36428 [(1152,63), (1151,71), (32530,15), (1148,31), (22562,126), (6989,47), (6715,111), (6987,55), (6857,103), (1047,119), (33230,512)] (by decide +kernel)
private theorem r36429 : OptReplay.Span certDb 36429 36430 :=
  OptReplay.advanceRup certDb 36429 [(1151,71), (1152,63), (36428,79), (35810,23), (34850,7), (7272,86), (35793,127), (34619,119), (33498,30), (6976,47), (7309,110), (26681,15), (32917,512)] (by decide +kernel)
private theorem r36430 : OptReplay.Span certDb 36430 36431 :=
  OptReplay.advanceRup certDb 36430 [(17708,453), (20104,477), (7533,388), (7572,508), (19019,512)] (by decide +kernel)
private theorem r36431 : OptReplay.Span certDb 36431 36432 :=
  OptReplay.advanceRup certDb 36431 [(290,397), (27861,493), (7542,512)] (by decide +kernel)
private theorem r36432 : OptReplay.Span certDb 36432 36433 :=
  OptReplay.advanceRup certDb 36432 [(83,503), (299,447), (32251,512)] (by decide +kernel)
private theorem r36433 : OptReplay.Span certDb 36433 36434 :=
  OptReplay.advanceRup certDb 36433 [(31435,421), (28038,509), (260,469), (26775,501), (7572,476), (7554,484), (34630,512)] (by decide +kernel)
private theorem r36434 : OptReplay.Span certDb 36434 36435 :=
  OptReplay.advanceRup certDb 36434 [(26727,103), (6555,47), (6557,31), (6535,87), (1258,230), (1243,174), (1237,158), (1252,214), (5944,512)] (by decide +kernel)
private theorem r36435 : OptReplay.Span certDb 36435 36436 :=
  OptReplay.advanceRup certDb 36435 [(5587,231), (5618,191), (1258,102), (1246,62), (6879,512)] (by decide +kernel)
private theorem r36436 : OptReplay.Span certDb 36436 36437 :=
  OptReplay.advanceRup certDb 36436 [(779,245), (1264,246), (5413,205), (1249,78), (5415,165), (781,229), (7386,180), (5414,197), (786,213), (5416,149), (7354,132), (8517,141), (788,157), (787,189), (1252,214), (31836,183), (822,151), (1234,22), (36435,159), (7375,190), (1237,30), (33357,239), (8883,14), (24439,126), (1148,95), (33605,38), (7142,71), (34831,7), (32492,512)] (by decide +kernel)
private theorem r36437 : OptReplay.Span certDb 36437 36438 :=
  OptReplay.advanceRup certDb 36437 [(5413,205), (1249,78), (5414,197), (5415,165), (783,173), (5416,149), (779,245), (787,189), (1264,246), (36436,86), (1167,71), (1169,47), (35813,23), (33359,62), (1243,174), (1234,150), (7067,39), (5633,167), (1240,512)] (by decide +kernel)
private theorem r36438 : OptReplay.Span certDb 36438 36439 :=
  OptReplay.advanceRup certDb 36438 [(6536,31), (6502,103), (1087,23), (1237,158), (1258,230), (1234,150), (5959,512)] (by decide +kernel)
private theorem r36439 : OptReplay.Span certDb 36439 36440 :=
  OptReplay.advanceRup certDb 36439 [(5945,231), (6114,191), (6115,175), (1258,102), (1246,62), (1243,46), (6512,512)] (by decide +kernel)
private theorem r36440 : OptReplay.Span certDb 36440 36441 :=
  OptReplay.advanceRup certDb 36440 [(5415,165), (783,173), (5413,205), (5416,149), (781,229), (786,213), (788,157), (787,189), (1249,78), (36437,118), (36434,39), (1240,166), (36438,87), (1252,214), (36439,151), (1234,22), (6522,95), (6558,31), (6507,103), (6556,47), (24109,127), (1237,158), (1258,230), (33641,512)] (by decide +kernel)
private theorem r36441 : OptReplay.Span certDb 36441 36442 :=
  OptReplay.advanceRup certDb 36441 [(6574,39), (6564,63), (1240,166), (1246,190), (6101,512)] (by decide +kernel)
private theorem r36442 : OptReplay.Span certDb 36442 36443 :=
  OptReplay.advanceRup certDb 36442 [(949,183), (950,175), (1243,46), (36441,23), (1234,150), (822,247), (36439,167), (5940,231), (7388,512)] (by decide +kernel)
private theorem r36443 : OptReplay.Span certDb 36443 36444 :=
  OptReplay.advanceRup certDb 36443 [(786,213), (787,189), (781,229), (5416,149), (783,173), (5415,165), (36440,206), (36442,215), (1252,86), (1087,23), (34619,95), (788,157), (36434,79), (1090,15), (6542,63), (35947,103), (30758,231), (1258,512)] (by decide +kernel)
private theorem r36444 : OptReplay.Span certDb 36444 36445 :=
  OptReplay.advanceRup certDb 36444 [(6504,47), (6505,31), (1243,174), (1237,158), (6161,512)] (by decide +kernel)
private theorem r36445 : OptReplay.Span certDb 36445 36446 :=
  OptReplay.advanceRup certDb 36445 [(36440,206), (5415,165), (783,173), (5416,149), (781,229), (779,245), (786,213), (788,157), (787,189), (36442,215), (1252,86), (34619,95), (1087,23), (36443,39), (1240,166), (36438,79), (36444,103), (22384,15), (1258,230), (7282,30), (30758,62), (35125,512)] (by decide +kernel)
private theorem r36446 : OptReplay.Span certDb 36446 36447 :=
  OptReplay.advanceRup certDb 36446 [(817,231), (5625,159), (5623,175), (1258,102), (1237,30), (1243,46), (6874,512)] (by decide +kernel)
private theorem r36447 : OptReplay.Span certDb 36447 36448 :=
  OptReplay.advanceRup certDb 36447 [(36429,95), (6866,79), (34845,47), (35110,111), (1132,55), (6875,23), (33609,31), (1234,150), (29609,223), (34434,512)] (by decide +kernel)
private theorem r36448 : OptReplay.Span certDb 36448 36449 :=
  OptReplay.advanceRup certDb 36448 [(36446,167), (1240,38), (36447,103), (1258,230), (5589,151), (5588,175), (890,159), (1234,22), (1243,46), (1237,30), (7096,512)] (by decide +kernel)
private theorem r36449 : OptReplay.Span certDb 36449 36450 :=
  OptReplay.advanceRup certDb 36449 [(779,245), (786,213), (788,157), (781,229), (5416,149), (5413,205), (783,173), (5415,165), (36440,206), (36445,119), (1264,246), (36448,87), (1252,214), (950,175), (5611,167), (5585,231), (1243,46), (1240,38), (1258,102), (34845,512)] (by decide +kernel)
private theorem r36450 : OptReplay.Span certDb 36450 36451 :=
  OptReplay.advanceRup certDb 36450 [(1264,246), (822,151), (5612,159), (5566,239), (1237,30), (8883,14), (6907,512)] (by decide +kernel)
private theorem r36451 : OptReplay.Span certDb 36451 36452 :=
  OptReplay.advanceRup certDb 36451 [(28958,71), (6907,15), (6896,63), (32794,512)] (by decide +kernel)
private theorem r36452 : OptReplay.Span certDb 36452 36453 :=
  OptReplay.advanceRup certDb 36452 [(779,245), (1264,246), (786,213), (1252,214), (822,151), (36449,237), (788,157), (787,189), (34845,39), (1240,164), (935,141), (5454,173), (5452,181), (7365,148), (7396,204), (36450,207), (36451,31), (1237,158), (5618,191), (1246,62), (8886,54), (1200,512)] (by decide +kernel)
private theorem r36453 : OptReplay.Span certDb 36453 36454 :=
  OptReplay.advanceRup certDb 36453 [(28826,79), (28828,55), (7308,512)] (by decide +kernel)
private theorem r36454 : OptReplay.Span certDb 36454 36455 :=
  OptReplay.advanceRup certDb 36454 [(33357,239), (7414,512)] (by decide +kernel)
private theorem r36455 : OptReplay.Span certDb 36455 36456 :=
  OptReplay.advanceRup certDb 36455 [(786,213), (1252,214), (779,245), (1264,246), (36449,237), (788,157), (787,189), (36452,47), (36453,63), (1246,190), (5618,159), (1237,30), (5568,239), (35109,111), (1261,512)] (by decide +kernel)
private theorem r36456 : OptReplay.Span certDb 36456 36457 :=
  OptReplay.advanceRup certDb 36456 [(786,213), (1252,214), (779,245), (1264,246), (36449,237), (788,157), (34017,239), (5587,159), (1261,110), (1237,30), (34823,39), (32787,54), (1240,164), (34111,63), (6757,47), (6251,127), (5454,173), (17252,512)] (by decide +kernel)
private theorem r36457 : OptReplay.Span certDb 36457 36458 :=
  OptReplay.advanceRup certDb 36457 [(818,223), (1246,190), (8898,70), (5618,159), (6321,31), (1237,512)] (by decide +kernel)
private theorem r36458 : OptReplay.Span certDb 36458 36459 :=
  OptReplay.advanceRup certDb 36458 [(779,245), (1264,246), (786,213), (1252,214), (822,151), (36449,237), (788,157), (787,189), (36455,103), (36456,231), (1258,228), (5430,197), (5432,165), (36411,141), (1240,38), (36429,95), (7330,126), (36457,62), (21520,15), (1050,111), (1193,71), (8883,238), (32980,206), (5566,512)] (by decide +kernel)
private theorem r36459 : OptReplay.Span certDb 36459 36460 :=
  OptReplay.advanceRup certDb 36459 [(1249,78), (36429,95), (7151,31), (7152,15), (16465,512)] (by decide +kernel)
private theorem r36460 : OptReplay.Span certDb 36460 36461 :=
  OptReplay.advanceRup certDb 36460 [(787,189), (786,213), (1252,214), (779,245), (1264,246), (36458,166), (5617,191), (1246,62), (825,143), (5611,207), (818,223), (788,157), (5429,205), (36411,141), (1249,78), (28826,103), (36459,39), (7299,54), (26757,23), (6733,111), (7148,15), (7281,512)] (by decide +kernel)
private theorem r36461 : OptReplay.Span certDb 36461 36462 :=
  OptReplay.advanceRup certDb 36461 [(779,245), (1264,246), (36449,237), (786,213), (787,189), (1252,214), (36458,166), (5611,207), (817,231), (5617,191), (1246,62), (36460,229), (1258,102), (28826,79), (31853,15), (34982,71), (1249,204), (23547,111), (928,197), (32980,512)] (by decide +kernel)
private theorem r36462 : OptReplay.Span certDb 36462 36463 :=
  OptReplay.advanceRup certDb 36462 [(36461,86), (779,245), (1264,246), (786,213), (24880,23), (7281,110), (6724,79), (6731,7), (6730,55), (28772,71), (23547,103), (6710,95), (1249,204), (24260,30), (1258,230), (930,141), (5447,181), (5448,173), (23558,47), (34017,239), (816,183), (16476,214), (8883,150), (822,512)] (by decide +kernel)
private theorem r36463 : OptReplay.Span certDb 36463 36464 :=
  OptReplay.advanceRup certDb 36463 [(23600,55), (21520,39), (7299,512)] (by decide +kernel)
private theorem r36464 : OptReplay.Span certDb 36464 36465 :=
  OptReplay.advanceRup certDb 36464 [(822,151), (5618,191), (5569,239), (35413,512)] (by decide +kernel)
private theorem r36465 : OptReplay.Span certDb 36465 36466 :=
  OptReplay.advanceRup certDb 36465 [(36461,86), (36463,102), (34982,71), (779,245), (1264,246), (36449,237), (786,213), (788,157), (1249,204), (928,197), (5447,181), (5448,173), (32980,110), (6708,31), (6730,55), (6695,47), (1237,158), (32894,223), (1243,174), (32880,231), (36464,215), (16476,182), (35309,167), (35636,239), (824,151), (998,191), (35429,512)] (by decide +kernel)
private theorem r36466 : OptReplay.Span certDb 36466 36467 :=
  OptReplay.advanceRup certDb 36466 [(36461,86), (779,245), (1264,246), (36449,237), (788,157), (36462,14), (36463,102), (34982,71), (36465,78), (35813,23), (1145,95), (7068,31), (6724,111), (1237,158), (1261,238), (33778,205), (814,151), (32833,149), (1234,512)] (by decide +kernel)
private theorem r36467 : OptReplay.Span certDb 36467 36468 :=
  OptReplay.advanceRup certDb 36467 [(7068,31), (6724,111), (1237,158), (1261,238), (5572,512)] (by decide +kernel)
private theorem r36468 : OptReplay.Span certDb 36468 36469 :=
  OptReplay.advanceRup certDb 36468 [(33742,231), (5572,159), (1258,102), (1237,30), (6854,95), (35279,512)] (by decide +kernel)
private theorem r36469 : OptReplay.Span certDb 36469 36470 :=
  OptReplay.advanceRup certDb 36469 [(1261,110), (6710,95), (6730,55), (1050,127), (6731,7), (35467,23), (1264,246), (35109,103), (35775,15), (1258,230), (33733,512)] (by decide +kernel)
private theorem r36470 : OptReplay.Span certDb 36470 36471 :=
  OptReplay.advanceRup certDb 36470 [(36461,86), (779,245), (1264,246), (36449,237), (788,157), (36466,206), (36467,79), (36468,239), (1261,110), (6731,7), (1050,127), (6730,55), (6710,95), (36469,31), (1237,158), (7273,102), (32985,39), (5626,151), (5625,167), (6695,47), (1240,164), (5454,173), (5452,181), (1243,174), (8886,190), (6158,512)] (by decide +kernel)
private theorem r36471 : OptReplay.Span certDb 36471 36472 :=
  OptReplay.advanceRup certDb 36471 [(1264,246), (6730,55), (33194,239), (33195,151), (8883,14), (36463,102), (6708,31), (6752,39), (1237,158), (1240,166), (5625,512)] (by decide +kernel)
private theorem r36472 : OptReplay.Span certDb 36472 36473 :=
  OptReplay.advanceRup certDb 36472 [(1264,246), (36467,79), (36471,111), (1261,238), (5572,159), (33194,54), (1237,30), (34111,512)] (by decide +kernel)
private theorem r36473 : OptReplay.Span certDb 36473 36474 :=
  OptReplay.advanceRup certDb 36473 [(36461,86), (779,245), (1264,246), (36449,237), (786,213), (788,157), (36470,228), (5429,205), (5431,181), (5430,197), (5432,165), (36411,141), (36472,207), (1249,78), (1167,71), (6724,111), (32980,512)] (by decide +kernel)
private theorem r36474 : OptReplay.Span certDb 36474 36475 :=
  OptReplay.advanceRup certDb 36474 [(36461,86), (36473,63), (35793,127), (779,245), (1264,246), (35088,23), (787,189), (1246,190), (36449,237), (33360,151), (33357,239), (1234,148), (1261,110), (5450,197), (33359,70), (6728,47), (6729,15), (1107,103), (6727,55), (1167,79), (1171,7), (33209,205), (1249,512)] (by decide +kernel)
private theorem r36475 : OptReplay.Span certDb 36475 36476 :=
  OptReplay.advanceRup certDb 36475 [(35793,127), (35088,23), (6728,47), (6729,15), (1107,103), (6727,55), (1171,7), (33198,512)] (by decide +kernel)
private theorem r36476 : OptReplay.Span certDb 36476 36477 :=
  OptReplay.advanceRup certDb 36476 [(35793,127), (35088,23), (7288,30), (33939,7), (35109,103), (32787,38), (36429,95), (33313,46), (33115,14), (31019,512)] (by decide +kernel)
private theorem r36477 : OptReplay.Span certDb 36477 36478 :=
  OptReplay.advanceRup certDb 36477 [(35088,23), (36476,54), (28791,103), (1172,47), (34737,15), (35410,94), (32835,159), (32930,31), (1237,512)] (by decide +kernel)
private theorem r36478 : OptReplay.Span certDb 36478 36479 :=
  OptReplay.advanceRup certDb 36478 [(35793,127), (1264,246), (35088,23), (36477,70), (6728,47), (6729,15), (1107,103), (6727,55), (24611,95), (1171,7), (36475,204), (33866,512)] (by decide +kernel)
private theorem r36479 : OptReplay.Span certDb 36479 36480 :=
  OptReplay.advanceRup certDb 36479 [(35793,127), (35088,23), (1261,238), (7309,46), (7281,14), (5572,159), (7097,31), (1237,512)] (by decide +kernel)
private theorem r36480 : OptReplay.Span certDb 36480 36481 :=
  OptReplay.advanceRup certDb 36480 [(36449,237), (779,245), (786,213), (788,157), (787,189), (1264,246), (36461,86), (36473,63), (1246,190), (35088,23), (35793,127), (36474,206), (36479,110), (36478,78), (1167,71), (1169,47), (1168,55), (1145,95), (24483,103), (6726,7), (33355,14), (7288,30), (32492,512)] (by decide +kernel)
private theorem r36481 : OptReplay.Span certDb 36481 36482 :=
  OptReplay.advanceRup certDb 36481 [(33864,151), (1234,148), (34387,223), (32906,228), (34399,205), (32901,512)] (by decide +kernel)
private theorem r36482 : OptReplay.Span certDb 36482 36483 :=
  OptReplay.advanceRup certDb 36482 [(1246,190), (36481,207), (1249,204), (33359,196), (928,512)] (by decide +kernel)
private theorem r36483 : OptReplay.Span certDb 36483 36484 :=
  OptReplay.advanceRup certDb 36483 [(5447,181), (5429,229), (5448,173), (8895,166), (1243,174), (1002,512)] (by decide +kernel)
private theorem r36484 : OptReplay.Span certDb 36484 36485 :=
  OptReplay.advanceRup certDb 36484 [(32833,149), (1258,230), (1234,150), (5949,512)] (by decide +kernel)
private theorem r36485 : OptReplay.Span certDb 36485 36486 :=
  OptReplay.advanceRup certDb 36485 [(36480,118), (32667,30), (6536,79), (6505,103), (33939,7), (1048,127), (1086,55), (1087,23), (34619,95), (787,189), (1246,190), (36449,237), (6479,71), (6481,47), (36482,247), (36483,205), (1249,206), (36484,228), (5431,181), (5430,197), (35045,215), (8894,174), (36048,150), (6159,512)] (by decide +kernel)
private theorem r36486 : OptReplay.Span certDb 36486 36487 :=
  OptReplay.advanceRup certDb 36486 [(35636,183), (33742,231), (5816,167), (7388,512)] (by decide +kernel)
private theorem r36487 : OptReplay.Span certDb 36487 36488 :=
  OptReplay.advanceRup certDb 36487 [(36486,207), (1249,204), (5429,229), (1258,230), (8895,166), (5785,512)] (by decide +kernel)
private theorem r36488 : OptReplay.Span certDb 36488 36489 :=
  OptReplay.advanceRup certDb 36488 [(36487,246), (34017,231), (33194,204), (1258,228), (5429,512)] (by decide +kernel)
private theorem r36489 : OptReplay.Span certDb 36489 36490 :=
  OptReplay.advanceRup certDb 36489 [(787,189), (1246,190), (36480,118), (36449,237), (1087,23), (1086,55), (32667,30), (6505,103), (6536,79), (36485,111), (1261,238), (863,151), (1234,148), (5453,181), (36488,512)] (by decide +kernel)
private theorem r36490 : OptReplay.Span certDb 36490 36491 :=
  OptReplay.advanceRup certDb 36490 [(383,359), (392,287), (391,303), (36020,343), (7431,352), (36029,377), (36028,257), (14012,512)] (by decide +kernel)
private theorem r36491 : OptReplay.Span certDb 36491 36492 :=
  OptReplay.advanceRup certDb 36491 [(24653,265), (4915,345), (14028,512)] (by decide +kernel)
private theorem r36492 : OptReplay.Span certDb 36492 36493 :=
  OptReplay.advanceRup certDb 36492 [(32660,345), (24065,265), (14028,512)] (by decide +kernel)
private theorem r36493 : OptReplay.Span certDb 36493 36494 :=
  OptReplay.advanceRup certDb 36493 [(23662,337), (4098,345), (25748,512)] (by decide +kernel)
private theorem r36494 : OptReplay.Span certDb 36494 36495 :=
  OptReplay.advanceRup certDb 36494 [(7370,278), (13996,342), (4522,512)] (by decide +kernel)
private theorem r36495 : OptReplay.Span certDb 36495 36496 :=
  OptReplay.advanceRup certDb 36495 [(4719,273), (27705,512)] (by decide +kernel)
private theorem r36496 : OptReplay.Span certDb 36496 36497 :=
  OptReplay.advanceRup certDb 36496 [(29419,321), (24148,361), (24083,376), (431,345), (3635,289), (7480,512)] (by decide +kernel)
private theorem r36497 : OptReplay.Span certDb 36497 36498 :=
  OptReplay.advanceRup certDb 36497 [(450,311), (3787,303), (7401,304), (7391,296), (24055,512)] (by decide +kernel)
private theorem r36498 : OptReplay.Span certDb 36498 36499 :=
  OptReplay.advanceRup certDb 36498 [(34774,453), (27537,512)] (by decide +kernel)
private theorem r36499 : OptReplay.Span certDb 36499 36500 :=
  OptReplay.advanceRup certDb 36499 [(20472,444), (31284,512)] (by decide +kernel)
private theorem r36500 : OptReplay.Span certDb 36500 36501 :=
  OptReplay.advanceRup certDb 36500 [(367,405), (2331,493), (7542,512)] (by decide +kernel)
private theorem r36501 : OptReplay.Span certDb 36501 36502 :=
  OptReplay.advanceRup certDb 36501 [(3322,383), (5096,279), (7443,376), (7370,272), (3740,265), (7360,270), (28024,318), (34704,512)] (by decide +kernel)
private theorem r36502 : OptReplay.Span certDb 36502 36503 :=
  OptReplay.advanceRup certDb 36502 [(7421,240), (7349,128), (34376,512)] (by decide +kernel)
private theorem r36503 : OptReplay.Span certDb 36503 36504 :=
  OptReplay.advanceRup certDb 36503 [(19037,496), (115,512)] (by decide +kernel)
private theorem r36504 : OptReplay.Span certDb 36504 36505 :=
  OptReplay.advanceRup certDb 36504 [(352,397), (3194,413), (36332,477), (7543,512)] (by decide +kernel)
private theorem r36505 : OptReplay.Span certDb 36505 36506 :=
  OptReplay.advanceRup certDb 36505 [(1269,503), (1327,487), (7556,512)] (by decide +kernel)
private theorem r36506 : OptReplay.Span certDb 36506 36507 :=
  OptReplay.advanceRup certDb 36506 [(4310,317), (4314,261), (7501,446), (18899,512)] (by decide +kernel)
private theorem r36507 : OptReplay.Span certDb 36507 36508 :=
  OptReplay.advanceRup certDb 36507 [(325,421), (321,437), (31284,501), (2575,485), (7554,512)] (by decide +kernel)
private theorem r36508 : OptReplay.Span certDb 36508 36509 :=
  OptReplay.advanceRup certDb 36508 [(358,393), (25788,408), (35181,512)] (by decide +kernel)
private theorem r36509 : OptReplay.Span certDb 36509 36510 :=
  OptReplay.advanceRup certDb 36509 [(32522,367), (729,303), (32347,286), (32340,343), (35378,319), (7497,382), (392,512)] (by decide +kernel)
private theorem r36510 : OptReplay.Span certDb 36510 36511 :=
  OptReplay.advanceRup certDb 36510 [(367,413), (35182,477), (22430,512)] (by decide +kernel)
private theorem r36511 : OptReplay.Span certDb 36511 36512 :=
  OptReplay.advanceRup certDb 36511 [(7430,480), (200,449), (34600,489), (14071,512)] (by decide +kernel)
private theorem r36512 : OptReplay.Span certDb 36512 36513 :=
  OptReplay.advanceRup certDb 36512 [(27720,75), (1248,458), (23437,115), (31330,512)] (by decide +kernel)
private theorem r36513 : OptReplay.Span certDb 36513 36514 :=
  OptReplay.advanceRup certDb 36513 [(25623,27), (27883,83), (31301,18), (26581,2), (7041,512)] (by decide +kernel)
private theorem r36514 : OptReplay.Span certDb 36514 36515 :=
  OptReplay.advanceRup certDb 36514 [(25623,27), (1236,410), (27883,83), (32586,395), (1251,466), (28552,490), (36513,443), (32106,402), (32032,122), (17719,98), (6389,512)] (by decide +kernel)
private theorem r36515 : OptReplay.Span certDb 36515 36516 :=
  OptReplay.advanceRup certDb 36515 [(20467,107), (18152,43), (33436,19), (20047,10), (23246,99), (20125,483), (1257,512)] (by decide +kernel)
private theorem r36516 : OptReplay.Span certDb 36516 36517 :=
  OptReplay.advanceRup certDb 36516 [(1251,466), (27415,427), (34512,490), (32123,395), (21380,418), (36515,123), (33875,483), (31974,403), (1257,98), (1233,18), (32141,107), (33436,42), (32491,27), (32136,51), (34294,512)] (by decide +kernel)
private theorem r36517 : OptReplay.Span certDb 36517 36518 :=
  OptReplay.advanceRup certDb 36517 [(1233,18), (18164,43), (1182,51), (19588,512)] (by decide +kernel)
private theorem r36518 : OptReplay.Span certDb 36518 36519 :=
  OptReplay.advanceRup certDb 36518 [(99,499), (2352,411), (2350,419), (1236,26), (1239,34), (33999,50), (7059,512)] (by decide +kernel)
private theorem r36519 : OptReplay.Span certDb 36519 36520 :=
  OptReplay.advanceRup certDb 36519 [(7542,500), (31578,35), (16462,394), (1239,418), (2624,512)] (by decide +kernel)
private theorem r36520 : OptReplay.Span certDb 36520 36521 :=
  OptReplay.advanceRup certDb 36520 [(34512,467), (28486,451), (1182,19), (36519,498), (16854,507), (34647,419), (25255,395), (28547,411), (1239,34), (1236,26), (7059,512)] (by decide +kernel)
private theorem r36521 : OptReplay.Span certDb 36521 36522 :=
  OptReplay.advanceRup certDb 36521 [(533,275), (24206,323), (416,379), (4383,339), (4372,347), (24101,259), (7451,512)] (by decide +kernel)
private theorem r36522 : OptReplay.Span certDb 36522 36523 :=
  OptReplay.advanceRup certDb 36522 [(36521,363), (32916,274), (32700,267), (3604,379), (4866,347), (32120,512)] (by decide +kernel)
private theorem r36523 : OptReplay.Span certDb 36523 36524 :=
  OptReplay.advanceRup certDb 36523 [(4654,275), (22774,512)] (by decide +kernel)
private theorem r36524 : OptReplay.Span certDb 36524 36525 :=
  OptReplay.advanceRup certDb 36524 [(23194,401), (7538,392), (34298,512)] (by decide +kernel)
private theorem r36525 : OptReplay.Span certDb 36525 36526 :=
  OptReplay.advanceRup certDb 36525 [(32758,283), (610,347), (3586,379), (5138,267), (24964,275), (32109,512)] (by decide +kernel)
private theorem r36526 : OptReplay.Span certDb 36526 36527 :=
  OptReplay.advanceRup certDb 36526 [(34674,368), (4092,512)] (by decide +kernel)
private theorem r36527 : OptReplay.Span certDb 36527 36528 :=
  OptReplay.advanceRup certDb 36527 [(325,421), (25396,493), (1239,34), (1260,106), (19885,512)] (by decide +kernel)
private theorem r36528 : OptReplay.Span certDb 36528 36529 :=
  OptReplay.advanceRup certDb 36528 [(1260,106), (19509,91), (19510,512)] (by decide +kernel)
private theorem r36529 : OptReplay.Span certDb 36529 36530 :=
  OptReplay.advanceRup certDb 36529 [(24358,509), (27328,501), (17903,469), (7554,420), (31661,512)] (by decide +kernel)
private theorem r36530 : OptReplay.Span certDb 36530 36531 :=
  OptReplay.advanceRup certDb 36530 [(28597,507), (21382,482), (34711,453), (7568,460), (24350,469), (1251,82), (27876,500), (31666,508), (16860,512)] (by decide +kernel)
private theorem r36531 : OptReplay.Span certDb 36531 36532 :=
  OptReplay.advanceRup certDb 36531 [(1245,444), (22749,451), (32586,411), (21383,402), (34512,467), (36529,493), (1260,106), (36528,99), (8893,50), (35076,123), (36530,421), (7554,500), (1239,34), (22665,115), (31578,396), (6821,75), (6828,67), (1214,43), (27330,469), (1953,453), (1959,429), (1962,413), (24441,477), (1248,460), (16479,90), (27411,512)] (by decide +kernel)
private theorem r36532 : OptReplay.Span certDb 36532 36533 :=
  OptReplay.advanceRup certDb 36532 [(22749,451), (32586,411), (21383,402), (34512,467), (231,459), (1891,477), (1904,429), (19,509), (1905,413), (22665,115), (1236,26), (27330,469), (19615,75), (32709,42), (7562,460), (35316,91), (1214,51), (34994,512)] (by decide +kernel)
private theorem r36533 : OptReplay.Span certDb 36533 36534 :=
  OptReplay.advanceRup certDb 36533 [(231,459), (36531,484), (1245,444), (28597,507), (22749,451), (32586,411), (21382,482), (36532,501), (1263,114), (23658,75), (1248,460), (27393,468), (17905,512)] (by decide +kernel)
private theorem r36534 : OptReplay.Span certDb 36534 36535 :=
  OptReplay.advanceRup certDb 36534 [(231,459), (36531,484), (1245,444), (22749,451), (32586,411), (1260,106), (36533,35), (1239,420), (27869,469), (33874,429), (24974,461), (7562,512)] (by decide +kernel)
private theorem r36535 : OptReplay.Span certDb 36535 36536 :=
  OptReplay.advanceRup certDb 36535 [(1245,444), (231,459), (22749,451), (32586,411), (36531,484), (36534,492), (142,453), (25396,429), (2264,389), (85,501), (24358,509), (36408,405), (17903,469), (7533,512)] (by decide +kernel)
private theorem r36536 : OptReplay.Span certDb 36536 36537 :=
  OptReplay.advanceRup certDb 36536 [(321,429), (180,461), (2261,493), (1465,509), (1248,74), (1260,106), (27853,18), (6824,512)] (by decide +kernel)
private theorem r36537 : OptReplay.Span certDb 36537 36538 :=
  OptReplay.advanceRup certDb 36537 [(324,405), (323,413), (321,429), (32665,501), (7534,388), (7542,396), (3162,512)] (by decide +kernel)
private theorem r36538 : OptReplay.Span certDb 36538 36539 :=
  OptReplay.advanceRup certDb 36538 [(34512,467), (28597,507), (22749,451), (32586,411), (21382,482), (1494,469), (1409,501), (27876,461), (20275,75), (1248,512)] (by decide +kernel)
private theorem r36539 : OptReplay.Span certDb 36539 36540 :=
  OptReplay.advanceRup certDb 36539 [(22749,451), (32586,411), (21383,402), (28597,507), (7561,426), (34512,467), (231,459), (1245,444), (36535,436), (321,429), (323,413), (1236,26), (36536,485), (36538,509), (32665,501), (36537,492), (23575,461), (1263,114), (34786,469), (1248,74), (17756,512)] (by decide +kernel)
private theorem r36540 : OptReplay.Span certDb 36540 36541 :=
  OptReplay.advanceRup certDb 36540 [(35385,429), (36539,58), (22749,451), (32586,411), (21383,402), (28597,507), (7561,426), (34512,467), (231,459), (32665,501), (1263,114), (17903,469), (31525,91), (17756,75), (27404,34), (23289,512)] (by decide +kernel)
private theorem r36541 : OptReplay.Span certDb 36541 36542 :=
  OptReplay.advanceRup certDb 36541 [(35385,429), (36540,508), (35093,389), (35383,397), (1441,421), (7532,512)] (by decide +kernel)
private theorem r36542 : OptReplay.Span certDb 36542 36543 :=
  OptReplay.advanceRup certDb 36542 [(1124,43), (22749,451), (32586,411), (27583,413), (36538,445), (1236,26), (1208,51), (6840,3), (6820,75), (6839,11), (18505,99), (7306,82), (7268,34), (23669,115), (19607,476), (24437,512)] (by decide +kernel)
private theorem r36543 : OptReplay.Span certDb 36543 36544 :=
  OptReplay.advanceRup certDb 36543 [(36539,58), (231,459), (36541,493), (1260,106), (1065,123), (1124,43), (36542,509), (8888,428), (321,445), (341,421), (27862,461), (1239,34), (1248,74), (6819,512)] (by decide +kernel)
private theorem r36544 : OptReplay.Span certDb 36544 36545 :=
  OptReplay.advanceRup certDb 36544 [(34512,467), (22749,451), (32586,411), (23651,114), (6796,91), (6590,35), (20275,468), (34442,421), (1239,512)] (by decide +kernel)
private theorem r36545 : OptReplay.Span certDb 36545 36546 :=
  OptReplay.advanceRup certDb 36545 [(36544,75), (1248,460), (31435,421), (35170,35), (1239,512)] (by decide +kernel)
private theorem r36546 : OptReplay.Span certDb 36546 36547 :=
  OptReplay.advanceRup certDb 36546 [(1260,106), (34512,467), (1248,460), (23669,115), (34807,477), (1263,500), (27336,468), (21,512)] (by decide +kernel)
private theorem r36547 : OptReplay.Span certDb 36547 36548 :=
  OptReplay.advanceRup certDb 36547 [(22749,451), (32586,411), (1260,106), (1065,123), (1124,43), (36545,429), (8888,508), (36546,74), (23651,114), (6796,91), (6820,27), (6818,51), (34291,99), (1236,412), (33929,512)] (by decide +kernel)
private theorem r36548 : OptReplay.Span certDb 36548 36549 :=
  OptReplay.advanceRup certDb 36548 [(36547,492), (22749,451), (32586,411), (21383,402), (34512,467), (28597,507), (21382,482), (20275,468), (17901,500), (94,405), (87,397), (1873,389), (27328,445), (7548,412), (24325,420), (34836,512)] (by decide +kernel)
private theorem r36549 : OptReplay.Span certDb 36549 36550 :=
  OptReplay.advanceRup certDb 36549 [(231,459), (22749,451), (32586,411), (34512,467), (36539,58), (36543,437), (36547,492), (36548,75), (1248,460), (25714,501), (17093,477), (17903,469), (27336,512)] (by decide +kernel)
private theorem r36550 : OptReplay.Span certDb 36550 36551 :=
  OptReplay.advanceRup certDb 36550 [(34328,429), (36408,512)] (by decide +kernel)
private theorem r36551 : OptReplay.Span certDb 36551 36552 :=
  OptReplay.advanceRup certDb 36551 [(28597,507), (22749,451), (32586,411), (21382,482), (36549,442), (2805,403), (19518,466), (231,459), (27717,114), (36138,27), (36143,19), (1236,412), (1233,404), (1446,509), (2273,485), (27266,477), (36550,512)] (by decide +kernel)
private theorem r36552 : OptReplay.Span certDb 36552 36553 :=
  OptReplay.advanceRup certDb 36552 [(36549,442), (2803,427), (2805,403), (231,459), (22749,451), (32586,411), (36551,500), (86,405), (1233,18), (36080,429), (36140,115), (36075,512)] (by decide +kernel)
private theorem r36553 : OptReplay.Span certDb 36553 36554 :=
  OptReplay.advanceRup certDb 36553 [(28597,507), (21382,482), (19518,466), (1233,18), (36143,115), (1263,500), (36075,428), (36080,512)] (by decide +kernel)
private theorem r36554 : OptReplay.Span certDb 36554 36555 :=
  OptReplay.advanceRup certDb 36554 [(22749,451), (32586,411), (231,459), (36549,442), (2805,403), (2803,427), (36553,404), (28597,507), (21382,482), (19518,466), (36552,59), (86,501), (27717,114), (36143,19), (36133,123), (36173,26), (34749,477), (19941,91), (34752,107), (36145,43), (7307,512)] (by decide +kernel)
private theorem r36555 : OptReplay.Span certDb 36555 36556 :=
  OptReplay.advanceRup certDb 36555 [(30923,345), (34693,280), (3655,512)] (by decide +kernel)
private theorem r36556 : OptReplay.Span certDb 36556 36557 :=
  OptReplay.advanceRup certDb 36556 [(2119,497), (31484,416), (2856,512)] (by decide +kernel)
private theorem r36557 : OptReplay.Span certDb 36557 36558 :=
  OptReplay.advanceRup certDb 36557 [(31446,507), (22749,451), (34517,482), (32586,411), (25255,499), (21383,402), (36549,418), (2624,512)] (by decide +kernel)
private theorem r36558 : OptReplay.Span certDb 36558 36559 :=
  OptReplay.advanceRup certDb 36558 [(123,401), (2140,393), (24279,440), (33524,385), (19274,512)] (by decide +kernel)
private theorem r36559 : OptReplay.Span certDb 36559 36560 :=
  OptReplay.advanceRup certDb 36559 [(490,361), (25202,353), (31091,305), (34669,328), (34718,337), (34915,257), (34686,280), (3622,377), (35222,512)] (by decide +kernel)
private theorem r36560 : OptReplay.Span certDb 36560 36561 :=
  OptReplay.advanceRup certDb 36560 [(26481,385), (3079,393), (19138,512)] (by decide +kernel)
private theorem r36561 : OptReplay.Span certDb 36561 36562 :=
  OptReplay.advanceRup certDb 36561 [(34915,257), (36559,273), (24840,512)] (by decide +kernel)
private theorem r36562 : OptReplay.Span certDb 36562 36563 :=
  OptReplay.advanceRup certDb 36562 [(17266,173), (928,205), (927,213), (7396,512)] (by decide +kernel)
private theorem r36563 : OptReplay.Span certDb 36563 36564 :=
  OptReplay.advanceRup certDb 36563 [(5679,245), (1004,181), (7386,512)] (by decide +kernel)
private theorem r36564 : OptReplay.Span certDb 36564 36565 :=
  OptReplay.advanceRup certDb 36564 [(446,377), (4093,369), (20215,512)] (by decide +kernel)
private theorem r36565 : OptReplay.Span certDb 36565 36566 :=
  OptReplay.advanceRup certDb 36565 [(3142,393), (243,473), (7539,512)] (by decide +kernel)
private theorem r36566 : OptReplay.Span certDb 36566 36567 :=
  OptReplay.advanceRup certDb 36566 [(371,393), (32043,496), (31827,489), (35181,449), (7566,512)] (by decide +kernel)
private theorem r36567 : OptReplay.Span certDb 36567 36568 :=
  OptReplay.advanceRup certDb 36567 [(218,477), (25903,512)] (by decide +kernel)
private theorem r36568 : OptReplay.Span certDb 36568 36569 :=
  OptReplay.advanceRup certDb 36568 [(5892,185), (5886,217), (7383,512)] (by decide +kernel)
private theorem r36569 : OptReplay.Span certDb 36569 36570 :=
  OptReplay.advanceRup certDb 36569 [(1120,43), (1242,426), (27415,467), (1251,82), (26022,115), (31654,443), (23651,59), (1245,512)] (by decide +kernel)
private theorem r36570 : OptReplay.Span certDb 36570 36571 :=
  OptReplay.advanceRup certDb 36570 [(36430,500), (1412,512)] (by decide +kernel)
private theorem r36571 : OptReplay.Span certDb 36571 36572 :=
  OptReplay.advanceRup certDb 36571 [(1637,425), (125,393), (7526,512)] (by decide +kernel)
private theorem r36572 : OptReplay.Span certDb 36572 36573 :=
  OptReplay.advanceRup certDb 36572 [(607,331), (25211,283), (568,355), (36314,379), (7452,258), (35788,307), (23562,371), (31072,512)] (by decide +kernel)
private theorem r36573 : OptReplay.Span certDb 36573 36574 :=
  OptReplay.advanceRup certDb 36573 [(22561,126), (34743,512)] (by decide +kernel)
private theorem r36574 : OptReplay.Span certDb 36574 36575 :=
  OptReplay.advanceRup certDb 36574 [(24982,297), (26424,288), (35222,336), (31926,512)] (by decide +kernel)
private theorem r36575 : OptReplay.Span certDb 36575 36576 :=
  OptReplay.advanceRup certDb 36575 [(914,225), (5922,161), (5722,241), (1012,177), (7382,512)] (by decide +kernel)
private theorem r36576 : OptReplay.Span certDb 36576 36577 :=
  OptReplay.advanceRup certDb 36576 [(663,311), (3323,287), (7475,512)] (by decide +kernel)
private theorem r36577 : OptReplay.Span certDb 36577 36578 :=
  OptReplay.advanceRup certDb 36577 [(7383,160), (7421,208), (34385,512)] (by decide +kernel)
private theorem r36578 : OptReplay.Span certDb 36578 36579 :=
  OptReplay.advanceRup certDb 36578 [(812,249), (879,193), (5717,241), (36577,216), (940,512)] (by decide +kernel)
private theorem r36579 : OptReplay.Span certDb 36579 36580 :=
  OptReplay.advanceRup certDb 36579 [(812,249), (1042,137), (1041,145), (940,217), (36578,233), (7393,168), (7361,240), (6189,161), (8588,193), (7383,512)] (by decide +kernel)
private theorem r36580 : OptReplay.Span certDb 36580 36581 :=
  OptReplay.advanceRup certDb 36580 [(34376,161), (33729,209), (5724,177), (5710,217), (7383,192), (7392,168), (8578,512)] (by decide +kernel)
private theorem r36581 : OptReplay.Span certDb 36581 36582 :=
  OptReplay.advanceRup certDb 36581 [(996,161), (914,225), (36580,241), (5920,177), (7382,512)] (by decide +kernel)
private theorem r36582 : OptReplay.Span certDb 36582 36583 :=
  OptReplay.advanceRup certDb 36582 [(953,175), (821,247), (35309,167), (5381,159), (768,223), (35732,512)] (by decide +kernel)
private theorem r36583 : OptReplay.Span certDb 36583 36584 :=
  OptReplay.advanceRup certDb 36583 [(24055,297), (714,313), (499,369), (7490,376), (7461,264), (31223,512)] (by decide +kernel)
private theorem r36584 : OptReplay.Span certDb 36584 36585 :=
  OptReplay.advanceRup certDb 36584 [(918,159), (769,191), (7375,512)] (by decide +kernel)
private theorem r36585 : OptReplay.Span certDb 36585 36586 :=
  OptReplay.advanceRup certDb 36585 [(29560,265), (7461,368), (4118,329), (29502,256), (25751,512)] (by decide +kernel)
private theorem r36586 : OptReplay.Span certDb 36586 36587 :=
  OptReplay.advanceRup certDb 36586 [(890,159), (5359,191), (7375,512)] (by decide +kernel)
private theorem r36587 : OptReplay.Span certDb 36587 36588 :=
  OptReplay.advanceRup certDb 36587 [(5326,247), (978,143), (7367,512)] (by decide +kernel)
private theorem r36588 : OptReplay.Span certDb 36588 36589 :=
  OptReplay.advanceRup certDb 36588 [(21599,185), (5905,233), (1029,169), (7393,512)] (by decide +kernel)
private theorem r36589 : OptReplay.Span certDb 36589 36590 :=
  OptReplay.advanceRup certDb 36589 [(22561,15), (22562,95), (1088,55), (6535,87), (6484,111), (6557,31), (26727,103), (6555,47), (6551,71), (1261,236), (33212,23), (34094,512)] (by decide +kernel)
private theorem r36590 : OptReplay.Span certDb 36590 36591 :=
  OptReplay.advanceRup certDb 36590 [(22562,95), (22561,15), (36589,119), (36206,7), (7330,86), (1168,55), (35813,23), (1169,47), (35947,103), (1167,71), (7067,63), (33355,512)] (by decide +kernel)
private theorem r36591 : OptReplay.Span certDb 36591 36592 :=
  OptReplay.advanceRup certDb 36591 [(36480,253), (774,159), (764,239), (1258,228), (8877,132), (32847,245), (1027,141), (1264,246), (8883,150), (5331,512)] (by decide +kernel)
private theorem r36592 : OptReplay.Span certDb 36592 36593 :=
  OptReplay.advanceRup certDb 36592 [(36591,230), (760,247), (5359,207), (5365,151), (1264,244), (1249,204), (1234,148), (5675,512)] (by decide +kernel)
private theorem r36593 : OptReplay.Span certDb 36593 36594 :=
  OptReplay.advanceRup certDb 36593 [(32874,207), (32884,148), (32882,512)] (by decide +kernel)
private theorem r36594 : OptReplay.Span certDb 36594 36595 :=
  OptReplay.advanceRup certDb 36594 [(34627,7), (7273,30), (35810,23), (773,175), (769,223), (1243,172), (36592,221), (1255,94), (1152,63), (6974,55), (36593,70), (1151,512)] (by decide +kernel)
private theorem r36595 : OptReplay.Span certDb 36595 36596 :=
  OptReplay.advanceRup certDb 36595 [(34627,7), (7273,30), (35810,23), (774,159), (769,223), (7281,110), (36594,46), (6720,95), (6745,71), (23493,55), (7085,63), (33127,213), (33115,207), (7368,142), (1249,204), (5393,151), (35534,512)] (by decide +kernel)
private theorem r36596 : OptReplay.Span certDb 36596 36597 :=
  OptReplay.advanceRup certDb 36596 [(34627,7), (35810,23), (769,223), (7273,30), (36595,14), (36463,63), (25242,110), (6729,71), (34739,47), (34737,55), (26750,95), (33311,247), (1255,220), (33321,207), (33393,512)] (by decide +kernel)
private theorem r36597 : OptReplay.Span certDb 36597 36598 :=
  OptReplay.advanceRup certDb 36597 [(774,159), (773,175), (769,223), (764,239), (36596,102), (34845,47), (35110,111), (30186,31), (6853,95), (1243,172), (1261,236), (1237,156), (1255,220), (5858,512)] (by decide +kernel)
private theorem r36598 : OptReplay.Span certDb 36598 36599 :=
  OptReplay.advanceRup certDb 36598 [(36597,87), (7330,94), (1152,63), (33554,31), (35068,512)] (by decide +kernel)
private theorem r36599 : OptReplay.Span certDb 36599 36600 :=
  OptReplay.advanceRup certDb 36599 [(1151,71), (34619,87), (23791,512)] (by decide +kernel)
private theorem r36600 : OptReplay.Span certDb 36600 36601 :=
  OptReplay.advanceRup certDb 36600 [(5374,215), (5359,231), (1252,212), (1258,228), (5829,512)] (by decide +kernel)
private theorem r36601 : OptReplay.Span certDb 36601 36602 :=
  OptReplay.advanceRup certDb 36601 [(1090,15), (36599,95), (7282,30), (769,223), (1255,220), (35810,23), (774,159), (764,239), (23791,70), (34823,111), (1131,103), (1261,236), (36600,207), (7368,142), (1249,204), (5393,151), (5854,149), (1234,512)] (by decide +kernel)
private theorem r36602 : OptReplay.Span certDb 36602 36603 :=
  OptReplay.advanceRup certDb 36602 [(1234,148), (773,175), (1243,172), (769,223), (1255,220), (774,159), (5374,215), (32906,228), (36481,247), (34399,205), (34400,512)] (by decide +kernel)
private theorem r36603 : OptReplay.Span certDb 36603 36604 :=
  OptReplay.advanceRup certDb 36603 [(774,159), (773,175), (769,223), (764,239), (1088,55), (1090,15), (36589,79), (35810,23), (36599,95), (1255,220), (7282,30), (6566,63), (34831,7), (36601,86), (6544,47), (6539,71), (35947,103), (1243,172), (34398,151), (1234,148), (36602,207), (1249,204), (928,197), (6065,165), (5674,245), (6061,189), (979,181), (8898,166), (7386,228), (5364,231), (34386,512)] (by decide +kernel)
private theorem r36604 : OptReplay.Span certDb 36604 36605 :=
  OptReplay.advanceRup certDb 36604 [(773,175), (769,223), (36603,119), (36598,78), (22562,95), (22561,15), (1255,220), (36206,7), (7330,86), (35813,23), (1169,47), (1167,71), (7067,63), (6866,103), (1243,172), (36591,230), (760,247), (5365,151), (5364,167), (1264,244), (1234,148), (5679,189), (5677,197), (8898,512)] (by decide +kernel)
private theorem r36605 : OptReplay.Span certDb 36605 36606 :=
  OptReplay.advanceRup certDb 36605 [(7299,54), (23600,63), (1168,79), (1172,47), (27462,23), (29251,31), (7309,110), (1243,172), (33056,94), (1237,156), (5858,237), (6073,165), (936,141), (929,205), (1240,166), (1249,206), (36484,228), (35398,244), (5659,512)] (by decide +kernel)
private theorem r36606 : OptReplay.Span certDb 36606 36607 :=
  OptReplay.advanceRup certDb 36606 [(18310,353), (5252,321), (678,329), (7503,512)] (by decide +kernel)
private theorem r36607 : OptReplay.Span certDb 36607 36608 :=
  OptReplay.advanceRup certDb 36607 [(18171,337), (26790,265), (499,305), (7420,342), (7360,270), (7401,310), (4222,512)] (by decide +kernel)
private theorem r36608 : OptReplay.Span certDb 36608 36609 :=
  OptReplay.advanceRup certDb 36608 [(3226,383), (32563,512)] (by decide +kernel)
private theorem r36609 : OptReplay.Span certDb 36609 36610 :=
  OptReplay.advanceRup certDb 36609 [(4136,321), (19436,329), (7503,512)] (by decide +kernel)
private theorem r36610 : OptReplay.Span certDb 36610 36611 :=
  OptReplay.advanceRup certDb 36610 [(24397,385), (68,441), (60,481), (31211,473), (21378,256), (7500,312), (7518,352), (7516,344), (4697,512)] (by decide +kernel)
private theorem r36611 : OptReplay.Span certDb 36611 36612 :=
  OptReplay.advanceRup certDb 36611 [(2956,465), (246,473), (34856,424), (19457,433), (7570,496), (2098,481), (36508,385), (21379,304), (7518,352), (14087,272), (4736,512)] (by decide +kernel)
private theorem r36612 : OptReplay.Span certDb 36612 36613 :=
  OptReplay.advanceRup certDb 36612 [(1258,228), (8877,132), (30854,237), (32791,149), (5658,245), (36421,141), (7365,512)] (by decide +kernel)
private theorem r36613 : OptReplay.Span certDb 36613 36614 :=
  OptReplay.advanceRup certDb 36613 [(1258,228), (8877,132), (30854,237), (36612,221), (904,165), (1261,238), (35984,150), (1240,166), (5806,512)] (by decide +kernel)
private theorem r36614 : OptReplay.Span certDb 36614 36615 :=
  OptReplay.advanceRup certDb 36614 [(32157,417), (35905,449), (7380,160), (7408,192), (943,512)] (by decide +kernel)
private theorem r36615 : OptReplay.Span certDb 36615 36616 :=
  OptReplay.advanceRup certDb 36615 [(36610,505), (204,481), (7518,352), (578,321), (7502,448), (36611,441), (35905,473), (7500,312), (7516,344), (4697,512)] (by decide +kernel)
private theorem r36616 : OptReplay.Span certDb 36616 36617 :=
  OptReplay.advanceRup certDb 36616 [(578,321), (7502,448), (36611,441), (7500,312), (23674,329), (4729,297), (4727,305), (21379,432), (34867,512)] (by decide +kernel)
private theorem r36617 : OptReplay.Span certDb 36617 36618 :=
  OptReplay.advanceRup certDb 36617 [(198,457), (2644,465), (2632,473), (22420,433), (7570,496), (7558,424), (21379,304), (34870,512)] (by decide +kernel)
private theorem r36618 : OptReplay.Span certDb 36618 36619 :=
  OptReplay.advanceRup certDb 36618 [(36616,353), (7518,480), (36617,449), (7502,320), (693,289), (34915,296), (5248,305), (7479,512)] (by decide +kernel)
private theorem r36619 : OptReplay.Span certDb 36619 36620 :=
  OptReplay.advanceRup certDb 36619 [(7488,424), (67,441), (32466,376), (7500,312), (31740,512)] (by decide +kernel)
private theorem r36620 : OptReplay.Span certDb 36620 36621 :=
  OptReplay.advanceRup certDb 36620 [(22389,507), (36619,296), (661,337), (445,377), (7511,344), (28468,321), (4925,313), (7502,448), (7500,440), (32489,353), (1683,481), (7518,512)] (by decide +kernel)
private theorem r36621 : OptReplay.Span certDb 36621 36622 :=
  OptReplay.advanceRup certDb 36621 [(443,313), (3679,305), (3674,321), (7500,440), (21379,432), (7502,448), (19457,512)] (by decide +kernel)
private theorem r36622 : OptReplay.Span certDb 36622 36623 :=
  OptReplay.advanceRup certDb 36622 [(21379,304), (17608,376), (3733,273), (443,313), (14103,512)] (by decide +kernel)
private theorem r36623 : OptReplay.Span certDb 36623 36624 :=
  OptReplay.advanceRup certDb 36623 [(36615,385), (36618,512)] (by decide +kernel)
private theorem r36624 : OptReplay.Span certDb 36624 36625 :=
  OptReplay.advanceRup certDb 36624 [(693,289), (34915,296), (5248,305), (578,353), (7479,512)] (by decide +kernel)
private theorem r36625 : OptReplay.Span certDb 36625 36626 :=
  OptReplay.advanceRup certDb 36625 [(21379,304), (35985,377), (661,337), (22895,273), (7511,344), (14103,312), (4925,512)] (by decide +kernel)
private theorem r36626 : OptReplay.Span certDb 36626 36627 :=
  OptReplay.advanceRup certDb 36626 [(7488,424), (2660,441), (19346,489), (14116,512)] (by decide +kernel)
private theorem r36627 : OptReplay.Span certDb 36627 36628 :=
  OptReplay.advanceRup certDb 36627 [(26812,497), (22420,433), (21379,304), (35985,377), (36626,296), (4734,353), (36625,512)] (by decide +kernel)
private theorem r36628 : OptReplay.Span certDb 36628 36629 :=
  OptReplay.advanceRup certDb 36628 [(26675,59), (1123,67), (16595,512)] (by decide +kernel)
private theorem r36629 : OptReplay.Span certDb 36629 36630 :=
  OptReplay.advanceRup certDb 36629 [(21379,432), (34728,392), (22399,507), (27317,451), (33530,385), (32466,425), (32467,457), (32468,465), (25342,337), (32587,512)] (by decide +kernel)
private theorem r36630 : OptReplay.Span certDb 36630 36631 :=
  OptReplay.advanceRup certDb 36630 [(21722,151), (34887,236), (1234,148), (34890,512)] (by decide +kernel)
private theorem r36631 : OptReplay.Span certDb 36631 36632 :=
  OptReplay.advanceRup certDb 36631 [(20463,103), (1237,156), (784,229), (1258,230), (788,221), (792,189), (25334,15), (34619,95), (1087,23), (5424,197), (5428,149), (35951,212), (7387,164), (1234,150), (35950,512)] (by decide +kernel)
private theorem r36632 : OptReplay.Span certDb 36632 36633 :=
  OptReplay.advanceRup certDb 36632 [(6543,31), (1086,55), (1087,23), (34619,95), (1048,127), (6538,71), (6542,39), (6541,47), (20463,103), (25334,15), (36630,159), (1237,156), (788,221), (784,229), (36631,237), (1258,230), (1261,238), (34888,149), (5778,167), (1234,150), (1240,164), (35956,512)] (by decide +kernel)
private theorem r36633 : OptReplay.Span certDb 36633 36634 :=
  OptReplay.advanceRup certDb 36633 [(1261,238), (35956,165), (5828,167), (1240,512)] (by decide +kernel)
private theorem r36634 : OptReplay.Span certDb 36634 36635 :=
  OptReplay.advanceRup certDb 36634 [(6543,31), (1237,156), (25334,15), (20463,103), (6541,47), (1048,127), (34619,95), (1086,55), (819,247), (35967,150), (21632,172), (35957,229), (5858,221), (875,141), (5878,181), (8882,206), (33178,512)] (by decide +kernel)
private theorem r36635 : OptReplay.Span certDb 36635 36636 :=
  OptReplay.advanceRup certDb 36635 [(25334,15), (20463,103), (6542,39), (6543,31), (34619,95), (1087,23), (1086,55), (36634,167), (1240,164), (35960,228), (5845,149), (35957,151), (1234,512)] (by decide +kernel)
private theorem r36636 : OptReplay.Span certDb 36636 36637 :=
  OptReplay.advanceRup certDb 36636 [(25334,15), (20463,103), (6541,47), (6542,39), (6538,71), (6543,31), (1048,127), (34619,95), (1087,23), (1086,55), (36630,159), (36632,253), (36635,237), (1261,238), (35636,183), (35083,191), (7375,150), (5806,167), (35956,165), (1240,512)] (by decide +kernel)
private theorem r36637 : OptReplay.Span certDb 36637 36638 :=
  OptReplay.advanceRup certDb 36637 [(2069,497), (23297,512)] (by decide +kernel)
private theorem r36638 : OptReplay.Span certDb 36638 36639 :=
  OptReplay.advanceRup certDb 36638 [(25226,313), (30923,305), (7500,440), (21379,432), (19457,512)] (by decide +kernel)
private theorem r36639 : OptReplay.Span certDb 36639 36640 :=
  OptReplay.advanceRup certDb 36639 [(33560,353), (22096,305), (21390,512)] (by decide +kernel)
private theorem r36640 : OptReplay.Span certDb 36640 36641 :=
  OptReplay.advanceRup certDb 36640 [(21378,256), (24653,273), (28492,321), (14087,512)] (by decide +kernel)
private theorem r36641 : OptReplay.Span certDb 36641 36642 :=
  OptReplay.advanceRup certDb 36641 [(35701,425), (7500,312), (3673,353), (33575,329), (443,297), (34667,369), (7522,496), (1635,433), (19137,512)] (by decide +kernel)
private theorem r36642 : OptReplay.Span certDb 36642 36643 :=
  OptReplay.advanceRup certDb 36642 [(848,137), (847,161), (7359,140), (7380,164), (935,512)] (by decide +kernel)
private theorem r36643 : OptReplay.Span certDb 36643 36644 :=
  OptReplay.advanceRup certDb 36643 [(28597,507), (25749,489), (1625,441), (1626,417), (32254,385), (14116,296), (7478,288), (21378,256), (737,512)] (by decide +kernel)
private theorem r36644 : OptReplay.Span certDb 36644 36645 :=
  OptReplay.advanceRup certDb 36644 [(58,489), (24071,496), (7520,360), (23274,512)] (by decide +kernel)
private theorem r36645 : OptReplay.Span certDb 36645 36646 :=
  OptReplay.advanceRup certDb 36645 [(35701,425), (1635,433), (19137,512)] (by decide +kernel)
private theorem r36646 : OptReplay.Span certDb 36646 36647 :=
  OptReplay.advanceRup certDb 36646 [(27344,451), (24397,409), (66,465), (7476,280), (7510,336), (36644,441), (7500,312), (36645,497), (4139,369), (7522,512)] (by decide +kernel)
private theorem r36647 : OptReplay.Span certDb 36647 36648 :=
  OptReplay.advanceRup certDb 36647 [(23598,392), (34026,512)] (by decide +kernel)
private theorem r36648 : OptReplay.Span certDb 36648 36649 :=
  OptReplay.advanceRup certDb 36648 [(27344,451), (25076,283), (488,371), (24540,259), (535,363), (36646,385), (21378,256), (34444,321), (7502,448), (36647,465), (7510,336), (34631,313), (7500,440), (68,409), (35117,489), (1625,497), (21675,512)] (by decide +kernel)
private theorem r36649 : OptReplay.Span certDb 36649 36650 :=
  OptReplay.advanceRup certDb 36649 [(27344,451), (34444,321), (446,281), (26552,337), (35985,305), (33975,369), (7502,448), (7510,464), (34674,361), (7522,496), (21883,512)] (by decide +kernel)
private theorem r36650 : OptReplay.Span certDb 36650 36651 :=
  OptReplay.advanceRup certDb 36650 [(27344,451), (7510,464), (278,449), (27696,401), (7502,320), (34047,457), (34481,361), (34018,329), (31693,281), (34271,393), (7520,488), (7462,264), (34451,512)] (by decide +kernel)
private theorem r36651 : OptReplay.Span certDb 36651 36652 :=
  OptReplay.advanceRup certDb 36651 [(278,449), (31832,409), (7502,320), (7476,280), (3704,512)] (by decide +kernel)
private theorem r36652 : OptReplay.Span certDb 36652 36653 :=
  OptReplay.advanceRup certDb 36652 [(3702,313), (3703,289), (7500,440), (34632,512)] (by decide +kernel)
private theorem r36653 : OptReplay.Span certDb 36653 36654 :=
  OptReplay.advanceRup certDb 36653 [(438,345), (36652,321), (7502,448), (33529,417), (7478,288), (3706,313), (3708,305), (7500,440), (21379,432), (19457,512)] (by decide +kernel)
private theorem r36654 : OptReplay.Span certDb 36654 36655 :=
  OptReplay.advanceRup certDb 36654 [(21381,402), (7553,474), (2025,512)] (by decide +kernel)
private theorem r36655 : OptReplay.Span certDb 36655 36656 :=
  OptReplay.advanceRup certDb 36655 [(278,449), (24465,433), (34461,489), (21379,304), (7520,360), (36555,512)] (by decide +kernel)
private theorem r36656 : OptReplay.Span certDb 36656 36657 :=
  OptReplay.advanceRup certDb 36656 [(34084,443), (36654,450), (28486,483), (1248,460), (18194,474), (2564,397), (34646,500), (35179,428), (21284,509), (26771,512)] (by decide +kernel)
private theorem r36657 : OptReplay.Span certDb 36657 36658 :=
  OptReplay.advanceRup certDb 36657 [(438,345), (7500,312), (14108,288), (3706,512)] (by decide +kernel)
private theorem r36658 : OptReplay.Span certDb 36658 36659 :=
  OptReplay.advanceRup certDb 36658 [(35353,419), (27415,467), (2365,491), (2015,459), (2025,403), (36656,405), (1233,512)] (by decide +kernel)
private theorem r36659 : OptReplay.Span certDb 36659 36660 :=
  OptReplay.advanceRup certDb 36659 [(345,425), (1739,393), (23597,400), (24211,512)] (by decide +kernel)
private theorem r36660 : OptReplay.Span certDb 36660 36661 :=
  OptReplay.advanceRup certDb 36660 [(34072,239), (1261,512)] (by decide +kernel)
private theorem r36661 : OptReplay.Span certDb 36661 36662 :=
  OptReplay.advanceRup certDb 36661 [(614,347), (32010,338), (31858,512)] (by decide +kernel)
private theorem r36662 : OptReplay.Span certDb 36662 36663 :=
  OptReplay.advanceRup certDb 36662 [(6385,27), (35789,512)] (by decide +kernel)
private theorem r36663 : OptReplay.Span certDb 36663 36664 :=
  OptReplay.advanceRup certDb 36663 [(1251,468), (21381,402), (21,509), (27224,477), (25444,461), (27833,396), (1248,458), (23650,493), (1959,429), (22411,512)] (by decide +kernel)
private theorem r36664 : OptReplay.Span certDb 36664 36665 :=
  OptReplay.advanceRup certDb 36664 [(35351,499), (27344,451), (1263,500), (36663,466), (27415,427), (1242,428), (18924,461), (32,509), (1904,485), (35706,468), (34853,512)] (by decide +kernel)
private theorem r36665 : OptReplay.Span certDb 36665 36666 :=
  OptReplay.advanceRup certDb 36665 [(28644,469), (35337,461), (35706,508), (1248,458), (19,485), (28111,512)] (by decide +kernel)
private theorem r36666 : OptReplay.Span certDb 36666 36667 :=
  OptReplay.advanceRup certDb 36666 [(27415,427), (25946,451), (1242,428), (36665,501), (22518,459), (27717,512)] (by decide +kernel)
private theorem r36667 : OptReplay.Span certDb 36667 36668 :=
  OptReplay.advanceRup certDb 36667 [(1263,498), (22518,459), (24934,396), (25311,419), (1248,460), (31451,421), (1239,512)] (by decide +kernel)
private theorem r36668 : OptReplay.Span certDb 36668 36669 :=
  OptReplay.advanceRup certDb 36668 [(547,335), (24430,295), (382,287), (32529,310), (26810,270), (3283,512)] (by decide +kernel)
private theorem r36669 : OptReplay.Span certDb 36669 36670 :=
  OptReplay.advanceRup certDb 36669 [(19885,99), (6838,59), (6823,75), (6602,115), (35806,51), (7287,26), (7306,82), (7065,91), (34362,512)] (by decide +kernel)
private theorem r36670 : OptReplay.Span certDb 36670 36671 :=
  OptReplay.advanceRup certDb 36670 [(27489,321), (34914,353), (32449,345), (7502,448), (7518,480), (7516,472), (1671,512)] (by decide +kernel)
private theorem r36671 : OptReplay.Span certDb 36671 36672 :=
  OptReplay.advanceRup certDb 36671 [(1261,238), (34926,206), (35883,512)] (by decide +kernel)
private theorem r36672 : OptReplay.Span certDb 36672 36673 :=
  OptReplay.advanceRup certDb 36672 [(1261,236), (5858,173), (5860,149), (1243,174), (8889,190), (1234,150), (6159,512)] (by decide +kernel)
private theorem r36673 : OptReplay.Span certDb 36673 36674 :=
  OptReplay.advanceRup certDb 36673 [(929,205), (1249,206), (36672,238), (35883,151), (36486,191), (858,175), (1234,148), (35742,255), (5860,237), (34086,512)] (by decide +kernel)
private theorem r36674 : OptReplay.Span certDb 36674 36675 :=
  OptReplay.advanceRup certDb 36674 [(1237,158), (33090,191), (858,175), (5347,255), (34999,172), (8886,180), (34086,236), (5879,512)] (by decide +kernel)
private theorem r36675 : OptReplay.Span certDb 36675 36676 :=
  OptReplay.advanceRup certDb 36675 [(1237,158), (1234,148), (36674,207), (1249,204), (928,197), (35127,181), (5854,237), (8901,230), (8886,190), (5786,512)] (by decide +kernel)
private theorem r36676 : OptReplay.Span certDb 36676 36677 :=
  OptReplay.advanceRup certDb 36676 [(36673,157), (1237,158), (36675,150), (5807,223), (34070,231), (35883,207), (863,191), (5351,255), (5827,175), (1249,204), (17537,165), (35127,181), (35259,229), (7386,512)] (by decide +kernel)
private theorem r36677 : OptReplay.Span certDb 36677 36678 :=
  OptReplay.advanceRup certDb 36677 [(542,273), (31210,305), (28574,337), (4072,369), (31102,512)] (by decide +kernel)
private theorem r36678 : OptReplay.Span certDb 36678 36679 :=
  OptReplay.advanceRup certDb 36678 [(34922,215), (35355,512)] (by decide +kernel)
private theorem r36679 : OptReplay.Span certDb 36679 36680 :=
  OptReplay.advanceRup certDb 36679 [(36449,237), (1261,238), (1237,158), (1234,148), (5450,197), (5453,181), (8886,190), (36486,207), (5786,231), (8901,512)] (by decide +kernel)
private theorem r36680 : OptReplay.Span certDb 36680 36681 :=
  OptReplay.advanceRup certDb 36680 [(1237,158), (36449,237), (1261,238), (36679,150), (35883,207), (33774,205), (1249,512)] (by decide +kernel)
private theorem r36681 : OptReplay.Span certDb 36681 36682 :=
  OptReplay.advanceRup certDb 36681 [(1261,236), (1017,183), (34070,231), (7388,166), (19362,205), (6207,175), (6194,199), (17512,254), (17517,172), (5382,215), (5855,197), (8894,180), (16483,228), (5841,512)] (by decide +kernel)
private theorem r36682 : OptReplay.Span certDb 36682 36683 :=
  OptReplay.advanceRup certDb 36682 [(35357,247), (1237,158), (36678,223), (1255,220), (36680,253), (36676,239), (1261,236), (36681,151), (1234,148), (7367,142), (5854,205), (978,207), (1249,512)] (by decide +kernel)
private theorem r36683 : OptReplay.Span certDb 36683 36684 :=
  OptReplay.advanceRup certDb 36683 [(788,253), (36673,512)] (by decide +kernel)
private theorem r36684 : OptReplay.Span certDb 36684 36685 :=
  OptReplay.advanceRup certDb 36684 [(4471,337), (31813,280), (4489,512)] (by decide +kernel)
private theorem r36685 : OptReplay.Span certDb 36685 36686 :=
  OptReplay.advanceRup certDb 36685 [(36665,444), (1904,512)] (by decide +kernel)
private theorem r36686 : OptReplay.Span certDb 36686 36687 :=
  OptReplay.advanceRup certDb 36686 [(7306,50), (19,509), (89,421), (1239,418), (36685,429), (31996,442), (34005,512)] (by decide +kernel)
private theorem r36687 : OptReplay.Span certDb 36687 36688 :=
  OptReplay.advanceRup certDb 36687 [(1242,426), (27415,467), (1251,468), (21381,402), (21,509), (94,405), (26226,499), (24604,459), (32717,444), (22389,507), (33428,421), (7571,474), (1239,418), (234,443), (24226,512)] (by decide +kernel)
private theorem r36688 : OptReplay.Span certDb 36688 36689 :=
  OptReplay.advanceRup certDb 36688 [(1248,458), (25438,405), (36686,485), (1233,402), (7568,492), (1257,482), (23602,491), (2608,443), (23164,509), (33982,512)] (by decide +kernel)
private theorem r36689 : OptReplay.Span certDb 36689 36690 :=
  OptReplay.advanceRup certDb 36689 [(1263,498), (36567,461), (182,421), (1248,458), (1239,418), (22518,444), (35353,427), (2568,429), (1242,512)] (by decide +kernel)
private theorem r36690 : OptReplay.Span certDb 36690 36691 :=
  OptReplay.advanceRup certDb 36690 [(1263,498), (36689,485), (1257,482), (25628,459), (1248,460), (27714,443), (17708,445), (1245,512)] (by decide +kernel)
private theorem r36691 : OptReplay.Span certDb 36691 36692 :=
  OptReplay.advanceRup certDb 36691 [(258,469), (36687,428), (35337,444), (18275,512)] (by decide +kernel)
private theorem r36692 : OptReplay.Span certDb 36692 36693 :=
  OptReplay.advanceRup certDb 36692 [(33200,508), (21,512)] (by decide +kernel)
private theorem r36693 : OptReplay.Span certDb 36693 36694 :=
  OptReplay.advanceRup certDb 36693 [(7306,50), (36690,500), (36686,485), (36060,405), (1257,482), (1233,402), (36691,461), (1248,458), (19967,467), (2608,443), (1251,468), (1245,444), (36692,512)] (by decide +kernel)
private theorem r36694 : OptReplay.Span certDb 36694 36695 :=
  OptReplay.advanceRup certDb 36694 [(23485,507), (22749,395), (27344,498), (28486,483), (34957,419), (34948,459), (21382,410), (1257,484), (1239,420), (1248,460), (31259,444), (24974,512)] (by decide +kernel)
private theorem r36695 : OptReplay.Span certDb 36695 36696 :=
  OptReplay.advanceRup certDb 36695 [(754,257), (5055,337), (36684,361), (21378,384), (7510,464), (7520,488), (31693,377), (2434,441), (7511,368), (7500,312), (4163,512)] (by decide +kernel)
private theorem r36696 : OptReplay.Span certDb 36696 36697 :=
  OptReplay.advanceRup certDb 36696 [(119,497), (362,417), (34930,433), (31707,464), (7550,480), (2628,512)] (by decide +kernel)
private theorem r36697 : OptReplay.Span certDb 36697 36698 :=
  OptReplay.advanceRup certDb 36697 [(21378,256), (19286,489), (34915,296), (36624,368), (7520,360), (4091,512)] (by decide +kernel)
private theorem r36698 : OptReplay.Span certDb 36698 36699 :=
  OptReplay.advanceRup certDb 36698 [(6823,75), (36669,10), (21564,512)] (by decide +kernel)
private theorem r36699 : OptReplay.Span certDb 36699 36700 :=
  OptReplay.advanceRup certDb 36699 [(547,335), (382,287), (32529,512)] (by decide +kernel)
private theorem r36700 : OptReplay.Span certDb 36700 36701 :=
  OptReplay.advanceRup certDb 36700 [(1183,83), (7329,90), (1263,500), (28588,509), (7571,466), (8903,468), (27224,477), (94,405), (31982,485), (1233,402), (1257,482), (32628,512)] (by decide +kernel)
private theorem r36701 : OptReplay.Span certDb 36701 36702 :=
  OptReplay.advanceRup certDb 36701 [(1248,460), (22389,507), (1220,35), (1183,83), (36694,451), (7329,90), (7541,410), (36700,498), (27714,443), (26495,483), (26496,403), (31259,444), (1257,484), (7567,490), (21381,466), (17963,469), (20282,512)] (by decide +kernel)
private theorem r36702 : OptReplay.Span certDb 36702 36703 :=
  OptReplay.advanceRup certDb 36702 [(32084,329), (497,305), (21391,512)] (by decide +kernel)
private theorem r36703 : OptReplay.Span certDb 36703 36704 :=
  OptReplay.advanceRup certDb 36703 [(25628,483), (23491,443), (34958,475), (7518,352), (7553,418), (4725,297), (35353,427), (7488,512)] (by decide +kernel)
private theorem r36704 : OptReplay.Span certDb 36704 36705 :=
  OptReplay.advanceRup certDb 36704 [(22389,507), (27714,443), (103,467), (34647,419), (1245,444), (1251,468), (1239,420), (36654,411), (27869,492), (23693,512)] (by decide +kernel)
private theorem r36705 : OptReplay.Span certDb 36705 36706 :=
  OptReplay.advanceRup certDb 36705 [(1248,460), (1245,444), (33405,421), (1239,418), (21330,468), (31992,477), (94,405), (31982,485), (1233,402), (1257,482), (18296,426), (18276,512)] (by decide +kernel)
private theorem r36706 : OptReplay.Span certDb 36706 36707 :=
  OptReplay.advanceRup certDb 36706 [(6785,99), (1124,59), (1220,35), (1183,83), (1120,75), (36694,451), (6601,115), (7329,90), (32685,27), (6850,19), (1248,460), (36701,474), (36704,499), (1263,500), (28588,509), (36705,442), (234,419), (1239,420), (31666,468), (1939,389), (24164,512)] (by decide +kernel)
private theorem r36707 : OptReplay.Span certDb 36707 36708 :=
  OptReplay.advanceRup certDb 36707 [(1183,83), (7329,90), (23491,499), (1263,500), (28588,509), (21322,468), (94,405), (1233,402), (21832,429), (33386,512)] (by decide +kernel)
private theorem r36708 : OptReplay.Span certDb 36708 36709 :=
  OptReplay.advanceRup certDb 36708 [(4156,369), (34474,297), (7522,496), (7488,424), (23533,512)] (by decide +kernel)
private theorem r36709 : OptReplay.Span certDb 36709 36710 :=
  OptReplay.advanceRup certDb 36709 [(7520,360), (34297,433), (4490,305), (21379,512)] (by decide +kernel)
private theorem r36710 : OptReplay.Span certDb 36710 36711 :=
  OptReplay.advanceRup certDb 36710 [(358,385), (32547,257), (21378,512)] (by decide +kernel)
private theorem r36711 : OptReplay.Span certDb 36711 36712 :=
  OptReplay.advanceRup certDb 36711 [(36707,443), (32026,512)] (by decide +kernel)
private theorem r36712 : OptReplay.Span certDb 36712 36713 :=
  OptReplay.advanceRup certDb 36712 [(36694,451), (32586,411), (1236,412), (1245,444), (25255,499), (31257,474), (33,509), (1263,500), (36705,512)] (by decide +kernel)
private theorem r36713 : OptReplay.Span certDb 36713 36714 :=
  OptReplay.advanceRup certDb 36713 [(6785,99), (1124,59), (1220,35), (1183,83), (1120,75), (36694,451), (6601,115), (7329,90), (7297,50), (32685,27), (6850,19), (31446,507), (32586,411), (1236,412), (21382,482), (36711,459), (1248,460), (36712,442), (27717,500), (27714,499), (18271,427), (19534,493), (35932,509), (1950,421), (1239,418), (234,475), (25708,445), (31281,512)] (by decide +kernel)
private theorem r36714 : OptReplay.Span certDb 36714 36715 :=
  OptReplay.advanceRup certDb 36714 [(25279,342), (4949,512)] (by decide +kernel)
private theorem r36715 : OptReplay.Span certDb 36715 36716 :=
  OptReplay.advanceRup certDb 36715 [(35487,351), (547,335), (7469,270), (4525,343), (4556,311), (31783,512)] (by decide +kernel)
private theorem r36716 : OptReplay.Span certDb 36716 36717 :=
  OptReplay.advanceRup certDb 36716 [(1245,444), (25628,483), (1257,484), (34958,475), (1254,476), (7553,418), (1891,501), (34960,460), (34368,512)] (by decide +kernel)
private theorem r36717 : OptReplay.Span certDb 36717 36718 :=
  OptReplay.advanceRup certDb 36717 [(1263,500), (32026,395), (1254,476), (224,413), (35066,429), (31258,437), (17093,493), (19821,482), (24441,397), (23624,405), (16462,490), (148,512)] (by decide +kernel)
private theorem r36718 : OptReplay.Span certDb 36718 36719 :=
  OptReplay.advanceRup certDb 36718 [(1245,444), (21669,421), (22567,477), (16479,452), (1902,485), (25905,437), (8893,512)] (by decide +kernel)
private theorem r36719 : OptReplay.Span certDb 36719 36720 :=
  OptReplay.advanceRup certDb 36719 [(1263,500), (32026,395), (1245,444), (7329,82), (36717,474), (31772,491), (36718,418), (2593,483), (2797,427), (1257,484), (19793,493), (1906,405), (1901,397), (16462,512)] (by decide +kernel)
private theorem r36720 : OptReplay.Span certDb 36720 36721 :=
  OptReplay.advanceRup certDb 36720 [(19885,99), (1245,444), (32026,395), (36716,499), (1263,500), (36719,461), (31282,405), (23642,437), (23644,477), (23650,493), (1233,402), (1254,474), (23602,491), (22659,419), (17154,396), (27409,421), (8893,484), (16479,452), (25932,512)] (by decide +kernel)
private theorem r36721 : OptReplay.Span certDb 36721 36722 :=
  OptReplay.advanceRup certDb 36721 [(8897,452), (34030,512)] (by decide +kernel)
private theorem r36722 : OptReplay.Span certDb 36722 36723 :=
  OptReplay.advanceRup certDb 36722 [(1263,500), (20,509), (26809,475), (23644,445), (31299,411), (34374,491), (36721,418), (25321,436), (3058,395), (19933,402), (34478,429), (33386,512)] (by decide +kernel)
private theorem r36723 : OptReplay.Span certDb 36723 36724 :=
  OptReplay.advanceRup certDb 36723 [(6803,91), (6600,115), (7329,82), (6830,67), (6847,19), (1214,51), (19885,99), (1126,11), (1120,75), (34944,451), (36720,442), (34084,499), (26809,475), (1263,500), (1254,476), (20,509), (36722,460), (26533,429), (22567,418), (33386,403), (19933,512)] (by decide +kernel)
private theorem r36724 : OptReplay.Span certDb 36724 36725 :=
  OptReplay.advanceRup certDb 36724 [(1254,476), (7571,466), (26533,429), (22567,418), (23624,405), (2939,403), (1233,512)] (by decide +kernel)
private theorem r36725 : OptReplay.Span certDb 36725 36726 :=
  OptReplay.advanceRup certDb 36725 [(1120,75), (1248,460), (22389,507), (1126,11), (34084,499), (1263,500), (34370,444), (36724,474), (26607,491), (28626,512)] (by decide +kernel)
private theorem r36726 : OptReplay.Span certDb 36726 36727 :=
  OptReplay.advanceRup certDb 36726 [(788,253), (934,189), (1261,238), (7397,172), (35636,183), (763,231), (6073,165), (6070,181), (16471,512)] (by decide +kernel)
private theorem r36727 : OptReplay.Span certDb 36727 36728 :=
  OptReplay.advanceRup certDb 36727 [(34619,95), (1255,220), (788,253), (1086,55), (5858,173), (5832,229), (1243,174), (1258,230), (35960,165), (23606,167), (1240,512)] (by decide +kernel)
private theorem r36728 : OptReplay.Span certDb 36728 36729 :=
  OptReplay.advanceRup certDb 36728 [(1261,238), (7425,254), (36726,244), (763,231), (5659,229), (1258,512)] (by decide +kernel)
private theorem r36729 : OptReplay.Span certDb 36729 36730 :=
  OptReplay.advanceRup certDb 36729 [(6502,103), (1048,127), (7309,62), (6538,71), (6543,31), (34619,95), (1086,55), (34017,231), (35554,166), (17505,512)] (by decide +kernel)
private theorem r36730 : OptReplay.Span certDb 36730 36731 :=
  OptReplay.advanceRup certDb 36730 [(34619,95), (1048,127), (7309,62), (6543,31), (1086,55), (1087,23), (6537,15), (24260,6), (36636,223), (1255,220), (788,253), (934,189), (6502,103), (6542,39), (36727,237), (1261,238), (7397,172), (35636,183), (6073,165), (36729,247), (1240,166), (36728,214), (33274,191), (7375,150), (5783,231), (36633,135), (5345,255), (7358,512)] (by decide +kernel)
private theorem r36731 : OptReplay.Span certDb 36731 36732 :=
  OptReplay.advanceRup certDb 36731 [(1255,220), (929,205), (788,253), (934,189), (1261,238), (7397,172), (36728,214), (35636,183), (6073,165), (6070,181), (34878,151), (1240,166), (1234,148), (5683,245), (36726,255), (16471,230), (5785,191), (5958,175), (34086,512)] (by decide +kernel)
private theorem r36732 : OptReplay.Span certDb 36732 36733 :=
  OptReplay.advanceRup certDb 36732 [(5860,149), (34881,151), (1234,512)] (by decide +kernel)
private theorem r36733 : OptReplay.Span certDb 36733 36734 :=
  OptReplay.advanceRup certDb 36733 [(34619,95), (1048,127), (7309,62), (6543,31), (1086,55), (1087,23), (6537,15), (24260,6), (36636,223), (1255,220), (6502,103), (6542,39), (6538,71), (36730,158), (36732,237), (1261,238), (36731,246), (34017,231), (17505,167), (5572,207), (35764,512)] (by decide +kernel)
private theorem r36734 : OptReplay.Span certDb 36734 36735 :=
  OptReplay.advanceRup certDb 36734 [(1048,127), (7309,62), (6543,31), (36733,157), (1237,158), (34619,95), (1086,55), (1087,23), (6537,15), (24260,6), (36636,223), (1255,220), (6502,103), (6542,39), (6538,71), (17505,167), (1240,164), (32435,207), (35764,230), (34017,239), (1261,236), (17523,512)] (by decide +kernel)
private theorem r36735 : OptReplay.Span certDb 36735 36736 :=
  OptReplay.advanceRup certDb 36735 [(1237,158), (1255,220), (34070,151), (1234,148), (5854,205), (876,141), (5859,165), (34891,167), (1240,512)] (by decide +kernel)
private theorem r36736 : OptReplay.Span certDb 36736 36737 :=
  OptReplay.advanceRup certDb 36736 [(1237,158), (1255,220), (36735,231), (1258,228), (866,205), (5831,165), (1240,166), (35309,183), (19344,149), (1234,150), (34879,214), (34878,512)] (by decide +kernel)
private theorem r36737 : OptReplay.Span certDb 36737 36738 :=
  OptReplay.advanceRup certDb 36737 [(1261,238), (35636,183), (1237,158), (1258,228), (7388,166), (36660,151), (1234,148), (36679,253), (36674,207), (21615,213), (8901,196), (35259,205), (36412,172), (17545,512)] (by decide +kernel)
private theorem r36738 : OptReplay.Span certDb 36738 36739 :=
  OptReplay.advanceRup certDb 36738 [(1048,127), (7309,62), (6542,39), (6538,71), (6543,31), (34619,95), (1087,23), (1086,55), (6537,15), (6502,103), (24260,6), (36636,223), (1255,220), (36733,157), (1237,158), (36734,247), (36736,237), (1261,238), (36737,230), (766,255), (34070,151), (5786,191), (5790,175), (1234,148), (36679,253), (34086,512)] (by decide +kernel)
private theorem r36739 : OptReplay.Span certDb 36739 36740 :=
  OptReplay.advanceRup certDb 36739 [(1169,47), (36738,512)] (by decide +kernel)
private theorem r36740 : OptReplay.Span certDb 36740 36741 :=
  OptReplay.advanceRup certDb 36740 [(7497,366), (19460,512)] (by decide +kernel)
private theorem r36741 : OptReplay.Span certDb 36741 36742 :=
  OptReplay.advanceRup certDb 36741 [(32201,267), (32202,291), (13938,512)] (by decide +kernel)
private theorem r36742 : OptReplay.Span certDb 36742 36743 :=
  OptReplay.advanceRup certDb 36742 [(1255,222), (866,205), (34194,165), (1249,206), (1240,166), (5932,512)] (by decide +kernel)
private theorem r36743 : OptReplay.Span certDb 36743 36744 :=
  OptReplay.advanceRup certDb 36743 [(1249,204), (8882,140), (870,512)] (by decide +kernel)
private theorem r36744 : OptReplay.Span certDb 36744 36745 :=
  OptReplay.advanceRup certDb 36744 [(1255,222), (36742,229), (5932,167), (5580,247), (1240,164), (8895,180), (1005,512)] (by decide +kernel)
private theorem r36745 : OptReplay.Span certDb 36745 36746 :=
  OptReplay.advanceRup certDb 36745 [(1255,222), (36743,206), (6038,191), (1246,188), (36744,231), (5602,247), (782,253), (36613,512)] (by decide +kernel)
private theorem r36746 : OptReplay.Span certDb 36746 36747 :=
  OptReplay.advanceRup certDb 36746 [(34619,95), (1255,222), (6545,15), (6504,103), (6544,39), (6541,63), (36739,79), (32167,7), (1048,127), (1087,23), (1086,55), (30851,149), (1234,150), (36745,158), (33291,247), (918,207), (923,191), (6049,167), (1249,204), (35587,512)] (by decide +kernel)
private theorem r36747 : OptReplay.Span certDb 36747 36748 :=
  OptReplay.advanceRup certDb 36747 [(923,191), (5807,151), (5779,231), (1246,188), (1234,148), (1258,228), (5980,512)] (by decide +kernel)
private theorem r36748 : OptReplay.Span certDb 36748 36749 :=
  OptReplay.advanceRup certDb 36748 [(34619,95), (1255,222), (36328,247), (6504,103), (6541,63), (1087,23), (36747,159), (35984,150), (863,191), (5806,167), (35799,512)] (by decide +kernel)
private theorem r36749 : OptReplay.Span certDb 36749 36750 :=
  OptReplay.advanceRup certDb 36749 [(36739,79), (34619,95), (1255,222), (36746,237), (1261,238), (36328,247), (36748,205), (1249,206), (918,159), (5800,151), (35984,512)] (by decide +kernel)
private theorem r36750 : OptReplay.Span certDb 36750 36751 :=
  OptReplay.advanceRup certDb 36750 [(36328,247), (918,159), (5800,151), (36486,191), (1234,148), (32864,512)] (by decide +kernel)
private theorem r36751 : OptReplay.Span certDb 36751 36752 :=
  OptReplay.advanceRup certDb 36751 [(36328,247), (35636,183), (7375,190), (35967,167), (5777,231), (7388,512)] (by decide +kernel)
private theorem r36752 : OptReplay.Span certDb 36752 36753 :=
  OptReplay.advanceRup certDb 36752 [(6504,103), (6541,63), (34619,95), (1087,23), (1086,55), (36750,207), (1249,204), (36747,159), (36751,150), (863,191), (5806,167), (35799,512)] (by decide +kernel)
private theorem r36753 : OptReplay.Span certDb 36753 36754 :=
  OptReplay.advanceRup certDb 36753 [(35636,183), (35491,199), (863,191), (1246,188), (7389,166), (36612,230), (5792,512)] (by decide +kernel)
private theorem r36754 : OptReplay.Span certDb 36754 36755 :=
  OptReplay.advanceRup certDb 36754 [(35636,183), (36753,151), (7375,190), (33274,167), (1240,164), (933,189), (21633,181), (7397,172), (6065,205), (1249,206), (33194,247), (36486,512)] (by decide +kernel)
private theorem r36755 : OptReplay.Span certDb 36755 36756 :=
  OptReplay.advanceRup certDb 36755 [(35636,183), (33090,207), (5786,231), (1249,204), (1258,228), (35127,181), (5675,245), (5964,165), (16471,512)] (by decide +kernel)
private theorem r36756 : OptReplay.Span certDb 36756 36757 :=
  OptReplay.advanceRup certDb 36756 [(33291,247), (35636,183), (1234,148), (36755,191), (1246,188), (933,165), (6062,205), (1007,181), (33584,245), (1240,166), (1249,206), (33859,214), (16471,230), (5939,512)] (by decide +kernel)
private theorem r36757 : OptReplay.Span certDb 36757 36758 :=
  OptReplay.advanceRup certDb 36757 [(6541,63), (36749,220), (36489,253), (1086,55), (1087,23), (7288,30), (6504,103), (6544,39), (36739,79), (32167,7), (1048,127), (34619,95), (1261,238), (36752,223), (36754,158), (33291,247), (36756,150), (863,191), (5820,207), (34070,231), (1249,204), (1258,228), (35284,512)] (by decide +kernel)
private theorem r36758 : OptReplay.Span certDb 36758 36759 :=
  OptReplay.advanceRup certDb 36758 [(34070,231), (1017,183), (1258,228), (7388,166), (5830,189), (19340,191), (1246,512)] (by decide +kernel)
private theorem r36759 : OptReplay.Span certDb 36759 36760 :=
  OptReplay.advanceRup certDb 36759 [(5854,205), (874,189), (5859,165), (1249,206), (1246,190), (1240,166), (5948,231), (6101,215), (1002,175), (1258,228), (8894,180), (5842,512)] (by decide +kernel)
private theorem r36760 : OptReplay.Span certDb 36760 36761 :=
  OptReplay.advanceRup certDb 36760 [(25090,477), (23642,437), (1905,413), (1254,474), (22983,512)] (by decide +kernel)
private theorem r36761 : OptReplay.Span certDb 36761 36762 :=
  OptReplay.advanceRup certDb 36761 [(31170,296), (659,512)] (by decide +kernel)
private theorem r36762 : OptReplay.Span certDb 36762 36763 :=
  OptReplay.advanceRup certDb 36762 [(19286,489), (22557,512)] (by decide +kernel)
private theorem r36763 : OptReplay.Span certDb 36763 36764 :=
  OptReplay.advanceRup certDb 36763 [(7512,338), (32090,290), (5020,512)] (by decide +kernel)
private theorem r36764 : OptReplay.Span certDb 36764 36765 :=
  OptReplay.advanceRup certDb 36764 [(31121,337), (20212,329), (7508,458), (7489,296), (4127,369), (4934,281), (34674,361), (7522,498), (7520,490), (24647,512)] (by decide +kernel)
private theorem r36765 : OptReplay.Span certDb 36765 36766 :=
  OptReplay.advanceRup certDb 36765 [(36764,345), (36624,321), (7522,498), (7480,288), (35212,353), (21390,482), (25628,459), (99,491), (7508,328), (7520,360), (31834,337), (34633,512)] (by decide +kernel)
private theorem r36766 : OptReplay.Span certDb 36766 36767 :=
  OptReplay.advanceRup certDb 36766 [(36765,368), (34306,273), (36496,329), (36493,353), (7471,280), (7508,458), (21390,482), (4093,361), (148,491), (7520,512)] (by decide +kernel)
private theorem r36767 : OptReplay.Span certDb 36767 36768 :=
  OptReplay.advanceRup certDb 36767 [(7520,360), (34564,419), (34633,289), (7478,512)] (by decide +kernel)
private theorem r36768 : OptReplay.Span certDb 36768 36769 :=
  OptReplay.advanceRup certDb 36768 [(22399,402), (3061,411), (28597,418), (23823,443), (1245,444), (27450,475), (1254,476), (224,413), (1236,26), (32679,491), (23707,483), (35353,499), (31446,395), (23485,451), (21868,467), (16942,509), (21326,98), (19890,485), (32487,468), (24331,512)] (by decide +kernel)
private theorem r36769 : OptReplay.Span certDb 36769 36770 :=
  OptReplay.advanceRup certDb 36769 [(28597,418), (22399,402), (23823,443), (1245,444), (3061,411), (23707,483), (27450,475), (35353,499), (31446,395), (23485,451), (16942,509), (1254,476), (224,413), (1236,26), (36768,115), (1263,500), (23644,460), (27224,469), (19821,98), (32487,512)] (by decide +kernel)
private theorem r36770 : OptReplay.Span certDb 36770 36771 :=
  OptReplay.advanceRup certDb 36770 [(1245,444), (31446,395), (22399,402), (23485,451), (16942,509), (23644,460), (27224,469), (19821,98), (32487,512)] (by decide +kernel)
private theorem r36771 : OptReplay.Span certDb 36771 36772 :=
  OptReplay.advanceRup certDb 36771 [(1245,444), (16942,509), (224,413), (1236,26), (36770,501), (1263,114), (25633,35), (27817,123), (19890,485), (21945,83), (8903,468), (24331,512)] (by decide +kernel)
private theorem r36772 : OptReplay.Span certDb 36772 36773 :=
  OptReplay.advanceRup certDb 36772 [(1245,444), (21868,467), (16942,509), (1263,114), (25633,35), (27817,123), (27222,75), (19901,99), (8888,42), (1257,484), (32117,3), (8876,388), (7270,26), (2573,437), (186,421), (7057,51), (18415,512)] (by decide +kernel)
private theorem r36773 : OptReplay.Span certDb 36773 36774 :=
  OptReplay.advanceRup certDb 36773 [(35316,35), (28563,3), (16977,388), (32445,107), (1873,493), (1260,512)] (by decide +kernel)
private theorem r36774 : OptReplay.Span certDb 36774 36775 :=
  OptReplay.advanceRup certDb 36774 [(22399,402), (3061,411), (32679,491), (28597,418), (23823,443), (23707,483), (27450,475), (35353,499), (21868,467), (16942,509), (1245,444), (36769,90), (36771,477), (17854,429), (36772,500), (32714,42), (32716,75), (17855,468), (21527,51), (36773,27), (1236,412), (28464,493), (25337,512)] (by decide +kernel)
private theorem r36775 : OptReplay.Span certDb 36775 36776 :=
  OptReplay.advanceRup certDb 36775 [(22399,402), (23485,451), (21868,467), (16942,509), (1254,90), (17854,429), (1070,123), (27307,27), (1161,67), (31525,115), (23371,492), (8888,42), (1236,412), (27345,75), (1263,500), (85,485), (87,397), (1124,107), (17855,468), (19639,389), (31592,421), (24325,512)] (by decide +kernel)
private theorem r36776 : OptReplay.Span certDb 36776 36777 :=
  OptReplay.advanceRup certDb 36776 [(22399,402), (16942,509), (23371,428), (1260,106), (1924,389), (1065,123), (8876,512)] (by decide +kernel)
private theorem r36777 : OptReplay.Span certDb 36777 36778 :=
  OptReplay.advanceRup certDb 36777 [(28597,418), (35353,499), (22399,402), (27450,475), (23707,483), (36775,476), (21868,467), (16942,509), (27224,469), (22634,115), (1251,82), (31814,3), (36776,492), (24503,429), (22329,436), (32651,512)] (by decide +kernel)
private theorem r36778 : OptReplay.Span certDb 36778 36779 :=
  OptReplay.advanceRup certDb 36778 [(28597,418), (22399,402), (16942,509), (35353,499), (27450,475), (23707,483), (23823,443), (32679,491), (3061,411), (36774,58), (36775,476), (36777,501), (1263,114), (19891,485), (1257,98), (34528,43), (1061,123), (6621,27), (8888,428), (1236,412), (24511,404), (33912,420), (34383,512)] (by decide +kernel)
private theorem r36779 : OptReplay.Span certDb 36779 36780 :=
  OptReplay.advanceRup certDb 36779 [(36778,427), (21868,467), (16942,509), (34528,43), (6621,27), (1242,428), (1236,412), (24511,404), (27574,437), (34383,421), (35205,469), (224,445), (34779,453), (35907,461), (34462,493), (27682,106), (16920,512)] (by decide +kernel)
private theorem r36780 : OptReplay.Span certDb 36780 36781 :=
  OptReplay.advanceRup certDb 36780 [(863,239), (6103,215), (5949,231), (1261,110), (1252,86), (1258,102), (6689,512)] (by decide +kernel)
private theorem r36781 : OptReplay.Span certDb 36781 36782 :=
  OptReplay.advanceRup certDb 36781 [(36780,151), (1234,22), (34843,39), (1175,87), (1240,166), (1252,214), (6101,512)] (by decide +kernel)
private theorem r36782 : OptReplay.Span certDb 36782 36783 :=
  OptReplay.advanceRup certDb 36782 [(6029,215), (922,167), (1252,86), (1240,38), (34627,512)] (by decide +kernel)
private theorem r36783 : OptReplay.Span certDb 36783 36784 :=
  OptReplay.advanceRup certDb 36783 [(36206,118), (32498,62), (1255,222), (1090,15), (1217,47), (27225,103), (6325,127), (30111,71), (6738,111), (8882,158), (34887,512)] (by decide +kernel)
private theorem r36784 : OptReplay.Span certDb 36784 36785 :=
  OptReplay.advanceRup certDb 36784 [(35810,78), (35813,512)] (by decide +kernel)
private theorem r36785 : OptReplay.Span certDb 36785 36786 :=
  OptReplay.advanceRup certDb 36785 [(1145,79), (6979,39), (36034,247), (27462,55), (35467,111), (6981,31), (6971,63), (1249,206), (1246,190), (33472,512)] (by decide +kernel)
private theorem r36786 : OptReplay.Span certDb 36786 36787 :=
  OptReplay.advanceRup certDb 36786 [(362,417), (36696,473), (14110,512)] (by decide +kernel)
private theorem r36787 : OptReplay.Span certDb 36787 36788 :=
  OptReplay.advanceRup certDb 36787 [(34245,115), (23602,98), (7279,106), (1118,512)] (by decide +kernel)
private theorem r36788 : OptReplay.Span certDb 36788 36789 :=
  OptReplay.advanceRup certDb 36788 [(5294,295), (633,343), (512,303), (509,327), (27532,383), (32009,512)] (by decide +kernel)
private theorem r36789 : OptReplay.Span certDb 36789 36790 :=
  OptReplay.advanceRup certDb 36789 [(7459,358), (7497,302), (4556,512)] (by decide +kernel)
private theorem r36790 : OptReplay.Span certDb 36790 36791 :=
  OptReplay.advanceRup certDb 36790 [(23289,74), (32747,512)] (by decide +kernel)
private theorem r36791 : OptReplay.Span certDb 36791 36792 :=
  OptReplay.advanceRup certDb 36791 [(19548,371), (614,267), (4852,275), (7463,512)] (by decide +kernel)
private theorem r36792 : OptReplay.Span certDb 36792 36793 :=
  OptReplay.advanceRup certDb 36792 [(6617,99), (23289,74), (23545,42), (32747,512)] (by decide +kernel)
private theorem r36793 : OptReplay.Span certDb 36793 36794 :=
  OptReplay.advanceRup certDb 36793 [(1074,123), (7166,27), (7173,3), (7270,512)] (by decide +kernel)
private theorem r36794 : OptReplay.Span certDb 36794 36795 :=
  OptReplay.advanceRup certDb 36794 [(279,465), (59,505), (2061,473), (34794,512)] (by decide +kernel)
private theorem r36795 : OptReplay.Span certDb 36795 36796 :=
  OptReplay.advanceRup certDb 36795 [(85,501), (143,453), (2273,413), (2266,437), (2275,389), (2271,421), (27652,397), (7532,428), (33496,509), (36403,460), (35384,512)] (by decide +kernel)
private theorem r36796 : OptReplay.Span certDb 36796 36797 :=
  OptReplay.advanceRup certDb 36796 [(35385,437), (2269,413), (25396,445), (7548,512)] (by decide +kernel)
private theorem r36797 : OptReplay.Span certDb 36797 36798 :=
  OptReplay.advanceRup certDb 36797 [(568,323), (572,259), (475,363), (412,379), (19548,339), (23671,275), (7451,512)] (by decide +kernel)
private theorem r36798 : OptReplay.Span certDb 36798 36799 :=
  OptReplay.advanceRup certDb 36798 [(34740,448), (2837,512)] (by decide +kernel)
private theorem r36799 : OptReplay.Span certDb 36799 36800 :=
  OptReplay.advanceRup certDb 36799 [(34933,440), (36762,512)] (by decide +kernel)
private theorem r36800 : OptReplay.Span certDb 36800 36801 :=
  OptReplay.advanceRup certDb 36800 [(4903,257), (4896,305), (21378,384), (21379,432), (34930,512)] (by decide +kernel)
private theorem r36801 : OptReplay.Span certDb 36801 36802 :=
  OptReplay.advanceRup certDb 36801 [(21379,304), (4892,313), (25732,273), (14103,512)] (by decide +kernel)
private theorem r36802 : OptReplay.Span certDb 36802 36803 :=
  OptReplay.advanceRup certDb 36802 [(25226,377), (624,281), (494,369), (31714,512)] (by decide +kernel)
private theorem r36803 : OptReplay.Span certDb 36803 36804 :=
  OptReplay.advanceRup certDb 36803 [(30923,377), (29560,512)] (by decide +kernel)
private theorem r36804 : OptReplay.Span certDb 36804 36805 :=
  OptReplay.advanceRup certDb 36804 [(358,393), (36794,497), (14097,512)] (by decide +kernel)
private theorem r36805 : OptReplay.Span certDb 36805 36806 :=
  OptReplay.advanceRup certDb 36805 [(21378,256), (25752,305), (754,281), (742,289), (24653,273), (21379,432), (7471,312), (4495,361), (7520,488), (25636,449), (19106,481), (22865,401), (14108,440), (23589,465), (7527,512)] (by decide +kernel)
private theorem r36806 : OptReplay.Span certDb 36806 36807 :=
  OptReplay.advanceRup certDb 36806 [(836,149), (780,253), (5660,229), (5685,157), (1234,150), (1258,230), (34173,512)] (by decide +kernel)
private theorem r36807 : OptReplay.Span certDb 36807 36808 :=
  OptReplay.advanceRup certDb 36807 [(1264,246), (36328,239), (5602,151), (8883,140), (1234,148), (1037,512)] (by decide +kernel)
private theorem r36808 : OptReplay.Span certDb 36808 36809 :=
  OptReplay.advanceRup certDb 36808 [(5602,151), (819,167), (5580,231), (1234,148), (1240,164), (1258,228), (5976,512)] (by decide +kernel)
private theorem r36809 : OptReplay.Span certDb 36809 36810 :=
  OptReplay.advanceRup certDb 36809 [(789,173), (786,221), (784,157), (781,237), (1243,46), (1255,94), (1237,30), (1261,110), (6721,512)] (by decide +kernel)
private theorem r36810 : OptReplay.Span certDb 36810 36811 :=
  OptReplay.advanceRup certDb 36810 [(1662,409), (58,441), (59,425), (35096,393), (31174,456), (33563,512)] (by decide +kernel)
private theorem r36811 : OptReplay.Span certDb 36811 36812 :=
  OptReplay.advanceRup certDb 36811 [(5971,181), (5973,157), (957,205), (5972,173), (960,149), (36353,189), (7374,512)] (by decide +kernel)
private theorem r36812 : OptReplay.Span certDb 36812 36813 :=
  OptReplay.advanceRup certDb 36812 [(1666,409), (1648,473), (7539,512)] (by decide +kernel)
private theorem r36813 : OptReplay.Span certDb 36813 36814 :=
  OptReplay.advanceRup certDb 36813 [(25150,11), (6939,75), (8881,114), (23356,512)] (by decide +kernel)
private theorem r36814 : OptReplay.Span certDb 36814 36815 :=
  OptReplay.advanceRup certDb 36814 [(34528,43), (19486,477), (1254,90), (23437,74), (23543,512)] (by decide +kernel)
private theorem r36815 : OptReplay.Span certDb 36815 36816 :=
  OptReplay.advanceRup certDb 36815 [(23630,509), (36550,476), (36408,428), (25871,512)] (by decide +kernel)
private theorem r36816 : OptReplay.Span certDb 36816 36817 :=
  OptReplay.advanceRup certDb 36816 [(27344,498), (24647,491), (23491,443), (27317,426), (3050,403), (2015,475), (34957,419), (28486,483), (36795,485), (1257,98), (36815,460), (23575,445), (19497,114), (1245,58), (36814,512)] (by decide +kernel)
private theorem r36817 : OptReplay.Span certDb 36817 36818 :=
  OptReplay.advanceRup certDb 36817 [(1095,51), (21514,91), (20412,10), (35067,512)] (by decide +kernel)
private theorem r36818 : OptReplay.Span certDb 36818 36819 :=
  OptReplay.advanceRup certDb 36818 [(22634,501), (1095,51), (1061,123), (1254,476), (26565,19), (35216,445), (1233,404), (1245,58), (27266,413), (22266,437), (6621,27), (8885,512)] (by decide +kernel)
private theorem r36819 : OptReplay.Span certDb 36819 36820 :=
  OptReplay.advanceRup certDb 36819 [(36817,107), (1061,123), (261,469), (36018,413), (36061,445), (26186,42), (1245,58), (32485,75), (33452,512)] (by decide +kernel)
private theorem r36820 : OptReplay.Span certDb 36820 36821 :=
  OptReplay.advanceRup certDb 36820 [(22399,507), (21382,410), (36817,107), (1096,35), (1260,490), (26683,443), (24647,459), (27828,475), (22634,501), (36818,90), (1099,11), (36315,67), (27272,27), (8900,452), (36819,405), (1233,18), (6627,3), (7268,42), (32485,75), (34528,59), (25305,445), (1245,512)] (by decide +kernel)
private theorem r36821 : OptReplay.Span certDb 36821 36822 :=
  OptReplay.advanceRup certDb 36821 [(36817,107), (1061,123), (7307,58), (23543,75), (23437,512)] (by decide +kernel)
private theorem r36822 : OptReplay.Span certDb 36822 36823 :=
  OptReplay.advanceRup certDb 36822 [(5566,239), (822,151), (1234,22), (36356,512)] (by decide +kernel)
private theorem r36823 : OptReplay.Span certDb 36823 36824 :=
  OptReplay.advanceRup certDb 36823 [(1252,214), (915,223), (1255,94), (36822,247), (32964,126), (35024,63), (1246,190), (6103,151), (36486,239), (1234,22), (36356,512)] (by decide +kernel)
private theorem r36824 : OptReplay.Span certDb 36824 36825 :=
  OptReplay.advanceRup certDb 36824 [(35636,183), (1255,94), (8904,126), (1148,31), (6986,63), (6988,55), (6258,103), (1246,190), (16468,158), (1258,230), (5786,512)] (by decide +kernel)
private theorem r36825 : OptReplay.Span certDb 36825 36826 :=
  OptReplay.advanceRup certDb 36825 [(36823,207), (1249,78), (1252,214), (36356,238), (36824,222), (5794,191), (5776,231), (1246,62), (1258,102), (6879,512)] (by decide +kernel)
private theorem r36826 : OptReplay.Span certDb 36826 36827 :=
  OptReplay.advanceRup certDb 36826 [(863,191), (5796,223), (1246,62), (1255,94), (6986,512)] (by decide +kernel)
private theorem r36827 : OptReplay.Span certDb 36827 36828 :=
  OptReplay.advanceRup certDb 36827 [(36823,207), (1249,78), (1252,214), (36825,150), (36826,239), (1261,110), (1108,71), (1106,103), (1114,63), (6716,95), (6737,55), (34233,512)] (by decide +kernel)
private theorem r36828 : OptReplay.Span certDb 36828 36829 :=
  OptReplay.advanceRup certDb 36828 [(951,199), (1261,110), (7414,230), (1108,71), (5945,167), (7272,6), (1240,38), (6738,512)] (by decide +kernel)
private theorem r36829 : OptReplay.Span certDb 36829 36830 :=
  OptReplay.advanceRup certDb 36829 [(1234,150), (36828,238), (863,191), (5783,231), (5796,223), (1246,62), (1258,102), (1255,94), (6856,512)] (by decide +kernel)
private theorem r36830 : OptReplay.Span certDb 36830 36831 :=
  OptReplay.advanceRup certDb 36830 [(1252,214), (36823,207), (1249,78), (36829,22), (36827,246), (821,183), (822,151), (36435,159), (36356,238), (7375,190), (33357,512)] (by decide +kernel)
private theorem r36831 : OptReplay.Span certDb 36831 36832 :=
  OptReplay.advanceRup certDb 36831 [(35467,111), (27462,55), (35813,79), (1261,238), (33194,512)] (by decide +kernel)
private theorem r36832 : OptReplay.Span certDb 36832 36833 :=
  OptReplay.advanceRup certDb 36832 [(33195,54), (1249,206), (6694,103), (5589,231), (1258,512)] (by decide +kernel)
private theorem r36833 : OptReplay.Span certDb 36833 36834 :=
  OptReplay.advanceRup certDb 36833 [(36831,23), (1234,150), (814,239), (1261,110), (36832,78), (1145,95), (6724,63), (1255,222), (1246,190), (5607,512)] (by decide +kernel)
private theorem r36834 : OptReplay.Span certDb 36834 36835 :=
  OptReplay.advanceRup certDb 36834 [(834,221), (1145,95), (1168,55), (1169,47), (1167,71), (6240,127), (1106,103), (6724,63), (7300,38), (22561,15), (33918,512)] (by decide +kernel)
private theorem r36835 : OptReplay.Span certDb 36835 36836 :=
  OptReplay.advanceRup certDb 36835 [(6038,223), (36780,95), (1255,512)] (by decide +kernel)
private theorem r36836 : OptReplay.Span certDb 36836 36837 :=
  OptReplay.advanceRup certDb 36836 [(839,165), (829,237), (834,221), (36834,79), (1249,206), (36835,191), (1246,62), (6710,95), (6730,55), (1255,222), (35006,512)] (by decide +kernel)
private theorem r36837 : OptReplay.Span certDb 36837 36838 :=
  OptReplay.advanceRup certDb 36837 [(1261,238), (863,191), (35010,95), (5800,223), (1255,512)] (by decide +kernel)
private theorem r36838 : OptReplay.Span certDb 36838 36839 :=
  OptReplay.advanceRup certDb 36838 [(834,221), (829,237), (839,165), (36830,86), (36833,247), (36836,111), (1261,238), (863,191), (1246,62), (36837,207), (1249,78), (1145,95), (7067,39), (1255,222), (1240,166), (5806,512)] (by decide +kernel)
private theorem r36839 : OptReplay.Span certDb 36839 36840 :=
  OptReplay.advanceRup certDb 36839 [(834,221), (829,237), (839,165), (8566,229), (8516,253), (8575,181), (8573,189), (36830,86), (36838,151), (1234,22), (36356,238), (27462,55), (36785,95), (35813,79), (19338,223), (1255,512)] (by decide +kernel)
private theorem r36840 : OptReplay.Span certDb 36840 36841 :=
  OptReplay.advanceRup certDb 36840 [(918,159), (915,215), (35962,231), (36751,239), (35967,167), (1252,86), (35468,512)] (by decide +kernel)
private theorem r36841 : OptReplay.Span certDb 36841 36842 :=
  OptReplay.advanceRup certDb 36841 [(1145,95), (1255,222), (35704,230), (22850,14), (922,167), (7070,39), (1240,512)] (by decide +kernel)
private theorem r36842 : OptReplay.Span certDb 36842 36843 :=
  OptReplay.advanceRup certDb 36842 [(878,233), (796,249), (5735,185), (7393,512)] (by decide +kernel)
private theorem r36843 : OptReplay.Span certDb 36843 36844 :=
  OptReplay.advanceRup certDb 36843 [(186,485), (1420,509), (1887,493), (1939,469), (7568,460), (23503,437), (31666,122), (31664,59), (31665,90), (31615,442), (31435,429), (31610,115), (31613,83), (20467,107), (34006,499), (1251,466), (1260,490), (27415,427), (156,403), (1242,42), (1233,18), (32724,418), (26520,98), (2927,459), (2342,483), (18534,512)] (by decide +kernel)
private theorem r36844 : OptReplay.Span certDb 36844 36845 :=
  OptReplay.advanceRup certDb 36844 [(31451,397), (23507,469), (7542,492), (31661,508), (35093,512)] (by decide +kernel)
private theorem r36845 : OptReplay.Span certDb 36845 36846 :=
  OptReplay.advanceRup certDb 36845 [(1263,498), (36374,512)] (by decide +kernel)
private theorem r36846 : OptReplay.Span certDb 36846 36847 :=
  OptReplay.advanceRup certDb 36846 [(1095,51), (36817,107), (24620,59), (36315,67), (24935,512)] (by decide +kernel)
private theorem r36847 : OptReplay.Span certDb 36847 36848 :=
  OptReplay.advanceRup certDb 36847 [(36845,114), (31661,468), (35697,467), (36375,90), (27850,395), (36846,99), (1257,482), (23565,19), (28486,451), (25628,459), (28547,411), (1233,402), (36380,58), (23358,51), (25258,443), (17904,107), (24618,512)] (by decide +kernel)
private theorem r36848 : OptReplay.Span certDb 36848 36849 :=
  OptReplay.advanceRup certDb 36848 [(36380,58), (23437,74), (24620,50), (7033,512)] (by decide +kernel)
private theorem r36849 : OptReplay.Span certDb 36849 36850 :=
  OptReplay.advanceRup certDb 36849 [(23551,2), (6457,123), (27823,74), (27819,512)] (by decide +kernel)
private theorem r36850 : OptReplay.Span certDb 36850 36851 :=
  OptReplay.advanceRup certDb 36850 [(1254,474), (2918,437), (35093,509), (186,485), (36382,99), (1257,482), (21691,418), (21720,443), (31568,11), (17742,403), (2336,491), (23705,512)] (by decide +kernel)
private theorem r36851 : OptReplay.Span certDb 36851 36852 :=
  OptReplay.advanceRup certDb 36851 [(35093,509), (31661,468), (34571,412), (2779,477), (1254,474), (368,397), (2331,429), (2918,437), (2321,445), (186,485), (36849,51), (36850,75), (23276,123), (23356,19), (1248,458), (1233,402), (34747,467), (32782,42), (8892,426), (34528,99), (31529,512)] (by decide +kernel)
private theorem r36852 : OptReplay.Span certDb 36852 36853 :=
  OptReplay.advanceRup certDb 36852 [(186,485), (35093,509), (2321,445), (31661,468), (2918,437), (34571,412), (2331,429), (368,397), (2779,477), (36845,114), (36847,499), (27344,451), (36848,91), (1254,474), (36851,59), (1245,442), (23043,10), (26809,459), (234,419), (26607,491), (1105,19), (35067,107), (22389,507), (1248,74), (36554,395), (26432,402), (23235,35), (34840,512)] (by decide +kernel)
private theorem r36853 : OptReplay.Span certDb 36853 36854 :=
  OptReplay.advanceRup certDb 36853 [(1254,474), (1245,442), (23043,10), (26809,459), (234,419), (26607,491), (1105,19), (35067,107), (22389,507), (1248,74), (36554,395), (26432,402), (23235,35), (34840,512)] (by decide +kernel)
private theorem r36854 : OptReplay.Span certDb 36854 36855 :=
  OptReplay.advanceRup certDb 36854 [(2965,425), (2966,417), (7526,512)] (by decide +kernel)
private theorem r36855 : OptReplay.Span certDb 36855 36856 :=
  OptReplay.advanceRup certDb 36855 [(279,433), (2976,409), (2977,401), (7546,512)] (by decide +kernel)
private theorem r36856 : OptReplay.Span certDb 36856 36857 :=
  OptReplay.advanceRup certDb 36856 [(877,233), (907,177), (7434,492), (7400,436), (2313,512)] (by decide +kernel)
private theorem r36857 : OptReplay.Span certDb 36857 36858 :=
  OptReplay.advanceRup certDb 36857 [(844,241), (911,161), (7421,208), (7383,184), (6142,512)] (by decide +kernel)
private theorem r36858 : OptReplay.Span certDb 36858 36859 :=
  OptReplay.advanceRup certDb 36858 [(1096,99), (27426,83), (36790,43), (1251,466), (1242,426), (27415,512)] (by decide +kernel)
private theorem r36859 : OptReplay.Span certDb 36859 36860 :=
  OptReplay.advanceRup certDb 36859 [(27579,34), (1096,99), (25633,91), (1257,482), (1254,474), (36858,59), (1245,442), (20086,411), (26809,459), (26607,491), (1248,74), (234,419), (26548,512)] (by decide +kernel)
private theorem r36860 : OptReplay.Span certDb 36860 36861 :=
  OptReplay.advanceRup certDb 36860 [(35993,429), (31448,493), (16942,507), (261,469), (306,389), (36061,445), (23577,485), (36060,501), (26557,461), (36859,115), (31654,443), (1263,498), (1245,58), (26567,475), (36023,83), (1254,90), (22518,459), (27345,75), (1248,512)] (by decide +kernel)
private theorem r36861 : OptReplay.Span certDb 36861 36862 :=
  OptReplay.advanceRup certDb 36861 [(36860,405), (35993,429), (31448,493), (16942,507), (35996,484), (1455,469), (26567,475), (1254,90), (27582,35), (1239,418), (27579,115), (22829,459), (25311,443), (1248,74), (1245,58), (27345,512)] (by decide +kernel)
private theorem r36862 : OptReplay.Span certDb 36862 36863 :=
  OptReplay.advanceRup certDb 36862 [(27579,34), (31447,19), (25633,91), (1102,51), (36858,59), (1254,474), (1245,442), (7287,26), (26809,459), (6666,75), (1248,512)] (by decide +kernel)
private theorem r36863 : OptReplay.Span certDb 36863 36864 :=
  OptReplay.advanceRup certDb 36863 [(36860,405), (35993,429), (31448,493), (16942,507), (36861,499), (1263,114), (36862,468), (1455,485), (36000,491), (1260,106), (36817,99), (1257,482), (36001,75), (23669,59), (1248,458), (1245,442), (20086,411), (35098,27), (1236,512)] (by decide +kernel)
private theorem r36864 : OptReplay.Span certDb 36864 36865 :=
  OptReplay.advanceRup certDb 36864 [(27950,484), (23510,512)] (by decide +kernel)
private theorem r36865 : OptReplay.Span certDb 36865 36866 :=
  OptReplay.advanceRup certDb 36865 [(36864,509), (23572,485), (7534,512)] (by decide +kernel)
private theorem r36866 : OptReplay.Span certDb 36866 36867 :=
  OptReplay.advanceRup certDb 36866 [(7548,436), (7534,484), (18944,453), (184,421), (7555,476), (25138,396), (19002,512)] (by decide +kernel)
private theorem r36867 : OptReplay.Span certDb 36867 36868 :=
  OptReplay.advanceRup certDb 36867 [(31451,397), (31435,429), (7533,452), (26549,500), (34711,445), (139,493), (25775,512)] (by decide +kernel)
private theorem r36868 : OptReplay.Span certDb 36868 36869 :=
  OptReplay.advanceRup certDb 36868 [(24343,477), (31451,397), (260,429), (258,453), (19571,493), (94,501), (24097,508), (24350,445), (16942,507), (1497,437), (24488,485), (36363,498), (24382,123), (36367,115), (36368,75), (36369,90), (27811,35), (36370,107), (27801,66), (26228,42), (1157,83), (7045,11), (1161,59), (36667,443), (1245,512)] (by decide +kernel)
private theorem r36869 : OptReplay.Span certDb 36869 36870 :=
  OptReplay.advanceRup certDb 36869 [(258,453), (31451,397), (24343,477), (36868,405), (24905,501), (7542,492), (34571,512)] (by decide +kernel)
private theorem r36870 : OptReplay.Span certDb 36870 36871 :=
  OptReplay.advanceRup certDb 36870 [(24647,491), (19984,467), (25628,483), (22829,419), (1260,106), (25713,475), (23509,403), (1254,90), (17123,43), (22411,512)] (by decide +kernel)
private theorem r36871 : OptReplay.Span certDb 36871 36872 :=
  OptReplay.advanceRup certDb 36871 [(1120,43), (1242,426), (35353,419), (20467,123), (19504,402), (28387,475), (22942,443), (18155,411), (26802,512)] (by decide +kernel)
private theorem r36872 : OptReplay.Span certDb 36872 36873 :=
  OptReplay.advanceRup certDb 36872 [(1120,43), (36871,91), (1254,474), (28387,122), (35076,51), (6375,27), (22983,512)] (by decide +kernel)
private theorem r36873 : OptReplay.Span certDb 36873 36874 :=
  OptReplay.advanceRup certDb 36873 [(1248,74), (36872,107), (1260,490), (24375,35), (100,403), (99,483), (1233,18), (8900,66), (23249,512)] (by decide +kernel)
private theorem r36874 : OptReplay.Span certDb 36874 36875 :=
  OptReplay.advanceRup certDb 36874 [(36873,458), (24647,491), (25628,483), (36870,506), (1260,106), (23377,410), (22399,402), (2047,512)] (by decide +kernel)
private theorem r36875 : OptReplay.Span certDb 36875 36876 :=
  OptReplay.advanceRup certDb 36875 [(983,201), (886,137), (7362,512)] (by decide +kernel)
private theorem r36876 : OptReplay.Span certDb 36876 36877 :=
  OptReplay.advanceRup certDb 36876 [(1033,161), (5923,185), (7383,192), (36409,209), (23758,249), (7421,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 33677 36877 :=
  (OptReplay.join certDb 33677 35277 36877 (OptReplay.join certDb 33677 34477 35277 (OptReplay.join certDb 33677 34077 34477 (OptReplay.join certDb 33677 33877 34077 (OptReplay.join certDb 33677 33777 33877 (OptReplay.join certDb 33677 33727 33777 (OptReplay.join certDb 33677 33702 33727 (OptReplay.join certDb 33677 33689 33702 (OptReplay.join certDb 33677 33683 33689 (OptReplay.join certDb 33677 33680 33683 (OptReplay.join certDb 33677 33678 33680 r33677 (OptReplay.join certDb 33678 33679 33680 r33678 r33679)) (OptReplay.join certDb 33680 33681 33683 r33680 (OptReplay.join certDb 33681 33682 33683 r33681 r33682))) (OptReplay.join certDb 33683 33686 33689 (OptReplay.join certDb 33683 33684 33686 r33683 (OptReplay.join certDb 33684 33685 33686 r33684 r33685)) (OptReplay.join certDb 33686 33687 33689 r33686 (OptReplay.join certDb 33687 33688 33689 r33687 r33688)))) (OptReplay.join certDb 33689 33695 33702 (OptReplay.join certDb 33689 33692 33695 (OptReplay.join certDb 33689 33690 33692 r33689 (OptReplay.join certDb 33690 33691 33692 r33690 r33691)) (OptReplay.join certDb 33692 33693 33695 r33692 (OptReplay.join certDb 33693 33694 33695 r33693 r33694))) (OptReplay.join certDb 33695 33698 33702 (OptReplay.join certDb 33695 33696 33698 r33695 (OptReplay.join certDb 33696 33697 33698 r33696 r33697)) (OptReplay.join certDb 33698 33700 33702 (OptReplay.join certDb 33698 33699 33700 r33698 r33699) (OptReplay.join certDb 33700 33701 33702 r33700 r33701))))) (OptReplay.join certDb 33702 33714 33727 (OptReplay.join certDb 33702 33708 33714 (OptReplay.join certDb 33702 33705 33708 (OptReplay.join certDb 33702 33703 33705 r33702 (OptReplay.join certDb 33703 33704 33705 r33703 r33704)) (OptReplay.join certDb 33705 33706 33708 r33705 (OptReplay.join certDb 33706 33707 33708 r33706 r33707))) (OptReplay.join certDb 33708 33711 33714 (OptReplay.join certDb 33708 33709 33711 r33708 (OptReplay.join certDb 33709 33710 33711 r33709 r33710)) (OptReplay.join certDb 33711 33712 33714 r33711 (OptReplay.join certDb 33712 33713 33714 r33712 r33713)))) (OptReplay.join certDb 33714 33720 33727 (OptReplay.join certDb 33714 33717 33720 (OptReplay.join certDb 33714 33715 33717 r33714 (OptReplay.join certDb 33715 33716 33717 r33715 r33716)) (OptReplay.join certDb 33717 33718 33720 r33717 (OptReplay.join certDb 33718 33719 33720 r33718 r33719))) (OptReplay.join certDb 33720 33723 33727 (OptReplay.join certDb 33720 33721 33723 r33720 (OptReplay.join certDb 33721 33722 33723 r33721 r33722)) (OptReplay.join certDb 33723 33725 33727 (OptReplay.join certDb 33723 33724 33725 r33723 r33724) (OptReplay.join certDb 33725 33726 33727 r33725 r33726)))))) (OptReplay.join certDb 33727 33752 33777 (OptReplay.join certDb 33727 33739 33752 (OptReplay.join certDb 33727 33733 33739 (OptReplay.join certDb 33727 33730 33733 (OptReplay.join certDb 33727 33728 33730 r33727 (OptReplay.join certDb 33728 33729 33730 r33728 r33729)) (OptReplay.join certDb 33730 33731 33733 r33730 (OptReplay.join certDb 33731 33732 33733 r33731 r33732))) (OptReplay.join certDb 33733 33736 33739 (OptReplay.join certDb 33733 33734 33736 r33733 (OptReplay.join certDb 33734 33735 33736 r33734 r33735)) (OptReplay.join certDb 33736 33737 33739 r33736 (OptReplay.join certDb 33737 33738 33739 r33737 r33738)))) (OptReplay.join certDb 33739 33745 33752 (OptReplay.join certDb 33739 33742 33745 (OptReplay.join certDb 33739 33740 33742 r33739 (OptReplay.join certDb 33740 33741 33742 r33740 r33741)) (OptReplay.join certDb 33742 33743 33745 r33742 (OptReplay.join certDb 33743 33744 33745 r33743 r33744))) (OptReplay.join certDb 33745 33748 33752 (OptReplay.join certDb 33745 33746 33748 r33745 (OptReplay.join certDb 33746 33747 33748 r33746 r33747)) (OptReplay.join certDb 33748 33750 33752 (OptReplay.join certDb 33748 33749 33750 r33748 r33749) (OptReplay.join certDb 33750 33751 33752 r33750 r33751))))) (OptReplay.join certDb 33752 33764 33777 (OptReplay.join certDb 33752 33758 33764 (OptReplay.join certDb 33752 33755 33758 (OptReplay.join certDb 33752 33753 33755 r33752 (OptReplay.join certDb 33753 33754 33755 r33753 r33754)) (OptReplay.join certDb 33755 33756 33758 r33755 (OptReplay.join certDb 33756 33757 33758 r33756 r33757))) (OptReplay.join certDb 33758 33761 33764 (OptReplay.join certDb 33758 33759 33761 r33758 (OptReplay.join certDb 33759 33760 33761 r33759 r33760)) (OptReplay.join certDb 33761 33762 33764 r33761 (OptReplay.join certDb 33762 33763 33764 r33762 r33763)))) (OptReplay.join certDb 33764 33770 33777 (OptReplay.join certDb 33764 33767 33770 (OptReplay.join certDb 33764 33765 33767 r33764 (OptReplay.join certDb 33765 33766 33767 r33765 r33766)) (OptReplay.join certDb 33767 33768 33770 r33767 (OptReplay.join certDb 33768 33769 33770 r33768 r33769))) (OptReplay.join certDb 33770 33773 33777 (OptReplay.join certDb 33770 33771 33773 r33770 (OptReplay.join certDb 33771 33772 33773 r33771 r33772)) (OptReplay.join certDb 33773 33775 33777 (OptReplay.join certDb 33773 33774 33775 r33773 r33774) (OptReplay.join certDb 33775 33776 33777 r33775 r33776))))))) (OptReplay.join certDb 33777 33827 33877 (OptReplay.join certDb 33777 33802 33827 (OptReplay.join certDb 33777 33789 33802 (OptReplay.join certDb 33777 33783 33789 (OptReplay.join certDb 33777 33780 33783 (OptReplay.join certDb 33777 33778 33780 r33777 (OptReplay.join certDb 33778 33779 33780 r33778 r33779)) (OptReplay.join certDb 33780 33781 33783 r33780 (OptReplay.join certDb 33781 33782 33783 r33781 r33782))) (OptReplay.join certDb 33783 33786 33789 (OptReplay.join certDb 33783 33784 33786 r33783 (OptReplay.join certDb 33784 33785 33786 r33784 r33785)) (OptReplay.join certDb 33786 33787 33789 r33786 (OptReplay.join certDb 33787 33788 33789 r33787 r33788)))) (OptReplay.join certDb 33789 33795 33802 (OptReplay.join certDb 33789 33792 33795 (OptReplay.join certDb 33789 33790 33792 r33789 (OptReplay.join certDb 33790 33791 33792 r33790 r33791)) (OptReplay.join certDb 33792 33793 33795 r33792 (OptReplay.join certDb 33793 33794 33795 r33793 r33794))) (OptReplay.join certDb 33795 33798 33802 (OptReplay.join certDb 33795 33796 33798 r33795 (OptReplay.join certDb 33796 33797 33798 r33796 r33797)) (OptReplay.join certDb 33798 33800 33802 (OptReplay.join certDb 33798 33799 33800 r33798 r33799) (OptReplay.join certDb 33800 33801 33802 r33800 r33801))))) (OptReplay.join certDb 33802 33814 33827 (OptReplay.join certDb 33802 33808 33814 (OptReplay.join certDb 33802 33805 33808 (OptReplay.join certDb 33802 33803 33805 r33802 (OptReplay.join certDb 33803 33804 33805 r33803 r33804)) (OptReplay.join certDb 33805 33806 33808 r33805 (OptReplay.join certDb 33806 33807 33808 r33806 r33807))) (OptReplay.join certDb 33808 33811 33814 (OptReplay.join certDb 33808 33809 33811 r33808 (OptReplay.join certDb 33809 33810 33811 r33809 r33810)) (OptReplay.join certDb 33811 33812 33814 r33811 (OptReplay.join certDb 33812 33813 33814 r33812 r33813)))) (OptReplay.join certDb 33814 33820 33827 (OptReplay.join certDb 33814 33817 33820 (OptReplay.join certDb 33814 33815 33817 r33814 (OptReplay.join certDb 33815 33816 33817 r33815 r33816)) (OptReplay.join certDb 33817 33818 33820 r33817 (OptReplay.join certDb 33818 33819 33820 r33818 r33819))) (OptReplay.join certDb 33820 33823 33827 (OptReplay.join certDb 33820 33821 33823 r33820 (OptReplay.join certDb 33821 33822 33823 r33821 r33822)) (OptReplay.join certDb 33823 33825 33827 (OptReplay.join certDb 33823 33824 33825 r33823 r33824) (OptReplay.join certDb 33825 33826 33827 r33825 r33826)))))) (OptReplay.join certDb 33827 33852 33877 (OptReplay.join certDb 33827 33839 33852 (OptReplay.join certDb 33827 33833 33839 (OptReplay.join certDb 33827 33830 33833 (OptReplay.join certDb 33827 33828 33830 r33827 (OptReplay.join certDb 33828 33829 33830 r33828 r33829)) (OptReplay.join certDb 33830 33831 33833 r33830 (OptReplay.join certDb 33831 33832 33833 r33831 r33832))) (OptReplay.join certDb 33833 33836 33839 (OptReplay.join certDb 33833 33834 33836 r33833 (OptReplay.join certDb 33834 33835 33836 r33834 r33835)) (OptReplay.join certDb 33836 33837 33839 r33836 (OptReplay.join certDb 33837 33838 33839 r33837 r33838)))) (OptReplay.join certDb 33839 33845 33852 (OptReplay.join certDb 33839 33842 33845 (OptReplay.join certDb 33839 33840 33842 r33839 (OptReplay.join certDb 33840 33841 33842 r33840 r33841)) (OptReplay.join certDb 33842 33843 33845 r33842 (OptReplay.join certDb 33843 33844 33845 r33843 r33844))) (OptReplay.join certDb 33845 33848 33852 (OptReplay.join certDb 33845 33846 33848 r33845 (OptReplay.join certDb 33846 33847 33848 r33846 r33847)) (OptReplay.join certDb 33848 33850 33852 (OptReplay.join certDb 33848 33849 33850 r33848 r33849) (OptReplay.join certDb 33850 33851 33852 r33850 r33851))))) (OptReplay.join certDb 33852 33864 33877 (OptReplay.join certDb 33852 33858 33864 (OptReplay.join certDb 33852 33855 33858 (OptReplay.join certDb 33852 33853 33855 r33852 (OptReplay.join certDb 33853 33854 33855 r33853 r33854)) (OptReplay.join certDb 33855 33856 33858 r33855 (OptReplay.join certDb 33856 33857 33858 r33856 r33857))) (OptReplay.join certDb 33858 33861 33864 (OptReplay.join certDb 33858 33859 33861 r33858 (OptReplay.join certDb 33859 33860 33861 r33859 r33860)) (OptReplay.join certDb 33861 33862 33864 r33861 (OptReplay.join certDb 33862 33863 33864 r33862 r33863)))) (OptReplay.join certDb 33864 33870 33877 (OptReplay.join certDb 33864 33867 33870 (OptReplay.join certDb 33864 33865 33867 r33864 (OptReplay.join certDb 33865 33866 33867 r33865 r33866)) (OptReplay.join certDb 33867 33868 33870 r33867 (OptReplay.join certDb 33868 33869 33870 r33868 r33869))) (OptReplay.join certDb 33870 33873 33877 (OptReplay.join certDb 33870 33871 33873 r33870 (OptReplay.join certDb 33871 33872 33873 r33871 r33872)) (OptReplay.join certDb 33873 33875 33877 (OptReplay.join certDb 33873 33874 33875 r33873 r33874) (OptReplay.join certDb 33875 33876 33877 r33875 r33876)))))))) (OptReplay.join certDb 33877 33977 34077 (OptReplay.join certDb 33877 33927 33977 (OptReplay.join certDb 33877 33902 33927 (OptReplay.join certDb 33877 33889 33902 (OptReplay.join certDb 33877 33883 33889 (OptReplay.join certDb 33877 33880 33883 (OptReplay.join certDb 33877 33878 33880 r33877 (OptReplay.join certDb 33878 33879 33880 r33878 r33879)) (OptReplay.join certDb 33880 33881 33883 r33880 (OptReplay.join certDb 33881 33882 33883 r33881 r33882))) (OptReplay.join certDb 33883 33886 33889 (OptReplay.join certDb 33883 33884 33886 r33883 (OptReplay.join certDb 33884 33885 33886 r33884 r33885)) (OptReplay.join certDb 33886 33887 33889 r33886 (OptReplay.join certDb 33887 33888 33889 r33887 r33888)))) (OptReplay.join certDb 33889 33895 33902 (OptReplay.join certDb 33889 33892 33895 (OptReplay.join certDb 33889 33890 33892 r33889 (OptReplay.join certDb 33890 33891 33892 r33890 r33891)) (OptReplay.join certDb 33892 33893 33895 r33892 (OptReplay.join certDb 33893 33894 33895 r33893 r33894))) (OptReplay.join certDb 33895 33898 33902 (OptReplay.join certDb 33895 33896 33898 r33895 (OptReplay.join certDb 33896 33897 33898 r33896 r33897)) (OptReplay.join certDb 33898 33900 33902 (OptReplay.join certDb 33898 33899 33900 r33898 r33899) (OptReplay.join certDb 33900 33901 33902 r33900 r33901))))) (OptReplay.join certDb 33902 33914 33927 (OptReplay.join certDb 33902 33908 33914 (OptReplay.join certDb 33902 33905 33908 (OptReplay.join certDb 33902 33903 33905 r33902 (OptReplay.join certDb 33903 33904 33905 r33903 r33904)) (OptReplay.join certDb 33905 33906 33908 r33905 (OptReplay.join certDb 33906 33907 33908 r33906 r33907))) (OptReplay.join certDb 33908 33911 33914 (OptReplay.join certDb 33908 33909 33911 r33908 (OptReplay.join certDb 33909 33910 33911 r33909 r33910)) (OptReplay.join certDb 33911 33912 33914 r33911 (OptReplay.join certDb 33912 33913 33914 r33912 r33913)))) (OptReplay.join certDb 33914 33920 33927 (OptReplay.join certDb 33914 33917 33920 (OptReplay.join certDb 33914 33915 33917 r33914 (OptReplay.join certDb 33915 33916 33917 r33915 r33916)) (OptReplay.join certDb 33917 33918 33920 r33917 (OptReplay.join certDb 33918 33919 33920 r33918 r33919))) (OptReplay.join certDb 33920 33923 33927 (OptReplay.join certDb 33920 33921 33923 r33920 (OptReplay.join certDb 33921 33922 33923 r33921 r33922)) (OptReplay.join certDb 33923 33925 33927 (OptReplay.join certDb 33923 33924 33925 r33923 r33924) (OptReplay.join certDb 33925 33926 33927 r33925 r33926)))))) (OptReplay.join certDb 33927 33952 33977 (OptReplay.join certDb 33927 33939 33952 (OptReplay.join certDb 33927 33933 33939 (OptReplay.join certDb 33927 33930 33933 (OptReplay.join certDb 33927 33928 33930 r33927 (OptReplay.join certDb 33928 33929 33930 r33928 r33929)) (OptReplay.join certDb 33930 33931 33933 r33930 (OptReplay.join certDb 33931 33932 33933 r33931 r33932))) (OptReplay.join certDb 33933 33936 33939 (OptReplay.join certDb 33933 33934 33936 r33933 (OptReplay.join certDb 33934 33935 33936 r33934 r33935)) (OptReplay.join certDb 33936 33937 33939 r33936 (OptReplay.join certDb 33937 33938 33939 r33937 r33938)))) (OptReplay.join certDb 33939 33945 33952 (OptReplay.join certDb 33939 33942 33945 (OptReplay.join certDb 33939 33940 33942 r33939 (OptReplay.join certDb 33940 33941 33942 r33940 r33941)) (OptReplay.join certDb 33942 33943 33945 r33942 (OptReplay.join certDb 33943 33944 33945 r33943 r33944))) (OptReplay.join certDb 33945 33948 33952 (OptReplay.join certDb 33945 33946 33948 r33945 (OptReplay.join certDb 33946 33947 33948 r33946 r33947)) (OptReplay.join certDb 33948 33950 33952 (OptReplay.join certDb 33948 33949 33950 r33948 r33949) (OptReplay.join certDb 33950 33951 33952 r33950 r33951))))) (OptReplay.join certDb 33952 33964 33977 (OptReplay.join certDb 33952 33958 33964 (OptReplay.join certDb 33952 33955 33958 (OptReplay.join certDb 33952 33953 33955 r33952 (OptReplay.join certDb 33953 33954 33955 r33953 r33954)) (OptReplay.join certDb 33955 33956 33958 r33955 (OptReplay.join certDb 33956 33957 33958 r33956 r33957))) (OptReplay.join certDb 33958 33961 33964 (OptReplay.join certDb 33958 33959 33961 r33958 (OptReplay.join certDb 33959 33960 33961 r33959 r33960)) (OptReplay.join certDb 33961 33962 33964 r33961 (OptReplay.join certDb 33962 33963 33964 r33962 r33963)))) (OptReplay.join certDb 33964 33970 33977 (OptReplay.join certDb 33964 33967 33970 (OptReplay.join certDb 33964 33965 33967 r33964 (OptReplay.join certDb 33965 33966 33967 r33965 r33966)) (OptReplay.join certDb 33967 33968 33970 r33967 (OptReplay.join certDb 33968 33969 33970 r33968 r33969))) (OptReplay.join certDb 33970 33973 33977 (OptReplay.join certDb 33970 33971 33973 r33970 (OptReplay.join certDb 33971 33972 33973 r33971 r33972)) (OptReplay.join certDb 33973 33975 33977 (OptReplay.join certDb 33973 33974 33975 r33973 r33974) (OptReplay.join certDb 33975 33976 33977 r33975 r33976))))))) (OptReplay.join certDb 33977 34027 34077 (OptReplay.join certDb 33977 34002 34027 (OptReplay.join certDb 33977 33989 34002 (OptReplay.join certDb 33977 33983 33989 (OptReplay.join certDb 33977 33980 33983 (OptReplay.join certDb 33977 33978 33980 r33977 (OptReplay.join certDb 33978 33979 33980 r33978 r33979)) (OptReplay.join certDb 33980 33981 33983 r33980 (OptReplay.join certDb 33981 33982 33983 r33981 r33982))) (OptReplay.join certDb 33983 33986 33989 (OptReplay.join certDb 33983 33984 33986 r33983 (OptReplay.join certDb 33984 33985 33986 r33984 r33985)) (OptReplay.join certDb 33986 33987 33989 r33986 (OptReplay.join certDb 33987 33988 33989 r33987 r33988)))) (OptReplay.join certDb 33989 33995 34002 (OptReplay.join certDb 33989 33992 33995 (OptReplay.join certDb 33989 33990 33992 r33989 (OptReplay.join certDb 33990 33991 33992 r33990 r33991)) (OptReplay.join certDb 33992 33993 33995 r33992 (OptReplay.join certDb 33993 33994 33995 r33993 r33994))) (OptReplay.join certDb 33995 33998 34002 (OptReplay.join certDb 33995 33996 33998 r33995 (OptReplay.join certDb 33996 33997 33998 r33996 r33997)) (OptReplay.join certDb 33998 34000 34002 (OptReplay.join certDb 33998 33999 34000 r33998 r33999) (OptReplay.join certDb 34000 34001 34002 r34000 r34001))))) (OptReplay.join certDb 34002 34014 34027 (OptReplay.join certDb 34002 34008 34014 (OptReplay.join certDb 34002 34005 34008 (OptReplay.join certDb 34002 34003 34005 r34002 (OptReplay.join certDb 34003 34004 34005 r34003 r34004)) (OptReplay.join certDb 34005 34006 34008 r34005 (OptReplay.join certDb 34006 34007 34008 r34006 r34007))) (OptReplay.join certDb 34008 34011 34014 (OptReplay.join certDb 34008 34009 34011 r34008 (OptReplay.join certDb 34009 34010 34011 r34009 r34010)) (OptReplay.join certDb 34011 34012 34014 r34011 (OptReplay.join certDb 34012 34013 34014 r34012 r34013)))) (OptReplay.join certDb 34014 34020 34027 (OptReplay.join certDb 34014 34017 34020 (OptReplay.join certDb 34014 34015 34017 r34014 (OptReplay.join certDb 34015 34016 34017 r34015 r34016)) (OptReplay.join certDb 34017 34018 34020 r34017 (OptReplay.join certDb 34018 34019 34020 r34018 r34019))) (OptReplay.join certDb 34020 34023 34027 (OptReplay.join certDb 34020 34021 34023 r34020 (OptReplay.join certDb 34021 34022 34023 r34021 r34022)) (OptReplay.join certDb 34023 34025 34027 (OptReplay.join certDb 34023 34024 34025 r34023 r34024) (OptReplay.join certDb 34025 34026 34027 r34025 r34026)))))) (OptReplay.join certDb 34027 34052 34077 (OptReplay.join certDb 34027 34039 34052 (OptReplay.join certDb 34027 34033 34039 (OptReplay.join certDb 34027 34030 34033 (OptReplay.join certDb 34027 34028 34030 r34027 (OptReplay.join certDb 34028 34029 34030 r34028 r34029)) (OptReplay.join certDb 34030 34031 34033 r34030 (OptReplay.join certDb 34031 34032 34033 r34031 r34032))) (OptReplay.join certDb 34033 34036 34039 (OptReplay.join certDb 34033 34034 34036 r34033 (OptReplay.join certDb 34034 34035 34036 r34034 r34035)) (OptReplay.join certDb 34036 34037 34039 r34036 (OptReplay.join certDb 34037 34038 34039 r34037 r34038)))) (OptReplay.join certDb 34039 34045 34052 (OptReplay.join certDb 34039 34042 34045 (OptReplay.join certDb 34039 34040 34042 r34039 (OptReplay.join certDb 34040 34041 34042 r34040 r34041)) (OptReplay.join certDb 34042 34043 34045 r34042 (OptReplay.join certDb 34043 34044 34045 r34043 r34044))) (OptReplay.join certDb 34045 34048 34052 (OptReplay.join certDb 34045 34046 34048 r34045 (OptReplay.join certDb 34046 34047 34048 r34046 r34047)) (OptReplay.join certDb 34048 34050 34052 (OptReplay.join certDb 34048 34049 34050 r34048 r34049) (OptReplay.join certDb 34050 34051 34052 r34050 r34051))))) (OptReplay.join certDb 34052 34064 34077 (OptReplay.join certDb 34052 34058 34064 (OptReplay.join certDb 34052 34055 34058 (OptReplay.join certDb 34052 34053 34055 r34052 (OptReplay.join certDb 34053 34054 34055 r34053 r34054)) (OptReplay.join certDb 34055 34056 34058 r34055 (OptReplay.join certDb 34056 34057 34058 r34056 r34057))) (OptReplay.join certDb 34058 34061 34064 (OptReplay.join certDb 34058 34059 34061 r34058 (OptReplay.join certDb 34059 34060 34061 r34059 r34060)) (OptReplay.join certDb 34061 34062 34064 r34061 (OptReplay.join certDb 34062 34063 34064 r34062 r34063)))) (OptReplay.join certDb 34064 34070 34077 (OptReplay.join certDb 34064 34067 34070 (OptReplay.join certDb 34064 34065 34067 r34064 (OptReplay.join certDb 34065 34066 34067 r34065 r34066)) (OptReplay.join certDb 34067 34068 34070 r34067 (OptReplay.join certDb 34068 34069 34070 r34068 r34069))) (OptReplay.join certDb 34070 34073 34077 (OptReplay.join certDb 34070 34071 34073 r34070 (OptReplay.join certDb 34071 34072 34073 r34071 r34072)) (OptReplay.join certDb 34073 34075 34077 (OptReplay.join certDb 34073 34074 34075 r34073 r34074) (OptReplay.join certDb 34075 34076 34077 r34075 r34076))))))))) (OptReplay.join certDb 34077 34277 34477 (OptReplay.join certDb 34077 34177 34277 (OptReplay.join certDb 34077 34127 34177 (OptReplay.join certDb 34077 34102 34127 (OptReplay.join certDb 34077 34089 34102 (OptReplay.join certDb 34077 34083 34089 (OptReplay.join certDb 34077 34080 34083 (OptReplay.join certDb 34077 34078 34080 r34077 (OptReplay.join certDb 34078 34079 34080 r34078 r34079)) (OptReplay.join certDb 34080 34081 34083 r34080 (OptReplay.join certDb 34081 34082 34083 r34081 r34082))) (OptReplay.join certDb 34083 34086 34089 (OptReplay.join certDb 34083 34084 34086 r34083 (OptReplay.join certDb 34084 34085 34086 r34084 r34085)) (OptReplay.join certDb 34086 34087 34089 r34086 (OptReplay.join certDb 34087 34088 34089 r34087 r34088)))) (OptReplay.join certDb 34089 34095 34102 (OptReplay.join certDb 34089 34092 34095 (OptReplay.join certDb 34089 34090 34092 r34089 (OptReplay.join certDb 34090 34091 34092 r34090 r34091)) (OptReplay.join certDb 34092 34093 34095 r34092 (OptReplay.join certDb 34093 34094 34095 r34093 r34094))) (OptReplay.join certDb 34095 34098 34102 (OptReplay.join certDb 34095 34096 34098 r34095 (OptReplay.join certDb 34096 34097 34098 r34096 r34097)) (OptReplay.join certDb 34098 34100 34102 (OptReplay.join certDb 34098 34099 34100 r34098 r34099) (OptReplay.join certDb 34100 34101 34102 r34100 r34101))))) (OptReplay.join certDb 34102 34114 34127 (OptReplay.join certDb 34102 34108 34114 (OptReplay.join certDb 34102 34105 34108 (OptReplay.join certDb 34102 34103 34105 r34102 (OptReplay.join certDb 34103 34104 34105 r34103 r34104)) (OptReplay.join certDb 34105 34106 34108 r34105 (OptReplay.join certDb 34106 34107 34108 r34106 r34107))) (OptReplay.join certDb 34108 34111 34114 (OptReplay.join certDb 34108 34109 34111 r34108 (OptReplay.join certDb 34109 34110 34111 r34109 r34110)) (OptReplay.join certDb 34111 34112 34114 r34111 (OptReplay.join certDb 34112 34113 34114 r34112 r34113)))) (OptReplay.join certDb 34114 34120 34127 (OptReplay.join certDb 34114 34117 34120 (OptReplay.join certDb 34114 34115 34117 r34114 (OptReplay.join certDb 34115 34116 34117 r34115 r34116)) (OptReplay.join certDb 34117 34118 34120 r34117 (OptReplay.join certDb 34118 34119 34120 r34118 r34119))) (OptReplay.join certDb 34120 34123 34127 (OptReplay.join certDb 34120 34121 34123 r34120 (OptReplay.join certDb 34121 34122 34123 r34121 r34122)) (OptReplay.join certDb 34123 34125 34127 (OptReplay.join certDb 34123 34124 34125 r34123 r34124) (OptReplay.join certDb 34125 34126 34127 r34125 r34126)))))) (OptReplay.join certDb 34127 34152 34177 (OptReplay.join certDb 34127 34139 34152 (OptReplay.join certDb 34127 34133 34139 (OptReplay.join certDb 34127 34130 34133 (OptReplay.join certDb 34127 34128 34130 r34127 (OptReplay.join certDb 34128 34129 34130 r34128 r34129)) (OptReplay.join certDb 34130 34131 34133 r34130 (OptReplay.join certDb 34131 34132 34133 r34131 r34132))) (OptReplay.join certDb 34133 34136 34139 (OptReplay.join certDb 34133 34134 34136 r34133 (OptReplay.join certDb 34134 34135 34136 r34134 r34135)) (OptReplay.join certDb 34136 34137 34139 r34136 (OptReplay.join certDb 34137 34138 34139 r34137 r34138)))) (OptReplay.join certDb 34139 34145 34152 (OptReplay.join certDb 34139 34142 34145 (OptReplay.join certDb 34139 34140 34142 r34139 (OptReplay.join certDb 34140 34141 34142 r34140 r34141)) (OptReplay.join certDb 34142 34143 34145 r34142 (OptReplay.join certDb 34143 34144 34145 r34143 r34144))) (OptReplay.join certDb 34145 34148 34152 (OptReplay.join certDb 34145 34146 34148 r34145 (OptReplay.join certDb 34146 34147 34148 r34146 r34147)) (OptReplay.join certDb 34148 34150 34152 (OptReplay.join certDb 34148 34149 34150 r34148 r34149) (OptReplay.join certDb 34150 34151 34152 r34150 r34151))))) (OptReplay.join certDb 34152 34164 34177 (OptReplay.join certDb 34152 34158 34164 (OptReplay.join certDb 34152 34155 34158 (OptReplay.join certDb 34152 34153 34155 r34152 (OptReplay.join certDb 34153 34154 34155 r34153 r34154)) (OptReplay.join certDb 34155 34156 34158 r34155 (OptReplay.join certDb 34156 34157 34158 r34156 r34157))) (OptReplay.join certDb 34158 34161 34164 (OptReplay.join certDb 34158 34159 34161 r34158 (OptReplay.join certDb 34159 34160 34161 r34159 r34160)) (OptReplay.join certDb 34161 34162 34164 r34161 (OptReplay.join certDb 34162 34163 34164 r34162 r34163)))) (OptReplay.join certDb 34164 34170 34177 (OptReplay.join certDb 34164 34167 34170 (OptReplay.join certDb 34164 34165 34167 r34164 (OptReplay.join certDb 34165 34166 34167 r34165 r34166)) (OptReplay.join certDb 34167 34168 34170 r34167 (OptReplay.join certDb 34168 34169 34170 r34168 r34169))) (OptReplay.join certDb 34170 34173 34177 (OptReplay.join certDb 34170 34171 34173 r34170 (OptReplay.join certDb 34171 34172 34173 r34171 r34172)) (OptReplay.join certDb 34173 34175 34177 (OptReplay.join certDb 34173 34174 34175 r34173 r34174) (OptReplay.join certDb 34175 34176 34177 r34175 r34176))))))) (OptReplay.join certDb 34177 34227 34277 (OptReplay.join certDb 34177 34202 34227 (OptReplay.join certDb 34177 34189 34202 (OptReplay.join certDb 34177 34183 34189 (OptReplay.join certDb 34177 34180 34183 (OptReplay.join certDb 34177 34178 34180 r34177 (OptReplay.join certDb 34178 34179 34180 r34178 r34179)) (OptReplay.join certDb 34180 34181 34183 r34180 (OptReplay.join certDb 34181 34182 34183 r34181 r34182))) (OptReplay.join certDb 34183 34186 34189 (OptReplay.join certDb 34183 34184 34186 r34183 (OptReplay.join certDb 34184 34185 34186 r34184 r34185)) (OptReplay.join certDb 34186 34187 34189 r34186 (OptReplay.join certDb 34187 34188 34189 r34187 r34188)))) (OptReplay.join certDb 34189 34195 34202 (OptReplay.join certDb 34189 34192 34195 (OptReplay.join certDb 34189 34190 34192 r34189 (OptReplay.join certDb 34190 34191 34192 r34190 r34191)) (OptReplay.join certDb 34192 34193 34195 r34192 (OptReplay.join certDb 34193 34194 34195 r34193 r34194))) (OptReplay.join certDb 34195 34198 34202 (OptReplay.join certDb 34195 34196 34198 r34195 (OptReplay.join certDb 34196 34197 34198 r34196 r34197)) (OptReplay.join certDb 34198 34200 34202 (OptReplay.join certDb 34198 34199 34200 r34198 r34199) (OptReplay.join certDb 34200 34201 34202 r34200 r34201))))) (OptReplay.join certDb 34202 34214 34227 (OptReplay.join certDb 34202 34208 34214 (OptReplay.join certDb 34202 34205 34208 (OptReplay.join certDb 34202 34203 34205 r34202 (OptReplay.join certDb 34203 34204 34205 r34203 r34204)) (OptReplay.join certDb 34205 34206 34208 r34205 (OptReplay.join certDb 34206 34207 34208 r34206 r34207))) (OptReplay.join certDb 34208 34211 34214 (OptReplay.join certDb 34208 34209 34211 r34208 (OptReplay.join certDb 34209 34210 34211 r34209 r34210)) (OptReplay.join certDb 34211 34212 34214 r34211 (OptReplay.join certDb 34212 34213 34214 r34212 r34213)))) (OptReplay.join certDb 34214 34220 34227 (OptReplay.join certDb 34214 34217 34220 (OptReplay.join certDb 34214 34215 34217 r34214 (OptReplay.join certDb 34215 34216 34217 r34215 r34216)) (OptReplay.join certDb 34217 34218 34220 r34217 (OptReplay.join certDb 34218 34219 34220 r34218 r34219))) (OptReplay.join certDb 34220 34223 34227 (OptReplay.join certDb 34220 34221 34223 r34220 (OptReplay.join certDb 34221 34222 34223 r34221 r34222)) (OptReplay.join certDb 34223 34225 34227 (OptReplay.join certDb 34223 34224 34225 r34223 r34224) (OptReplay.join certDb 34225 34226 34227 r34225 r34226)))))) (OptReplay.join certDb 34227 34252 34277 (OptReplay.join certDb 34227 34239 34252 (OptReplay.join certDb 34227 34233 34239 (OptReplay.join certDb 34227 34230 34233 (OptReplay.join certDb 34227 34228 34230 r34227 (OptReplay.join certDb 34228 34229 34230 r34228 r34229)) (OptReplay.join certDb 34230 34231 34233 r34230 (OptReplay.join certDb 34231 34232 34233 r34231 r34232))) (OptReplay.join certDb 34233 34236 34239 (OptReplay.join certDb 34233 34234 34236 r34233 (OptReplay.join certDb 34234 34235 34236 r34234 r34235)) (OptReplay.join certDb 34236 34237 34239 r34236 (OptReplay.join certDb 34237 34238 34239 r34237 r34238)))) (OptReplay.join certDb 34239 34245 34252 (OptReplay.join certDb 34239 34242 34245 (OptReplay.join certDb 34239 34240 34242 r34239 (OptReplay.join certDb 34240 34241 34242 r34240 r34241)) (OptReplay.join certDb 34242 34243 34245 r34242 (OptReplay.join certDb 34243 34244 34245 r34243 r34244))) (OptReplay.join certDb 34245 34248 34252 (OptReplay.join certDb 34245 34246 34248 r34245 (OptReplay.join certDb 34246 34247 34248 r34246 r34247)) (OptReplay.join certDb 34248 34250 34252 (OptReplay.join certDb 34248 34249 34250 r34248 r34249) (OptReplay.join certDb 34250 34251 34252 r34250 r34251))))) (OptReplay.join certDb 34252 34264 34277 (OptReplay.join certDb 34252 34258 34264 (OptReplay.join certDb 34252 34255 34258 (OptReplay.join certDb 34252 34253 34255 r34252 (OptReplay.join certDb 34253 34254 34255 r34253 r34254)) (OptReplay.join certDb 34255 34256 34258 r34255 (OptReplay.join certDb 34256 34257 34258 r34256 r34257))) (OptReplay.join certDb 34258 34261 34264 (OptReplay.join certDb 34258 34259 34261 r34258 (OptReplay.join certDb 34259 34260 34261 r34259 r34260)) (OptReplay.join certDb 34261 34262 34264 r34261 (OptReplay.join certDb 34262 34263 34264 r34262 r34263)))) (OptReplay.join certDb 34264 34270 34277 (OptReplay.join certDb 34264 34267 34270 (OptReplay.join certDb 34264 34265 34267 r34264 (OptReplay.join certDb 34265 34266 34267 r34265 r34266)) (OptReplay.join certDb 34267 34268 34270 r34267 (OptReplay.join certDb 34268 34269 34270 r34268 r34269))) (OptReplay.join certDb 34270 34273 34277 (OptReplay.join certDb 34270 34271 34273 r34270 (OptReplay.join certDb 34271 34272 34273 r34271 r34272)) (OptReplay.join certDb 34273 34275 34277 (OptReplay.join certDb 34273 34274 34275 r34273 r34274) (OptReplay.join certDb 34275 34276 34277 r34275 r34276)))))))) (OptReplay.join certDb 34277 34377 34477 (OptReplay.join certDb 34277 34327 34377 (OptReplay.join certDb 34277 34302 34327 (OptReplay.join certDb 34277 34289 34302 (OptReplay.join certDb 34277 34283 34289 (OptReplay.join certDb 34277 34280 34283 (OptReplay.join certDb 34277 34278 34280 r34277 (OptReplay.join certDb 34278 34279 34280 r34278 r34279)) (OptReplay.join certDb 34280 34281 34283 r34280 (OptReplay.join certDb 34281 34282 34283 r34281 r34282))) (OptReplay.join certDb 34283 34286 34289 (OptReplay.join certDb 34283 34284 34286 r34283 (OptReplay.join certDb 34284 34285 34286 r34284 r34285)) (OptReplay.join certDb 34286 34287 34289 r34286 (OptReplay.join certDb 34287 34288 34289 r34287 r34288)))) (OptReplay.join certDb 34289 34295 34302 (OptReplay.join certDb 34289 34292 34295 (OptReplay.join certDb 34289 34290 34292 r34289 (OptReplay.join certDb 34290 34291 34292 r34290 r34291)) (OptReplay.join certDb 34292 34293 34295 r34292 (OptReplay.join certDb 34293 34294 34295 r34293 r34294))) (OptReplay.join certDb 34295 34298 34302 (OptReplay.join certDb 34295 34296 34298 r34295 (OptReplay.join certDb 34296 34297 34298 r34296 r34297)) (OptReplay.join certDb 34298 34300 34302 (OptReplay.join certDb 34298 34299 34300 r34298 r34299) (OptReplay.join certDb 34300 34301 34302 r34300 r34301))))) (OptReplay.join certDb 34302 34314 34327 (OptReplay.join certDb 34302 34308 34314 (OptReplay.join certDb 34302 34305 34308 (OptReplay.join certDb 34302 34303 34305 r34302 (OptReplay.join certDb 34303 34304 34305 r34303 r34304)) (OptReplay.join certDb 34305 34306 34308 r34305 (OptReplay.join certDb 34306 34307 34308 r34306 r34307))) (OptReplay.join certDb 34308 34311 34314 (OptReplay.join certDb 34308 34309 34311 r34308 (OptReplay.join certDb 34309 34310 34311 r34309 r34310)) (OptReplay.join certDb 34311 34312 34314 r34311 (OptReplay.join certDb 34312 34313 34314 r34312 r34313)))) (OptReplay.join certDb 34314 34320 34327 (OptReplay.join certDb 34314 34317 34320 (OptReplay.join certDb 34314 34315 34317 r34314 (OptReplay.join certDb 34315 34316 34317 r34315 r34316)) (OptReplay.join certDb 34317 34318 34320 r34317 (OptReplay.join certDb 34318 34319 34320 r34318 r34319))) (OptReplay.join certDb 34320 34323 34327 (OptReplay.join certDb 34320 34321 34323 r34320 (OptReplay.join certDb 34321 34322 34323 r34321 r34322)) (OptReplay.join certDb 34323 34325 34327 (OptReplay.join certDb 34323 34324 34325 r34323 r34324) (OptReplay.join certDb 34325 34326 34327 r34325 r34326)))))) (OptReplay.join certDb 34327 34352 34377 (OptReplay.join certDb 34327 34339 34352 (OptReplay.join certDb 34327 34333 34339 (OptReplay.join certDb 34327 34330 34333 (OptReplay.join certDb 34327 34328 34330 r34327 (OptReplay.join certDb 34328 34329 34330 r34328 r34329)) (OptReplay.join certDb 34330 34331 34333 r34330 (OptReplay.join certDb 34331 34332 34333 r34331 r34332))) (OptReplay.join certDb 34333 34336 34339 (OptReplay.join certDb 34333 34334 34336 r34333 (OptReplay.join certDb 34334 34335 34336 r34334 r34335)) (OptReplay.join certDb 34336 34337 34339 r34336 (OptReplay.join certDb 34337 34338 34339 r34337 r34338)))) (OptReplay.join certDb 34339 34345 34352 (OptReplay.join certDb 34339 34342 34345 (OptReplay.join certDb 34339 34340 34342 r34339 (OptReplay.join certDb 34340 34341 34342 r34340 r34341)) (OptReplay.join certDb 34342 34343 34345 r34342 (OptReplay.join certDb 34343 34344 34345 r34343 r34344))) (OptReplay.join certDb 34345 34348 34352 (OptReplay.join certDb 34345 34346 34348 r34345 (OptReplay.join certDb 34346 34347 34348 r34346 r34347)) (OptReplay.join certDb 34348 34350 34352 (OptReplay.join certDb 34348 34349 34350 r34348 r34349) (OptReplay.join certDb 34350 34351 34352 r34350 r34351))))) (OptReplay.join certDb 34352 34364 34377 (OptReplay.join certDb 34352 34358 34364 (OptReplay.join certDb 34352 34355 34358 (OptReplay.join certDb 34352 34353 34355 r34352 (OptReplay.join certDb 34353 34354 34355 r34353 r34354)) (OptReplay.join certDb 34355 34356 34358 r34355 (OptReplay.join certDb 34356 34357 34358 r34356 r34357))) (OptReplay.join certDb 34358 34361 34364 (OptReplay.join certDb 34358 34359 34361 r34358 (OptReplay.join certDb 34359 34360 34361 r34359 r34360)) (OptReplay.join certDb 34361 34362 34364 r34361 (OptReplay.join certDb 34362 34363 34364 r34362 r34363)))) (OptReplay.join certDb 34364 34370 34377 (OptReplay.join certDb 34364 34367 34370 (OptReplay.join certDb 34364 34365 34367 r34364 (OptReplay.join certDb 34365 34366 34367 r34365 r34366)) (OptReplay.join certDb 34367 34368 34370 r34367 (OptReplay.join certDb 34368 34369 34370 r34368 r34369))) (OptReplay.join certDb 34370 34373 34377 (OptReplay.join certDb 34370 34371 34373 r34370 (OptReplay.join certDb 34371 34372 34373 r34371 r34372)) (OptReplay.join certDb 34373 34375 34377 (OptReplay.join certDb 34373 34374 34375 r34373 r34374) (OptReplay.join certDb 34375 34376 34377 r34375 r34376))))))) (OptReplay.join certDb 34377 34427 34477 (OptReplay.join certDb 34377 34402 34427 (OptReplay.join certDb 34377 34389 34402 (OptReplay.join certDb 34377 34383 34389 (OptReplay.join certDb 34377 34380 34383 (OptReplay.join certDb 34377 34378 34380 r34377 (OptReplay.join certDb 34378 34379 34380 r34378 r34379)) (OptReplay.join certDb 34380 34381 34383 r34380 (OptReplay.join certDb 34381 34382 34383 r34381 r34382))) (OptReplay.join certDb 34383 34386 34389 (OptReplay.join certDb 34383 34384 34386 r34383 (OptReplay.join certDb 34384 34385 34386 r34384 r34385)) (OptReplay.join certDb 34386 34387 34389 r34386 (OptReplay.join certDb 34387 34388 34389 r34387 r34388)))) (OptReplay.join certDb 34389 34395 34402 (OptReplay.join certDb 34389 34392 34395 (OptReplay.join certDb 34389 34390 34392 r34389 (OptReplay.join certDb 34390 34391 34392 r34390 r34391)) (OptReplay.join certDb 34392 34393 34395 r34392 (OptReplay.join certDb 34393 34394 34395 r34393 r34394))) (OptReplay.join certDb 34395 34398 34402 (OptReplay.join certDb 34395 34396 34398 r34395 (OptReplay.join certDb 34396 34397 34398 r34396 r34397)) (OptReplay.join certDb 34398 34400 34402 (OptReplay.join certDb 34398 34399 34400 r34398 r34399) (OptReplay.join certDb 34400 34401 34402 r34400 r34401))))) (OptReplay.join certDb 34402 34414 34427 (OptReplay.join certDb 34402 34408 34414 (OptReplay.join certDb 34402 34405 34408 (OptReplay.join certDb 34402 34403 34405 r34402 (OptReplay.join certDb 34403 34404 34405 r34403 r34404)) (OptReplay.join certDb 34405 34406 34408 r34405 (OptReplay.join certDb 34406 34407 34408 r34406 r34407))) (OptReplay.join certDb 34408 34411 34414 (OptReplay.join certDb 34408 34409 34411 r34408 (OptReplay.join certDb 34409 34410 34411 r34409 r34410)) (OptReplay.join certDb 34411 34412 34414 r34411 (OptReplay.join certDb 34412 34413 34414 r34412 r34413)))) (OptReplay.join certDb 34414 34420 34427 (OptReplay.join certDb 34414 34417 34420 (OptReplay.join certDb 34414 34415 34417 r34414 (OptReplay.join certDb 34415 34416 34417 r34415 r34416)) (OptReplay.join certDb 34417 34418 34420 r34417 (OptReplay.join certDb 34418 34419 34420 r34418 r34419))) (OptReplay.join certDb 34420 34423 34427 (OptReplay.join certDb 34420 34421 34423 r34420 (OptReplay.join certDb 34421 34422 34423 r34421 r34422)) (OptReplay.join certDb 34423 34425 34427 (OptReplay.join certDb 34423 34424 34425 r34423 r34424) (OptReplay.join certDb 34425 34426 34427 r34425 r34426)))))) (OptReplay.join certDb 34427 34452 34477 (OptReplay.join certDb 34427 34439 34452 (OptReplay.join certDb 34427 34433 34439 (OptReplay.join certDb 34427 34430 34433 (OptReplay.join certDb 34427 34428 34430 r34427 (OptReplay.join certDb 34428 34429 34430 r34428 r34429)) (OptReplay.join certDb 34430 34431 34433 r34430 (OptReplay.join certDb 34431 34432 34433 r34431 r34432))) (OptReplay.join certDb 34433 34436 34439 (OptReplay.join certDb 34433 34434 34436 r34433 (OptReplay.join certDb 34434 34435 34436 r34434 r34435)) (OptReplay.join certDb 34436 34437 34439 r34436 (OptReplay.join certDb 34437 34438 34439 r34437 r34438)))) (OptReplay.join certDb 34439 34445 34452 (OptReplay.join certDb 34439 34442 34445 (OptReplay.join certDb 34439 34440 34442 r34439 (OptReplay.join certDb 34440 34441 34442 r34440 r34441)) (OptReplay.join certDb 34442 34443 34445 r34442 (OptReplay.join certDb 34443 34444 34445 r34443 r34444))) (OptReplay.join certDb 34445 34448 34452 (OptReplay.join certDb 34445 34446 34448 r34445 (OptReplay.join certDb 34446 34447 34448 r34446 r34447)) (OptReplay.join certDb 34448 34450 34452 (OptReplay.join certDb 34448 34449 34450 r34448 r34449) (OptReplay.join certDb 34450 34451 34452 r34450 r34451))))) (OptReplay.join certDb 34452 34464 34477 (OptReplay.join certDb 34452 34458 34464 (OptReplay.join certDb 34452 34455 34458 (OptReplay.join certDb 34452 34453 34455 r34452 (OptReplay.join certDb 34453 34454 34455 r34453 r34454)) (OptReplay.join certDb 34455 34456 34458 r34455 (OptReplay.join certDb 34456 34457 34458 r34456 r34457))) (OptReplay.join certDb 34458 34461 34464 (OptReplay.join certDb 34458 34459 34461 r34458 (OptReplay.join certDb 34459 34460 34461 r34459 r34460)) (OptReplay.join certDb 34461 34462 34464 r34461 (OptReplay.join certDb 34462 34463 34464 r34462 r34463)))) (OptReplay.join certDb 34464 34470 34477 (OptReplay.join certDb 34464 34467 34470 (OptReplay.join certDb 34464 34465 34467 r34464 (OptReplay.join certDb 34465 34466 34467 r34465 r34466)) (OptReplay.join certDb 34467 34468 34470 r34467 (OptReplay.join certDb 34468 34469 34470 r34468 r34469))) (OptReplay.join certDb 34470 34473 34477 (OptReplay.join certDb 34470 34471 34473 r34470 (OptReplay.join certDb 34471 34472 34473 r34471 r34472)) (OptReplay.join certDb 34473 34475 34477 (OptReplay.join certDb 34473 34474 34475 r34473 r34474) (OptReplay.join certDb 34475 34476 34477 r34475 r34476)))))))))) (OptReplay.join certDb 34477 34877 35277 (OptReplay.join certDb 34477 34677 34877 (OptReplay.join certDb 34477 34577 34677 (OptReplay.join certDb 34477 34527 34577 (OptReplay.join certDb 34477 34502 34527 (OptReplay.join certDb 34477 34489 34502 (OptReplay.join certDb 34477 34483 34489 (OptReplay.join certDb 34477 34480 34483 (OptReplay.join certDb 34477 34478 34480 r34477 (OptReplay.join certDb 34478 34479 34480 r34478 r34479)) (OptReplay.join certDb 34480 34481 34483 r34480 (OptReplay.join certDb 34481 34482 34483 r34481 r34482))) (OptReplay.join certDb 34483 34486 34489 (OptReplay.join certDb 34483 34484 34486 r34483 (OptReplay.join certDb 34484 34485 34486 r34484 r34485)) (OptReplay.join certDb 34486 34487 34489 r34486 (OptReplay.join certDb 34487 34488 34489 r34487 r34488)))) (OptReplay.join certDb 34489 34495 34502 (OptReplay.join certDb 34489 34492 34495 (OptReplay.join certDb 34489 34490 34492 r34489 (OptReplay.join certDb 34490 34491 34492 r34490 r34491)) (OptReplay.join certDb 34492 34493 34495 r34492 (OptReplay.join certDb 34493 34494 34495 r34493 r34494))) (OptReplay.join certDb 34495 34498 34502 (OptReplay.join certDb 34495 34496 34498 r34495 (OptReplay.join certDb 34496 34497 34498 r34496 r34497)) (OptReplay.join certDb 34498 34500 34502 (OptReplay.join certDb 34498 34499 34500 r34498 r34499) (OptReplay.join certDb 34500 34501 34502 r34500 r34501))))) (OptReplay.join certDb 34502 34514 34527 (OptReplay.join certDb 34502 34508 34514 (OptReplay.join certDb 34502 34505 34508 (OptReplay.join certDb 34502 34503 34505 r34502 (OptReplay.join certDb 34503 34504 34505 r34503 r34504)) (OptReplay.join certDb 34505 34506 34508 r34505 (OptReplay.join certDb 34506 34507 34508 r34506 r34507))) (OptReplay.join certDb 34508 34511 34514 (OptReplay.join certDb 34508 34509 34511 r34508 (OptReplay.join certDb 34509 34510 34511 r34509 r34510)) (OptReplay.join certDb 34511 34512 34514 r34511 (OptReplay.join certDb 34512 34513 34514 r34512 r34513)))) (OptReplay.join certDb 34514 34520 34527 (OptReplay.join certDb 34514 34517 34520 (OptReplay.join certDb 34514 34515 34517 r34514 (OptReplay.join certDb 34515 34516 34517 r34515 r34516)) (OptReplay.join certDb 34517 34518 34520 r34517 (OptReplay.join certDb 34518 34519 34520 r34518 r34519))) (OptReplay.join certDb 34520 34523 34527 (OptReplay.join certDb 34520 34521 34523 r34520 (OptReplay.join certDb 34521 34522 34523 r34521 r34522)) (OptReplay.join certDb 34523 34525 34527 (OptReplay.join certDb 34523 34524 34525 r34523 r34524) (OptReplay.join certDb 34525 34526 34527 r34525 r34526)))))) (OptReplay.join certDb 34527 34552 34577 (OptReplay.join certDb 34527 34539 34552 (OptReplay.join certDb 34527 34533 34539 (OptReplay.join certDb 34527 34530 34533 (OptReplay.join certDb 34527 34528 34530 r34527 (OptReplay.join certDb 34528 34529 34530 r34528 r34529)) (OptReplay.join certDb 34530 34531 34533 r34530 (OptReplay.join certDb 34531 34532 34533 r34531 r34532))) (OptReplay.join certDb 34533 34536 34539 (OptReplay.join certDb 34533 34534 34536 r34533 (OptReplay.join certDb 34534 34535 34536 r34534 r34535)) (OptReplay.join certDb 34536 34537 34539 r34536 (OptReplay.join certDb 34537 34538 34539 r34537 r34538)))) (OptReplay.join certDb 34539 34545 34552 (OptReplay.join certDb 34539 34542 34545 (OptReplay.join certDb 34539 34540 34542 r34539 (OptReplay.join certDb 34540 34541 34542 r34540 r34541)) (OptReplay.join certDb 34542 34543 34545 r34542 (OptReplay.join certDb 34543 34544 34545 r34543 r34544))) (OptReplay.join certDb 34545 34548 34552 (OptReplay.join certDb 34545 34546 34548 r34545 (OptReplay.join certDb 34546 34547 34548 r34546 r34547)) (OptReplay.join certDb 34548 34550 34552 (OptReplay.join certDb 34548 34549 34550 r34548 r34549) (OptReplay.join certDb 34550 34551 34552 r34550 r34551))))) (OptReplay.join certDb 34552 34564 34577 (OptReplay.join certDb 34552 34558 34564 (OptReplay.join certDb 34552 34555 34558 (OptReplay.join certDb 34552 34553 34555 r34552 (OptReplay.join certDb 34553 34554 34555 r34553 r34554)) (OptReplay.join certDb 34555 34556 34558 r34555 (OptReplay.join certDb 34556 34557 34558 r34556 r34557))) (OptReplay.join certDb 34558 34561 34564 (OptReplay.join certDb 34558 34559 34561 r34558 (OptReplay.join certDb 34559 34560 34561 r34559 r34560)) (OptReplay.join certDb 34561 34562 34564 r34561 (OptReplay.join certDb 34562 34563 34564 r34562 r34563)))) (OptReplay.join certDb 34564 34570 34577 (OptReplay.join certDb 34564 34567 34570 (OptReplay.join certDb 34564 34565 34567 r34564 (OptReplay.join certDb 34565 34566 34567 r34565 r34566)) (OptReplay.join certDb 34567 34568 34570 r34567 (OptReplay.join certDb 34568 34569 34570 r34568 r34569))) (OptReplay.join certDb 34570 34573 34577 (OptReplay.join certDb 34570 34571 34573 r34570 (OptReplay.join certDb 34571 34572 34573 r34571 r34572)) (OptReplay.join certDb 34573 34575 34577 (OptReplay.join certDb 34573 34574 34575 r34573 r34574) (OptReplay.join certDb 34575 34576 34577 r34575 r34576))))))) (OptReplay.join certDb 34577 34627 34677 (OptReplay.join certDb 34577 34602 34627 (OptReplay.join certDb 34577 34589 34602 (OptReplay.join certDb 34577 34583 34589 (OptReplay.join certDb 34577 34580 34583 (OptReplay.join certDb 34577 34578 34580 r34577 (OptReplay.join certDb 34578 34579 34580 r34578 r34579)) (OptReplay.join certDb 34580 34581 34583 r34580 (OptReplay.join certDb 34581 34582 34583 r34581 r34582))) (OptReplay.join certDb 34583 34586 34589 (OptReplay.join certDb 34583 34584 34586 r34583 (OptReplay.join certDb 34584 34585 34586 r34584 r34585)) (OptReplay.join certDb 34586 34587 34589 r34586 (OptReplay.join certDb 34587 34588 34589 r34587 r34588)))) (OptReplay.join certDb 34589 34595 34602 (OptReplay.join certDb 34589 34592 34595 (OptReplay.join certDb 34589 34590 34592 r34589 (OptReplay.join certDb 34590 34591 34592 r34590 r34591)) (OptReplay.join certDb 34592 34593 34595 r34592 (OptReplay.join certDb 34593 34594 34595 r34593 r34594))) (OptReplay.join certDb 34595 34598 34602 (OptReplay.join certDb 34595 34596 34598 r34595 (OptReplay.join certDb 34596 34597 34598 r34596 r34597)) (OptReplay.join certDb 34598 34600 34602 (OptReplay.join certDb 34598 34599 34600 r34598 r34599) (OptReplay.join certDb 34600 34601 34602 r34600 r34601))))) (OptReplay.join certDb 34602 34614 34627 (OptReplay.join certDb 34602 34608 34614 (OptReplay.join certDb 34602 34605 34608 (OptReplay.join certDb 34602 34603 34605 r34602 (OptReplay.join certDb 34603 34604 34605 r34603 r34604)) (OptReplay.join certDb 34605 34606 34608 r34605 (OptReplay.join certDb 34606 34607 34608 r34606 r34607))) (OptReplay.join certDb 34608 34611 34614 (OptReplay.join certDb 34608 34609 34611 r34608 (OptReplay.join certDb 34609 34610 34611 r34609 r34610)) (OptReplay.join certDb 34611 34612 34614 r34611 (OptReplay.join certDb 34612 34613 34614 r34612 r34613)))) (OptReplay.join certDb 34614 34620 34627 (OptReplay.join certDb 34614 34617 34620 (OptReplay.join certDb 34614 34615 34617 r34614 (OptReplay.join certDb 34615 34616 34617 r34615 r34616)) (OptReplay.join certDb 34617 34618 34620 r34617 (OptReplay.join certDb 34618 34619 34620 r34618 r34619))) (OptReplay.join certDb 34620 34623 34627 (OptReplay.join certDb 34620 34621 34623 r34620 (OptReplay.join certDb 34621 34622 34623 r34621 r34622)) (OptReplay.join certDb 34623 34625 34627 (OptReplay.join certDb 34623 34624 34625 r34623 r34624) (OptReplay.join certDb 34625 34626 34627 r34625 r34626)))))) (OptReplay.join certDb 34627 34652 34677 (OptReplay.join certDb 34627 34639 34652 (OptReplay.join certDb 34627 34633 34639 (OptReplay.join certDb 34627 34630 34633 (OptReplay.join certDb 34627 34628 34630 r34627 (OptReplay.join certDb 34628 34629 34630 r34628 r34629)) (OptReplay.join certDb 34630 34631 34633 r34630 (OptReplay.join certDb 34631 34632 34633 r34631 r34632))) (OptReplay.join certDb 34633 34636 34639 (OptReplay.join certDb 34633 34634 34636 r34633 (OptReplay.join certDb 34634 34635 34636 r34634 r34635)) (OptReplay.join certDb 34636 34637 34639 r34636 (OptReplay.join certDb 34637 34638 34639 r34637 r34638)))) (OptReplay.join certDb 34639 34645 34652 (OptReplay.join certDb 34639 34642 34645 (OptReplay.join certDb 34639 34640 34642 r34639 (OptReplay.join certDb 34640 34641 34642 r34640 r34641)) (OptReplay.join certDb 34642 34643 34645 r34642 (OptReplay.join certDb 34643 34644 34645 r34643 r34644))) (OptReplay.join certDb 34645 34648 34652 (OptReplay.join certDb 34645 34646 34648 r34645 (OptReplay.join certDb 34646 34647 34648 r34646 r34647)) (OptReplay.join certDb 34648 34650 34652 (OptReplay.join certDb 34648 34649 34650 r34648 r34649) (OptReplay.join certDb 34650 34651 34652 r34650 r34651))))) (OptReplay.join certDb 34652 34664 34677 (OptReplay.join certDb 34652 34658 34664 (OptReplay.join certDb 34652 34655 34658 (OptReplay.join certDb 34652 34653 34655 r34652 (OptReplay.join certDb 34653 34654 34655 r34653 r34654)) (OptReplay.join certDb 34655 34656 34658 r34655 (OptReplay.join certDb 34656 34657 34658 r34656 r34657))) (OptReplay.join certDb 34658 34661 34664 (OptReplay.join certDb 34658 34659 34661 r34658 (OptReplay.join certDb 34659 34660 34661 r34659 r34660)) (OptReplay.join certDb 34661 34662 34664 r34661 (OptReplay.join certDb 34662 34663 34664 r34662 r34663)))) (OptReplay.join certDb 34664 34670 34677 (OptReplay.join certDb 34664 34667 34670 (OptReplay.join certDb 34664 34665 34667 r34664 (OptReplay.join certDb 34665 34666 34667 r34665 r34666)) (OptReplay.join certDb 34667 34668 34670 r34667 (OptReplay.join certDb 34668 34669 34670 r34668 r34669))) (OptReplay.join certDb 34670 34673 34677 (OptReplay.join certDb 34670 34671 34673 r34670 (OptReplay.join certDb 34671 34672 34673 r34671 r34672)) (OptReplay.join certDb 34673 34675 34677 (OptReplay.join certDb 34673 34674 34675 r34673 r34674) (OptReplay.join certDb 34675 34676 34677 r34675 r34676)))))))) (OptReplay.join certDb 34677 34777 34877 (OptReplay.join certDb 34677 34727 34777 (OptReplay.join certDb 34677 34702 34727 (OptReplay.join certDb 34677 34689 34702 (OptReplay.join certDb 34677 34683 34689 (OptReplay.join certDb 34677 34680 34683 (OptReplay.join certDb 34677 34678 34680 r34677 (OptReplay.join certDb 34678 34679 34680 r34678 r34679)) (OptReplay.join certDb 34680 34681 34683 r34680 (OptReplay.join certDb 34681 34682 34683 r34681 r34682))) (OptReplay.join certDb 34683 34686 34689 (OptReplay.join certDb 34683 34684 34686 r34683 (OptReplay.join certDb 34684 34685 34686 r34684 r34685)) (OptReplay.join certDb 34686 34687 34689 r34686 (OptReplay.join certDb 34687 34688 34689 r34687 r34688)))) (OptReplay.join certDb 34689 34695 34702 (OptReplay.join certDb 34689 34692 34695 (OptReplay.join certDb 34689 34690 34692 r34689 (OptReplay.join certDb 34690 34691 34692 r34690 r34691)) (OptReplay.join certDb 34692 34693 34695 r34692 (OptReplay.join certDb 34693 34694 34695 r34693 r34694))) (OptReplay.join certDb 34695 34698 34702 (OptReplay.join certDb 34695 34696 34698 r34695 (OptReplay.join certDb 34696 34697 34698 r34696 r34697)) (OptReplay.join certDb 34698 34700 34702 (OptReplay.join certDb 34698 34699 34700 r34698 r34699) (OptReplay.join certDb 34700 34701 34702 r34700 r34701))))) (OptReplay.join certDb 34702 34714 34727 (OptReplay.join certDb 34702 34708 34714 (OptReplay.join certDb 34702 34705 34708 (OptReplay.join certDb 34702 34703 34705 r34702 (OptReplay.join certDb 34703 34704 34705 r34703 r34704)) (OptReplay.join certDb 34705 34706 34708 r34705 (OptReplay.join certDb 34706 34707 34708 r34706 r34707))) (OptReplay.join certDb 34708 34711 34714 (OptReplay.join certDb 34708 34709 34711 r34708 (OptReplay.join certDb 34709 34710 34711 r34709 r34710)) (OptReplay.join certDb 34711 34712 34714 r34711 (OptReplay.join certDb 34712 34713 34714 r34712 r34713)))) (OptReplay.join certDb 34714 34720 34727 (OptReplay.join certDb 34714 34717 34720 (OptReplay.join certDb 34714 34715 34717 r34714 (OptReplay.join certDb 34715 34716 34717 r34715 r34716)) (OptReplay.join certDb 34717 34718 34720 r34717 (OptReplay.join certDb 34718 34719 34720 r34718 r34719))) (OptReplay.join certDb 34720 34723 34727 (OptReplay.join certDb 34720 34721 34723 r34720 (OptReplay.join certDb 34721 34722 34723 r34721 r34722)) (OptReplay.join certDb 34723 34725 34727 (OptReplay.join certDb 34723 34724 34725 r34723 r34724) (OptReplay.join certDb 34725 34726 34727 r34725 r34726)))))) (OptReplay.join certDb 34727 34752 34777 (OptReplay.join certDb 34727 34739 34752 (OptReplay.join certDb 34727 34733 34739 (OptReplay.join certDb 34727 34730 34733 (OptReplay.join certDb 34727 34728 34730 r34727 (OptReplay.join certDb 34728 34729 34730 r34728 r34729)) (OptReplay.join certDb 34730 34731 34733 r34730 (OptReplay.join certDb 34731 34732 34733 r34731 r34732))) (OptReplay.join certDb 34733 34736 34739 (OptReplay.join certDb 34733 34734 34736 r34733 (OptReplay.join certDb 34734 34735 34736 r34734 r34735)) (OptReplay.join certDb 34736 34737 34739 r34736 (OptReplay.join certDb 34737 34738 34739 r34737 r34738)))) (OptReplay.join certDb 34739 34745 34752 (OptReplay.join certDb 34739 34742 34745 (OptReplay.join certDb 34739 34740 34742 r34739 (OptReplay.join certDb 34740 34741 34742 r34740 r34741)) (OptReplay.join certDb 34742 34743 34745 r34742 (OptReplay.join certDb 34743 34744 34745 r34743 r34744))) (OptReplay.join certDb 34745 34748 34752 (OptReplay.join certDb 34745 34746 34748 r34745 (OptReplay.join certDb 34746 34747 34748 r34746 r34747)) (OptReplay.join certDb 34748 34750 34752 (OptReplay.join certDb 34748 34749 34750 r34748 r34749) (OptReplay.join certDb 34750 34751 34752 r34750 r34751))))) (OptReplay.join certDb 34752 34764 34777 (OptReplay.join certDb 34752 34758 34764 (OptReplay.join certDb 34752 34755 34758 (OptReplay.join certDb 34752 34753 34755 r34752 (OptReplay.join certDb 34753 34754 34755 r34753 r34754)) (OptReplay.join certDb 34755 34756 34758 r34755 (OptReplay.join certDb 34756 34757 34758 r34756 r34757))) (OptReplay.join certDb 34758 34761 34764 (OptReplay.join certDb 34758 34759 34761 r34758 (OptReplay.join certDb 34759 34760 34761 r34759 r34760)) (OptReplay.join certDb 34761 34762 34764 r34761 (OptReplay.join certDb 34762 34763 34764 r34762 r34763)))) (OptReplay.join certDb 34764 34770 34777 (OptReplay.join certDb 34764 34767 34770 (OptReplay.join certDb 34764 34765 34767 r34764 (OptReplay.join certDb 34765 34766 34767 r34765 r34766)) (OptReplay.join certDb 34767 34768 34770 r34767 (OptReplay.join certDb 34768 34769 34770 r34768 r34769))) (OptReplay.join certDb 34770 34773 34777 (OptReplay.join certDb 34770 34771 34773 r34770 (OptReplay.join certDb 34771 34772 34773 r34771 r34772)) (OptReplay.join certDb 34773 34775 34777 (OptReplay.join certDb 34773 34774 34775 r34773 r34774) (OptReplay.join certDb 34775 34776 34777 r34775 r34776))))))) (OptReplay.join certDb 34777 34827 34877 (OptReplay.join certDb 34777 34802 34827 (OptReplay.join certDb 34777 34789 34802 (OptReplay.join certDb 34777 34783 34789 (OptReplay.join certDb 34777 34780 34783 (OptReplay.join certDb 34777 34778 34780 r34777 (OptReplay.join certDb 34778 34779 34780 r34778 r34779)) (OptReplay.join certDb 34780 34781 34783 r34780 (OptReplay.join certDb 34781 34782 34783 r34781 r34782))) (OptReplay.join certDb 34783 34786 34789 (OptReplay.join certDb 34783 34784 34786 r34783 (OptReplay.join certDb 34784 34785 34786 r34784 r34785)) (OptReplay.join certDb 34786 34787 34789 r34786 (OptReplay.join certDb 34787 34788 34789 r34787 r34788)))) (OptReplay.join certDb 34789 34795 34802 (OptReplay.join certDb 34789 34792 34795 (OptReplay.join certDb 34789 34790 34792 r34789 (OptReplay.join certDb 34790 34791 34792 r34790 r34791)) (OptReplay.join certDb 34792 34793 34795 r34792 (OptReplay.join certDb 34793 34794 34795 r34793 r34794))) (OptReplay.join certDb 34795 34798 34802 (OptReplay.join certDb 34795 34796 34798 r34795 (OptReplay.join certDb 34796 34797 34798 r34796 r34797)) (OptReplay.join certDb 34798 34800 34802 (OptReplay.join certDb 34798 34799 34800 r34798 r34799) (OptReplay.join certDb 34800 34801 34802 r34800 r34801))))) (OptReplay.join certDb 34802 34814 34827 (OptReplay.join certDb 34802 34808 34814 (OptReplay.join certDb 34802 34805 34808 (OptReplay.join certDb 34802 34803 34805 r34802 (OptReplay.join certDb 34803 34804 34805 r34803 r34804)) (OptReplay.join certDb 34805 34806 34808 r34805 (OptReplay.join certDb 34806 34807 34808 r34806 r34807))) (OptReplay.join certDb 34808 34811 34814 (OptReplay.join certDb 34808 34809 34811 r34808 (OptReplay.join certDb 34809 34810 34811 r34809 r34810)) (OptReplay.join certDb 34811 34812 34814 r34811 (OptReplay.join certDb 34812 34813 34814 r34812 r34813)))) (OptReplay.join certDb 34814 34820 34827 (OptReplay.join certDb 34814 34817 34820 (OptReplay.join certDb 34814 34815 34817 r34814 (OptReplay.join certDb 34815 34816 34817 r34815 r34816)) (OptReplay.join certDb 34817 34818 34820 r34817 (OptReplay.join certDb 34818 34819 34820 r34818 r34819))) (OptReplay.join certDb 34820 34823 34827 (OptReplay.join certDb 34820 34821 34823 r34820 (OptReplay.join certDb 34821 34822 34823 r34821 r34822)) (OptReplay.join certDb 34823 34825 34827 (OptReplay.join certDb 34823 34824 34825 r34823 r34824) (OptReplay.join certDb 34825 34826 34827 r34825 r34826)))))) (OptReplay.join certDb 34827 34852 34877 (OptReplay.join certDb 34827 34839 34852 (OptReplay.join certDb 34827 34833 34839 (OptReplay.join certDb 34827 34830 34833 (OptReplay.join certDb 34827 34828 34830 r34827 (OptReplay.join certDb 34828 34829 34830 r34828 r34829)) (OptReplay.join certDb 34830 34831 34833 r34830 (OptReplay.join certDb 34831 34832 34833 r34831 r34832))) (OptReplay.join certDb 34833 34836 34839 (OptReplay.join certDb 34833 34834 34836 r34833 (OptReplay.join certDb 34834 34835 34836 r34834 r34835)) (OptReplay.join certDb 34836 34837 34839 r34836 (OptReplay.join certDb 34837 34838 34839 r34837 r34838)))) (OptReplay.join certDb 34839 34845 34852 (OptReplay.join certDb 34839 34842 34845 (OptReplay.join certDb 34839 34840 34842 r34839 (OptReplay.join certDb 34840 34841 34842 r34840 r34841)) (OptReplay.join certDb 34842 34843 34845 r34842 (OptReplay.join certDb 34843 34844 34845 r34843 r34844))) (OptReplay.join certDb 34845 34848 34852 (OptReplay.join certDb 34845 34846 34848 r34845 (OptReplay.join certDb 34846 34847 34848 r34846 r34847)) (OptReplay.join certDb 34848 34850 34852 (OptReplay.join certDb 34848 34849 34850 r34848 r34849) (OptReplay.join certDb 34850 34851 34852 r34850 r34851))))) (OptReplay.join certDb 34852 34864 34877 (OptReplay.join certDb 34852 34858 34864 (OptReplay.join certDb 34852 34855 34858 (OptReplay.join certDb 34852 34853 34855 r34852 (OptReplay.join certDb 34853 34854 34855 r34853 r34854)) (OptReplay.join certDb 34855 34856 34858 r34855 (OptReplay.join certDb 34856 34857 34858 r34856 r34857))) (OptReplay.join certDb 34858 34861 34864 (OptReplay.join certDb 34858 34859 34861 r34858 (OptReplay.join certDb 34859 34860 34861 r34859 r34860)) (OptReplay.join certDb 34861 34862 34864 r34861 (OptReplay.join certDb 34862 34863 34864 r34862 r34863)))) (OptReplay.join certDb 34864 34870 34877 (OptReplay.join certDb 34864 34867 34870 (OptReplay.join certDb 34864 34865 34867 r34864 (OptReplay.join certDb 34865 34866 34867 r34865 r34866)) (OptReplay.join certDb 34867 34868 34870 r34867 (OptReplay.join certDb 34868 34869 34870 r34868 r34869))) (OptReplay.join certDb 34870 34873 34877 (OptReplay.join certDb 34870 34871 34873 r34870 (OptReplay.join certDb 34871 34872 34873 r34871 r34872)) (OptReplay.join certDb 34873 34875 34877 (OptReplay.join certDb 34873 34874 34875 r34873 r34874) (OptReplay.join certDb 34875 34876 34877 r34875 r34876))))))))) (OptReplay.join certDb 34877 35077 35277 (OptReplay.join certDb 34877 34977 35077 (OptReplay.join certDb 34877 34927 34977 (OptReplay.join certDb 34877 34902 34927 (OptReplay.join certDb 34877 34889 34902 (OptReplay.join certDb 34877 34883 34889 (OptReplay.join certDb 34877 34880 34883 (OptReplay.join certDb 34877 34878 34880 r34877 (OptReplay.join certDb 34878 34879 34880 r34878 r34879)) (OptReplay.join certDb 34880 34881 34883 r34880 (OptReplay.join certDb 34881 34882 34883 r34881 r34882))) (OptReplay.join certDb 34883 34886 34889 (OptReplay.join certDb 34883 34884 34886 r34883 (OptReplay.join certDb 34884 34885 34886 r34884 r34885)) (OptReplay.join certDb 34886 34887 34889 r34886 (OptReplay.join certDb 34887 34888 34889 r34887 r34888)))) (OptReplay.join certDb 34889 34895 34902 (OptReplay.join certDb 34889 34892 34895 (OptReplay.join certDb 34889 34890 34892 r34889 (OptReplay.join certDb 34890 34891 34892 r34890 r34891)) (OptReplay.join certDb 34892 34893 34895 r34892 (OptReplay.join certDb 34893 34894 34895 r34893 r34894))) (OptReplay.join certDb 34895 34898 34902 (OptReplay.join certDb 34895 34896 34898 r34895 (OptReplay.join certDb 34896 34897 34898 r34896 r34897)) (OptReplay.join certDb 34898 34900 34902 (OptReplay.join certDb 34898 34899 34900 r34898 r34899) (OptReplay.join certDb 34900 34901 34902 r34900 r34901))))) (OptReplay.join certDb 34902 34914 34927 (OptReplay.join certDb 34902 34908 34914 (OptReplay.join certDb 34902 34905 34908 (OptReplay.join certDb 34902 34903 34905 r34902 (OptReplay.join certDb 34903 34904 34905 r34903 r34904)) (OptReplay.join certDb 34905 34906 34908 r34905 (OptReplay.join certDb 34906 34907 34908 r34906 r34907))) (OptReplay.join certDb 34908 34911 34914 (OptReplay.join certDb 34908 34909 34911 r34908 (OptReplay.join certDb 34909 34910 34911 r34909 r34910)) (OptReplay.join certDb 34911 34912 34914 r34911 (OptReplay.join certDb 34912 34913 34914 r34912 r34913)))) (OptReplay.join certDb 34914 34920 34927 (OptReplay.join certDb 34914 34917 34920 (OptReplay.join certDb 34914 34915 34917 r34914 (OptReplay.join certDb 34915 34916 34917 r34915 r34916)) (OptReplay.join certDb 34917 34918 34920 r34917 (OptReplay.join certDb 34918 34919 34920 r34918 r34919))) (OptReplay.join certDb 34920 34923 34927 (OptReplay.join certDb 34920 34921 34923 r34920 (OptReplay.join certDb 34921 34922 34923 r34921 r34922)) (OptReplay.join certDb 34923 34925 34927 (OptReplay.join certDb 34923 34924 34925 r34923 r34924) (OptReplay.join certDb 34925 34926 34927 r34925 r34926)))))) (OptReplay.join certDb 34927 34952 34977 (OptReplay.join certDb 34927 34939 34952 (OptReplay.join certDb 34927 34933 34939 (OptReplay.join certDb 34927 34930 34933 (OptReplay.join certDb 34927 34928 34930 r34927 (OptReplay.join certDb 34928 34929 34930 r34928 r34929)) (OptReplay.join certDb 34930 34931 34933 r34930 (OptReplay.join certDb 34931 34932 34933 r34931 r34932))) (OptReplay.join certDb 34933 34936 34939 (OptReplay.join certDb 34933 34934 34936 r34933 (OptReplay.join certDb 34934 34935 34936 r34934 r34935)) (OptReplay.join certDb 34936 34937 34939 r34936 (OptReplay.join certDb 34937 34938 34939 r34937 r34938)))) (OptReplay.join certDb 34939 34945 34952 (OptReplay.join certDb 34939 34942 34945 (OptReplay.join certDb 34939 34940 34942 r34939 (OptReplay.join certDb 34940 34941 34942 r34940 r34941)) (OptReplay.join certDb 34942 34943 34945 r34942 (OptReplay.join certDb 34943 34944 34945 r34943 r34944))) (OptReplay.join certDb 34945 34948 34952 (OptReplay.join certDb 34945 34946 34948 r34945 (OptReplay.join certDb 34946 34947 34948 r34946 r34947)) (OptReplay.join certDb 34948 34950 34952 (OptReplay.join certDb 34948 34949 34950 r34948 r34949) (OptReplay.join certDb 34950 34951 34952 r34950 r34951))))) (OptReplay.join certDb 34952 34964 34977 (OptReplay.join certDb 34952 34958 34964 (OptReplay.join certDb 34952 34955 34958 (OptReplay.join certDb 34952 34953 34955 r34952 (OptReplay.join certDb 34953 34954 34955 r34953 r34954)) (OptReplay.join certDb 34955 34956 34958 r34955 (OptReplay.join certDb 34956 34957 34958 r34956 r34957))) (OptReplay.join certDb 34958 34961 34964 (OptReplay.join certDb 34958 34959 34961 r34958 (OptReplay.join certDb 34959 34960 34961 r34959 r34960)) (OptReplay.join certDb 34961 34962 34964 r34961 (OptReplay.join certDb 34962 34963 34964 r34962 r34963)))) (OptReplay.join certDb 34964 34970 34977 (OptReplay.join certDb 34964 34967 34970 (OptReplay.join certDb 34964 34965 34967 r34964 (OptReplay.join certDb 34965 34966 34967 r34965 r34966)) (OptReplay.join certDb 34967 34968 34970 r34967 (OptReplay.join certDb 34968 34969 34970 r34968 r34969))) (OptReplay.join certDb 34970 34973 34977 (OptReplay.join certDb 34970 34971 34973 r34970 (OptReplay.join certDb 34971 34972 34973 r34971 r34972)) (OptReplay.join certDb 34973 34975 34977 (OptReplay.join certDb 34973 34974 34975 r34973 r34974) (OptReplay.join certDb 34975 34976 34977 r34975 r34976))))))) (OptReplay.join certDb 34977 35027 35077 (OptReplay.join certDb 34977 35002 35027 (OptReplay.join certDb 34977 34989 35002 (OptReplay.join certDb 34977 34983 34989 (OptReplay.join certDb 34977 34980 34983 (OptReplay.join certDb 34977 34978 34980 r34977 (OptReplay.join certDb 34978 34979 34980 r34978 r34979)) (OptReplay.join certDb 34980 34981 34983 r34980 (OptReplay.join certDb 34981 34982 34983 r34981 r34982))) (OptReplay.join certDb 34983 34986 34989 (OptReplay.join certDb 34983 34984 34986 r34983 (OptReplay.join certDb 34984 34985 34986 r34984 r34985)) (OptReplay.join certDb 34986 34987 34989 r34986 (OptReplay.join certDb 34987 34988 34989 r34987 r34988)))) (OptReplay.join certDb 34989 34995 35002 (OptReplay.join certDb 34989 34992 34995 (OptReplay.join certDb 34989 34990 34992 r34989 (OptReplay.join certDb 34990 34991 34992 r34990 r34991)) (OptReplay.join certDb 34992 34993 34995 r34992 (OptReplay.join certDb 34993 34994 34995 r34993 r34994))) (OptReplay.join certDb 34995 34998 35002 (OptReplay.join certDb 34995 34996 34998 r34995 (OptReplay.join certDb 34996 34997 34998 r34996 r34997)) (OptReplay.join certDb 34998 35000 35002 (OptReplay.join certDb 34998 34999 35000 r34998 r34999) (OptReplay.join certDb 35000 35001 35002 r35000 r35001))))) (OptReplay.join certDb 35002 35014 35027 (OptReplay.join certDb 35002 35008 35014 (OptReplay.join certDb 35002 35005 35008 (OptReplay.join certDb 35002 35003 35005 r35002 (OptReplay.join certDb 35003 35004 35005 r35003 r35004)) (OptReplay.join certDb 35005 35006 35008 r35005 (OptReplay.join certDb 35006 35007 35008 r35006 r35007))) (OptReplay.join certDb 35008 35011 35014 (OptReplay.join certDb 35008 35009 35011 r35008 (OptReplay.join certDb 35009 35010 35011 r35009 r35010)) (OptReplay.join certDb 35011 35012 35014 r35011 (OptReplay.join certDb 35012 35013 35014 r35012 r35013)))) (OptReplay.join certDb 35014 35020 35027 (OptReplay.join certDb 35014 35017 35020 (OptReplay.join certDb 35014 35015 35017 r35014 (OptReplay.join certDb 35015 35016 35017 r35015 r35016)) (OptReplay.join certDb 35017 35018 35020 r35017 (OptReplay.join certDb 35018 35019 35020 r35018 r35019))) (OptReplay.join certDb 35020 35023 35027 (OptReplay.join certDb 35020 35021 35023 r35020 (OptReplay.join certDb 35021 35022 35023 r35021 r35022)) (OptReplay.join certDb 35023 35025 35027 (OptReplay.join certDb 35023 35024 35025 r35023 r35024) (OptReplay.join certDb 35025 35026 35027 r35025 r35026)))))) (OptReplay.join certDb 35027 35052 35077 (OptReplay.join certDb 35027 35039 35052 (OptReplay.join certDb 35027 35033 35039 (OptReplay.join certDb 35027 35030 35033 (OptReplay.join certDb 35027 35028 35030 r35027 (OptReplay.join certDb 35028 35029 35030 r35028 r35029)) (OptReplay.join certDb 35030 35031 35033 r35030 (OptReplay.join certDb 35031 35032 35033 r35031 r35032))) (OptReplay.join certDb 35033 35036 35039 (OptReplay.join certDb 35033 35034 35036 r35033 (OptReplay.join certDb 35034 35035 35036 r35034 r35035)) (OptReplay.join certDb 35036 35037 35039 r35036 (OptReplay.join certDb 35037 35038 35039 r35037 r35038)))) (OptReplay.join certDb 35039 35045 35052 (OptReplay.join certDb 35039 35042 35045 (OptReplay.join certDb 35039 35040 35042 r35039 (OptReplay.join certDb 35040 35041 35042 r35040 r35041)) (OptReplay.join certDb 35042 35043 35045 r35042 (OptReplay.join certDb 35043 35044 35045 r35043 r35044))) (OptReplay.join certDb 35045 35048 35052 (OptReplay.join certDb 35045 35046 35048 r35045 (OptReplay.join certDb 35046 35047 35048 r35046 r35047)) (OptReplay.join certDb 35048 35050 35052 (OptReplay.join certDb 35048 35049 35050 r35048 r35049) (OptReplay.join certDb 35050 35051 35052 r35050 r35051))))) (OptReplay.join certDb 35052 35064 35077 (OptReplay.join certDb 35052 35058 35064 (OptReplay.join certDb 35052 35055 35058 (OptReplay.join certDb 35052 35053 35055 r35052 (OptReplay.join certDb 35053 35054 35055 r35053 r35054)) (OptReplay.join certDb 35055 35056 35058 r35055 (OptReplay.join certDb 35056 35057 35058 r35056 r35057))) (OptReplay.join certDb 35058 35061 35064 (OptReplay.join certDb 35058 35059 35061 r35058 (OptReplay.join certDb 35059 35060 35061 r35059 r35060)) (OptReplay.join certDb 35061 35062 35064 r35061 (OptReplay.join certDb 35062 35063 35064 r35062 r35063)))) (OptReplay.join certDb 35064 35070 35077 (OptReplay.join certDb 35064 35067 35070 (OptReplay.join certDb 35064 35065 35067 r35064 (OptReplay.join certDb 35065 35066 35067 r35065 r35066)) (OptReplay.join certDb 35067 35068 35070 r35067 (OptReplay.join certDb 35068 35069 35070 r35068 r35069))) (OptReplay.join certDb 35070 35073 35077 (OptReplay.join certDb 35070 35071 35073 r35070 (OptReplay.join certDb 35071 35072 35073 r35071 r35072)) (OptReplay.join certDb 35073 35075 35077 (OptReplay.join certDb 35073 35074 35075 r35073 r35074) (OptReplay.join certDb 35075 35076 35077 r35075 r35076)))))))) (OptReplay.join certDb 35077 35177 35277 (OptReplay.join certDb 35077 35127 35177 (OptReplay.join certDb 35077 35102 35127 (OptReplay.join certDb 35077 35089 35102 (OptReplay.join certDb 35077 35083 35089 (OptReplay.join certDb 35077 35080 35083 (OptReplay.join certDb 35077 35078 35080 r35077 (OptReplay.join certDb 35078 35079 35080 r35078 r35079)) (OptReplay.join certDb 35080 35081 35083 r35080 (OptReplay.join certDb 35081 35082 35083 r35081 r35082))) (OptReplay.join certDb 35083 35086 35089 (OptReplay.join certDb 35083 35084 35086 r35083 (OptReplay.join certDb 35084 35085 35086 r35084 r35085)) (OptReplay.join certDb 35086 35087 35089 r35086 (OptReplay.join certDb 35087 35088 35089 r35087 r35088)))) (OptReplay.join certDb 35089 35095 35102 (OptReplay.join certDb 35089 35092 35095 (OptReplay.join certDb 35089 35090 35092 r35089 (OptReplay.join certDb 35090 35091 35092 r35090 r35091)) (OptReplay.join certDb 35092 35093 35095 r35092 (OptReplay.join certDb 35093 35094 35095 r35093 r35094))) (OptReplay.join certDb 35095 35098 35102 (OptReplay.join certDb 35095 35096 35098 r35095 (OptReplay.join certDb 35096 35097 35098 r35096 r35097)) (OptReplay.join certDb 35098 35100 35102 (OptReplay.join certDb 35098 35099 35100 r35098 r35099) (OptReplay.join certDb 35100 35101 35102 r35100 r35101))))) (OptReplay.join certDb 35102 35114 35127 (OptReplay.join certDb 35102 35108 35114 (OptReplay.join certDb 35102 35105 35108 (OptReplay.join certDb 35102 35103 35105 r35102 (OptReplay.join certDb 35103 35104 35105 r35103 r35104)) (OptReplay.join certDb 35105 35106 35108 r35105 (OptReplay.join certDb 35106 35107 35108 r35106 r35107))) (OptReplay.join certDb 35108 35111 35114 (OptReplay.join certDb 35108 35109 35111 r35108 (OptReplay.join certDb 35109 35110 35111 r35109 r35110)) (OptReplay.join certDb 35111 35112 35114 r35111 (OptReplay.join certDb 35112 35113 35114 r35112 r35113)))) (OptReplay.join certDb 35114 35120 35127 (OptReplay.join certDb 35114 35117 35120 (OptReplay.join certDb 35114 35115 35117 r35114 (OptReplay.join certDb 35115 35116 35117 r35115 r35116)) (OptReplay.join certDb 35117 35118 35120 r35117 (OptReplay.join certDb 35118 35119 35120 r35118 r35119))) (OptReplay.join certDb 35120 35123 35127 (OptReplay.join certDb 35120 35121 35123 r35120 (OptReplay.join certDb 35121 35122 35123 r35121 r35122)) (OptReplay.join certDb 35123 35125 35127 (OptReplay.join certDb 35123 35124 35125 r35123 r35124) (OptReplay.join certDb 35125 35126 35127 r35125 r35126)))))) (OptReplay.join certDb 35127 35152 35177 (OptReplay.join certDb 35127 35139 35152 (OptReplay.join certDb 35127 35133 35139 (OptReplay.join certDb 35127 35130 35133 (OptReplay.join certDb 35127 35128 35130 r35127 (OptReplay.join certDb 35128 35129 35130 r35128 r35129)) (OptReplay.join certDb 35130 35131 35133 r35130 (OptReplay.join certDb 35131 35132 35133 r35131 r35132))) (OptReplay.join certDb 35133 35136 35139 (OptReplay.join certDb 35133 35134 35136 r35133 (OptReplay.join certDb 35134 35135 35136 r35134 r35135)) (OptReplay.join certDb 35136 35137 35139 r35136 (OptReplay.join certDb 35137 35138 35139 r35137 r35138)))) (OptReplay.join certDb 35139 35145 35152 (OptReplay.join certDb 35139 35142 35145 (OptReplay.join certDb 35139 35140 35142 r35139 (OptReplay.join certDb 35140 35141 35142 r35140 r35141)) (OptReplay.join certDb 35142 35143 35145 r35142 (OptReplay.join certDb 35143 35144 35145 r35143 r35144))) (OptReplay.join certDb 35145 35148 35152 (OptReplay.join certDb 35145 35146 35148 r35145 (OptReplay.join certDb 35146 35147 35148 r35146 r35147)) (OptReplay.join certDb 35148 35150 35152 (OptReplay.join certDb 35148 35149 35150 r35148 r35149) (OptReplay.join certDb 35150 35151 35152 r35150 r35151))))) (OptReplay.join certDb 35152 35164 35177 (OptReplay.join certDb 35152 35158 35164 (OptReplay.join certDb 35152 35155 35158 (OptReplay.join certDb 35152 35153 35155 r35152 (OptReplay.join certDb 35153 35154 35155 r35153 r35154)) (OptReplay.join certDb 35155 35156 35158 r35155 (OptReplay.join certDb 35156 35157 35158 r35156 r35157))) (OptReplay.join certDb 35158 35161 35164 (OptReplay.join certDb 35158 35159 35161 r35158 (OptReplay.join certDb 35159 35160 35161 r35159 r35160)) (OptReplay.join certDb 35161 35162 35164 r35161 (OptReplay.join certDb 35162 35163 35164 r35162 r35163)))) (OptReplay.join certDb 35164 35170 35177 (OptReplay.join certDb 35164 35167 35170 (OptReplay.join certDb 35164 35165 35167 r35164 (OptReplay.join certDb 35165 35166 35167 r35165 r35166)) (OptReplay.join certDb 35167 35168 35170 r35167 (OptReplay.join certDb 35168 35169 35170 r35168 r35169))) (OptReplay.join certDb 35170 35173 35177 (OptReplay.join certDb 35170 35171 35173 r35170 (OptReplay.join certDb 35171 35172 35173 r35171 r35172)) (OptReplay.join certDb 35173 35175 35177 (OptReplay.join certDb 35173 35174 35175 r35173 r35174) (OptReplay.join certDb 35175 35176 35177 r35175 r35176))))))) (OptReplay.join certDb 35177 35227 35277 (OptReplay.join certDb 35177 35202 35227 (OptReplay.join certDb 35177 35189 35202 (OptReplay.join certDb 35177 35183 35189 (OptReplay.join certDb 35177 35180 35183 (OptReplay.join certDb 35177 35178 35180 r35177 (OptReplay.join certDb 35178 35179 35180 r35178 r35179)) (OptReplay.join certDb 35180 35181 35183 r35180 (OptReplay.join certDb 35181 35182 35183 r35181 r35182))) (OptReplay.join certDb 35183 35186 35189 (OptReplay.join certDb 35183 35184 35186 r35183 (OptReplay.join certDb 35184 35185 35186 r35184 r35185)) (OptReplay.join certDb 35186 35187 35189 r35186 (OptReplay.join certDb 35187 35188 35189 r35187 r35188)))) (OptReplay.join certDb 35189 35195 35202 (OptReplay.join certDb 35189 35192 35195 (OptReplay.join certDb 35189 35190 35192 r35189 (OptReplay.join certDb 35190 35191 35192 r35190 r35191)) (OptReplay.join certDb 35192 35193 35195 r35192 (OptReplay.join certDb 35193 35194 35195 r35193 r35194))) (OptReplay.join certDb 35195 35198 35202 (OptReplay.join certDb 35195 35196 35198 r35195 (OptReplay.join certDb 35196 35197 35198 r35196 r35197)) (OptReplay.join certDb 35198 35200 35202 (OptReplay.join certDb 35198 35199 35200 r35198 r35199) (OptReplay.join certDb 35200 35201 35202 r35200 r35201))))) (OptReplay.join certDb 35202 35214 35227 (OptReplay.join certDb 35202 35208 35214 (OptReplay.join certDb 35202 35205 35208 (OptReplay.join certDb 35202 35203 35205 r35202 (OptReplay.join certDb 35203 35204 35205 r35203 r35204)) (OptReplay.join certDb 35205 35206 35208 r35205 (OptReplay.join certDb 35206 35207 35208 r35206 r35207))) (OptReplay.join certDb 35208 35211 35214 (OptReplay.join certDb 35208 35209 35211 r35208 (OptReplay.join certDb 35209 35210 35211 r35209 r35210)) (OptReplay.join certDb 35211 35212 35214 r35211 (OptReplay.join certDb 35212 35213 35214 r35212 r35213)))) (OptReplay.join certDb 35214 35220 35227 (OptReplay.join certDb 35214 35217 35220 (OptReplay.join certDb 35214 35215 35217 r35214 (OptReplay.join certDb 35215 35216 35217 r35215 r35216)) (OptReplay.join certDb 35217 35218 35220 r35217 (OptReplay.join certDb 35218 35219 35220 r35218 r35219))) (OptReplay.join certDb 35220 35223 35227 (OptReplay.join certDb 35220 35221 35223 r35220 (OptReplay.join certDb 35221 35222 35223 r35221 r35222)) (OptReplay.join certDb 35223 35225 35227 (OptReplay.join certDb 35223 35224 35225 r35223 r35224) (OptReplay.join certDb 35225 35226 35227 r35225 r35226)))))) (OptReplay.join certDb 35227 35252 35277 (OptReplay.join certDb 35227 35239 35252 (OptReplay.join certDb 35227 35233 35239 (OptReplay.join certDb 35227 35230 35233 (OptReplay.join certDb 35227 35228 35230 r35227 (OptReplay.join certDb 35228 35229 35230 r35228 r35229)) (OptReplay.join certDb 35230 35231 35233 r35230 (OptReplay.join certDb 35231 35232 35233 r35231 r35232))) (OptReplay.join certDb 35233 35236 35239 (OptReplay.join certDb 35233 35234 35236 r35233 (OptReplay.join certDb 35234 35235 35236 r35234 r35235)) (OptReplay.join certDb 35236 35237 35239 r35236 (OptReplay.join certDb 35237 35238 35239 r35237 r35238)))) (OptReplay.join certDb 35239 35245 35252 (OptReplay.join certDb 35239 35242 35245 (OptReplay.join certDb 35239 35240 35242 r35239 (OptReplay.join certDb 35240 35241 35242 r35240 r35241)) (OptReplay.join certDb 35242 35243 35245 r35242 (OptReplay.join certDb 35243 35244 35245 r35243 r35244))) (OptReplay.join certDb 35245 35248 35252 (OptReplay.join certDb 35245 35246 35248 r35245 (OptReplay.join certDb 35246 35247 35248 r35246 r35247)) (OptReplay.join certDb 35248 35250 35252 (OptReplay.join certDb 35248 35249 35250 r35248 r35249) (OptReplay.join certDb 35250 35251 35252 r35250 r35251))))) (OptReplay.join certDb 35252 35264 35277 (OptReplay.join certDb 35252 35258 35264 (OptReplay.join certDb 35252 35255 35258 (OptReplay.join certDb 35252 35253 35255 r35252 (OptReplay.join certDb 35253 35254 35255 r35253 r35254)) (OptReplay.join certDb 35255 35256 35258 r35255 (OptReplay.join certDb 35256 35257 35258 r35256 r35257))) (OptReplay.join certDb 35258 35261 35264 (OptReplay.join certDb 35258 35259 35261 r35258 (OptReplay.join certDb 35259 35260 35261 r35259 r35260)) (OptReplay.join certDb 35261 35262 35264 r35261 (OptReplay.join certDb 35262 35263 35264 r35262 r35263)))) (OptReplay.join certDb 35264 35270 35277 (OptReplay.join certDb 35264 35267 35270 (OptReplay.join certDb 35264 35265 35267 r35264 (OptReplay.join certDb 35265 35266 35267 r35265 r35266)) (OptReplay.join certDb 35267 35268 35270 r35267 (OptReplay.join certDb 35268 35269 35270 r35268 r35269))) (OptReplay.join certDb 35270 35273 35277 (OptReplay.join certDb 35270 35271 35273 r35270 (OptReplay.join certDb 35271 35272 35273 r35271 r35272)) (OptReplay.join certDb 35273 35275 35277 (OptReplay.join certDb 35273 35274 35275 r35273 r35274) (OptReplay.join certDb 35275 35276 35277 r35275 r35276))))))))))) (OptReplay.join certDb 35277 36077 36877 (OptReplay.join certDb 35277 35677 36077 (OptReplay.join certDb 35277 35477 35677 (OptReplay.join certDb 35277 35377 35477 (OptReplay.join certDb 35277 35327 35377 (OptReplay.join certDb 35277 35302 35327 (OptReplay.join certDb 35277 35289 35302 (OptReplay.join certDb 35277 35283 35289 (OptReplay.join certDb 35277 35280 35283 (OptReplay.join certDb 35277 35278 35280 r35277 (OptReplay.join certDb 35278 35279 35280 r35278 r35279)) (OptReplay.join certDb 35280 35281 35283 r35280 (OptReplay.join certDb 35281 35282 35283 r35281 r35282))) (OptReplay.join certDb 35283 35286 35289 (OptReplay.join certDb 35283 35284 35286 r35283 (OptReplay.join certDb 35284 35285 35286 r35284 r35285)) (OptReplay.join certDb 35286 35287 35289 r35286 (OptReplay.join certDb 35287 35288 35289 r35287 r35288)))) (OptReplay.join certDb 35289 35295 35302 (OptReplay.join certDb 35289 35292 35295 (OptReplay.join certDb 35289 35290 35292 r35289 (OptReplay.join certDb 35290 35291 35292 r35290 r35291)) (OptReplay.join certDb 35292 35293 35295 r35292 (OptReplay.join certDb 35293 35294 35295 r35293 r35294))) (OptReplay.join certDb 35295 35298 35302 (OptReplay.join certDb 35295 35296 35298 r35295 (OptReplay.join certDb 35296 35297 35298 r35296 r35297)) (OptReplay.join certDb 35298 35300 35302 (OptReplay.join certDb 35298 35299 35300 r35298 r35299) (OptReplay.join certDb 35300 35301 35302 r35300 r35301))))) (OptReplay.join certDb 35302 35314 35327 (OptReplay.join certDb 35302 35308 35314 (OptReplay.join certDb 35302 35305 35308 (OptReplay.join certDb 35302 35303 35305 r35302 (OptReplay.join certDb 35303 35304 35305 r35303 r35304)) (OptReplay.join certDb 35305 35306 35308 r35305 (OptReplay.join certDb 35306 35307 35308 r35306 r35307))) (OptReplay.join certDb 35308 35311 35314 (OptReplay.join certDb 35308 35309 35311 r35308 (OptReplay.join certDb 35309 35310 35311 r35309 r35310)) (OptReplay.join certDb 35311 35312 35314 r35311 (OptReplay.join certDb 35312 35313 35314 r35312 r35313)))) (OptReplay.join certDb 35314 35320 35327 (OptReplay.join certDb 35314 35317 35320 (OptReplay.join certDb 35314 35315 35317 r35314 (OptReplay.join certDb 35315 35316 35317 r35315 r35316)) (OptReplay.join certDb 35317 35318 35320 r35317 (OptReplay.join certDb 35318 35319 35320 r35318 r35319))) (OptReplay.join certDb 35320 35323 35327 (OptReplay.join certDb 35320 35321 35323 r35320 (OptReplay.join certDb 35321 35322 35323 r35321 r35322)) (OptReplay.join certDb 35323 35325 35327 (OptReplay.join certDb 35323 35324 35325 r35323 r35324) (OptReplay.join certDb 35325 35326 35327 r35325 r35326)))))) (OptReplay.join certDb 35327 35352 35377 (OptReplay.join certDb 35327 35339 35352 (OptReplay.join certDb 35327 35333 35339 (OptReplay.join certDb 35327 35330 35333 (OptReplay.join certDb 35327 35328 35330 r35327 (OptReplay.join certDb 35328 35329 35330 r35328 r35329)) (OptReplay.join certDb 35330 35331 35333 r35330 (OptReplay.join certDb 35331 35332 35333 r35331 r35332))) (OptReplay.join certDb 35333 35336 35339 (OptReplay.join certDb 35333 35334 35336 r35333 (OptReplay.join certDb 35334 35335 35336 r35334 r35335)) (OptReplay.join certDb 35336 35337 35339 r35336 (OptReplay.join certDb 35337 35338 35339 r35337 r35338)))) (OptReplay.join certDb 35339 35345 35352 (OptReplay.join certDb 35339 35342 35345 (OptReplay.join certDb 35339 35340 35342 r35339 (OptReplay.join certDb 35340 35341 35342 r35340 r35341)) (OptReplay.join certDb 35342 35343 35345 r35342 (OptReplay.join certDb 35343 35344 35345 r35343 r35344))) (OptReplay.join certDb 35345 35348 35352 (OptReplay.join certDb 35345 35346 35348 r35345 (OptReplay.join certDb 35346 35347 35348 r35346 r35347)) (OptReplay.join certDb 35348 35350 35352 (OptReplay.join certDb 35348 35349 35350 r35348 r35349) (OptReplay.join certDb 35350 35351 35352 r35350 r35351))))) (OptReplay.join certDb 35352 35364 35377 (OptReplay.join certDb 35352 35358 35364 (OptReplay.join certDb 35352 35355 35358 (OptReplay.join certDb 35352 35353 35355 r35352 (OptReplay.join certDb 35353 35354 35355 r35353 r35354)) (OptReplay.join certDb 35355 35356 35358 r35355 (OptReplay.join certDb 35356 35357 35358 r35356 r35357))) (OptReplay.join certDb 35358 35361 35364 (OptReplay.join certDb 35358 35359 35361 r35358 (OptReplay.join certDb 35359 35360 35361 r35359 r35360)) (OptReplay.join certDb 35361 35362 35364 r35361 (OptReplay.join certDb 35362 35363 35364 r35362 r35363)))) (OptReplay.join certDb 35364 35370 35377 (OptReplay.join certDb 35364 35367 35370 (OptReplay.join certDb 35364 35365 35367 r35364 (OptReplay.join certDb 35365 35366 35367 r35365 r35366)) (OptReplay.join certDb 35367 35368 35370 r35367 (OptReplay.join certDb 35368 35369 35370 r35368 r35369))) (OptReplay.join certDb 35370 35373 35377 (OptReplay.join certDb 35370 35371 35373 r35370 (OptReplay.join certDb 35371 35372 35373 r35371 r35372)) (OptReplay.join certDb 35373 35375 35377 (OptReplay.join certDb 35373 35374 35375 r35373 r35374) (OptReplay.join certDb 35375 35376 35377 r35375 r35376))))))) (OptReplay.join certDb 35377 35427 35477 (OptReplay.join certDb 35377 35402 35427 (OptReplay.join certDb 35377 35389 35402 (OptReplay.join certDb 35377 35383 35389 (OptReplay.join certDb 35377 35380 35383 (OptReplay.join certDb 35377 35378 35380 r35377 (OptReplay.join certDb 35378 35379 35380 r35378 r35379)) (OptReplay.join certDb 35380 35381 35383 r35380 (OptReplay.join certDb 35381 35382 35383 r35381 r35382))) (OptReplay.join certDb 35383 35386 35389 (OptReplay.join certDb 35383 35384 35386 r35383 (OptReplay.join certDb 35384 35385 35386 r35384 r35385)) (OptReplay.join certDb 35386 35387 35389 r35386 (OptReplay.join certDb 35387 35388 35389 r35387 r35388)))) (OptReplay.join certDb 35389 35395 35402 (OptReplay.join certDb 35389 35392 35395 (OptReplay.join certDb 35389 35390 35392 r35389 (OptReplay.join certDb 35390 35391 35392 r35390 r35391)) (OptReplay.join certDb 35392 35393 35395 r35392 (OptReplay.join certDb 35393 35394 35395 r35393 r35394))) (OptReplay.join certDb 35395 35398 35402 (OptReplay.join certDb 35395 35396 35398 r35395 (OptReplay.join certDb 35396 35397 35398 r35396 r35397)) (OptReplay.join certDb 35398 35400 35402 (OptReplay.join certDb 35398 35399 35400 r35398 r35399) (OptReplay.join certDb 35400 35401 35402 r35400 r35401))))) (OptReplay.join certDb 35402 35414 35427 (OptReplay.join certDb 35402 35408 35414 (OptReplay.join certDb 35402 35405 35408 (OptReplay.join certDb 35402 35403 35405 r35402 (OptReplay.join certDb 35403 35404 35405 r35403 r35404)) (OptReplay.join certDb 35405 35406 35408 r35405 (OptReplay.join certDb 35406 35407 35408 r35406 r35407))) (OptReplay.join certDb 35408 35411 35414 (OptReplay.join certDb 35408 35409 35411 r35408 (OptReplay.join certDb 35409 35410 35411 r35409 r35410)) (OptReplay.join certDb 35411 35412 35414 r35411 (OptReplay.join certDb 35412 35413 35414 r35412 r35413)))) (OptReplay.join certDb 35414 35420 35427 (OptReplay.join certDb 35414 35417 35420 (OptReplay.join certDb 35414 35415 35417 r35414 (OptReplay.join certDb 35415 35416 35417 r35415 r35416)) (OptReplay.join certDb 35417 35418 35420 r35417 (OptReplay.join certDb 35418 35419 35420 r35418 r35419))) (OptReplay.join certDb 35420 35423 35427 (OptReplay.join certDb 35420 35421 35423 r35420 (OptReplay.join certDb 35421 35422 35423 r35421 r35422)) (OptReplay.join certDb 35423 35425 35427 (OptReplay.join certDb 35423 35424 35425 r35423 r35424) (OptReplay.join certDb 35425 35426 35427 r35425 r35426)))))) (OptReplay.join certDb 35427 35452 35477 (OptReplay.join certDb 35427 35439 35452 (OptReplay.join certDb 35427 35433 35439 (OptReplay.join certDb 35427 35430 35433 (OptReplay.join certDb 35427 35428 35430 r35427 (OptReplay.join certDb 35428 35429 35430 r35428 r35429)) (OptReplay.join certDb 35430 35431 35433 r35430 (OptReplay.join certDb 35431 35432 35433 r35431 r35432))) (OptReplay.join certDb 35433 35436 35439 (OptReplay.join certDb 35433 35434 35436 r35433 (OptReplay.join certDb 35434 35435 35436 r35434 r35435)) (OptReplay.join certDb 35436 35437 35439 r35436 (OptReplay.join certDb 35437 35438 35439 r35437 r35438)))) (OptReplay.join certDb 35439 35445 35452 (OptReplay.join certDb 35439 35442 35445 (OptReplay.join certDb 35439 35440 35442 r35439 (OptReplay.join certDb 35440 35441 35442 r35440 r35441)) (OptReplay.join certDb 35442 35443 35445 r35442 (OptReplay.join certDb 35443 35444 35445 r35443 r35444))) (OptReplay.join certDb 35445 35448 35452 (OptReplay.join certDb 35445 35446 35448 r35445 (OptReplay.join certDb 35446 35447 35448 r35446 r35447)) (OptReplay.join certDb 35448 35450 35452 (OptReplay.join certDb 35448 35449 35450 r35448 r35449) (OptReplay.join certDb 35450 35451 35452 r35450 r35451))))) (OptReplay.join certDb 35452 35464 35477 (OptReplay.join certDb 35452 35458 35464 (OptReplay.join certDb 35452 35455 35458 (OptReplay.join certDb 35452 35453 35455 r35452 (OptReplay.join certDb 35453 35454 35455 r35453 r35454)) (OptReplay.join certDb 35455 35456 35458 r35455 (OptReplay.join certDb 35456 35457 35458 r35456 r35457))) (OptReplay.join certDb 35458 35461 35464 (OptReplay.join certDb 35458 35459 35461 r35458 (OptReplay.join certDb 35459 35460 35461 r35459 r35460)) (OptReplay.join certDb 35461 35462 35464 r35461 (OptReplay.join certDb 35462 35463 35464 r35462 r35463)))) (OptReplay.join certDb 35464 35470 35477 (OptReplay.join certDb 35464 35467 35470 (OptReplay.join certDb 35464 35465 35467 r35464 (OptReplay.join certDb 35465 35466 35467 r35465 r35466)) (OptReplay.join certDb 35467 35468 35470 r35467 (OptReplay.join certDb 35468 35469 35470 r35468 r35469))) (OptReplay.join certDb 35470 35473 35477 (OptReplay.join certDb 35470 35471 35473 r35470 (OptReplay.join certDb 35471 35472 35473 r35471 r35472)) (OptReplay.join certDb 35473 35475 35477 (OptReplay.join certDb 35473 35474 35475 r35473 r35474) (OptReplay.join certDb 35475 35476 35477 r35475 r35476)))))))) (OptReplay.join certDb 35477 35577 35677 (OptReplay.join certDb 35477 35527 35577 (OptReplay.join certDb 35477 35502 35527 (OptReplay.join certDb 35477 35489 35502 (OptReplay.join certDb 35477 35483 35489 (OptReplay.join certDb 35477 35480 35483 (OptReplay.join certDb 35477 35478 35480 r35477 (OptReplay.join certDb 35478 35479 35480 r35478 r35479)) (OptReplay.join certDb 35480 35481 35483 r35480 (OptReplay.join certDb 35481 35482 35483 r35481 r35482))) (OptReplay.join certDb 35483 35486 35489 (OptReplay.join certDb 35483 35484 35486 r35483 (OptReplay.join certDb 35484 35485 35486 r35484 r35485)) (OptReplay.join certDb 35486 35487 35489 r35486 (OptReplay.join certDb 35487 35488 35489 r35487 r35488)))) (OptReplay.join certDb 35489 35495 35502 (OptReplay.join certDb 35489 35492 35495 (OptReplay.join certDb 35489 35490 35492 r35489 (OptReplay.join certDb 35490 35491 35492 r35490 r35491)) (OptReplay.join certDb 35492 35493 35495 r35492 (OptReplay.join certDb 35493 35494 35495 r35493 r35494))) (OptReplay.join certDb 35495 35498 35502 (OptReplay.join certDb 35495 35496 35498 r35495 (OptReplay.join certDb 35496 35497 35498 r35496 r35497)) (OptReplay.join certDb 35498 35500 35502 (OptReplay.join certDb 35498 35499 35500 r35498 r35499) (OptReplay.join certDb 35500 35501 35502 r35500 r35501))))) (OptReplay.join certDb 35502 35514 35527 (OptReplay.join certDb 35502 35508 35514 (OptReplay.join certDb 35502 35505 35508 (OptReplay.join certDb 35502 35503 35505 r35502 (OptReplay.join certDb 35503 35504 35505 r35503 r35504)) (OptReplay.join certDb 35505 35506 35508 r35505 (OptReplay.join certDb 35506 35507 35508 r35506 r35507))) (OptReplay.join certDb 35508 35511 35514 (OptReplay.join certDb 35508 35509 35511 r35508 (OptReplay.join certDb 35509 35510 35511 r35509 r35510)) (OptReplay.join certDb 35511 35512 35514 r35511 (OptReplay.join certDb 35512 35513 35514 r35512 r35513)))) (OptReplay.join certDb 35514 35520 35527 (OptReplay.join certDb 35514 35517 35520 (OptReplay.join certDb 35514 35515 35517 r35514 (OptReplay.join certDb 35515 35516 35517 r35515 r35516)) (OptReplay.join certDb 35517 35518 35520 r35517 (OptReplay.join certDb 35518 35519 35520 r35518 r35519))) (OptReplay.join certDb 35520 35523 35527 (OptReplay.join certDb 35520 35521 35523 r35520 (OptReplay.join certDb 35521 35522 35523 r35521 r35522)) (OptReplay.join certDb 35523 35525 35527 (OptReplay.join certDb 35523 35524 35525 r35523 r35524) (OptReplay.join certDb 35525 35526 35527 r35525 r35526)))))) (OptReplay.join certDb 35527 35552 35577 (OptReplay.join certDb 35527 35539 35552 (OptReplay.join certDb 35527 35533 35539 (OptReplay.join certDb 35527 35530 35533 (OptReplay.join certDb 35527 35528 35530 r35527 (OptReplay.join certDb 35528 35529 35530 r35528 r35529)) (OptReplay.join certDb 35530 35531 35533 r35530 (OptReplay.join certDb 35531 35532 35533 r35531 r35532))) (OptReplay.join certDb 35533 35536 35539 (OptReplay.join certDb 35533 35534 35536 r35533 (OptReplay.join certDb 35534 35535 35536 r35534 r35535)) (OptReplay.join certDb 35536 35537 35539 r35536 (OptReplay.join certDb 35537 35538 35539 r35537 r35538)))) (OptReplay.join certDb 35539 35545 35552 (OptReplay.join certDb 35539 35542 35545 (OptReplay.join certDb 35539 35540 35542 r35539 (OptReplay.join certDb 35540 35541 35542 r35540 r35541)) (OptReplay.join certDb 35542 35543 35545 r35542 (OptReplay.join certDb 35543 35544 35545 r35543 r35544))) (OptReplay.join certDb 35545 35548 35552 (OptReplay.join certDb 35545 35546 35548 r35545 (OptReplay.join certDb 35546 35547 35548 r35546 r35547)) (OptReplay.join certDb 35548 35550 35552 (OptReplay.join certDb 35548 35549 35550 r35548 r35549) (OptReplay.join certDb 35550 35551 35552 r35550 r35551))))) (OptReplay.join certDb 35552 35564 35577 (OptReplay.join certDb 35552 35558 35564 (OptReplay.join certDb 35552 35555 35558 (OptReplay.join certDb 35552 35553 35555 r35552 (OptReplay.join certDb 35553 35554 35555 r35553 r35554)) (OptReplay.join certDb 35555 35556 35558 r35555 (OptReplay.join certDb 35556 35557 35558 r35556 r35557))) (OptReplay.join certDb 35558 35561 35564 (OptReplay.join certDb 35558 35559 35561 r35558 (OptReplay.join certDb 35559 35560 35561 r35559 r35560)) (OptReplay.join certDb 35561 35562 35564 r35561 (OptReplay.join certDb 35562 35563 35564 r35562 r35563)))) (OptReplay.join certDb 35564 35570 35577 (OptReplay.join certDb 35564 35567 35570 (OptReplay.join certDb 35564 35565 35567 r35564 (OptReplay.join certDb 35565 35566 35567 r35565 r35566)) (OptReplay.join certDb 35567 35568 35570 r35567 (OptReplay.join certDb 35568 35569 35570 r35568 r35569))) (OptReplay.join certDb 35570 35573 35577 (OptReplay.join certDb 35570 35571 35573 r35570 (OptReplay.join certDb 35571 35572 35573 r35571 r35572)) (OptReplay.join certDb 35573 35575 35577 (OptReplay.join certDb 35573 35574 35575 r35573 r35574) (OptReplay.join certDb 35575 35576 35577 r35575 r35576))))))) (OptReplay.join certDb 35577 35627 35677 (OptReplay.join certDb 35577 35602 35627 (OptReplay.join certDb 35577 35589 35602 (OptReplay.join certDb 35577 35583 35589 (OptReplay.join certDb 35577 35580 35583 (OptReplay.join certDb 35577 35578 35580 r35577 (OptReplay.join certDb 35578 35579 35580 r35578 r35579)) (OptReplay.join certDb 35580 35581 35583 r35580 (OptReplay.join certDb 35581 35582 35583 r35581 r35582))) (OptReplay.join certDb 35583 35586 35589 (OptReplay.join certDb 35583 35584 35586 r35583 (OptReplay.join certDb 35584 35585 35586 r35584 r35585)) (OptReplay.join certDb 35586 35587 35589 r35586 (OptReplay.join certDb 35587 35588 35589 r35587 r35588)))) (OptReplay.join certDb 35589 35595 35602 (OptReplay.join certDb 35589 35592 35595 (OptReplay.join certDb 35589 35590 35592 r35589 (OptReplay.join certDb 35590 35591 35592 r35590 r35591)) (OptReplay.join certDb 35592 35593 35595 r35592 (OptReplay.join certDb 35593 35594 35595 r35593 r35594))) (OptReplay.join certDb 35595 35598 35602 (OptReplay.join certDb 35595 35596 35598 r35595 (OptReplay.join certDb 35596 35597 35598 r35596 r35597)) (OptReplay.join certDb 35598 35600 35602 (OptReplay.join certDb 35598 35599 35600 r35598 r35599) (OptReplay.join certDb 35600 35601 35602 r35600 r35601))))) (OptReplay.join certDb 35602 35614 35627 (OptReplay.join certDb 35602 35608 35614 (OptReplay.join certDb 35602 35605 35608 (OptReplay.join certDb 35602 35603 35605 r35602 (OptReplay.join certDb 35603 35604 35605 r35603 r35604)) (OptReplay.join certDb 35605 35606 35608 r35605 (OptReplay.join certDb 35606 35607 35608 r35606 r35607))) (OptReplay.join certDb 35608 35611 35614 (OptReplay.join certDb 35608 35609 35611 r35608 (OptReplay.join certDb 35609 35610 35611 r35609 r35610)) (OptReplay.join certDb 35611 35612 35614 r35611 (OptReplay.join certDb 35612 35613 35614 r35612 r35613)))) (OptReplay.join certDb 35614 35620 35627 (OptReplay.join certDb 35614 35617 35620 (OptReplay.join certDb 35614 35615 35617 r35614 (OptReplay.join certDb 35615 35616 35617 r35615 r35616)) (OptReplay.join certDb 35617 35618 35620 r35617 (OptReplay.join certDb 35618 35619 35620 r35618 r35619))) (OptReplay.join certDb 35620 35623 35627 (OptReplay.join certDb 35620 35621 35623 r35620 (OptReplay.join certDb 35621 35622 35623 r35621 r35622)) (OptReplay.join certDb 35623 35625 35627 (OptReplay.join certDb 35623 35624 35625 r35623 r35624) (OptReplay.join certDb 35625 35626 35627 r35625 r35626)))))) (OptReplay.join certDb 35627 35652 35677 (OptReplay.join certDb 35627 35639 35652 (OptReplay.join certDb 35627 35633 35639 (OptReplay.join certDb 35627 35630 35633 (OptReplay.join certDb 35627 35628 35630 r35627 (OptReplay.join certDb 35628 35629 35630 r35628 r35629)) (OptReplay.join certDb 35630 35631 35633 r35630 (OptReplay.join certDb 35631 35632 35633 r35631 r35632))) (OptReplay.join certDb 35633 35636 35639 (OptReplay.join certDb 35633 35634 35636 r35633 (OptReplay.join certDb 35634 35635 35636 r35634 r35635)) (OptReplay.join certDb 35636 35637 35639 r35636 (OptReplay.join certDb 35637 35638 35639 r35637 r35638)))) (OptReplay.join certDb 35639 35645 35652 (OptReplay.join certDb 35639 35642 35645 (OptReplay.join certDb 35639 35640 35642 r35639 (OptReplay.join certDb 35640 35641 35642 r35640 r35641)) (OptReplay.join certDb 35642 35643 35645 r35642 (OptReplay.join certDb 35643 35644 35645 r35643 r35644))) (OptReplay.join certDb 35645 35648 35652 (OptReplay.join certDb 35645 35646 35648 r35645 (OptReplay.join certDb 35646 35647 35648 r35646 r35647)) (OptReplay.join certDb 35648 35650 35652 (OptReplay.join certDb 35648 35649 35650 r35648 r35649) (OptReplay.join certDb 35650 35651 35652 r35650 r35651))))) (OptReplay.join certDb 35652 35664 35677 (OptReplay.join certDb 35652 35658 35664 (OptReplay.join certDb 35652 35655 35658 (OptReplay.join certDb 35652 35653 35655 r35652 (OptReplay.join certDb 35653 35654 35655 r35653 r35654)) (OptReplay.join certDb 35655 35656 35658 r35655 (OptReplay.join certDb 35656 35657 35658 r35656 r35657))) (OptReplay.join certDb 35658 35661 35664 (OptReplay.join certDb 35658 35659 35661 r35658 (OptReplay.join certDb 35659 35660 35661 r35659 r35660)) (OptReplay.join certDb 35661 35662 35664 r35661 (OptReplay.join certDb 35662 35663 35664 r35662 r35663)))) (OptReplay.join certDb 35664 35670 35677 (OptReplay.join certDb 35664 35667 35670 (OptReplay.join certDb 35664 35665 35667 r35664 (OptReplay.join certDb 35665 35666 35667 r35665 r35666)) (OptReplay.join certDb 35667 35668 35670 r35667 (OptReplay.join certDb 35668 35669 35670 r35668 r35669))) (OptReplay.join certDb 35670 35673 35677 (OptReplay.join certDb 35670 35671 35673 r35670 (OptReplay.join certDb 35671 35672 35673 r35671 r35672)) (OptReplay.join certDb 35673 35675 35677 (OptReplay.join certDb 35673 35674 35675 r35673 r35674) (OptReplay.join certDb 35675 35676 35677 r35675 r35676))))))))) (OptReplay.join certDb 35677 35877 36077 (OptReplay.join certDb 35677 35777 35877 (OptReplay.join certDb 35677 35727 35777 (OptReplay.join certDb 35677 35702 35727 (OptReplay.join certDb 35677 35689 35702 (OptReplay.join certDb 35677 35683 35689 (OptReplay.join certDb 35677 35680 35683 (OptReplay.join certDb 35677 35678 35680 r35677 (OptReplay.join certDb 35678 35679 35680 r35678 r35679)) (OptReplay.join certDb 35680 35681 35683 r35680 (OptReplay.join certDb 35681 35682 35683 r35681 r35682))) (OptReplay.join certDb 35683 35686 35689 (OptReplay.join certDb 35683 35684 35686 r35683 (OptReplay.join certDb 35684 35685 35686 r35684 r35685)) (OptReplay.join certDb 35686 35687 35689 r35686 (OptReplay.join certDb 35687 35688 35689 r35687 r35688)))) (OptReplay.join certDb 35689 35695 35702 (OptReplay.join certDb 35689 35692 35695 (OptReplay.join certDb 35689 35690 35692 r35689 (OptReplay.join certDb 35690 35691 35692 r35690 r35691)) (OptReplay.join certDb 35692 35693 35695 r35692 (OptReplay.join certDb 35693 35694 35695 r35693 r35694))) (OptReplay.join certDb 35695 35698 35702 (OptReplay.join certDb 35695 35696 35698 r35695 (OptReplay.join certDb 35696 35697 35698 r35696 r35697)) (OptReplay.join certDb 35698 35700 35702 (OptReplay.join certDb 35698 35699 35700 r35698 r35699) (OptReplay.join certDb 35700 35701 35702 r35700 r35701))))) (OptReplay.join certDb 35702 35714 35727 (OptReplay.join certDb 35702 35708 35714 (OptReplay.join certDb 35702 35705 35708 (OptReplay.join certDb 35702 35703 35705 r35702 (OptReplay.join certDb 35703 35704 35705 r35703 r35704)) (OptReplay.join certDb 35705 35706 35708 r35705 (OptReplay.join certDb 35706 35707 35708 r35706 r35707))) (OptReplay.join certDb 35708 35711 35714 (OptReplay.join certDb 35708 35709 35711 r35708 (OptReplay.join certDb 35709 35710 35711 r35709 r35710)) (OptReplay.join certDb 35711 35712 35714 r35711 (OptReplay.join certDb 35712 35713 35714 r35712 r35713)))) (OptReplay.join certDb 35714 35720 35727 (OptReplay.join certDb 35714 35717 35720 (OptReplay.join certDb 35714 35715 35717 r35714 (OptReplay.join certDb 35715 35716 35717 r35715 r35716)) (OptReplay.join certDb 35717 35718 35720 r35717 (OptReplay.join certDb 35718 35719 35720 r35718 r35719))) (OptReplay.join certDb 35720 35723 35727 (OptReplay.join certDb 35720 35721 35723 r35720 (OptReplay.join certDb 35721 35722 35723 r35721 r35722)) (OptReplay.join certDb 35723 35725 35727 (OptReplay.join certDb 35723 35724 35725 r35723 r35724) (OptReplay.join certDb 35725 35726 35727 r35725 r35726)))))) (OptReplay.join certDb 35727 35752 35777 (OptReplay.join certDb 35727 35739 35752 (OptReplay.join certDb 35727 35733 35739 (OptReplay.join certDb 35727 35730 35733 (OptReplay.join certDb 35727 35728 35730 r35727 (OptReplay.join certDb 35728 35729 35730 r35728 r35729)) (OptReplay.join certDb 35730 35731 35733 r35730 (OptReplay.join certDb 35731 35732 35733 r35731 r35732))) (OptReplay.join certDb 35733 35736 35739 (OptReplay.join certDb 35733 35734 35736 r35733 (OptReplay.join certDb 35734 35735 35736 r35734 r35735)) (OptReplay.join certDb 35736 35737 35739 r35736 (OptReplay.join certDb 35737 35738 35739 r35737 r35738)))) (OptReplay.join certDb 35739 35745 35752 (OptReplay.join certDb 35739 35742 35745 (OptReplay.join certDb 35739 35740 35742 r35739 (OptReplay.join certDb 35740 35741 35742 r35740 r35741)) (OptReplay.join certDb 35742 35743 35745 r35742 (OptReplay.join certDb 35743 35744 35745 r35743 r35744))) (OptReplay.join certDb 35745 35748 35752 (OptReplay.join certDb 35745 35746 35748 r35745 (OptReplay.join certDb 35746 35747 35748 r35746 r35747)) (OptReplay.join certDb 35748 35750 35752 (OptReplay.join certDb 35748 35749 35750 r35748 r35749) (OptReplay.join certDb 35750 35751 35752 r35750 r35751))))) (OptReplay.join certDb 35752 35764 35777 (OptReplay.join certDb 35752 35758 35764 (OptReplay.join certDb 35752 35755 35758 (OptReplay.join certDb 35752 35753 35755 r35752 (OptReplay.join certDb 35753 35754 35755 r35753 r35754)) (OptReplay.join certDb 35755 35756 35758 r35755 (OptReplay.join certDb 35756 35757 35758 r35756 r35757))) (OptReplay.join certDb 35758 35761 35764 (OptReplay.join certDb 35758 35759 35761 r35758 (OptReplay.join certDb 35759 35760 35761 r35759 r35760)) (OptReplay.join certDb 35761 35762 35764 r35761 (OptReplay.join certDb 35762 35763 35764 r35762 r35763)))) (OptReplay.join certDb 35764 35770 35777 (OptReplay.join certDb 35764 35767 35770 (OptReplay.join certDb 35764 35765 35767 r35764 (OptReplay.join certDb 35765 35766 35767 r35765 r35766)) (OptReplay.join certDb 35767 35768 35770 r35767 (OptReplay.join certDb 35768 35769 35770 r35768 r35769))) (OptReplay.join certDb 35770 35773 35777 (OptReplay.join certDb 35770 35771 35773 r35770 (OptReplay.join certDb 35771 35772 35773 r35771 r35772)) (OptReplay.join certDb 35773 35775 35777 (OptReplay.join certDb 35773 35774 35775 r35773 r35774) (OptReplay.join certDb 35775 35776 35777 r35775 r35776))))))) (OptReplay.join certDb 35777 35827 35877 (OptReplay.join certDb 35777 35802 35827 (OptReplay.join certDb 35777 35789 35802 (OptReplay.join certDb 35777 35783 35789 (OptReplay.join certDb 35777 35780 35783 (OptReplay.join certDb 35777 35778 35780 r35777 (OptReplay.join certDb 35778 35779 35780 r35778 r35779)) (OptReplay.join certDb 35780 35781 35783 r35780 (OptReplay.join certDb 35781 35782 35783 r35781 r35782))) (OptReplay.join certDb 35783 35786 35789 (OptReplay.join certDb 35783 35784 35786 r35783 (OptReplay.join certDb 35784 35785 35786 r35784 r35785)) (OptReplay.join certDb 35786 35787 35789 r35786 (OptReplay.join certDb 35787 35788 35789 r35787 r35788)))) (OptReplay.join certDb 35789 35795 35802 (OptReplay.join certDb 35789 35792 35795 (OptReplay.join certDb 35789 35790 35792 r35789 (OptReplay.join certDb 35790 35791 35792 r35790 r35791)) (OptReplay.join certDb 35792 35793 35795 r35792 (OptReplay.join certDb 35793 35794 35795 r35793 r35794))) (OptReplay.join certDb 35795 35798 35802 (OptReplay.join certDb 35795 35796 35798 r35795 (OptReplay.join certDb 35796 35797 35798 r35796 r35797)) (OptReplay.join certDb 35798 35800 35802 (OptReplay.join certDb 35798 35799 35800 r35798 r35799) (OptReplay.join certDb 35800 35801 35802 r35800 r35801))))) (OptReplay.join certDb 35802 35814 35827 (OptReplay.join certDb 35802 35808 35814 (OptReplay.join certDb 35802 35805 35808 (OptReplay.join certDb 35802 35803 35805 r35802 (OptReplay.join certDb 35803 35804 35805 r35803 r35804)) (OptReplay.join certDb 35805 35806 35808 r35805 (OptReplay.join certDb 35806 35807 35808 r35806 r35807))) (OptReplay.join certDb 35808 35811 35814 (OptReplay.join certDb 35808 35809 35811 r35808 (OptReplay.join certDb 35809 35810 35811 r35809 r35810)) (OptReplay.join certDb 35811 35812 35814 r35811 (OptReplay.join certDb 35812 35813 35814 r35812 r35813)))) (OptReplay.join certDb 35814 35820 35827 (OptReplay.join certDb 35814 35817 35820 (OptReplay.join certDb 35814 35815 35817 r35814 (OptReplay.join certDb 35815 35816 35817 r35815 r35816)) (OptReplay.join certDb 35817 35818 35820 r35817 (OptReplay.join certDb 35818 35819 35820 r35818 r35819))) (OptReplay.join certDb 35820 35823 35827 (OptReplay.join certDb 35820 35821 35823 r35820 (OptReplay.join certDb 35821 35822 35823 r35821 r35822)) (OptReplay.join certDb 35823 35825 35827 (OptReplay.join certDb 35823 35824 35825 r35823 r35824) (OptReplay.join certDb 35825 35826 35827 r35825 r35826)))))) (OptReplay.join certDb 35827 35852 35877 (OptReplay.join certDb 35827 35839 35852 (OptReplay.join certDb 35827 35833 35839 (OptReplay.join certDb 35827 35830 35833 (OptReplay.join certDb 35827 35828 35830 r35827 (OptReplay.join certDb 35828 35829 35830 r35828 r35829)) (OptReplay.join certDb 35830 35831 35833 r35830 (OptReplay.join certDb 35831 35832 35833 r35831 r35832))) (OptReplay.join certDb 35833 35836 35839 (OptReplay.join certDb 35833 35834 35836 r35833 (OptReplay.join certDb 35834 35835 35836 r35834 r35835)) (OptReplay.join certDb 35836 35837 35839 r35836 (OptReplay.join certDb 35837 35838 35839 r35837 r35838)))) (OptReplay.join certDb 35839 35845 35852 (OptReplay.join certDb 35839 35842 35845 (OptReplay.join certDb 35839 35840 35842 r35839 (OptReplay.join certDb 35840 35841 35842 r35840 r35841)) (OptReplay.join certDb 35842 35843 35845 r35842 (OptReplay.join certDb 35843 35844 35845 r35843 r35844))) (OptReplay.join certDb 35845 35848 35852 (OptReplay.join certDb 35845 35846 35848 r35845 (OptReplay.join certDb 35846 35847 35848 r35846 r35847)) (OptReplay.join certDb 35848 35850 35852 (OptReplay.join certDb 35848 35849 35850 r35848 r35849) (OptReplay.join certDb 35850 35851 35852 r35850 r35851))))) (OptReplay.join certDb 35852 35864 35877 (OptReplay.join certDb 35852 35858 35864 (OptReplay.join certDb 35852 35855 35858 (OptReplay.join certDb 35852 35853 35855 r35852 (OptReplay.join certDb 35853 35854 35855 r35853 r35854)) (OptReplay.join certDb 35855 35856 35858 r35855 (OptReplay.join certDb 35856 35857 35858 r35856 r35857))) (OptReplay.join certDb 35858 35861 35864 (OptReplay.join certDb 35858 35859 35861 r35858 (OptReplay.join certDb 35859 35860 35861 r35859 r35860)) (OptReplay.join certDb 35861 35862 35864 r35861 (OptReplay.join certDb 35862 35863 35864 r35862 r35863)))) (OptReplay.join certDb 35864 35870 35877 (OptReplay.join certDb 35864 35867 35870 (OptReplay.join certDb 35864 35865 35867 r35864 (OptReplay.join certDb 35865 35866 35867 r35865 r35866)) (OptReplay.join certDb 35867 35868 35870 r35867 (OptReplay.join certDb 35868 35869 35870 r35868 r35869))) (OptReplay.join certDb 35870 35873 35877 (OptReplay.join certDb 35870 35871 35873 r35870 (OptReplay.join certDb 35871 35872 35873 r35871 r35872)) (OptReplay.join certDb 35873 35875 35877 (OptReplay.join certDb 35873 35874 35875 r35873 r35874) (OptReplay.join certDb 35875 35876 35877 r35875 r35876)))))))) (OptReplay.join certDb 35877 35977 36077 (OptReplay.join certDb 35877 35927 35977 (OptReplay.join certDb 35877 35902 35927 (OptReplay.join certDb 35877 35889 35902 (OptReplay.join certDb 35877 35883 35889 (OptReplay.join certDb 35877 35880 35883 (OptReplay.join certDb 35877 35878 35880 r35877 (OptReplay.join certDb 35878 35879 35880 r35878 r35879)) (OptReplay.join certDb 35880 35881 35883 r35880 (OptReplay.join certDb 35881 35882 35883 r35881 r35882))) (OptReplay.join certDb 35883 35886 35889 (OptReplay.join certDb 35883 35884 35886 r35883 (OptReplay.join certDb 35884 35885 35886 r35884 r35885)) (OptReplay.join certDb 35886 35887 35889 r35886 (OptReplay.join certDb 35887 35888 35889 r35887 r35888)))) (OptReplay.join certDb 35889 35895 35902 (OptReplay.join certDb 35889 35892 35895 (OptReplay.join certDb 35889 35890 35892 r35889 (OptReplay.join certDb 35890 35891 35892 r35890 r35891)) (OptReplay.join certDb 35892 35893 35895 r35892 (OptReplay.join certDb 35893 35894 35895 r35893 r35894))) (OptReplay.join certDb 35895 35898 35902 (OptReplay.join certDb 35895 35896 35898 r35895 (OptReplay.join certDb 35896 35897 35898 r35896 r35897)) (OptReplay.join certDb 35898 35900 35902 (OptReplay.join certDb 35898 35899 35900 r35898 r35899) (OptReplay.join certDb 35900 35901 35902 r35900 r35901))))) (OptReplay.join certDb 35902 35914 35927 (OptReplay.join certDb 35902 35908 35914 (OptReplay.join certDb 35902 35905 35908 (OptReplay.join certDb 35902 35903 35905 r35902 (OptReplay.join certDb 35903 35904 35905 r35903 r35904)) (OptReplay.join certDb 35905 35906 35908 r35905 (OptReplay.join certDb 35906 35907 35908 r35906 r35907))) (OptReplay.join certDb 35908 35911 35914 (OptReplay.join certDb 35908 35909 35911 r35908 (OptReplay.join certDb 35909 35910 35911 r35909 r35910)) (OptReplay.join certDb 35911 35912 35914 r35911 (OptReplay.join certDb 35912 35913 35914 r35912 r35913)))) (OptReplay.join certDb 35914 35920 35927 (OptReplay.join certDb 35914 35917 35920 (OptReplay.join certDb 35914 35915 35917 r35914 (OptReplay.join certDb 35915 35916 35917 r35915 r35916)) (OptReplay.join certDb 35917 35918 35920 r35917 (OptReplay.join certDb 35918 35919 35920 r35918 r35919))) (OptReplay.join certDb 35920 35923 35927 (OptReplay.join certDb 35920 35921 35923 r35920 (OptReplay.join certDb 35921 35922 35923 r35921 r35922)) (OptReplay.join certDb 35923 35925 35927 (OptReplay.join certDb 35923 35924 35925 r35923 r35924) (OptReplay.join certDb 35925 35926 35927 r35925 r35926)))))) (OptReplay.join certDb 35927 35952 35977 (OptReplay.join certDb 35927 35939 35952 (OptReplay.join certDb 35927 35933 35939 (OptReplay.join certDb 35927 35930 35933 (OptReplay.join certDb 35927 35928 35930 r35927 (OptReplay.join certDb 35928 35929 35930 r35928 r35929)) (OptReplay.join certDb 35930 35931 35933 r35930 (OptReplay.join certDb 35931 35932 35933 r35931 r35932))) (OptReplay.join certDb 35933 35936 35939 (OptReplay.join certDb 35933 35934 35936 r35933 (OptReplay.join certDb 35934 35935 35936 r35934 r35935)) (OptReplay.join certDb 35936 35937 35939 r35936 (OptReplay.join certDb 35937 35938 35939 r35937 r35938)))) (OptReplay.join certDb 35939 35945 35952 (OptReplay.join certDb 35939 35942 35945 (OptReplay.join certDb 35939 35940 35942 r35939 (OptReplay.join certDb 35940 35941 35942 r35940 r35941)) (OptReplay.join certDb 35942 35943 35945 r35942 (OptReplay.join certDb 35943 35944 35945 r35943 r35944))) (OptReplay.join certDb 35945 35948 35952 (OptReplay.join certDb 35945 35946 35948 r35945 (OptReplay.join certDb 35946 35947 35948 r35946 r35947)) (OptReplay.join certDb 35948 35950 35952 (OptReplay.join certDb 35948 35949 35950 r35948 r35949) (OptReplay.join certDb 35950 35951 35952 r35950 r35951))))) (OptReplay.join certDb 35952 35964 35977 (OptReplay.join certDb 35952 35958 35964 (OptReplay.join certDb 35952 35955 35958 (OptReplay.join certDb 35952 35953 35955 r35952 (OptReplay.join certDb 35953 35954 35955 r35953 r35954)) (OptReplay.join certDb 35955 35956 35958 r35955 (OptReplay.join certDb 35956 35957 35958 r35956 r35957))) (OptReplay.join certDb 35958 35961 35964 (OptReplay.join certDb 35958 35959 35961 r35958 (OptReplay.join certDb 35959 35960 35961 r35959 r35960)) (OptReplay.join certDb 35961 35962 35964 r35961 (OptReplay.join certDb 35962 35963 35964 r35962 r35963)))) (OptReplay.join certDb 35964 35970 35977 (OptReplay.join certDb 35964 35967 35970 (OptReplay.join certDb 35964 35965 35967 r35964 (OptReplay.join certDb 35965 35966 35967 r35965 r35966)) (OptReplay.join certDb 35967 35968 35970 r35967 (OptReplay.join certDb 35968 35969 35970 r35968 r35969))) (OptReplay.join certDb 35970 35973 35977 (OptReplay.join certDb 35970 35971 35973 r35970 (OptReplay.join certDb 35971 35972 35973 r35971 r35972)) (OptReplay.join certDb 35973 35975 35977 (OptReplay.join certDb 35973 35974 35975 r35973 r35974) (OptReplay.join certDb 35975 35976 35977 r35975 r35976))))))) (OptReplay.join certDb 35977 36027 36077 (OptReplay.join certDb 35977 36002 36027 (OptReplay.join certDb 35977 35989 36002 (OptReplay.join certDb 35977 35983 35989 (OptReplay.join certDb 35977 35980 35983 (OptReplay.join certDb 35977 35978 35980 r35977 (OptReplay.join certDb 35978 35979 35980 r35978 r35979)) (OptReplay.join certDb 35980 35981 35983 r35980 (OptReplay.join certDb 35981 35982 35983 r35981 r35982))) (OptReplay.join certDb 35983 35986 35989 (OptReplay.join certDb 35983 35984 35986 r35983 (OptReplay.join certDb 35984 35985 35986 r35984 r35985)) (OptReplay.join certDb 35986 35987 35989 r35986 (OptReplay.join certDb 35987 35988 35989 r35987 r35988)))) (OptReplay.join certDb 35989 35995 36002 (OptReplay.join certDb 35989 35992 35995 (OptReplay.join certDb 35989 35990 35992 r35989 (OptReplay.join certDb 35990 35991 35992 r35990 r35991)) (OptReplay.join certDb 35992 35993 35995 r35992 (OptReplay.join certDb 35993 35994 35995 r35993 r35994))) (OptReplay.join certDb 35995 35998 36002 (OptReplay.join certDb 35995 35996 35998 r35995 (OptReplay.join certDb 35996 35997 35998 r35996 r35997)) (OptReplay.join certDb 35998 36000 36002 (OptReplay.join certDb 35998 35999 36000 r35998 r35999) (OptReplay.join certDb 36000 36001 36002 r36000 r36001))))) (OptReplay.join certDb 36002 36014 36027 (OptReplay.join certDb 36002 36008 36014 (OptReplay.join certDb 36002 36005 36008 (OptReplay.join certDb 36002 36003 36005 r36002 (OptReplay.join certDb 36003 36004 36005 r36003 r36004)) (OptReplay.join certDb 36005 36006 36008 r36005 (OptReplay.join certDb 36006 36007 36008 r36006 r36007))) (OptReplay.join certDb 36008 36011 36014 (OptReplay.join certDb 36008 36009 36011 r36008 (OptReplay.join certDb 36009 36010 36011 r36009 r36010)) (OptReplay.join certDb 36011 36012 36014 r36011 (OptReplay.join certDb 36012 36013 36014 r36012 r36013)))) (OptReplay.join certDb 36014 36020 36027 (OptReplay.join certDb 36014 36017 36020 (OptReplay.join certDb 36014 36015 36017 r36014 (OptReplay.join certDb 36015 36016 36017 r36015 r36016)) (OptReplay.join certDb 36017 36018 36020 r36017 (OptReplay.join certDb 36018 36019 36020 r36018 r36019))) (OptReplay.join certDb 36020 36023 36027 (OptReplay.join certDb 36020 36021 36023 r36020 (OptReplay.join certDb 36021 36022 36023 r36021 r36022)) (OptReplay.join certDb 36023 36025 36027 (OptReplay.join certDb 36023 36024 36025 r36023 r36024) (OptReplay.join certDb 36025 36026 36027 r36025 r36026)))))) (OptReplay.join certDb 36027 36052 36077 (OptReplay.join certDb 36027 36039 36052 (OptReplay.join certDb 36027 36033 36039 (OptReplay.join certDb 36027 36030 36033 (OptReplay.join certDb 36027 36028 36030 r36027 (OptReplay.join certDb 36028 36029 36030 r36028 r36029)) (OptReplay.join certDb 36030 36031 36033 r36030 (OptReplay.join certDb 36031 36032 36033 r36031 r36032))) (OptReplay.join certDb 36033 36036 36039 (OptReplay.join certDb 36033 36034 36036 r36033 (OptReplay.join certDb 36034 36035 36036 r36034 r36035)) (OptReplay.join certDb 36036 36037 36039 r36036 (OptReplay.join certDb 36037 36038 36039 r36037 r36038)))) (OptReplay.join certDb 36039 36045 36052 (OptReplay.join certDb 36039 36042 36045 (OptReplay.join certDb 36039 36040 36042 r36039 (OptReplay.join certDb 36040 36041 36042 r36040 r36041)) (OptReplay.join certDb 36042 36043 36045 r36042 (OptReplay.join certDb 36043 36044 36045 r36043 r36044))) (OptReplay.join certDb 36045 36048 36052 (OptReplay.join certDb 36045 36046 36048 r36045 (OptReplay.join certDb 36046 36047 36048 r36046 r36047)) (OptReplay.join certDb 36048 36050 36052 (OptReplay.join certDb 36048 36049 36050 r36048 r36049) (OptReplay.join certDb 36050 36051 36052 r36050 r36051))))) (OptReplay.join certDb 36052 36064 36077 (OptReplay.join certDb 36052 36058 36064 (OptReplay.join certDb 36052 36055 36058 (OptReplay.join certDb 36052 36053 36055 r36052 (OptReplay.join certDb 36053 36054 36055 r36053 r36054)) (OptReplay.join certDb 36055 36056 36058 r36055 (OptReplay.join certDb 36056 36057 36058 r36056 r36057))) (OptReplay.join certDb 36058 36061 36064 (OptReplay.join certDb 36058 36059 36061 r36058 (OptReplay.join certDb 36059 36060 36061 r36059 r36060)) (OptReplay.join certDb 36061 36062 36064 r36061 (OptReplay.join certDb 36062 36063 36064 r36062 r36063)))) (OptReplay.join certDb 36064 36070 36077 (OptReplay.join certDb 36064 36067 36070 (OptReplay.join certDb 36064 36065 36067 r36064 (OptReplay.join certDb 36065 36066 36067 r36065 r36066)) (OptReplay.join certDb 36067 36068 36070 r36067 (OptReplay.join certDb 36068 36069 36070 r36068 r36069))) (OptReplay.join certDb 36070 36073 36077 (OptReplay.join certDb 36070 36071 36073 r36070 (OptReplay.join certDb 36071 36072 36073 r36071 r36072)) (OptReplay.join certDb 36073 36075 36077 (OptReplay.join certDb 36073 36074 36075 r36073 r36074) (OptReplay.join certDb 36075 36076 36077 r36075 r36076)))))))))) (OptReplay.join certDb 36077 36477 36877 (OptReplay.join certDb 36077 36277 36477 (OptReplay.join certDb 36077 36177 36277 (OptReplay.join certDb 36077 36127 36177 (OptReplay.join certDb 36077 36102 36127 (OptReplay.join certDb 36077 36089 36102 (OptReplay.join certDb 36077 36083 36089 (OptReplay.join certDb 36077 36080 36083 (OptReplay.join certDb 36077 36078 36080 r36077 (OptReplay.join certDb 36078 36079 36080 r36078 r36079)) (OptReplay.join certDb 36080 36081 36083 r36080 (OptReplay.join certDb 36081 36082 36083 r36081 r36082))) (OptReplay.join certDb 36083 36086 36089 (OptReplay.join certDb 36083 36084 36086 r36083 (OptReplay.join certDb 36084 36085 36086 r36084 r36085)) (OptReplay.join certDb 36086 36087 36089 r36086 (OptReplay.join certDb 36087 36088 36089 r36087 r36088)))) (OptReplay.join certDb 36089 36095 36102 (OptReplay.join certDb 36089 36092 36095 (OptReplay.join certDb 36089 36090 36092 r36089 (OptReplay.join certDb 36090 36091 36092 r36090 r36091)) (OptReplay.join certDb 36092 36093 36095 r36092 (OptReplay.join certDb 36093 36094 36095 r36093 r36094))) (OptReplay.join certDb 36095 36098 36102 (OptReplay.join certDb 36095 36096 36098 r36095 (OptReplay.join certDb 36096 36097 36098 r36096 r36097)) (OptReplay.join certDb 36098 36100 36102 (OptReplay.join certDb 36098 36099 36100 r36098 r36099) (OptReplay.join certDb 36100 36101 36102 r36100 r36101))))) (OptReplay.join certDb 36102 36114 36127 (OptReplay.join certDb 36102 36108 36114 (OptReplay.join certDb 36102 36105 36108 (OptReplay.join certDb 36102 36103 36105 r36102 (OptReplay.join certDb 36103 36104 36105 r36103 r36104)) (OptReplay.join certDb 36105 36106 36108 r36105 (OptReplay.join certDb 36106 36107 36108 r36106 r36107))) (OptReplay.join certDb 36108 36111 36114 (OptReplay.join certDb 36108 36109 36111 r36108 (OptReplay.join certDb 36109 36110 36111 r36109 r36110)) (OptReplay.join certDb 36111 36112 36114 r36111 (OptReplay.join certDb 36112 36113 36114 r36112 r36113)))) (OptReplay.join certDb 36114 36120 36127 (OptReplay.join certDb 36114 36117 36120 (OptReplay.join certDb 36114 36115 36117 r36114 (OptReplay.join certDb 36115 36116 36117 r36115 r36116)) (OptReplay.join certDb 36117 36118 36120 r36117 (OptReplay.join certDb 36118 36119 36120 r36118 r36119))) (OptReplay.join certDb 36120 36123 36127 (OptReplay.join certDb 36120 36121 36123 r36120 (OptReplay.join certDb 36121 36122 36123 r36121 r36122)) (OptReplay.join certDb 36123 36125 36127 (OptReplay.join certDb 36123 36124 36125 r36123 r36124) (OptReplay.join certDb 36125 36126 36127 r36125 r36126)))))) (OptReplay.join certDb 36127 36152 36177 (OptReplay.join certDb 36127 36139 36152 (OptReplay.join certDb 36127 36133 36139 (OptReplay.join certDb 36127 36130 36133 (OptReplay.join certDb 36127 36128 36130 r36127 (OptReplay.join certDb 36128 36129 36130 r36128 r36129)) (OptReplay.join certDb 36130 36131 36133 r36130 (OptReplay.join certDb 36131 36132 36133 r36131 r36132))) (OptReplay.join certDb 36133 36136 36139 (OptReplay.join certDb 36133 36134 36136 r36133 (OptReplay.join certDb 36134 36135 36136 r36134 r36135)) (OptReplay.join certDb 36136 36137 36139 r36136 (OptReplay.join certDb 36137 36138 36139 r36137 r36138)))) (OptReplay.join certDb 36139 36145 36152 (OptReplay.join certDb 36139 36142 36145 (OptReplay.join certDb 36139 36140 36142 r36139 (OptReplay.join certDb 36140 36141 36142 r36140 r36141)) (OptReplay.join certDb 36142 36143 36145 r36142 (OptReplay.join certDb 36143 36144 36145 r36143 r36144))) (OptReplay.join certDb 36145 36148 36152 (OptReplay.join certDb 36145 36146 36148 r36145 (OptReplay.join certDb 36146 36147 36148 r36146 r36147)) (OptReplay.join certDb 36148 36150 36152 (OptReplay.join certDb 36148 36149 36150 r36148 r36149) (OptReplay.join certDb 36150 36151 36152 r36150 r36151))))) (OptReplay.join certDb 36152 36164 36177 (OptReplay.join certDb 36152 36158 36164 (OptReplay.join certDb 36152 36155 36158 (OptReplay.join certDb 36152 36153 36155 r36152 (OptReplay.join certDb 36153 36154 36155 r36153 r36154)) (OptReplay.join certDb 36155 36156 36158 r36155 (OptReplay.join certDb 36156 36157 36158 r36156 r36157))) (OptReplay.join certDb 36158 36161 36164 (OptReplay.join certDb 36158 36159 36161 r36158 (OptReplay.join certDb 36159 36160 36161 r36159 r36160)) (OptReplay.join certDb 36161 36162 36164 r36161 (OptReplay.join certDb 36162 36163 36164 r36162 r36163)))) (OptReplay.join certDb 36164 36170 36177 (OptReplay.join certDb 36164 36167 36170 (OptReplay.join certDb 36164 36165 36167 r36164 (OptReplay.join certDb 36165 36166 36167 r36165 r36166)) (OptReplay.join certDb 36167 36168 36170 r36167 (OptReplay.join certDb 36168 36169 36170 r36168 r36169))) (OptReplay.join certDb 36170 36173 36177 (OptReplay.join certDb 36170 36171 36173 r36170 (OptReplay.join certDb 36171 36172 36173 r36171 r36172)) (OptReplay.join certDb 36173 36175 36177 (OptReplay.join certDb 36173 36174 36175 r36173 r36174) (OptReplay.join certDb 36175 36176 36177 r36175 r36176))))))) (OptReplay.join certDb 36177 36227 36277 (OptReplay.join certDb 36177 36202 36227 (OptReplay.join certDb 36177 36189 36202 (OptReplay.join certDb 36177 36183 36189 (OptReplay.join certDb 36177 36180 36183 (OptReplay.join certDb 36177 36178 36180 r36177 (OptReplay.join certDb 36178 36179 36180 r36178 r36179)) (OptReplay.join certDb 36180 36181 36183 r36180 (OptReplay.join certDb 36181 36182 36183 r36181 r36182))) (OptReplay.join certDb 36183 36186 36189 (OptReplay.join certDb 36183 36184 36186 r36183 (OptReplay.join certDb 36184 36185 36186 r36184 r36185)) (OptReplay.join certDb 36186 36187 36189 r36186 (OptReplay.join certDb 36187 36188 36189 r36187 r36188)))) (OptReplay.join certDb 36189 36195 36202 (OptReplay.join certDb 36189 36192 36195 (OptReplay.join certDb 36189 36190 36192 r36189 (OptReplay.join certDb 36190 36191 36192 r36190 r36191)) (OptReplay.join certDb 36192 36193 36195 r36192 (OptReplay.join certDb 36193 36194 36195 r36193 r36194))) (OptReplay.join certDb 36195 36198 36202 (OptReplay.join certDb 36195 36196 36198 r36195 (OptReplay.join certDb 36196 36197 36198 r36196 r36197)) (OptReplay.join certDb 36198 36200 36202 (OptReplay.join certDb 36198 36199 36200 r36198 r36199) (OptReplay.join certDb 36200 36201 36202 r36200 r36201))))) (OptReplay.join certDb 36202 36214 36227 (OptReplay.join certDb 36202 36208 36214 (OptReplay.join certDb 36202 36205 36208 (OptReplay.join certDb 36202 36203 36205 r36202 (OptReplay.join certDb 36203 36204 36205 r36203 r36204)) (OptReplay.join certDb 36205 36206 36208 r36205 (OptReplay.join certDb 36206 36207 36208 r36206 r36207))) (OptReplay.join certDb 36208 36211 36214 (OptReplay.join certDb 36208 36209 36211 r36208 (OptReplay.join certDb 36209 36210 36211 r36209 r36210)) (OptReplay.join certDb 36211 36212 36214 r36211 (OptReplay.join certDb 36212 36213 36214 r36212 r36213)))) (OptReplay.join certDb 36214 36220 36227 (OptReplay.join certDb 36214 36217 36220 (OptReplay.join certDb 36214 36215 36217 r36214 (OptReplay.join certDb 36215 36216 36217 r36215 r36216)) (OptReplay.join certDb 36217 36218 36220 r36217 (OptReplay.join certDb 36218 36219 36220 r36218 r36219))) (OptReplay.join certDb 36220 36223 36227 (OptReplay.join certDb 36220 36221 36223 r36220 (OptReplay.join certDb 36221 36222 36223 r36221 r36222)) (OptReplay.join certDb 36223 36225 36227 (OptReplay.join certDb 36223 36224 36225 r36223 r36224) (OptReplay.join certDb 36225 36226 36227 r36225 r36226)))))) (OptReplay.join certDb 36227 36252 36277 (OptReplay.join certDb 36227 36239 36252 (OptReplay.join certDb 36227 36233 36239 (OptReplay.join certDb 36227 36230 36233 (OptReplay.join certDb 36227 36228 36230 r36227 (OptReplay.join certDb 36228 36229 36230 r36228 r36229)) (OptReplay.join certDb 36230 36231 36233 r36230 (OptReplay.join certDb 36231 36232 36233 r36231 r36232))) (OptReplay.join certDb 36233 36236 36239 (OptReplay.join certDb 36233 36234 36236 r36233 (OptReplay.join certDb 36234 36235 36236 r36234 r36235)) (OptReplay.join certDb 36236 36237 36239 r36236 (OptReplay.join certDb 36237 36238 36239 r36237 r36238)))) (OptReplay.join certDb 36239 36245 36252 (OptReplay.join certDb 36239 36242 36245 (OptReplay.join certDb 36239 36240 36242 r36239 (OptReplay.join certDb 36240 36241 36242 r36240 r36241)) (OptReplay.join certDb 36242 36243 36245 r36242 (OptReplay.join certDb 36243 36244 36245 r36243 r36244))) (OptReplay.join certDb 36245 36248 36252 (OptReplay.join certDb 36245 36246 36248 r36245 (OptReplay.join certDb 36246 36247 36248 r36246 r36247)) (OptReplay.join certDb 36248 36250 36252 (OptReplay.join certDb 36248 36249 36250 r36248 r36249) (OptReplay.join certDb 36250 36251 36252 r36250 r36251))))) (OptReplay.join certDb 36252 36264 36277 (OptReplay.join certDb 36252 36258 36264 (OptReplay.join certDb 36252 36255 36258 (OptReplay.join certDb 36252 36253 36255 r36252 (OptReplay.join certDb 36253 36254 36255 r36253 r36254)) (OptReplay.join certDb 36255 36256 36258 r36255 (OptReplay.join certDb 36256 36257 36258 r36256 r36257))) (OptReplay.join certDb 36258 36261 36264 (OptReplay.join certDb 36258 36259 36261 r36258 (OptReplay.join certDb 36259 36260 36261 r36259 r36260)) (OptReplay.join certDb 36261 36262 36264 r36261 (OptReplay.join certDb 36262 36263 36264 r36262 r36263)))) (OptReplay.join certDb 36264 36270 36277 (OptReplay.join certDb 36264 36267 36270 (OptReplay.join certDb 36264 36265 36267 r36264 (OptReplay.join certDb 36265 36266 36267 r36265 r36266)) (OptReplay.join certDb 36267 36268 36270 r36267 (OptReplay.join certDb 36268 36269 36270 r36268 r36269))) (OptReplay.join certDb 36270 36273 36277 (OptReplay.join certDb 36270 36271 36273 r36270 (OptReplay.join certDb 36271 36272 36273 r36271 r36272)) (OptReplay.join certDb 36273 36275 36277 (OptReplay.join certDb 36273 36274 36275 r36273 r36274) (OptReplay.join certDb 36275 36276 36277 r36275 r36276)))))))) (OptReplay.join certDb 36277 36377 36477 (OptReplay.join certDb 36277 36327 36377 (OptReplay.join certDb 36277 36302 36327 (OptReplay.join certDb 36277 36289 36302 (OptReplay.join certDb 36277 36283 36289 (OptReplay.join certDb 36277 36280 36283 (OptReplay.join certDb 36277 36278 36280 r36277 (OptReplay.join certDb 36278 36279 36280 r36278 r36279)) (OptReplay.join certDb 36280 36281 36283 r36280 (OptReplay.join certDb 36281 36282 36283 r36281 r36282))) (OptReplay.join certDb 36283 36286 36289 (OptReplay.join certDb 36283 36284 36286 r36283 (OptReplay.join certDb 36284 36285 36286 r36284 r36285)) (OptReplay.join certDb 36286 36287 36289 r36286 (OptReplay.join certDb 36287 36288 36289 r36287 r36288)))) (OptReplay.join certDb 36289 36295 36302 (OptReplay.join certDb 36289 36292 36295 (OptReplay.join certDb 36289 36290 36292 r36289 (OptReplay.join certDb 36290 36291 36292 r36290 r36291)) (OptReplay.join certDb 36292 36293 36295 r36292 (OptReplay.join certDb 36293 36294 36295 r36293 r36294))) (OptReplay.join certDb 36295 36298 36302 (OptReplay.join certDb 36295 36296 36298 r36295 (OptReplay.join certDb 36296 36297 36298 r36296 r36297)) (OptReplay.join certDb 36298 36300 36302 (OptReplay.join certDb 36298 36299 36300 r36298 r36299) (OptReplay.join certDb 36300 36301 36302 r36300 r36301))))) (OptReplay.join certDb 36302 36314 36327 (OptReplay.join certDb 36302 36308 36314 (OptReplay.join certDb 36302 36305 36308 (OptReplay.join certDb 36302 36303 36305 r36302 (OptReplay.join certDb 36303 36304 36305 r36303 r36304)) (OptReplay.join certDb 36305 36306 36308 r36305 (OptReplay.join certDb 36306 36307 36308 r36306 r36307))) (OptReplay.join certDb 36308 36311 36314 (OptReplay.join certDb 36308 36309 36311 r36308 (OptReplay.join certDb 36309 36310 36311 r36309 r36310)) (OptReplay.join certDb 36311 36312 36314 r36311 (OptReplay.join certDb 36312 36313 36314 r36312 r36313)))) (OptReplay.join certDb 36314 36320 36327 (OptReplay.join certDb 36314 36317 36320 (OptReplay.join certDb 36314 36315 36317 r36314 (OptReplay.join certDb 36315 36316 36317 r36315 r36316)) (OptReplay.join certDb 36317 36318 36320 r36317 (OptReplay.join certDb 36318 36319 36320 r36318 r36319))) (OptReplay.join certDb 36320 36323 36327 (OptReplay.join certDb 36320 36321 36323 r36320 (OptReplay.join certDb 36321 36322 36323 r36321 r36322)) (OptReplay.join certDb 36323 36325 36327 (OptReplay.join certDb 36323 36324 36325 r36323 r36324) (OptReplay.join certDb 36325 36326 36327 r36325 r36326)))))) (OptReplay.join certDb 36327 36352 36377 (OptReplay.join certDb 36327 36339 36352 (OptReplay.join certDb 36327 36333 36339 (OptReplay.join certDb 36327 36330 36333 (OptReplay.join certDb 36327 36328 36330 r36327 (OptReplay.join certDb 36328 36329 36330 r36328 r36329)) (OptReplay.join certDb 36330 36331 36333 r36330 (OptReplay.join certDb 36331 36332 36333 r36331 r36332))) (OptReplay.join certDb 36333 36336 36339 (OptReplay.join certDb 36333 36334 36336 r36333 (OptReplay.join certDb 36334 36335 36336 r36334 r36335)) (OptReplay.join certDb 36336 36337 36339 r36336 (OptReplay.join certDb 36337 36338 36339 r36337 r36338)))) (OptReplay.join certDb 36339 36345 36352 (OptReplay.join certDb 36339 36342 36345 (OptReplay.join certDb 36339 36340 36342 r36339 (OptReplay.join certDb 36340 36341 36342 r36340 r36341)) (OptReplay.join certDb 36342 36343 36345 r36342 (OptReplay.join certDb 36343 36344 36345 r36343 r36344))) (OptReplay.join certDb 36345 36348 36352 (OptReplay.join certDb 36345 36346 36348 r36345 (OptReplay.join certDb 36346 36347 36348 r36346 r36347)) (OptReplay.join certDb 36348 36350 36352 (OptReplay.join certDb 36348 36349 36350 r36348 r36349) (OptReplay.join certDb 36350 36351 36352 r36350 r36351))))) (OptReplay.join certDb 36352 36364 36377 (OptReplay.join certDb 36352 36358 36364 (OptReplay.join certDb 36352 36355 36358 (OptReplay.join certDb 36352 36353 36355 r36352 (OptReplay.join certDb 36353 36354 36355 r36353 r36354)) (OptReplay.join certDb 36355 36356 36358 r36355 (OptReplay.join certDb 36356 36357 36358 r36356 r36357))) (OptReplay.join certDb 36358 36361 36364 (OptReplay.join certDb 36358 36359 36361 r36358 (OptReplay.join certDb 36359 36360 36361 r36359 r36360)) (OptReplay.join certDb 36361 36362 36364 r36361 (OptReplay.join certDb 36362 36363 36364 r36362 r36363)))) (OptReplay.join certDb 36364 36370 36377 (OptReplay.join certDb 36364 36367 36370 (OptReplay.join certDb 36364 36365 36367 r36364 (OptReplay.join certDb 36365 36366 36367 r36365 r36366)) (OptReplay.join certDb 36367 36368 36370 r36367 (OptReplay.join certDb 36368 36369 36370 r36368 r36369))) (OptReplay.join certDb 36370 36373 36377 (OptReplay.join certDb 36370 36371 36373 r36370 (OptReplay.join certDb 36371 36372 36373 r36371 r36372)) (OptReplay.join certDb 36373 36375 36377 (OptReplay.join certDb 36373 36374 36375 r36373 r36374) (OptReplay.join certDb 36375 36376 36377 r36375 r36376))))))) (OptReplay.join certDb 36377 36427 36477 (OptReplay.join certDb 36377 36402 36427 (OptReplay.join certDb 36377 36389 36402 (OptReplay.join certDb 36377 36383 36389 (OptReplay.join certDb 36377 36380 36383 (OptReplay.join certDb 36377 36378 36380 r36377 (OptReplay.join certDb 36378 36379 36380 r36378 r36379)) (OptReplay.join certDb 36380 36381 36383 r36380 (OptReplay.join certDb 36381 36382 36383 r36381 r36382))) (OptReplay.join certDb 36383 36386 36389 (OptReplay.join certDb 36383 36384 36386 r36383 (OptReplay.join certDb 36384 36385 36386 r36384 r36385)) (OptReplay.join certDb 36386 36387 36389 r36386 (OptReplay.join certDb 36387 36388 36389 r36387 r36388)))) (OptReplay.join certDb 36389 36395 36402 (OptReplay.join certDb 36389 36392 36395 (OptReplay.join certDb 36389 36390 36392 r36389 (OptReplay.join certDb 36390 36391 36392 r36390 r36391)) (OptReplay.join certDb 36392 36393 36395 r36392 (OptReplay.join certDb 36393 36394 36395 r36393 r36394))) (OptReplay.join certDb 36395 36398 36402 (OptReplay.join certDb 36395 36396 36398 r36395 (OptReplay.join certDb 36396 36397 36398 r36396 r36397)) (OptReplay.join certDb 36398 36400 36402 (OptReplay.join certDb 36398 36399 36400 r36398 r36399) (OptReplay.join certDb 36400 36401 36402 r36400 r36401))))) (OptReplay.join certDb 36402 36414 36427 (OptReplay.join certDb 36402 36408 36414 (OptReplay.join certDb 36402 36405 36408 (OptReplay.join certDb 36402 36403 36405 r36402 (OptReplay.join certDb 36403 36404 36405 r36403 r36404)) (OptReplay.join certDb 36405 36406 36408 r36405 (OptReplay.join certDb 36406 36407 36408 r36406 r36407))) (OptReplay.join certDb 36408 36411 36414 (OptReplay.join certDb 36408 36409 36411 r36408 (OptReplay.join certDb 36409 36410 36411 r36409 r36410)) (OptReplay.join certDb 36411 36412 36414 r36411 (OptReplay.join certDb 36412 36413 36414 r36412 r36413)))) (OptReplay.join certDb 36414 36420 36427 (OptReplay.join certDb 36414 36417 36420 (OptReplay.join certDb 36414 36415 36417 r36414 (OptReplay.join certDb 36415 36416 36417 r36415 r36416)) (OptReplay.join certDb 36417 36418 36420 r36417 (OptReplay.join certDb 36418 36419 36420 r36418 r36419))) (OptReplay.join certDb 36420 36423 36427 (OptReplay.join certDb 36420 36421 36423 r36420 (OptReplay.join certDb 36421 36422 36423 r36421 r36422)) (OptReplay.join certDb 36423 36425 36427 (OptReplay.join certDb 36423 36424 36425 r36423 r36424) (OptReplay.join certDb 36425 36426 36427 r36425 r36426)))))) (OptReplay.join certDb 36427 36452 36477 (OptReplay.join certDb 36427 36439 36452 (OptReplay.join certDb 36427 36433 36439 (OptReplay.join certDb 36427 36430 36433 (OptReplay.join certDb 36427 36428 36430 r36427 (OptReplay.join certDb 36428 36429 36430 r36428 r36429)) (OptReplay.join certDb 36430 36431 36433 r36430 (OptReplay.join certDb 36431 36432 36433 r36431 r36432))) (OptReplay.join certDb 36433 36436 36439 (OptReplay.join certDb 36433 36434 36436 r36433 (OptReplay.join certDb 36434 36435 36436 r36434 r36435)) (OptReplay.join certDb 36436 36437 36439 r36436 (OptReplay.join certDb 36437 36438 36439 r36437 r36438)))) (OptReplay.join certDb 36439 36445 36452 (OptReplay.join certDb 36439 36442 36445 (OptReplay.join certDb 36439 36440 36442 r36439 (OptReplay.join certDb 36440 36441 36442 r36440 r36441)) (OptReplay.join certDb 36442 36443 36445 r36442 (OptReplay.join certDb 36443 36444 36445 r36443 r36444))) (OptReplay.join certDb 36445 36448 36452 (OptReplay.join certDb 36445 36446 36448 r36445 (OptReplay.join certDb 36446 36447 36448 r36446 r36447)) (OptReplay.join certDb 36448 36450 36452 (OptReplay.join certDb 36448 36449 36450 r36448 r36449) (OptReplay.join certDb 36450 36451 36452 r36450 r36451))))) (OptReplay.join certDb 36452 36464 36477 (OptReplay.join certDb 36452 36458 36464 (OptReplay.join certDb 36452 36455 36458 (OptReplay.join certDb 36452 36453 36455 r36452 (OptReplay.join certDb 36453 36454 36455 r36453 r36454)) (OptReplay.join certDb 36455 36456 36458 r36455 (OptReplay.join certDb 36456 36457 36458 r36456 r36457))) (OptReplay.join certDb 36458 36461 36464 (OptReplay.join certDb 36458 36459 36461 r36458 (OptReplay.join certDb 36459 36460 36461 r36459 r36460)) (OptReplay.join certDb 36461 36462 36464 r36461 (OptReplay.join certDb 36462 36463 36464 r36462 r36463)))) (OptReplay.join certDb 36464 36470 36477 (OptReplay.join certDb 36464 36467 36470 (OptReplay.join certDb 36464 36465 36467 r36464 (OptReplay.join certDb 36465 36466 36467 r36465 r36466)) (OptReplay.join certDb 36467 36468 36470 r36467 (OptReplay.join certDb 36468 36469 36470 r36468 r36469))) (OptReplay.join certDb 36470 36473 36477 (OptReplay.join certDb 36470 36471 36473 r36470 (OptReplay.join certDb 36471 36472 36473 r36471 r36472)) (OptReplay.join certDb 36473 36475 36477 (OptReplay.join certDb 36473 36474 36475 r36473 r36474) (OptReplay.join certDb 36475 36476 36477 r36475 r36476))))))))) (OptReplay.join certDb 36477 36677 36877 (OptReplay.join certDb 36477 36577 36677 (OptReplay.join certDb 36477 36527 36577 (OptReplay.join certDb 36477 36502 36527 (OptReplay.join certDb 36477 36489 36502 (OptReplay.join certDb 36477 36483 36489 (OptReplay.join certDb 36477 36480 36483 (OptReplay.join certDb 36477 36478 36480 r36477 (OptReplay.join certDb 36478 36479 36480 r36478 r36479)) (OptReplay.join certDb 36480 36481 36483 r36480 (OptReplay.join certDb 36481 36482 36483 r36481 r36482))) (OptReplay.join certDb 36483 36486 36489 (OptReplay.join certDb 36483 36484 36486 r36483 (OptReplay.join certDb 36484 36485 36486 r36484 r36485)) (OptReplay.join certDb 36486 36487 36489 r36486 (OptReplay.join certDb 36487 36488 36489 r36487 r36488)))) (OptReplay.join certDb 36489 36495 36502 (OptReplay.join certDb 36489 36492 36495 (OptReplay.join certDb 36489 36490 36492 r36489 (OptReplay.join certDb 36490 36491 36492 r36490 r36491)) (OptReplay.join certDb 36492 36493 36495 r36492 (OptReplay.join certDb 36493 36494 36495 r36493 r36494))) (OptReplay.join certDb 36495 36498 36502 (OptReplay.join certDb 36495 36496 36498 r36495 (OptReplay.join certDb 36496 36497 36498 r36496 r36497)) (OptReplay.join certDb 36498 36500 36502 (OptReplay.join certDb 36498 36499 36500 r36498 r36499) (OptReplay.join certDb 36500 36501 36502 r36500 r36501))))) (OptReplay.join certDb 36502 36514 36527 (OptReplay.join certDb 36502 36508 36514 (OptReplay.join certDb 36502 36505 36508 (OptReplay.join certDb 36502 36503 36505 r36502 (OptReplay.join certDb 36503 36504 36505 r36503 r36504)) (OptReplay.join certDb 36505 36506 36508 r36505 (OptReplay.join certDb 36506 36507 36508 r36506 r36507))) (OptReplay.join certDb 36508 36511 36514 (OptReplay.join certDb 36508 36509 36511 r36508 (OptReplay.join certDb 36509 36510 36511 r36509 r36510)) (OptReplay.join certDb 36511 36512 36514 r36511 (OptReplay.join certDb 36512 36513 36514 r36512 r36513)))) (OptReplay.join certDb 36514 36520 36527 (OptReplay.join certDb 36514 36517 36520 (OptReplay.join certDb 36514 36515 36517 r36514 (OptReplay.join certDb 36515 36516 36517 r36515 r36516)) (OptReplay.join certDb 36517 36518 36520 r36517 (OptReplay.join certDb 36518 36519 36520 r36518 r36519))) (OptReplay.join certDb 36520 36523 36527 (OptReplay.join certDb 36520 36521 36523 r36520 (OptReplay.join certDb 36521 36522 36523 r36521 r36522)) (OptReplay.join certDb 36523 36525 36527 (OptReplay.join certDb 36523 36524 36525 r36523 r36524) (OptReplay.join certDb 36525 36526 36527 r36525 r36526)))))) (OptReplay.join certDb 36527 36552 36577 (OptReplay.join certDb 36527 36539 36552 (OptReplay.join certDb 36527 36533 36539 (OptReplay.join certDb 36527 36530 36533 (OptReplay.join certDb 36527 36528 36530 r36527 (OptReplay.join certDb 36528 36529 36530 r36528 r36529)) (OptReplay.join certDb 36530 36531 36533 r36530 (OptReplay.join certDb 36531 36532 36533 r36531 r36532))) (OptReplay.join certDb 36533 36536 36539 (OptReplay.join certDb 36533 36534 36536 r36533 (OptReplay.join certDb 36534 36535 36536 r36534 r36535)) (OptReplay.join certDb 36536 36537 36539 r36536 (OptReplay.join certDb 36537 36538 36539 r36537 r36538)))) (OptReplay.join certDb 36539 36545 36552 (OptReplay.join certDb 36539 36542 36545 (OptReplay.join certDb 36539 36540 36542 r36539 (OptReplay.join certDb 36540 36541 36542 r36540 r36541)) (OptReplay.join certDb 36542 36543 36545 r36542 (OptReplay.join certDb 36543 36544 36545 r36543 r36544))) (OptReplay.join certDb 36545 36548 36552 (OptReplay.join certDb 36545 36546 36548 r36545 (OptReplay.join certDb 36546 36547 36548 r36546 r36547)) (OptReplay.join certDb 36548 36550 36552 (OptReplay.join certDb 36548 36549 36550 r36548 r36549) (OptReplay.join certDb 36550 36551 36552 r36550 r36551))))) (OptReplay.join certDb 36552 36564 36577 (OptReplay.join certDb 36552 36558 36564 (OptReplay.join certDb 36552 36555 36558 (OptReplay.join certDb 36552 36553 36555 r36552 (OptReplay.join certDb 36553 36554 36555 r36553 r36554)) (OptReplay.join certDb 36555 36556 36558 r36555 (OptReplay.join certDb 36556 36557 36558 r36556 r36557))) (OptReplay.join certDb 36558 36561 36564 (OptReplay.join certDb 36558 36559 36561 r36558 (OptReplay.join certDb 36559 36560 36561 r36559 r36560)) (OptReplay.join certDb 36561 36562 36564 r36561 (OptReplay.join certDb 36562 36563 36564 r36562 r36563)))) (OptReplay.join certDb 36564 36570 36577 (OptReplay.join certDb 36564 36567 36570 (OptReplay.join certDb 36564 36565 36567 r36564 (OptReplay.join certDb 36565 36566 36567 r36565 r36566)) (OptReplay.join certDb 36567 36568 36570 r36567 (OptReplay.join certDb 36568 36569 36570 r36568 r36569))) (OptReplay.join certDb 36570 36573 36577 (OptReplay.join certDb 36570 36571 36573 r36570 (OptReplay.join certDb 36571 36572 36573 r36571 r36572)) (OptReplay.join certDb 36573 36575 36577 (OptReplay.join certDb 36573 36574 36575 r36573 r36574) (OptReplay.join certDb 36575 36576 36577 r36575 r36576))))))) (OptReplay.join certDb 36577 36627 36677 (OptReplay.join certDb 36577 36602 36627 (OptReplay.join certDb 36577 36589 36602 (OptReplay.join certDb 36577 36583 36589 (OptReplay.join certDb 36577 36580 36583 (OptReplay.join certDb 36577 36578 36580 r36577 (OptReplay.join certDb 36578 36579 36580 r36578 r36579)) (OptReplay.join certDb 36580 36581 36583 r36580 (OptReplay.join certDb 36581 36582 36583 r36581 r36582))) (OptReplay.join certDb 36583 36586 36589 (OptReplay.join certDb 36583 36584 36586 r36583 (OptReplay.join certDb 36584 36585 36586 r36584 r36585)) (OptReplay.join certDb 36586 36587 36589 r36586 (OptReplay.join certDb 36587 36588 36589 r36587 r36588)))) (OptReplay.join certDb 36589 36595 36602 (OptReplay.join certDb 36589 36592 36595 (OptReplay.join certDb 36589 36590 36592 r36589 (OptReplay.join certDb 36590 36591 36592 r36590 r36591)) (OptReplay.join certDb 36592 36593 36595 r36592 (OptReplay.join certDb 36593 36594 36595 r36593 r36594))) (OptReplay.join certDb 36595 36598 36602 (OptReplay.join certDb 36595 36596 36598 r36595 (OptReplay.join certDb 36596 36597 36598 r36596 r36597)) (OptReplay.join certDb 36598 36600 36602 (OptReplay.join certDb 36598 36599 36600 r36598 r36599) (OptReplay.join certDb 36600 36601 36602 r36600 r36601))))) (OptReplay.join certDb 36602 36614 36627 (OptReplay.join certDb 36602 36608 36614 (OptReplay.join certDb 36602 36605 36608 (OptReplay.join certDb 36602 36603 36605 r36602 (OptReplay.join certDb 36603 36604 36605 r36603 r36604)) (OptReplay.join certDb 36605 36606 36608 r36605 (OptReplay.join certDb 36606 36607 36608 r36606 r36607))) (OptReplay.join certDb 36608 36611 36614 (OptReplay.join certDb 36608 36609 36611 r36608 (OptReplay.join certDb 36609 36610 36611 r36609 r36610)) (OptReplay.join certDb 36611 36612 36614 r36611 (OptReplay.join certDb 36612 36613 36614 r36612 r36613)))) (OptReplay.join certDb 36614 36620 36627 (OptReplay.join certDb 36614 36617 36620 (OptReplay.join certDb 36614 36615 36617 r36614 (OptReplay.join certDb 36615 36616 36617 r36615 r36616)) (OptReplay.join certDb 36617 36618 36620 r36617 (OptReplay.join certDb 36618 36619 36620 r36618 r36619))) (OptReplay.join certDb 36620 36623 36627 (OptReplay.join certDb 36620 36621 36623 r36620 (OptReplay.join certDb 36621 36622 36623 r36621 r36622)) (OptReplay.join certDb 36623 36625 36627 (OptReplay.join certDb 36623 36624 36625 r36623 r36624) (OptReplay.join certDb 36625 36626 36627 r36625 r36626)))))) (OptReplay.join certDb 36627 36652 36677 (OptReplay.join certDb 36627 36639 36652 (OptReplay.join certDb 36627 36633 36639 (OptReplay.join certDb 36627 36630 36633 (OptReplay.join certDb 36627 36628 36630 r36627 (OptReplay.join certDb 36628 36629 36630 r36628 r36629)) (OptReplay.join certDb 36630 36631 36633 r36630 (OptReplay.join certDb 36631 36632 36633 r36631 r36632))) (OptReplay.join certDb 36633 36636 36639 (OptReplay.join certDb 36633 36634 36636 r36633 (OptReplay.join certDb 36634 36635 36636 r36634 r36635)) (OptReplay.join certDb 36636 36637 36639 r36636 (OptReplay.join certDb 36637 36638 36639 r36637 r36638)))) (OptReplay.join certDb 36639 36645 36652 (OptReplay.join certDb 36639 36642 36645 (OptReplay.join certDb 36639 36640 36642 r36639 (OptReplay.join certDb 36640 36641 36642 r36640 r36641)) (OptReplay.join certDb 36642 36643 36645 r36642 (OptReplay.join certDb 36643 36644 36645 r36643 r36644))) (OptReplay.join certDb 36645 36648 36652 (OptReplay.join certDb 36645 36646 36648 r36645 (OptReplay.join certDb 36646 36647 36648 r36646 r36647)) (OptReplay.join certDb 36648 36650 36652 (OptReplay.join certDb 36648 36649 36650 r36648 r36649) (OptReplay.join certDb 36650 36651 36652 r36650 r36651))))) (OptReplay.join certDb 36652 36664 36677 (OptReplay.join certDb 36652 36658 36664 (OptReplay.join certDb 36652 36655 36658 (OptReplay.join certDb 36652 36653 36655 r36652 (OptReplay.join certDb 36653 36654 36655 r36653 r36654)) (OptReplay.join certDb 36655 36656 36658 r36655 (OptReplay.join certDb 36656 36657 36658 r36656 r36657))) (OptReplay.join certDb 36658 36661 36664 (OptReplay.join certDb 36658 36659 36661 r36658 (OptReplay.join certDb 36659 36660 36661 r36659 r36660)) (OptReplay.join certDb 36661 36662 36664 r36661 (OptReplay.join certDb 36662 36663 36664 r36662 r36663)))) (OptReplay.join certDb 36664 36670 36677 (OptReplay.join certDb 36664 36667 36670 (OptReplay.join certDb 36664 36665 36667 r36664 (OptReplay.join certDb 36665 36666 36667 r36665 r36666)) (OptReplay.join certDb 36667 36668 36670 r36667 (OptReplay.join certDb 36668 36669 36670 r36668 r36669))) (OptReplay.join certDb 36670 36673 36677 (OptReplay.join certDb 36670 36671 36673 r36670 (OptReplay.join certDb 36671 36672 36673 r36671 r36672)) (OptReplay.join certDb 36673 36675 36677 (OptReplay.join certDb 36673 36674 36675 r36673 r36674) (OptReplay.join certDb 36675 36676 36677 r36675 r36676)))))))) (OptReplay.join certDb 36677 36777 36877 (OptReplay.join certDb 36677 36727 36777 (OptReplay.join certDb 36677 36702 36727 (OptReplay.join certDb 36677 36689 36702 (OptReplay.join certDb 36677 36683 36689 (OptReplay.join certDb 36677 36680 36683 (OptReplay.join certDb 36677 36678 36680 r36677 (OptReplay.join certDb 36678 36679 36680 r36678 r36679)) (OptReplay.join certDb 36680 36681 36683 r36680 (OptReplay.join certDb 36681 36682 36683 r36681 r36682))) (OptReplay.join certDb 36683 36686 36689 (OptReplay.join certDb 36683 36684 36686 r36683 (OptReplay.join certDb 36684 36685 36686 r36684 r36685)) (OptReplay.join certDb 36686 36687 36689 r36686 (OptReplay.join certDb 36687 36688 36689 r36687 r36688)))) (OptReplay.join certDb 36689 36695 36702 (OptReplay.join certDb 36689 36692 36695 (OptReplay.join certDb 36689 36690 36692 r36689 (OptReplay.join certDb 36690 36691 36692 r36690 r36691)) (OptReplay.join certDb 36692 36693 36695 r36692 (OptReplay.join certDb 36693 36694 36695 r36693 r36694))) (OptReplay.join certDb 36695 36698 36702 (OptReplay.join certDb 36695 36696 36698 r36695 (OptReplay.join certDb 36696 36697 36698 r36696 r36697)) (OptReplay.join certDb 36698 36700 36702 (OptReplay.join certDb 36698 36699 36700 r36698 r36699) (OptReplay.join certDb 36700 36701 36702 r36700 r36701))))) (OptReplay.join certDb 36702 36714 36727 (OptReplay.join certDb 36702 36708 36714 (OptReplay.join certDb 36702 36705 36708 (OptReplay.join certDb 36702 36703 36705 r36702 (OptReplay.join certDb 36703 36704 36705 r36703 r36704)) (OptReplay.join certDb 36705 36706 36708 r36705 (OptReplay.join certDb 36706 36707 36708 r36706 r36707))) (OptReplay.join certDb 36708 36711 36714 (OptReplay.join certDb 36708 36709 36711 r36708 (OptReplay.join certDb 36709 36710 36711 r36709 r36710)) (OptReplay.join certDb 36711 36712 36714 r36711 (OptReplay.join certDb 36712 36713 36714 r36712 r36713)))) (OptReplay.join certDb 36714 36720 36727 (OptReplay.join certDb 36714 36717 36720 (OptReplay.join certDb 36714 36715 36717 r36714 (OptReplay.join certDb 36715 36716 36717 r36715 r36716)) (OptReplay.join certDb 36717 36718 36720 r36717 (OptReplay.join certDb 36718 36719 36720 r36718 r36719))) (OptReplay.join certDb 36720 36723 36727 (OptReplay.join certDb 36720 36721 36723 r36720 (OptReplay.join certDb 36721 36722 36723 r36721 r36722)) (OptReplay.join certDb 36723 36725 36727 (OptReplay.join certDb 36723 36724 36725 r36723 r36724) (OptReplay.join certDb 36725 36726 36727 r36725 r36726)))))) (OptReplay.join certDb 36727 36752 36777 (OptReplay.join certDb 36727 36739 36752 (OptReplay.join certDb 36727 36733 36739 (OptReplay.join certDb 36727 36730 36733 (OptReplay.join certDb 36727 36728 36730 r36727 (OptReplay.join certDb 36728 36729 36730 r36728 r36729)) (OptReplay.join certDb 36730 36731 36733 r36730 (OptReplay.join certDb 36731 36732 36733 r36731 r36732))) (OptReplay.join certDb 36733 36736 36739 (OptReplay.join certDb 36733 36734 36736 r36733 (OptReplay.join certDb 36734 36735 36736 r36734 r36735)) (OptReplay.join certDb 36736 36737 36739 r36736 (OptReplay.join certDb 36737 36738 36739 r36737 r36738)))) (OptReplay.join certDb 36739 36745 36752 (OptReplay.join certDb 36739 36742 36745 (OptReplay.join certDb 36739 36740 36742 r36739 (OptReplay.join certDb 36740 36741 36742 r36740 r36741)) (OptReplay.join certDb 36742 36743 36745 r36742 (OptReplay.join certDb 36743 36744 36745 r36743 r36744))) (OptReplay.join certDb 36745 36748 36752 (OptReplay.join certDb 36745 36746 36748 r36745 (OptReplay.join certDb 36746 36747 36748 r36746 r36747)) (OptReplay.join certDb 36748 36750 36752 (OptReplay.join certDb 36748 36749 36750 r36748 r36749) (OptReplay.join certDb 36750 36751 36752 r36750 r36751))))) (OptReplay.join certDb 36752 36764 36777 (OptReplay.join certDb 36752 36758 36764 (OptReplay.join certDb 36752 36755 36758 (OptReplay.join certDb 36752 36753 36755 r36752 (OptReplay.join certDb 36753 36754 36755 r36753 r36754)) (OptReplay.join certDb 36755 36756 36758 r36755 (OptReplay.join certDb 36756 36757 36758 r36756 r36757))) (OptReplay.join certDb 36758 36761 36764 (OptReplay.join certDb 36758 36759 36761 r36758 (OptReplay.join certDb 36759 36760 36761 r36759 r36760)) (OptReplay.join certDb 36761 36762 36764 r36761 (OptReplay.join certDb 36762 36763 36764 r36762 r36763)))) (OptReplay.join certDb 36764 36770 36777 (OptReplay.join certDb 36764 36767 36770 (OptReplay.join certDb 36764 36765 36767 r36764 (OptReplay.join certDb 36765 36766 36767 r36765 r36766)) (OptReplay.join certDb 36767 36768 36770 r36767 (OptReplay.join certDb 36768 36769 36770 r36768 r36769))) (OptReplay.join certDb 36770 36773 36777 (OptReplay.join certDb 36770 36771 36773 r36770 (OptReplay.join certDb 36771 36772 36773 r36771 r36772)) (OptReplay.join certDb 36773 36775 36777 (OptReplay.join certDb 36773 36774 36775 r36773 r36774) (OptReplay.join certDb 36775 36776 36777 r36775 r36776))))))) (OptReplay.join certDb 36777 36827 36877 (OptReplay.join certDb 36777 36802 36827 (OptReplay.join certDb 36777 36789 36802 (OptReplay.join certDb 36777 36783 36789 (OptReplay.join certDb 36777 36780 36783 (OptReplay.join certDb 36777 36778 36780 r36777 (OptReplay.join certDb 36778 36779 36780 r36778 r36779)) (OptReplay.join certDb 36780 36781 36783 r36780 (OptReplay.join certDb 36781 36782 36783 r36781 r36782))) (OptReplay.join certDb 36783 36786 36789 (OptReplay.join certDb 36783 36784 36786 r36783 (OptReplay.join certDb 36784 36785 36786 r36784 r36785)) (OptReplay.join certDb 36786 36787 36789 r36786 (OptReplay.join certDb 36787 36788 36789 r36787 r36788)))) (OptReplay.join certDb 36789 36795 36802 (OptReplay.join certDb 36789 36792 36795 (OptReplay.join certDb 36789 36790 36792 r36789 (OptReplay.join certDb 36790 36791 36792 r36790 r36791)) (OptReplay.join certDb 36792 36793 36795 r36792 (OptReplay.join certDb 36793 36794 36795 r36793 r36794))) (OptReplay.join certDb 36795 36798 36802 (OptReplay.join certDb 36795 36796 36798 r36795 (OptReplay.join certDb 36796 36797 36798 r36796 r36797)) (OptReplay.join certDb 36798 36800 36802 (OptReplay.join certDb 36798 36799 36800 r36798 r36799) (OptReplay.join certDb 36800 36801 36802 r36800 r36801))))) (OptReplay.join certDb 36802 36814 36827 (OptReplay.join certDb 36802 36808 36814 (OptReplay.join certDb 36802 36805 36808 (OptReplay.join certDb 36802 36803 36805 r36802 (OptReplay.join certDb 36803 36804 36805 r36803 r36804)) (OptReplay.join certDb 36805 36806 36808 r36805 (OptReplay.join certDb 36806 36807 36808 r36806 r36807))) (OptReplay.join certDb 36808 36811 36814 (OptReplay.join certDb 36808 36809 36811 r36808 (OptReplay.join certDb 36809 36810 36811 r36809 r36810)) (OptReplay.join certDb 36811 36812 36814 r36811 (OptReplay.join certDb 36812 36813 36814 r36812 r36813)))) (OptReplay.join certDb 36814 36820 36827 (OptReplay.join certDb 36814 36817 36820 (OptReplay.join certDb 36814 36815 36817 r36814 (OptReplay.join certDb 36815 36816 36817 r36815 r36816)) (OptReplay.join certDb 36817 36818 36820 r36817 (OptReplay.join certDb 36818 36819 36820 r36818 r36819))) (OptReplay.join certDb 36820 36823 36827 (OptReplay.join certDb 36820 36821 36823 r36820 (OptReplay.join certDb 36821 36822 36823 r36821 r36822)) (OptReplay.join certDb 36823 36825 36827 (OptReplay.join certDb 36823 36824 36825 r36823 r36824) (OptReplay.join certDb 36825 36826 36827 r36825 r36826)))))) (OptReplay.join certDb 36827 36852 36877 (OptReplay.join certDb 36827 36839 36852 (OptReplay.join certDb 36827 36833 36839 (OptReplay.join certDb 36827 36830 36833 (OptReplay.join certDb 36827 36828 36830 r36827 (OptReplay.join certDb 36828 36829 36830 r36828 r36829)) (OptReplay.join certDb 36830 36831 36833 r36830 (OptReplay.join certDb 36831 36832 36833 r36831 r36832))) (OptReplay.join certDb 36833 36836 36839 (OptReplay.join certDb 36833 36834 36836 r36833 (OptReplay.join certDb 36834 36835 36836 r36834 r36835)) (OptReplay.join certDb 36836 36837 36839 r36836 (OptReplay.join certDb 36837 36838 36839 r36837 r36838)))) (OptReplay.join certDb 36839 36845 36852 (OptReplay.join certDb 36839 36842 36845 (OptReplay.join certDb 36839 36840 36842 r36839 (OptReplay.join certDb 36840 36841 36842 r36840 r36841)) (OptReplay.join certDb 36842 36843 36845 r36842 (OptReplay.join certDb 36843 36844 36845 r36843 r36844))) (OptReplay.join certDb 36845 36848 36852 (OptReplay.join certDb 36845 36846 36848 r36845 (OptReplay.join certDb 36846 36847 36848 r36846 r36847)) (OptReplay.join certDb 36848 36850 36852 (OptReplay.join certDb 36848 36849 36850 r36848 r36849) (OptReplay.join certDb 36850 36851 36852 r36850 r36851))))) (OptReplay.join certDb 36852 36864 36877 (OptReplay.join certDb 36852 36858 36864 (OptReplay.join certDb 36852 36855 36858 (OptReplay.join certDb 36852 36853 36855 r36852 (OptReplay.join certDb 36853 36854 36855 r36853 r36854)) (OptReplay.join certDb 36855 36856 36858 r36855 (OptReplay.join certDb 36856 36857 36858 r36856 r36857))) (OptReplay.join certDb 36858 36861 36864 (OptReplay.join certDb 36858 36859 36861 r36858 (OptReplay.join certDb 36859 36860 36861 r36859 r36860)) (OptReplay.join certDb 36861 36862 36864 r36861 (OptReplay.join certDb 36862 36863 36864 r36862 r36863)))) (OptReplay.join certDb 36864 36870 36877 (OptReplay.join certDb 36864 36867 36870 (OptReplay.join certDb 36864 36865 36867 r36864 (OptReplay.join certDb 36865 36866 36867 r36865 r36866)) (OptReplay.join certDb 36867 36868 36870 r36867 (OptReplay.join certDb 36868 36869 36870 r36868 r36869))) (OptReplay.join certDb 36870 36873 36877 (OptReplay.join certDb 36870 36871 36873 r36870 (OptReplay.join certDb 36871 36872 36873 r36871 r36872)) (OptReplay.join certDb 36873 36875 36877 (OptReplay.join certDb 36873 36874 36875 r36873 r36874) (OptReplay.join certDb 36875 36876 36877 r36875 r36876))))))))))))

example : OptReplay.Span certDb 33677 36877 := @solution

#print axioms solution
