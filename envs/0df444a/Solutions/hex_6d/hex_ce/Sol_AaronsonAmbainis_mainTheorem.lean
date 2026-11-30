-- Prove2me | solution 1 for AaronsonAmbainis.mainTheorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:46:19.49729+00:00
-- url     : https://prove2.me/submissions/6a131a08-b9db-4fe0-942f-465edb3dfd08

import Definitions.hex_27.hex_99.Def_AaronsonAmbainis_DetTheorem
import Definitions.hex_e8.hex_c3.Def_AaronsonAmbainis_TwoSided_Main
import Definitions.hex_c4.hex_9c.Def_AaronsonAmbainis_Level_Main
import Definitions.hex_50.hex_8d.Def_AaronsonAmbainis_Average_Main
import Definitions.hex_33.hex_3d.Def_AaronsonAmbainis_Row_Main
import Definitions.hex_87.hex_63.Def_AaronsonAmbainis_Row_DisjointBlocks
import Definitions.hex_d9.hex_a5.Def_AaronsonAmbainis_Pack_Main
import Definitions.hex_34.hex_7a.Def_AaronsonAmbainis_Dual_Main
import Definitions.hex_8f.hex_a2.Def_AaronsonAmbainis_MainTheorem
import Definitions.hex_cf.hex_67.Def_AaronsonAmbainis_Chain
import Theorems.hex_3f.hex_00.Thm_AaronsonAmbainis_influenceBound
import Theorems.hex_a2.hex_cd.Thm_AaronsonAmbainis_sensitivityBound
import Theorems.hex_11.hex_38.Thm_AaronsonAmbainis_rowBoundPM
import Theorems.hex_f0.hex_57.Thm_AaronsonAmbainis_mainTheorem_of_influence


set_option autoImplicit true
open AaronsonAmbainis
namespace AaronsonAmbainis
theorem _root_.solution : MainTheorem :=
  mainTheorem_of_influence influenceBound sensitivityBound rowBoundPM
end AaronsonAmbainis
