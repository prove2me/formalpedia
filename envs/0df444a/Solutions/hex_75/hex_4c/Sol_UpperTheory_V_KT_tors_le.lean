-- Prove2me | solution 1 for UpperTheory.V.KT.tors_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:08.186124+00:00
-- url     : https://prove2.me/submissions/ea0b2660-2248-43ae-9ee2-e57b71122021

import Definitions.hex_60.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Imports
import Definitions.hex_7c.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ColsMinSmul
import Definitions.hex_c6.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ImportsAlt
import Definitions.hex_41.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Orbnum
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycSimp
import Definitions.hex_7e.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TupExact
import Definitions.hex_de.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsBoundOf
import Definitions.hex_23.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumT
import Definitions.hex_71.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Assembly
import Theorems.hex_d1.hex_cc.Thm_UpperTheory_V_KT_sx_exact
import Theorems.hex_e4.hex_20.Thm_UpperTheory_V_KT_orbBound_mono
import Theorems.hex_bd.hex_dd.Thm_UpperTheory_V_KH_Chain_face_smul
import Theorems.hex_82.hex_2e.Thm_UpperTheory_V_KH_mainFace
import Theorems.hex_16.hex_14.Thm_UpperTheory_V_KT_Sx_face_smul
import Theorems.hex_fa.hex_4f.Thm_UpperTheory_V_KT_orb
import Theorems.hex_07.hex_f7.Thm_UpperTheory_V_KT_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V
open UpperTheory UpperTheory.V UpperTheory.V.KT
namespace UpperTheory.V.KT
theorem _root_.solution (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N m : ℕ) :
    KH.TorsLe (K.HGL L N m) (KH.bound m (orbBound L N m) (3 ^ (dd L N * N)) (m + 2)) :=
  KH.mainFace (Gm L N) (Sx L N) (Sx.face L N) Sx.face_smul m _ _ (Nat.one_le_pow _ _ (by norm_num))
    (sx_exact L N m)
    (fun p hp => ⟨(orb L N p).1, (orb L N p).2.trans (orbBound_mono L N hp)⟩)
    (fun p _ => stab L N p)
end UpperTheory.V.KT
