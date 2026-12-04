-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.class_lattice_eq_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:57:38.214104+00:00
-- url     : https://prove2.me/submissions/d0bc000c-caf0-405e-8736-fa3b9734f156

import Definitions.hex_93.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValS
import Definitions.hex_a0.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_LevelZeroClassLatticeIntegral
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_e3.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_ClassesLevelZeroNonempty
import Theorems.hex_0c.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_isLat_lat
import Theorems.hex_3c.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_Comp_eq_glob_of_hat
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.UG Formalism.UG.CS Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution {D : D7} (Lv : LevelData D) (u : D.what₂.Word) (c : (D.mem u).C.cls 0) :
    (K0 D).lat (D.clsLat u 0 c) = globLat ((Lv u).y c).1 (Lv u).Lb :=
  eq_glob_of_hat ((K0 D).isLat_lat (D.clsLat_lat u 0 c)) _ (fun v => by exact (Lv u).y_lat c v)
end Formalism.L2.GlobalTheoryTheory.ColValS
