-- Prove2me | solution 1 for GlobalTheory.T.siegelWeil_anisotropic_global_form_of_doubling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:24:18.111039+00:00
-- url     : https://prove2.me/submissions/3d34c696-c452-4eeb-aec4-c97789c59213

import Mathlib
import Definitions.hex_47.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropicGlobalFormOfDoubling
import Definitions.hex_1d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFormAniso
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropicGlobalFormOfDoublingStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_37.hex_69.Thm_GlobalTheory_BottomRallis_globalFormAniso_of_siegelWeilFockAniso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.DoublingMethod → ∀ D : D7, GlobalTheory.BottomRallis.SiegelWeilFockAniso D → GlobalTheory.BottomRallis.GlobalFormAniso D := by
  first | exact @GlobalTheory.BottomRallis.globalFormAniso_of_siegelWeilFockAniso | exact GlobalTheory.BottomRallis.globalFormAniso_of_siegelWeilFockAniso | (intros; apply GlobalTheory.BottomRallis.globalFormAniso_of_siegelWeilFockAniso <;> assumption)
end _root_.GlobalTheory.T
