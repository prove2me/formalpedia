-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.redM_mul_intM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:31:37.707058+00:00
-- url     : https://prove2.me/submissions/01bd34e9-314c-4d84-9fd3-92a9f278b4a8

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_6a.hex_5f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntM_intM
import Theorems.hex_5e.hex_2f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntM_mul
import Theorems.hex_e9.hex_ea.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_redM_of_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution (PP : Formalism.L2.DIV.Pl D.host.E) {a b : ℕ} {N : Matrix (Fin b) (Fin a) (EAf D)} (hN : IsIntM N)
    (y : GL (Fin a) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) :
    redM PP (N * intM y) = redM PP N * (y : Matrix (Fin a) (Fin a) _).map (Formalism.L2.DIV.resS D.host.F PP) := by
  ext i j
  have : (⟨(N * intM y) i j, isIntM_mul hN (isIntM_intM y) i j⟩ : ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) =
      ∑ k, ⟨N i k, hN i k⟩ * (y : Matrix (Fin a) (Fin a) _) k j := by
    apply Subtype.ext
    show (N * intM y) i j = ((∑ k, ⟨N i k, hN i k⟩ * (y : Matrix (Fin a) (Fin a) _) k j :
      ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) : EAf D)
    rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun k _ => rfl
  calc redM PP (N * intM y) i j
      = Formalism.L2.DIV.resS D.host.F PP ⟨(N * intM y) i j, isIntM_mul hN (isIntM_intM y) i j⟩ :=
        redM_of_int PP (isIntM_mul hN (isIntM_intM y)) i j
    _ = Formalism.L2.DIV.resS D.host.F PP (∑ k, ⟨N i k, hN i k⟩ * (y : Matrix (Fin a) (Fin a) _) k j) := congrArg _ this
    _ = ∑ k, Formalism.L2.DIV.resS D.host.F PP ⟨N i k, hN i k⟩ *
          Formalism.L2.DIV.resS D.host.F PP ((y : Matrix (Fin a) (Fin a) _) k j) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun k _ => map_mul _ _ _
    _ = _ := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [← redM_of_int PP hN i k]; rfl
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
