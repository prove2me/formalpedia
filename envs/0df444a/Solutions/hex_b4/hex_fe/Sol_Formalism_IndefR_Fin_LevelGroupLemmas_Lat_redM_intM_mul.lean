-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.redM_intM_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:17.152779+00:00
-- url     : https://prove2.me/submissions/f7754706-6fe3-4490-8ebb-366731952340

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
    (y : GL (Fin b) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) :
    redM PP (intM y * N) = (y : Matrix (Fin b) (Fin b) _).map (Formalism.L2.DIV.resS D.host.F PP) * redM PP N := by
  ext i j
  have : (⟨(intM y * N) i j, isIntM_mul (isIntM_intM y) hN i j⟩ : ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) =
      ∑ k, (y : Matrix (Fin b) (Fin b) _) i k * ⟨N k j, hN k j⟩ := by
    apply Subtype.ext
    show (intM y * N) i j = ((∑ k, (y : Matrix (Fin b) (Fin b) _) i k * ⟨N k j, hN k j⟩ :
      ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) : EAf D)
    rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun k _ => rfl
  calc redM PP (intM y * N) i j
      = Formalism.L2.DIV.resS D.host.F PP ⟨(intM y * N) i j, isIntM_mul (isIntM_intM y) hN i j⟩ :=
        redM_of_int PP (isIntM_mul (isIntM_intM y) hN) i j
    _ = Formalism.L2.DIV.resS D.host.F PP (∑ k, (y : Matrix (Fin b) (Fin b) _) i k * ⟨N k j, hN k j⟩) := congrArg _ this
    _ = ∑ k, Formalism.L2.DIV.resS D.host.F PP ((y : Matrix (Fin b) (Fin b) _) i k) *
          Formalism.L2.DIV.resS D.host.F PP ⟨N k j, hN k j⟩ := by
        rw [map_sum]; exact Finset.sum_congr rfl fun k _ => map_mul _ _ _
    _ = _ := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [← redM_of_int PP hN k j]; rfl
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
