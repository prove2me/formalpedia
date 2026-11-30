-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.cT_gram
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T02:52:25.383143+00:00
-- url     : https://prove2.me/submissions/cca456a1-ab2b-41b9-8095-667cbf105018

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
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

theorem solution (V : HSp D) (g : GA D V) :
    ((mt V g).map (cA D))ᵀ * V.gram.map (incA D) = V.gram.map (incA D) * mt V g⁻¹ := by
  have h : ((mt V g).map (cA D))ᵀ * V.gram.map (incA D) * mt V g = V.gram.map (incA D) := g.2
  have hu : mt V g * mt V g⁻¹ = 1 := by
    show (g.1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) * ((g.1⁻¹ : GL (Fin V.rank) (AE D)) : Matrix _ _ _) = 1
    exact Units.mul_inv g.1
  calc ((mt V g).map (cA D))ᵀ * V.gram.map (incA D)
      = ((mt V g).map (cA D))ᵀ * V.gram.map (incA D) * (mt V g * mt V g⁻¹) := by rw [hu, Matrix.mul_one]
    _ = V.gram.map (incA D) * mt V g⁻¹ := by rw [← Matrix.mul_assoc, h]

