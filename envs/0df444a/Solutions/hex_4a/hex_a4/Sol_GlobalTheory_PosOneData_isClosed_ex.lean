-- Prove2me | solution 1 for GlobalTheory.PosOneData.isClosed_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:08:11.316646+00:00
-- url     : https://prove2.me/submissions/7067747a-788c-452d-bfad-b39e2f5813aa

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_56.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormEqOfNcardPlacesOver
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_23.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyBesselPeriodPositionOneData
import Theorems.hex_84.hex_57.Thm_GlobalTheory_PosOneData_closed_fix
import Theorems.hex_f9.hex_92.Thm_GlobalTheory_PosOneData_closed_range
import Theorems.hex_3d.hex_a0.Thm_GlobalTheory_PosOneData_closed_supp
import Theorems.hex_23.hex_ec.Thm_GlobalTheory_PosOneData_closed_forall
import Theorems.hex_16.hex_27.Thm_GlobalTheory_PosOneData_ex_eq
import Theorems.hex_74.hex_5b.Thm_GlobalTheory_PosOneData_exists_leftInverse
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PosOneData
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
variable {D : D7}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (d : BesselDatum A B ι)
namespace GlobalTheory.PosOneData
theorem _root_.solution {ε : AE D} (hε : ε * ε = ε) (i : Fin (d.ρ + 1)) : IsClosed (d.Ex ε i : Set (GA D B)) := by
  have : T2Space (AF D.host.F) := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField _
  have : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
  have : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) _
  obtain ⟨e⟩ := GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := D.host.F) (E := D.host.E) (AF D.host.F)
  have : T2Space (AE D) := e.isEmbedding.t2Space
  have hm : Continuous (mt B) := Units.continuous_val.comp continuous_subtype_val
  obtain ⟨L, hL⟩ := exists_leftInverse d
  rw [ex_eq]
  have hz : ∀ v, IsClosed {g | ε • (actV B g v - vecA B v) = 0} := fun v => closed_fix hm (vecA B v)
  have h1 : IsClosed {g | SuppAt ε B g} := closed_supp hm
  exact h1.and ((closed_forall fun x => hz _).and ((closed_forall fun x => hz _).and
    ((closed_forall fun x => closed_forall fun _ => hz _).and (closed_range hε hL hm (vecA B (d.aux i))))))
end GlobalTheory.PosOneData
