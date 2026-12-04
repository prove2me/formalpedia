-- Prove2me | solution 1 for GlobalTheory.FunObj.GivenAdm.intM_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:07:50.167021+00:00
-- url     : https://prove2.me/submissions/22142744-1150-45bc-a0ca-3c6968ea96aa

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_46.hex_45.Thm_GlobalTheory_FunObj_GivenAdm_isEquiv_val
import Theorems.hex_1d.hex_3a.Thm_GlobalTheory_FunObj_GivenAdm_int_frames
import Theorems.hex_14.hex_de.Thm_GlobalTheory_FunObj_GivenAdm_map_frames
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c9.hex_70.Thm_GlobalTheory_AdeleBaseChange_map_tmul_one
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_StdFrames_toAd_spec
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
variable {G : GridData L sc} {t : T} {w : Pl D.host.E}
namespace GlobalTheory.FunObj.GivenAdm
theorem _root_.solution {a b : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin b → D.host.E)}
    {Λ' : Submodule (𝓞 D.host.E) (Fin a → D.host.E)} {β : GL (Fin b) (Formalism.IndefR.Lev.EAf D)}
    {β' : GL (Fin a) (Formalism.IndefR.Lev.EAf D)} (h : IsFrame β Λ) (h' : IsFrame β' Λ') (w : Pl D.host.E) (y : homLat Λ Λ') :
    IntM (((loc w β')⁻¹).val * y.1.map (algebraMap D.host.E (Kw w)) * (loc w β).val) := by
  let ι : D.host.E →+* Formalism.IndefR.Lev.EAf D := Formalism.UG.inclE (F := D.host.F) _
  have hι : ∀ x, cpt w (ι x) = algebraMap D.host.E (Kw w) x := fun x =>
    congrArg (fun z : FiniteAdeleRing (𝓞 D.host.E) D.host.E => z w) (GlobalTheory.AdeleBaseChange.map_tmul_one (toAd_spec D) x)
  intro i j
  have h2 := (mem_OA_iff _).1 (int_frames h h' y.2 i j) w
  rw [← map_frames, Matrix.map_map, show cpt w ∘ ι = algebraMap D.host.E (Kw w) from funext hι] at h2
  exact (isEquiv_val w).le_one_iff_le_one.2 h2
end GlobalTheory.FunObj.GivenAdm
