-- Prove2me | solution 1 for GlobalTheory.VanishLocInv.evFin_build
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:52.569039+00:00
-- url     : https://prove2.me/submissions/4b5ef10b-154e-4dd4-9e44-5073cb0ba31a

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationIsoBTriplePair
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.VanishLocInv
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.VanishLocInv
theorem _root_.solution (y : mixedEmbedding.mixedSpace F) (T : Finset (Pl F)) (p : ∀ w : Pl F, Fv F w) (u : Pl F) :
    evFin F u (build y T p) = if u ∈ T then p u else 0 := by
  rw [build, map_add, map_sum]
  have h0 : evFin F u (atInf y) = 0 := by
    show evalV F u (0 : Af F) = 0
    exact map_zero _
  rw [h0, zero_add]
  split_ifs with hu
  · rw [Finset.sum_eq_single u]
    · exact GlobalTheory.LatVac.evFin_liftV u (p u)
    · intro w _ hw
      exact GlobalTheory.AdelicU.evalV_singleFin_ne (Ne.symm hw) _
    · intro h; exact absurd hu h
  · apply Finset.sum_eq_zero
    intro w hw
    exact GlobalTheory.AdelicU.evalV_singleFin_ne (fun h : u = w => hu (h ▸ hw)) _
end GlobalTheory.VanishLocInv
