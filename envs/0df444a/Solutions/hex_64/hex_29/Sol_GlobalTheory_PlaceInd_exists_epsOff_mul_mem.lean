-- Prove2me | solution 1 for GlobalTheory.PlaceInd.exists_epsOff_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:46:27.924259+00:00
-- url     : https://prove2.me/submissions/9f094583-0f8b-46da-ad6f-cd74300948c8

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteOfTrivOutside
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruenceElementDecompose
import Definitions.hex_3d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitOfGPl
import Definitions.hex_62.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicGLInductionOverPlaces
import Theorems.hex_2a.hex_f3.Thm_GlobalTheory_PlaceInd_compAt_epsOff_of_mem
import Theorems.hex_be.hex_11.Thm_GlobalTheory_PlaceInd_epsOff_mem
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_3d.hex_a4.Thm_GlobalTheory_FormInner_exists_int_off
import Theorems.hex_b8.hex_9e.Thm_GlobalTheory_InertUmax_eq_zero_of_compAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open TensorProduct
open GlobalTheory GlobalTheory.PlaceInd
open GlobalTheory.IdemSplit GlobalTheory.CongSplit GlobalTheory.InertUmax
variable (L : Type) [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.PlaceInd
theorem _root_.solution (z : AL L) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield L))), epsOff L T * z ∈ ALint L := by
  classical
  obtain ⟨S, Y, hY, h⟩ := GlobalTheory.FormInner.exists_int_off z
  refine ⟨S, ?_⟩
  have e : epsOff L S * z = epsOff L S * Y := by
    apply sub_eq_zero.1
    apply eq_zero_of_compAt
    intro w
    rw [map_sub, map_mul, map_mul]
    by_cases hw : w ∈ S
    · rw [compAt_epsOff_of_mem L hw]; ring
    · rw [h w hw]; ring
  rw [e]
  exact Subring.mul_mem _ (epsOff_mem L S) hY
end GlobalTheory.PlaceInd
