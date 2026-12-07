-- Prove2me | solution 1 for GlobalTheory.DownLift.ShapeOff.evalV_offIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:40.290992+00:00
-- url     : https://prove2.me/submissions/17cc7212-f210-460e-9b78-751f4ee40400

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalThetaPairExistence
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFinsetOfMemNhds
import Definitions.hex_9d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiVNeOneOfTrace
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_cd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCartanInvOneOfOnb
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlacesThetaFunctionFixedVectorShape
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a1.hex_47.Thm_GlobalTheory_PlaceIdem_single_ne
import Theorems.hex_a5.hex_ef.Thm_GlobalTheory_PlaceIdem_single_same
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_70.hex_fd.Thm_GlobalTheory_SnMass_Inhab_single_ne
import Theorems.hex_8e.hex_f6.Thm_GlobalTheory_SnMass_Inhab_single_same
import Theorems.hex_88.hex_7c.Thm_GlobalTheory_StdCharTotReal_single_ne
import Theorems.hex_b8.hex_c2.Thm_GlobalTheory_StdCharTotReal_single_same
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.ShapeOff
variable {D : D7}
namespace GlobalTheory.DownLift.ShapeOff
theorem _root_.solution {F : Type} [Field F] [NumberField F] (Sb : Finset (HeightOneSpectrum (𝓞 F)))
    (w : HeightOneSpectrum (𝓞 F)) :
    (w ∈ Sb → evalV F w (offIdem F Sb) = 0) ∧ (w ∉ Sb → evalV F w (offIdem F Sb) = 1) := by
  have e1 : evalV F w (singleV F w 1) = 1 := GlobalTheory.StdCharTotReal.single_same w 1
  have e2 : ∀ v, v ≠ w → evalV F w (singleV F v 1) = 0 := fun v hv => GlobalTheory.StdCharTotReal.single_ne v 1 hv.symm
  unfold offIdem
  rw [map_sub, map_one, map_sum]
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rw [Finset.sum_eq_single_of_mem w hw fun v _ hv => e2 v hv, e1, sub_self]
  · rw [Finset.sum_eq_zero fun v hv => e2 v fun h => hw (h ▸ hv), sub_zero]
end GlobalTheory.DownLift.ShapeOff
