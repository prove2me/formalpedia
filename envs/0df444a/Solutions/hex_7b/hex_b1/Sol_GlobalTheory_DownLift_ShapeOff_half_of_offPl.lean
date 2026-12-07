-- Prove2me | solution 1 for GlobalTheory.DownLift.ShapeOff.half_of_offPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:28.041271+00:00
-- url     : https://prove2.me/submissions/0f60f80d-001c-4d42-8474-bc88f09f4f1b

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalThetaPairExistence
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFinsetOfMemNhds
import Definitions.hex_9d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiVNeOneOfTrace
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_cd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCartanInvOneOfOnb
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlacesThetaFunctionFixedVectorShape
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_91.hex_db.Thm_GlobalTheory_FinTranslate_smul_eq_zero_of_inf
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a1.hex_47.Thm_GlobalTheory_PlaceIdem_single_ne
import Theorems.hex_a5.hex_ef.Thm_GlobalTheory_PlaceIdem_single_same
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_70.hex_fd.Thm_GlobalTheory_SnMass_Inhab_single_ne
import Theorems.hex_8e.hex_f6.Thm_GlobalTheory_SnMass_Inhab_single_same
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_88.hex_7c.Thm_GlobalTheory_StdCharTotReal_single_ne
import Theorems.hex_b8.hex_c2.Thm_GlobalTheory_StdCharTotReal_single_same
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
variable {S T : HSp D}
namespace GlobalTheory.DownLift.ShapeOff
theorem _root_.solution (Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))) {u : WO S T} (hu : OffPl Sb u) :
    u ∈ GlobalTheory.PlaceModel.half S T (offE D Sb) := by
  refine (GlobalTheory.PlaceModel.isHalf_iff S T).1 fun i j => ?_
  have h1 : algebraMap (AF D.host.F) (AE D) (GlobalTheory.FinTranslate.eInf D) * u i j = 0 := by
    rw [← Algebra.smul_def]
    exact GlobalTheory.FinTranslate.smul_eq_zero_of_inf (congrFun (congrFun hu.1 i) j)
  have h2 : ∀ v ∈ Sb, algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 (singleV D.host.F v 1)) * u i j = 0 :=
    fun v hv => hu.2 v hv _ ⟨_, rfl, GlobalTheory.StdCharTotReal.single_same v 1,
      fun w hw => GlobalTheory.StdCharTotReal.single_ne v 1 hw⟩ i j
  have e : pairA D.host.F 0 (offIdem D.host.F Sb) =
      1 - GlobalTheory.FinTranslate.eInf D - ∑ v ∈ Sb, pairA D.host.F 0 (singleV D.host.F v 1) := by
    have e0 : ∑ v ∈ Sb, pairA D.host.F 0 (singleV D.host.F v 1) = pairA D.host.F 0 (∑ v ∈ Sb, singleV D.host.F v 1) :=
      (map_sum (AddMonoidHom.inr (Ainf D.host.F) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F)) _ _).symm
    rw [e0]
    exact Prod.ext (show (0 : Ainf D.host.F) = 1 - 1 - 0 by ring)
      (show 1 - ∑ v ∈ Sb, singleV D.host.F v 1 = 1 - 0 - ∑ v ∈ Sb, singleV D.host.F v 1 by rw [sub_zero])
  unfold offE
  rw [e, RingHom.map_sub, RingHom.map_sub, RingHom.map_one, map_sum, sub_mul, sub_mul, one_mul, h1, Finset.sum_mul,
    Finset.sum_eq_zero h2, sub_zero, sub_zero]
end GlobalTheory.DownLift.ShapeOff
