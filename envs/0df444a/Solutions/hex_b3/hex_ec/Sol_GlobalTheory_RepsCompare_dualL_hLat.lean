-- Prove2me | solution 1 for GlobalTheory.RepsCompare.dualL_hLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:19.282087+00:00
-- url     : https://prove2.me/submissions/26cbd9cd-f75b-4017-8055-f0e1f7eebf60

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_e6.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SublevelSplitting
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSplitPlaceOfSplitPl
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Theorems.hex_30.hex_8a.Thm_GlobalTheory_RepsCompare_coe_hLat
import Theorems.hex_5d.hex_9c.Thm_GlobalTheory_RepsCompare_isUnA_gf
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_AdLat_latOf_selfDual
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_95.hex_af.Thm_GlobalTheory_UnRep_ClassFin_mem_one_iff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RepsCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
open GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.FullReps GlobalTheory.Member
variable {D : D7}
namespace GlobalTheory.RepsCompare
theorem _root_.solution (V : HSp D) (g : Bridge.Gf V) : Formalism.L2.Herm.dualL D.sp.cm V (Bridge.hLat V g) = Bridge.hLat V g := by
  obtain ⟨-, -, hfg, hsp, c2, -, -, gh, gd, -, hsd⟩ := latHat_eq_hat_and_gram D V
  have key := latOf_selfDual D.host.F D.host.E V.rank (latC V) (cF D) V.gramᵀ 1 g.1 hfg hsp c2 gh gd one_ne_zero hsd
    (isUnA_gf V g)
  unfold Formalism.L2.Herm.dualL
  conv_rhs => rw [← Submodule.span_eq (Bridge.hLat V g)]
  congr 1
  ext v
  rw [coe_hLat, ← key, ← coe_hLat]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  have e : Formalism.UG.hform (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram y v = ∑ a, ∑ b, v a * V.gramᵀ a b * cF D (y b) := by
    unfold Formalism.UG.hform
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change star (y b) * V.gram b a * v a = v a * V.gram b a * star (y b)
    ring
  rw [e, FractionalIdeal.mem_one_iff]
  exact Iff.rfl
end GlobalTheory.RepsCompare
