-- Prove2me | solution 1 for GlobalTheory.AdIsom.dualL_lat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:48:48.653705+00:00
-- url     : https://prove2.me/submissions/f791d058-d8fc-409f-8634-00d8c7c7c7a7

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Theorems.hex_03.hex_f4.Thm_GlobalTheory_AdIsom_cjA_mem_iff
import Theorems.hex_c2.hex_f9.Thm_GlobalTheory_AdIsom_inc_mem_iff
import Theorems.hex_82.hex_67.Thm_GlobalTheory_AdIsom_inc_mem_hat
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_AdIsom_inc_mem_hat_iff
import Theorems.hex_9f.hex_58.Thm_GlobalTheory_AdIsom_cjA_hA
import Theorems.hex_4c.hex_ce.Thm_GlobalTheory_AdIsom_dual_hat_lat
import Theorems.hex_50.hex_02.Thm_GlobalTheory_AdIsom_hA_mem_of_forall
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_95.hex_cf.Thm_Formalism_UG_P_csDual_hform_incl
import Theorems.hex_84.hex_4f.Thm_GlobalTheory_HeckeVal_inc_mem_iff
import Theorems.hex_fc.hex_66.Thm_GlobalTheory_NormSum_AdLattice_lat_isLattice
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
variable (V : HSp D)
variable {V}
namespace GlobalTheory.AdIsom
theorem _root_.solution {β β' : GL (Fin V.rank) (EAf D)}
    (h : Formalism.UG.cT (cjA D) β.val * V.gram.map (inc D) * β'.val = 1) :
    Formalism.L2.Herm.dualL D.sp.cm V (lat β) = lat β' := by
  unfold Formalism.L2.Herm.dualL
  conv_rhs => rw [← Submodule.span_eq (lat β')]
  congr 1
  ext y
  have e : ∀ x : Fin V.rank → D.host.E, hA V (fun i => inc D (x i)) (fun i => inc D (y i)) ∈ OA D ↔
      Formalism.UG.hform (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram x y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    intro x
    rw [← cjA_mem_iff, cjA_hA, ← inc_mem_iff, ← Formalism.UG.P.csDual_hform_incl D.sp.cm.sig V.gram]
    rfl
  rw [SetLike.mem_coe, ← inc_mem_hat_iff (GlobalTheory.NormSum.AdLattice.lat_isLattice β'), ← dual_hat_lat h]
  exact ⟨fun H => hA_mem_of_forall fun x hx => (e x).2 (H x hx), fun H x hx => (e x).1 (H _ (inc_mem_hat hx))⟩
end GlobalTheory.AdIsom
