-- Prove2me | solution 1 for GlobalTheory.AdIsom.dual_hat_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:19:51.468597+00:00
-- url     : https://prove2.me/submissions/1667ea39-8035-421d-88f1-378dc7dccc26

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Theorems.hex_27.hex_66.Thm_GlobalTheory_AdIsom_cjA_mem
import Theorems.hex_03.hex_f4.Thm_GlobalTheory_AdIsom_cjA_mem_iff
import Theorems.hex_46.hex_da.Thm_GlobalTheory_AdIsom_mem_hat_lat
import Theorems.hex_a2.hex_80.Thm_GlobalTheory_AdIsom_hA_eq
import Theorems.hex_9f.hex_58.Thm_GlobalTheory_AdIsom_cjA_hA
import Theorems.hex_c3.hex_b9.Thm_GlobalTheory_AdIsom_dual_frame_gen
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
    (h : Formalism.UG.cT (cjA D) β.val * V.gram.map (inc D) * β'.val = 1) (y : Fin V.rank → EAf D) :
    (∀ x ∈ hat (lat β), hA V x y ∈ OA D) ↔ y ∈ hat (lat β') := by
  rw [mem_hat_lat, ← dual_frame_gen (OA D) (cjA D) (fun _ => cjA_mem) h]
  refine forall_congr' fun x => ?_
  rw [mem_hat_lat, ← cjA_mem_iff, cjA_hA, hA_eq]
end GlobalTheory.AdIsom
