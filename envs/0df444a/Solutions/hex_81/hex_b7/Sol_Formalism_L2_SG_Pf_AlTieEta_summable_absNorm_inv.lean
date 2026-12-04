-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieEta.summable_absNorm_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:37.749825+00:00
-- url     : https://prove2.me/submissions/68acf815-7dac-42a8-a32d-81a5d83d0e01

import Mathlib
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlpBoundHolds
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Theorems.hex_82.hex_0e.Thm_Formalism_FourierDecayAlt_P_DensitySumsAndDomination_densSum
import Theorems.hex_7a.hex_82.Thm_Formalism_L2_SG_DataCut_qP_nonneg
import Theorems.hex_a4.hex_83.Thm_Formalism_L2_SG_Pf_LocModel_qPl_eq
import Theorems.hex_9f.hex_b8.Thm_Formalism_L2_SG_Pf_placesOver_holds
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieEta
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (X : HidaSetting D)
variable {X}
namespace Formalism.L2.SG.Pf.AlTieEta
theorem _root_.solution (i : ℕ) (hi : 2 ≤ i) :
    Summable (fun p : PlF D => (((Ideal.absNorm p.asIdeal : ℕ) : ℝ))⁻¹ ^ i) := by
  have hP := Formalism.L2.SG.Pf.placesOver_holds D
  have hsum : ∀ S : Finset (PlF D), ∑ p ∈ S, (Formalism.L2.SG.DataCut.qP p ^ i)⁻¹ ≤ 3 * (D.R.f : ℝ) * ((2 : ℝ) ^ i)⁻¹ := by
    intro S
    exact Formalism.FourierDecayAlt.P.DensitySumsAndDomination.densSum (PlF D) S Formalism.L2.SG.DataCut.qP Loc.resChar D.R.f i hi
      (fun p _ => ⟨(D.s.atP p).ellPrime.out, hP.1 p⟩)
      (fun m => hP.2 m _ (fun p hp => (Finset.mem_filter.1 hp).2))
  have haS : Summable (fun p : PlF D => (Formalism.L2.SG.DataCut.qP p ^ i)⁻¹) :=
    summable_of_sum_le (fun p => inv_nonneg.2 (pow_nonneg (Formalism.L2.SG.DataCut.qP_nonneg p) _)) hsum
  refine haS.congr fun p => ?_
  have hq : Formalism.L2.SG.DataCut.qP p = ((Ideal.absNorm p.asIdeal : ℕ) : ℝ) := Formalism.L2.SG.Pf.LocModel.qPl_eq p
  rw [hq, inv_pow]
end Formalism.L2.SG.Pf.AlTieEta
