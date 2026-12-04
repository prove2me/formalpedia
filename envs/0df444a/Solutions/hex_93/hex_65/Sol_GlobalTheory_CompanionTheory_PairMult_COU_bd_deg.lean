-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.COU.bd_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:01:15.481748+00:00
-- url     : https://prove2.me/submissions/4762a1a8-4d74-4f71-a9f7-6eab0f8b92df

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Theorems.hex_54.hex_a1.Thm_GlobalTheory_CompanionTheory_PairMult_COU_bd_apply
import Theorems.hex_47.hex_9f.Thm_GlobalTheory_CompanionTheory_PairMult_COU_lift_mem
import Theorems.hex_e8.hex_d2.Thm_GlobalTheory_CompanionTheory_PairMult_COU_ann_deg
import Theorems.hex_99.hex_96.Thm_GlobalTheory_CompanionTheory_PairMult_COU_ann_eq_zero_of_degree_zero
import Theorems.hex_5b.hex_3d.Thm_GlobalTheory_CompanionTheory_PairMult_COU_cre_deg
import Theorems.hex_23.hex_c6.Thm_GlobalTheory_CompanionTheory_PairMult_COU_deg_iff
import Theorems.hex_35.hex_89.Thm_CompanionTheory_D_LK_bd_apply
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_cp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open GlobalTheory.CompanionTheory.RealMult (cp)
open GlobalTheory.CompanionTheory.RealMult.BdSqProof (d_sq sum_cp cp_jacobi)
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.PairMult.COU
theorem _root_.solution (E1 E2 : Fin n → Fin n → Module.End ℂ V) {m : ℕ} {x : Cq n V} (hx : DegQ (m + 1) x) :
    DegQ m (bdq E1 E2 x) := by
  rw [bd_apply, deg_iff]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => lift_mem _ (ann_deg i hx)) ?_
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
  cases m with
  | zero =>
    rw [ann_eq_zero_of_degree_zero j (ann_deg i hx), map_zero]
    exact Submodule.zero_mem _
  | succ m => exact cre_deg k (ann_deg j (ann_deg i hx))
end GlobalTheory.CompanionTheory.PairMult.COU
