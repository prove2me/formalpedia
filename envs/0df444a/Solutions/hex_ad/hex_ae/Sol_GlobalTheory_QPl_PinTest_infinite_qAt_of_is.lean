-- Prove2me | solution 1 for GlobalTheory.QPl.PinTest.infinite_qAt_of_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:43:07.022627+00:00
-- url     : https://prove2.me/submissions/7e02e08c-6396-42f9-b097-a3accc7999f5

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDoubleDescentRanksOneThreeFive
import Definitions.hex_e5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToOneSpherical
import Definitions.hex_4b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntIndFromCols
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_8d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatEqMul
import Definitions.hex_6b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAllStatement
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_InfiniteQAtOfIs
import Theorems.hex_30.hex_ef.Thm_GlobalTheory_QPl_PinTest_infinite_qAt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_21.hex_3b.Thm_GlobalTheory_SmoothAutCheck_gram_det_ne
import Theorems.hex_77.hex_c3.Thm_GlobalTheory_SplitOnto_gram_det_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.PinTest
open GlobalTheory.QPl.Model
variable {D : D7} {c : Comm D} {v : VCom c} {χ : ℕ → (AE D)ˣ →* Circle}
namespace GlobalTheory.QPl.PinTest
theorem _root_.solution (hc : c.Is) (hv : v.Is) {t : Tup c} (hW : WeilOK (t := t) v) (χ : ℕ → (AE D)ˣ →* Circle)
    (hχ : ∀ j, j < D.R.m → Continuous (χ j)) : {x | ∃ Q : QAt v χ, Q.q.v = x ∧ IsSphAt Q}.Infinite := by
  have h0 : D.R.m - 2 + 2 * 0 + 2 = D.R.m := by have := D.R.two_le_m; omega
  refine infinite_qAt hc.std v χ hχ (hW.tau _ h0).1 (fun j h e => ?_) (fun j hj => (hv.sd j hj).1) hv.sdT.1
  obtain ⟨h1, h2⟩ := hW.tau j h
  have hx := GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D
  rw [e, Matrix.mul_zero, Matrix.mul_zero, eq_comm, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact mul_ne_zero hx (star_ne_zero.2 hx) (neg_eq_zero.1 h2)
  · have hg := gram_det_ne c.Lz
    haveI : Nonempty (Fin c.Lz.rank) := by rw [h1]; infer_instance
    rw [h2, det_zero] at hg
    exact hg rfl
end GlobalTheory.QPl.PinTest
