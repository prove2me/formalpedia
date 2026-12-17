-- Prove2me | solution 1 for GlobalTheory.BdFamily.contDiffAt_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:40:27.3434+00:00
-- url     : https://prove2.me/submissions/84efd911-8da9-4102-a980-0f005ab4c55c

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryDistanceSmoothInterior
import Theorems.hex_92.hex_9b.Thm_GlobalTheory_BdFamily_contDiffAt_comp
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_1d.Thm_GlobalTheory_AffineThickening_Lifts_sub
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_00.hex_e0.Thm_GlobalTheory_CurveDens_IsDens_sub
import Theorems.hex_72.hex_bf.Thm_GlobalTheory_GeomConn_ReadOn_eventually
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_KS_IsCob_sub
import Theorems.hex_7d.hex_8f.Thm_GlobalTheory_KS_Sym_Der_sub
import Theorems.hex_69.hex_9b.Thm_GlobalTheory_MixDens_IsDens_sub
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_MixDens_IsDens_sum
import Theorems.hex_ce.hex_ed.Thm_GlobalTheory_MixDens_IsForm_sum
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_8a.hex_1c.Thm_GlobalTheory_PolFan_IsFine_sum
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_sub
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_RelExp_HolAt_eventually
import Theorems.hex_83.hex_37.Thm_GlobalTheory_ShFam_IsDivNorm_smoothOn_log
import Theorems.hex_01.hex_19.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_liesIn_genBd_iff
import Theorems.hex_b4.hex_d4.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_nrm_pos
import Theorems.hex_14.hex_63.Thm_GlobalTheory_ShFam_isOpen_not_liesIn
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_ZH_TwSec_IsProd_sub
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
open GlobalTheory GlobalTheory.BdFamily
namespace GlobalTheory.BdFamily
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s)
    (σ : κ.c.F →+* ℂ) (n : ℕ) (U : Set (V n)) (y : V n → CxPts (genStr s.T.Z) σ), IsOpen U →
    IsHolTo U (fun b => (y b).1) → ContinuousOn y U → ∀ u ∈ U, ¬ LiesIn (y u) (genBd s.T.Z) →
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun v => x.r σ (y v)) u := by
  intro D A N j S κ s x σ n U y hU hy hc u hu hb
  have h1 : ∀ i, ContDiffAt ℝ ∞ (fun v => Real.log (x.nrm σ i (y v) ^ 2)) u := fun i =>
    contDiffAt_comp _ hU hy hc (isOpen_not_liesIn _) (x.nrm_div σ i).smoothOn_log hu
      fun h => hb ((x.liesIn_genBd_iff _).2 ⟨i, h⟩)
  refine ((contDiffAt_const (c := Real.exp 1)).sub (ContDiffAt.sum (s := Finset.univ) fun i _ => h1 i)).congr_of_eventuallyEq ?_
  filter_upwards [(hc.continuousAt (hU.mem_nhds hu)).eventually ((isOpen_not_liesIn _).mem_nhds hb)] with v hv
  rw [OddPrimesWithRootsOfUnity.r, ← Finset.prod_pow, Real.log_prod fun i _ => (pow_pos (x.nrm_pos hv i) 2).ne']
end GlobalTheory.BdFamily
