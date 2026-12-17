-- Prove2me | solution 1 for GlobalTheory.ShFam.MetsTest.gram_some_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:34.388746+00:00
-- url     : https://prove2.me/submissions/c263fafd-9d60-4c24-ba53-cd2302e5fba6

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_6c.hex_52.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TendstoCutWt
import Theorems.hex_d1.hex_c8.Thm_GlobalTheory_ShFam_MetsTest_cutWt_mem_Ioo
import Theorems.hex_5e.hex_a0.Thm_GlobalTheory_ShFam_MetsTest_gram_some
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9b.hex_2f.Thm_GlobalTheory_HodgeDomain_BdData_exp_le_r
import Theorems.hex_e5.hex_5f.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_wt_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad GlobalTheory.ShFam ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TrueGeo
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MetsTest
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s)
  {σ σ' : κ.c.F →+* ℂ} {y : CxPts (genStr s.T.Z) σ}
namespace GlobalTheory.ShFam.MetsTest
theorem _root_.solution {R : ℝ} (hR : 2 ≤ R) (hy : ¬ LiesIn y (genBd s.T.Z)) (hr : x.r σ y ≤ R ^ 2)
    (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)) (t : D.what₂.Tau)
    (h : x.gram y g (DV.tauEmb D t) ≠ (x.hodge σ).gram y g _) :
    (x.eigMetAt σ (some R)).gram y g (DV.tauEmb D t) ≠ x.gram y g _ ∧
      (x.eigMetAt σ (some R)).gram y g (DV.tauEmb D t) ≠ (x.hodge σ).gram y g _ := by
  obtain ⟨w0, w1⟩ := cutWt_mem_Ioo x.kap hR ((Real.exp_pos 1).trans_le (x.exp_le_r σ y)) hr
  rw [← x.wt_eq hR hy] at w0 w1
  rw [gram_some, mix]
  have a0 : ((x.wt σ R y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 w0.ne'
  have a1 : ((1 - x.wt σ R y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_pos.2 w1).ne'
  refine ⟨fun e => h (smul_right_injective _ a0 ?_), fun e => h (smul_right_injective _ a1 ?_)⟩
  · push_cast at e ⊢
    rw [sub_smul, one_smul] at e
    linear_combination (norm := module) -e
  · push_cast at e ⊢
    linear_combination (norm := module) e
end GlobalTheory.ShFam.MetsTest
