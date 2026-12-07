-- Prove2me | solution 1 for GlobalTheory.SWLink.Darb.exists_pt_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:23.672922+00:00
-- url     : https://prove2.me/submissions/b4b07761-a6a9-43fa-a747-0401c8b446ca

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxBasisAdaptedCoordinates
import Theorems.hex_7f.hex_93.Thm_GlobalTheory_SWLink_Darb_cat_map
import Theorems.hex_89.hex_e4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_cj_cj
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_af.hex_85.Thm_GlobalTheory_SWLink_cj_rat
import Theorems.hex_48.hex_d2.Thm_GlobalTheory_SWLink_exists_cat
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_ThetaLatIndex_cj_cj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.Darb
variable {D : D7} {m n d : ℕ}
namespace GlobalTheory.SWLink.Darb
theorem _root_.solution (T : GL (Fin (n + n)) D.host.E) (u : Matrix (Fin m) (Fin (n + n)) D.host.E) :
    ∃ q x : Matrix (Fin m) (Fin n) D.host.E, (rat u : Mx D m (n + n)) = pt T (rat q) (rat x) := by
  obtain ⟨p, y, h⟩ := exists_cat (u * (T⁻¹).1ᵀ)
  refine ⟨p.map D.sp.cm.sig, y.map D.sp.cm.sig, ?_⟩
  have h1 : u = cat p y * T.1ᵀ := by
    rw [← h, Matrix.mul_assoc, ← Matrix.transpose_mul, T.mul_inv, Matrix.transpose_one, Matrix.mul_one]
  rw [pt, ← cj_rat, ← cj_rat, cj_cj, cj_cj, h1, rat_mul, rat, cat_map]
  rfl
end GlobalTheory.SWLink.Darb
