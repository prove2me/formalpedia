-- Prove2me | solution 1 for GlobalTheory.SWLink.mem_stabArch_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:05:47.504216+00:00
-- url     : https://prove2.me/submissions/1eb146b9-41eb-44d4-ae76-875270be30d7

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_d7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCompactUnderWittChart
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_ea.hex_9c.Thm_GlobalTheory_AdelicU_Frames_map_cT_sigR
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_AdelicU_mem_stabArch
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e4.hex_15.Thm_GlobalTheory_Mem_VolExists_infEmb_bijective
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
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
noncomputable section
open GlobalTheory GlobalTheory.SWLink
open GlobalTheory.AdelicU
namespace GlobalTheory.SWLink
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (hc : IsCMExt F E σ) {k : ℕ} (J : Matrix (Fin k) (Fin k) E) (w : InfinitePlace F)
    (τ : EmbOver E w) (x : GArch σ J w) :
    x ∈ stabArch σ J w (Formalism.UG.bc (compInf F E w) 1) ↔
      (matHom _ σ J x).1.map (infEmb τ) ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  rw [mem_stabArch, map_one, inv_one, one_mul, mul_one, Matrix.mem_unitaryGroup_iff']
  generalize matHom _ σ J x = y
  change Formalism.UG.cT _ y.1 * 1 * y.1 = 1 ↔ _
  rw [← (Matrix.map_injective (infEmb_bijective hc τ).1).eq_iff]
  beta_reduce
  rw [mul_one, Matrix.map_mul, Frames.map_cT_sigR hc, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.star_eq_conjTranspose]
end GlobalTheory.SWLink
