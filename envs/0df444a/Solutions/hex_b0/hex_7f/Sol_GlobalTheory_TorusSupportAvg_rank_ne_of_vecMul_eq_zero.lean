-- Prove2me | solution 1 for GlobalTheory.TorusSupportAvg.rank_ne_of_vecMul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:55:00.809654+00:00
-- url     : https://prove2.me/submissions/62cb6205-9cfa-49dc-b9f6-6a5fb0800848

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzB
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientSchwartzAverage
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.TorusSupportAvg
namespace GlobalTheory.TorusSupportAvg
theorem _root_.solution {K : Type} [Field K] {n d : ℕ} {c : Fin n → K} (hc : c ≠ 0)
    {Y : Matrix (Fin n) (Fin d) K} (h : Matrix.vecMul c Y = 0) : Y.rank ≠ n := by
  rw [← Matrix.rank_transpose, Matrix.rank]
  have hker : c ∈ LinearMap.ker Yᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, h]
  have hne : LinearMap.ker Yᵀ.mulVecLin ≠ ⊥ := by
    intro hb; rw [hb, Submodule.mem_bot] at hker; exact hc hker
  have hpos : 0 < Module.finrank K (LinearMap.ker Yᵀ.mulVecLin) := by
    rw [Nat.pos_iff_ne_zero]; exact fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
  have hrn := LinearMap.finrank_range_add_finrank_ker Yᵀ.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  omega
end GlobalTheory.TorusSupportAvg
