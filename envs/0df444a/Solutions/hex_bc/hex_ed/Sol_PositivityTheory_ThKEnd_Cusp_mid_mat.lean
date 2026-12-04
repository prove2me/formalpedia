-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.mid_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:53:02.145769+00:00
-- url     : https://prove2.me/submissions/233a6965-6258-4249-b3cf-7f9c26282a3f

import Definitions.hex_8d.hex_b6.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AdelicInclusionThirdIdempotent
import Definitions.hex_1e.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvgEqOfIsAv
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_d2.hex_94.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_IsAvLeft
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2d.hex_37.Thm_PositivityTheory_ThKEnd_Cusp_Fr_mid_mul
import Theorems.hex_1a.hex_7c.Thm_PositivityTheory_ThKEnd_Cusp_Fr_row_mul
import Theorems.hex_a8.hex_57.Thm_PositivityTheory_ThKEnd_Cusp_adj_mat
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKEnd.Two
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d j : ℕ}
  {W : Spc F E d} {u u' : Matrix (Fin d) (Fin j) E}
open GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.CuspRep.Generic
variable (C : Ctx σ W) (h : Fr (σ : E →+* E) W.J u u') {ct : (UA σ W.J → ℂ) → UA σ W.J → ℂ} (H : IsCt (colSp u) ct)
  {f : UA σ W.J → ℂ} (hf : IsAut (W := W) f)
include C h H hf
omit C H hf
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution {s t : UA σ W.J} (a : mat s * incM F u = incM F u) (b : mat t⁻¹ * incM F u = incM F u) :
    mid (cR σ) (incM F W.J) (incM F u) (incM F u') (mat (s * t)) =
      mid (cR σ) (incM F W.J) (incM F u) (incM F u') (mat s) * mid (cR σ) (incM F W.J) (incM F u) (incM F u') (mat t) := by
  have := (frA h).row_mul (adj_mat t) (g := 1) (by rw [Matrix.mul_one, b])
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, Matrix.one_mul] at this
  rw [mat_mul, (frA h).mid_mul (by rw [e1, ← Matrix.mul_assoc, a]) (by rw [e3, Matrix.neg_mul, Matrix.mul_assoc, this])]
end PositivityTheory.ThKEnd.Cusp
