-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.fr_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:54:00.929615+00:00
-- url     : https://prove2.me/submissions/ea5adafc-24a4-46df-8c04-92de03c7d436

import Definitions.hex_8d.hex_b6.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AdelicInclusionThirdIdempotent
import Definitions.hex_1e.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvgEqOfIsAv
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_d2.hex_94.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_IsAvLeft
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
theorem _root_.solution {r : ℕ} (hr : r ≤ j) : Fr (σ : E →+* E) W.J (fst u hr) (fst u' hr) := by
  have k : ∀ a b : Matrix (Fin d) (Fin j) E, (fst a hr)ᵀ * W.J * (fst b hr).map (σ : E →+* E) =
      (aᵀ * W.J * b.map (σ : E →+* E)).submatrix (Fin.castLE hr) (Fin.castLE hr) := fun a b => rfl
  exact ⟨h.cc, h.sk, by rw [k, h.uu]; rfl, by rw [k, h.vv]; rfl, by rw [k, h.uv, Matrix.submatrix_one _ (Fin.castLE_injective hr)]⟩
end PositivityTheory.ThKEnd.Cusp
