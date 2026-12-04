-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.emb2_map_inclR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:55:19.049745+00:00
-- url     : https://prove2.me/submissions/21d981b7-f2c9-43aa-bf82-e4f7fcb2ba4f

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Definitions.hex_75.hex_bd.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_EmbMMul
import Definitions.hex_00.hex_43.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_Emb2DiaMulVecIncVY
import Theorems.hex_6f.hex_6a.Thm_PositivityTheory_ThKEnd_Two_cols_map
import Theorems.hex_97.hex_68.Thm_PositivityTheory_ThKEnd_Two_mat_emb2_eq_embM
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_56.hex_2f.Thm_PositivityTheory_ThKEnd_Grp_incM_mulVec
import Theorems.hex_20.hex_df.Thm_PositivityTheory_ThKEnd_Two_Dual_map
import Theorems.hex_cc.hex_d5.Thm_PositivityTheory_ThKEnd_Two_embM_map
import Theorems.hex_80.hex_dd.Thm_PositivityTheory_ThKEnd_Two_rat_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix MatrixGroups Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ d₂ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {W₂ : Spc F E d₂} {H : Plane E d d₁} {H₁ : Plane E d₁ d₂}
variable (h : IsCMExt F E σ) (hJ : ∀ i j, σ (W.J j i) = -W.J i j) (hH : IsPlane σ H W W₁) (hH₁ : IsPlane σ H₁ W₁ W₂)
include h hJ hH hH₁
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (g : SL(2, E)) : emb2 h hJ hH hH₁ (Matrix.SpecialLinearGroup.map (inclR (F := F) (AF F)) g) ∈ ratU σ W.J :=
  (rat_iff _).2 ⟨embM σ W.J (cols H.x (H.ι *ᵥ H₁.x)) (cols H.y (H.ι *ᵥ H₁.y)) g.1 ((g⁻¹).1.map σ)ᵀ, by
    refine Eq.trans ?_ (embM_map (c' := cA σ) (X := cols H.x (H.ι *ᵥ H₁.x)) (Y := cols H.y (H.ι *ᵥ H₁.y)) (inclR (F := F) (AF F))
      (fun _ => rfl) _ _).symm
    rw [mat_emb2_eq_embM, ← map_inv, incM_mulVec, incM_mulVec, ← cols_map, ← cols_map]
    rfl⟩
end PositivityTheory.ThKEnd.Two
