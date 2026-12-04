-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.fa_iota2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:12:04.354749+00:00
-- url     : https://prove2.me/submissions/d548b748-e7da-411a-8ff6-de275687c774

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Definitions.hex_75.hex_bd.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_EmbMMul
import Definitions.hex_00.hex_43.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_Emb2DiaMulVecIncVY
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_62.hex_4f.Thm_PositivityTheory_ThKEnd_Grp_incM_conj
import Theorems.hex_80.hex_e9.Thm_PositivityTheory_ThKEnd_Grp_incM_mul
import Theorems.hex_20.hex_df.Thm_PositivityTheory_ThKEnd_Two_Dual_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (hH : IsPlane σ H W W₁) (u v : Fin d₁ → AE F E) : fa σ W.J (incM F H.ι *ᵥ u) (incM F H.ι *ᵥ v) = fa σ W₁.J u v := by
  have e : (fun i => cA σ ((incM F H.ι *ᵥ v) i)) = incM F (H.ι.map σ) *ᵥ fun i => cA σ (v i) :=
    incM_conj (F := F) (σ := σ) H.ι ▸ funext fun i => RingHom.map_mulVec (cA σ).toRingHom (incM F H.ι) v i
  rw [fa, fa, e, ← hH.gram, incM_mul, incM_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u]
  exact congrArg (· ⬝ᵥ _) (Matrix.vecMul_transpose _ _).symm
end PositivityTheory.ThKEnd.Two
