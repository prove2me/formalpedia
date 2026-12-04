-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.rat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:16:18.89321+00:00
-- url     : https://prove2.me/submissions/029e1f57-e9be-4823-982e-e92d4c66d016

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_e0.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StageSub
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Theorems.hex_4a.hex_8a.Thm_PositivityTheory_ThKEnd_Two_inc_inj
import Theorems.hex_ca.hex_b2.Thm_PositivityTheory_ThKEnd_Grp_Tri_zero_mul
import Theorems.hex_94.hex_76.Thm_PositivityTheory_ThKEnd_Grp_mat_mul_inv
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution {J : Matrix (Fin d) (Fin d) E} (g : UA σ J) : g ∈ ratU σ J ↔ ∃ A, mat g = incM F A := by
  refine ⟨fun ⟨A, h⟩ => ⟨A.1, (congrArg Units.val h).symm⟩, fun ⟨A, h⟩ => ?_⟩
  have h1 : A.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (mat_mul_inv g)
    rw [Matrix.det_mul, h, incM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, zero_mul, Matrix.det_one] at this
    exact zero_ne_one (inc_inj (F := F) (E := E) (by rw [map_zero, map_one, this]))
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A h1, Units.ext h.symm⟩
end PositivityTheory.ThKEnd.Two
