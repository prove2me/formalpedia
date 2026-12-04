-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.Par.conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:14:24.593621+00:00
-- url     : https://prove2.me/submissions/ec6ed154-0ac5-4ed8-b9c6-6a1aab27bc16

import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Theorems.hex_21.hex_0d.Thm_PositivityTheory_ThKEnd_Grp_fa_mat
import Theorems.hex_f6.hex_ee.Thm_PositivityTheory_ThKEnd_Grp_fa_smul
import Theorems.hex_d6.hex_0d.Thm_PositivityTheory_ThKEnd_Grp_inv_vec
import Theorems.hex_94.hex_76.Thm_PositivityTheory_ThKEnd_Grp_mat_mul_inv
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Tow.Levi
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
variable {J : Matrix (Fin d) (Fin d) E} {x x' : Fin d → E} {s t : (AE F E)ˣ} {m m' g : UA σ J}
namespace PositivityTheory.ThKEnd.Grp
namespace Par
theorem _root_.solution (h : Par x t m) (hg : mat g *ᵥ incV F x = s.1 • incV F x') : Par x' t (g * m * g⁻¹) := by
  have e : mat g⁻¹ *ᵥ incV F x' = (s⁻¹).1 • incV F x :=
    inv_vec (by rw [Matrix.mulVec_smul, hg, smul_smul, Units.inv_mul, one_smul])
  constructor
  · rw [mat_mul, mat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, h.1, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hg, smul_comm t.1, smul_smul _ s.1, Units.inv_mul, one_smul]
  · intro w hw
    obtain ⟨a, ha⟩ := h.2 (mat g⁻¹ *ᵥ w) (by
      rw [← fa_mat g, hg, fa_smul, Matrix.mulVec_mulVec, mat_mul_inv, Matrix.one_mulVec, hw, mul_zero])
    refine ⟨a * s.1, ?_⟩
    rw [mat_mul, mat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_add, Matrix.mulVec_mulVec, mat_mul_inv,
      Matrix.one_mulVec, Matrix.mulVec_smul, hg, smul_smul]
end Par
end PositivityTheory.ThKEnd.Grp
