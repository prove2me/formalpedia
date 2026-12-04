-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.Par.div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:12:44.158483+00:00
-- url     : https://prove2.me/submissions/c48d0a2b-0ad5-4563-8b49-24bd519ca99d

import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Theorems.hex_d6.hex_0d.Thm_PositivityTheory_ThKEnd_Grp_inv_vec
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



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
theorem _root_.solution (h : Par x t m) (h' : Par x t m') : Par x 1 (m * m'⁻¹) := by
  have e : mat m'⁻¹ *ᵥ incV F x = (t⁻¹).1 • incV F x :=
    inv_vec (by rw [Matrix.mulVec_smul, h'.1, smul_smul, Units.inv_mul, one_smul])
  refine ⟨by rw [mat_mul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, h.1, smul_smul, Units.inv_mul, Units.val_one], fun w hw => ?_⟩
  obtain ⟨a, ha⟩ := h.2 w hw
  obtain ⟨b, hb⟩ := h'.2 w hw
  have e2 : mat m'⁻¹ *ᵥ w = w - (b * (t⁻¹).1) • incV F x := by
    rw [eq_sub_iff_add_eq, mul_smul, ← e, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    exact inv_vec hb
  refine ⟨a - b, ?_⟩
  rw [mat_mul, ← Matrix.mulVec_mulVec, e2, Matrix.mulVec_sub, ha, Matrix.mulVec_smul, h.1, smul_smul, mul_assoc, Units.inv_mul,
    mul_one, sub_smul, add_sub_assoc]
end Par
end PositivityTheory.ThKEnd.Grp
