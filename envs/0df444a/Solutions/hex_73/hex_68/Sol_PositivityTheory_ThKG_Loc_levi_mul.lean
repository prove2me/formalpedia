-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.levi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:21:53.741991+00:00
-- url     : https://prove2.me/submissions/954517df-02ac-48e8-95f5-9525f2581788

import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_33.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LeviEx
import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Theorems.hex_ff.hex_68.Thm_PositivityTheory_ThKG_Loc_mat_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution {t t' : (AE F E)ˣ} {h h' : UA σ W₁.J} {m m' : UA σ W.J} (a : IsLevi H' t h m) (b : IsLevi H' t' h' m') :
    IsLevi H' (t * t') (h * h') (m * m') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mat_mul, ← Matrix.mulVec_mulVec, b.1, Matrix.mulVec_smul, a.1, smul_smul, Units.val_mul, mul_comm]
  · rw [mat_mul, ← Matrix.mulVec_mulVec, b.2.1, Matrix.mulVec_smul, a.2.1, smul_smul, ← map_mul, ← Units.val_mul, mul_inv_rev]
  · rw [mat_mul, Matrix.mul_assoc, b.2.2, ← Matrix.mul_assoc, a.2.2, Matrix.mul_assoc, mat_mul]
end PositivityTheory.ThKG.Loc
