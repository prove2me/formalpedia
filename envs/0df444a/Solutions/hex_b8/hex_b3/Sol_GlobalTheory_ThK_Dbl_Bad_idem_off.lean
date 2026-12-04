-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Bad.idem_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:03:33.764411+00:00
-- url     : https://prove2.me/submissions/aaef8583-99f1-4295-84e7-1716fea4a9d0

import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_96.hex_eb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CommuteTheta
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f0.hex_7b.Thm_Formalism_L2_Pj_evI_mul
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Bad
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc (idem)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {Y : Spc F E n} {B : Base F E} {v : Pl F} {r s : ℕ}
namespace GlobalTheory.ThK.Dbl.Bad
theorem _root_.solution {z : AE F E} (h : compFin F E v z = 0) : idem F v • z = 0 := by
  let j : Fv F v ⊗[F] E →ₗ[F] AE F E := TensorProduct.map (LinearMap.inr F (Ainf F) (Af F) ∘ₗ singleFin v) LinearMap.id
  have : ∀ z, idem F v • z = j (compFin F E v z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, map_zero]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]
    | tmul a x =>
      refine congrArg (· ⊗ₜ[F] x) (af_ext' ((evI_mul _ _).trans (by rw [evI_idem, zero_mul]; exact evI_zero.symm)) fun u => ?_)
      rcases eq_or_ne u v with rfl | h
      · rw [smul_eq_mul, map_mul, evFin_idem_self, one_mul]; exact (evalV_singleFin_self _ _).symm
      · rw [smul_eq_mul, map_mul, evFin_idem_ne h, zero_mul]; exact (evalV_singleFin_ne h _).symm
  rw [this, h, map_zero]
end GlobalTheory.ThK.Dbl.Bad
