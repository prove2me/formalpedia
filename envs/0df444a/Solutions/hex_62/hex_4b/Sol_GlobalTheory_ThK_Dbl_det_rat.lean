-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.det_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:13:35.44715+00:00
-- url     : https://prove2.me/submissions/cffc3369-4b48-4b73-966b-2f73f0a6c1f6

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_33.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LeviEx
import Definitions.hex_89.hex_df.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldA
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution {t : GL (Fin n) (AE F E)} {T : Matrix (Fin n) (Fin n) E} (h : t.1 = incM F T) :
    ∃ u : Eˣ, Matrix.GeneralLinearGroup.det t = Units.map (inclR (F := F) (AF F)).toMonoidHom u := by
  have e : (Matrix.GeneralLinearGroup.det t).1 = inclR (F := F) (AF F) T.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det h
  exact ⟨Units.mk0 T.det fun h0 => (Matrix.GeneralLinearGroup.det t).ne_zero (by rw [e, h0, map_zero]), Units.ext e⟩
end GlobalTheory.ThK.Dbl
