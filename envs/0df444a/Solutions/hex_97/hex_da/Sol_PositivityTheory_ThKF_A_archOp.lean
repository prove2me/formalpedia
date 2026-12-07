-- Prove2me | solution 1 for PositivityTheory.ThKF.A.archOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:44:33.616266+00:00
-- url     : https://prove2.me/submissions/ece16d0d-11b8-49af-b6f7-0fafb28c7efc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_7b.hex_85.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_NonemptyCoord
import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
import Theorems.hex_bb.hex_32.Thm_PositivityTheory_ThKF_A_exists_op
import Theorems.hex_cc.hex_c0.Thm_PositivityTheory_ThKF_A_map_Pol
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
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
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.A
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKF.W GlobalTheory.HeisSchA GlobalTheory.RealWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
variable {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
namespace PositivityTheory.ThKF.A
theorem _root_.solution : ArchOp := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP g hg h hh
  obtain ⟨T, hT⟩ := exists_op hP hg hh
  exact ⟨T, hT, fun kg kh => map_Pol hP (X₂ := X) (W₂ := W) M rfl hg hh (fun w => (kg.2 w).eq) (fun w => (kh.2 w).eq) hT⟩
end PositivityTheory.ThKF.A
