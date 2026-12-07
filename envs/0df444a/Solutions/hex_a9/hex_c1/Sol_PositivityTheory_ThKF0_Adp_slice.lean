-- Prove2me | solution 1 for PositivityTheory.ThKF0.Adp.slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:28:36.368462+00:00
-- url     : https://prove2.me/submissions/97d6e7b2-6763-4d6e-ac5a-e06aa4c903fa

import Definitions.hex_6c.hex_52.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CartanPos
import Definitions.hex_8f.hex_6e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsGaussBox
import Definitions.hex_da.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsRelationAdaptedVector
import Theorems.hex_79.hex_6d.Thm_PositivityTheory_ThKF0_Adp_ai
import Theorems.hex_8d.hex_c6.Thm_PositivityTheory_ThKF0_Adp_li
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_18.hex_b6.Thm_PositivityTheory_ThKF0_slice_dop
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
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
open scoped TensorProduct Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt Lib
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d d₁ r s r' s' i₀ i₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {B : Base F E} {H : Plane E d d₁}
variable {κ₀ : Type} [Fintype κ₀] {ε : Fin n × Fin d ≃ κ₀ ⊕ Fin n × Fin d₁} {Ma : Model σ X W} {M₁ : Model σ X W₁}
open PositivityTheory.ThKF0.Adp
variable (h : Adp H ε Ma M₁)
include h
namespace PositivityTheory.ThKF0.Adp
theorem _root_.solution {f g a} (hg : ∀ y, g y = f (glue ε a y)) (z : Matrix (Fin n) (Fin d₁) (AE F E)) (y) : Dp Ma (z * (incM F H.ι)ᵀ) f (glue ε a y) = Dp M₁ z g y := by
  rw [Dp, h.ai]
  exact slice_dop ε f g a hg _ _ (h.li z a) _ y
end PositivityTheory.ThKF0.Adp
