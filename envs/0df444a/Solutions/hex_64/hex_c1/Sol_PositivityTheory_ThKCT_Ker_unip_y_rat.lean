-- Prove2me | solution 1 for PositivityTheory.ThKCT.Ker.unip_y_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:28.987914+00:00
-- url     : https://prove2.me/submissions/eae6f098-caa9-4835-b07d-8b0dcaeb3419

import Definitions.hex_c8.hex_22.Def_Development_WeilBound_ThetaLifts_SmallCones_KerGeo
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_c5.hex_2a.Def_Development_WeilBound_ThetaLifts_SmallCones_KerUni
import Theorems.hex_95.hex_6b.Thm_PositivityTheory_ThKCT_Ker_coef_y
import Theorems.hex_a6.hex_0f.Thm_PositivityTheory_ThKCT_Ker_incV_smul
import Theorems.hex_8b.hex_39.Thm_PositivityTheory_ThKCT_Ker_incV_add
import Theorems.hex_9a.hex_a5.Thm_PositivityTheory_Mix_inc_mulVec
import Theorems.hex_58.hex_01.Thm_PositivityTheory_ThKCT_Fr_IsFr_ad
import Theorems.hex_8b.hex_21.Thm_PositivityTheory_ThKCT_Fr_IsFr_span
import Theorems.hex_08.hex_73.Thm_PositivityTheory_ThKCT_Fr_mem_ratU
import Theorems.hex_c8.hex_b4.Thm_PositivityTheory_ThKCT_Fr_mem_unip
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open GlobalTheory.Doubling (absE)
open Matrix (vecMulVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {H : Plane E d d₁} {ε : ℤ}
namespace PositivityTheory.ThKCT.Ker
theorem _root_.solution (h : PG σ W W₁ H ε) {u : UA σ W.J} (hu : u ∈ unip σ W H) (hr : u ∈ ratU σ W.J) :
    ∃ (a : E) (z : Fin d₁ → E), mat u *ᵥ incV F H.y = incV F (a • H.x) + incV F (H.ι *ᵥ z) + incV F H.y := by
  obtain ⟨D, hD⟩ := Fr.mem_ratU.1 hr
  obtain ⟨s, t, z, e⟩ := h.rat.span (D *ᵥ H.y)
  have e' : mat u *ᵥ incV F H.y = inclR (F := F) (AF F) s • incV F H.x + incM F H.ι *ᵥ incV F z +
      inclR (F := F) (AF F) t • incV F H.y := by
    rw [hD, inc_mulVec, e, incV_add, incV_add, incV_smul, incV_smul, inc_mulVec]
  exact ⟨s, z, by rw [e', coef_y h.ad u.2 (Fr.mem_unip.1 hu).1 e', one_smul, incV_smul, inc_mulVec]⟩
end PositivityTheory.ThKCT.Ker
