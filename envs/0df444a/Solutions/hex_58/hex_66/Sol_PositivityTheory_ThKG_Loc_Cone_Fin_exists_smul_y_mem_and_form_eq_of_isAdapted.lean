-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Fin.exists_smul_y_mem_and_form_eq_of_isAdapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:44:22.909065+00:00
-- url     : https://prove2.me/submissions/20a9326e-1b65-49d1-aee4-ad468876814b

import Definitions.hex_55.hex_7f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PureCancel
import Definitions.hex_0e.hex_55.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_Plane
import Theorems.hex_46.hex_30.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_form_lin
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_f3.hex_24.Thm_GlobalTheory_CompanionTheory_FinHeis_LawLine_orth
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Fin
open scoped TensorProduct NNReal Matrix nonZeroDivisors GlobalTheory.VacAny Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
variable {X : Spc F E n} {W : Spc F E d}
namespace PositivityTheory.ThKG.Loc.Cone.Fin
theorem _root_.solution {B : Base F E} {m : ℕ} {Y₁ : Spc F E m} {H : Plane E n m} {i j : ℕ} (h : H.IsAdapted σ B X Y₁ i j) :
    ∀ z ∈ X.L, ∃ s : E, s • H.y ∈ X.L ∧ form σ X.J z H.x = s * form σ X.J H.y H.x := fun z hz => by
  obtain ⟨s, t, u, -, ht, -, rfl⟩ := h.split z hz
  exact ⟨t, ht, by rw [form_lin, h.xx, (h.orth u).1]; ring⟩
end PositivityTheory.ThKG.Loc.Cone.Fin
