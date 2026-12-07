-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.un_e_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:10:58.254575+00:00
-- url     : https://prove2.me/submissions/c8ec47c1-7715-49ee-889a-b48f559ec17b

import Definitions.hex_3b.hex_22.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchHeisOf
import Definitions.hex_e5.hex_5b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_RationalWeightSuccMulInvNorm
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_01.hex_56.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_HeisenbergActionAddOfOrthogonal
import Theorems.hex_d3.hex_52.Thm_PositivityTheory_ThKG_Loc_Bump_pv_smul
import Theorems.hex_84.hex_e0.Thm_PositivityTheory_ThKG_Loc_Bump_un_e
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKCT PositivityTheory.ThKCT.Fr PositivityTheory.ThKF
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution {M : Model σ X W} {M₁ : Model σ X₁ W₁} (hM : M.IsGood B.ψ) (hM₁ : M₁.IsGood B.ψ) {e ei ev} (h : IsEvLoc M M₁ e ei ev) (l)
    (c : ℂ) {Ψ} (hΨ : ∃ f, Ψ = PV M f) : unp M₁ l (e (c • Ψ)) = c * unp M₁ l (e Ψ) := by
  obtain ⟨f, rfl⟩ := hΨ
  rw [← pv_smul, un_e hM hM₁ h, un_e hM hM₁ h, map_smul, map_smul, smul_eq_mul]
end PositivityTheory.ThKG.Loc.Bump
