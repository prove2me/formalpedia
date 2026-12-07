-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.pv_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:10.906796+00:00
-- url     : https://prove2.me/submissions/97f25dd4-d7aa-4ab4-8093-b483455f4222

import Definitions.hex_3b.hex_22.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchHeisOf
import Definitions.hex_e5.hex_5b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_RationalWeightSuccMulInvNorm
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_01.hex_56.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_HeisenbergActionAddOfOrthogonal
import Theorems.hex_43.hex_45.Thm_PositivityTheory_ThKG_Loc_Bump_pv_act
import Theorems.hex_87.hex_a3.Thm_PositivityTheory_ThKG_Loc_Bump_archHeis_of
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
theorem _root_.solution {M : Model σ X W} (hB : B.IsGood σ) (hM : M.IsGood B.ψ) {u} (hu : At (evI F) u) (f) :
    ∃ f₁, M.co.rho B.ψ u (PV M f) = PV M f₁ :=
  let ⟨f₁, h⟩ := (archHeis_of F E σ B n d X W M hB).2 u hu f; ⟨f₁, pv_act hM h⟩
end PositivityTheory.ThKG.Loc.Bump
