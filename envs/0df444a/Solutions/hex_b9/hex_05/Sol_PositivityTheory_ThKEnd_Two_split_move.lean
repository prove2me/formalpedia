-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.split_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:10:17.438173+00:00
-- url     : https://prove2.me/submissions/25ac4005-3094-41d0-8d1c-1f4830f0b9ae

import Definitions.hex_8b.hex_13.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SpanPairIff
import Definitions.hex_df.hex_4d.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SigSplitOf
import Definitions.hex_83.hex_53.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ExistsAbsGt
import Definitions.hex_0f.hex_c7.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_TwoStepOf
import Theorems.hex_21.hex_8e.Thm_PositivityTheory_ThKEnd_hasLaw_right
import Theorems.hex_a8.hex_e3.Thm_PositivityTheory_ThKEnd_isCT_right
import Theorems.hex_86.hex_20.Thm_PositivityTheory_ThKG_split2_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
open GlobalTheory.Doubling (absE)
open GlobalTheory.Eis.Conv (halfE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution {a a' d₁ : ℕ} {W : Spc F E (a + a')} {W₁ : Spc F E d₁} {H : Plane E (a + a') d₁} {X : Chars F E}
    {f fa fb g : UA σ W.J → ℂ} (h : Split2 W₁ H X f fa fb) (c : ℂ) (y : UA σ W.J) (e : ∀ x, c * f (x * y) = g x) :
    Split2 W₁ H X g (fun x => c * fa (x * y)) fun x => c * fb (x * y) :=
  funext e ▸ split2_smul (f := fun x => f (x * y)) ⟨isCT_right h.1 y, hasLaw_right h.2.1 y, hasLaw_right h.2.2 y⟩ c
end PositivityTheory.ThKEnd.Two
