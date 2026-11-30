-- Prove2me | solution 1 for GlobalTheory.WeilTieCompare.impl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:26:55.578131+00:00
-- url     : https://prove2.me/submissions/0ffdaea9-0225-4be5-9631-80c4b2368cab

import Mathlib
import Definitions.hex_05.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSplitIdemIff
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_a9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsAddHaarMeasureIsAddFundamentalDomainPrei
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_c9.hex_a8.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsJunkLiftNotVanishing
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Theorems.hex_59.hex_94.Thm_GlobalTheory_WeilTieCompare_heis_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A B V W : HSp D} {κ : WA A B ≃+ WA V W} {σ : GA D V × GA D W → GA D A × GA D B}
  {ψ : AddChar (AF D.host.F) ℂ} {S : Type} [AddCommGroup S] [Module ℂ S]
  {ev : S →ₗ[ℂ] (WA V W → ℂ)} {E : S ≃ₗ[ℂ] HeisenbergWeilMatrices.Theta ψ A B}
namespace GlobalTheory.WeilTieCompare
theorem _root_.solution (hκ : IsChange κ σ) (hE : ∀ Φ, ev Φ ∘ κ = E Φ) {M : Module.End ℂ S}
    {N : Module.End ℂ (HeisenbergWeilMatrices.Theta ψ A B)} (hM : ∀ Φ, E (M Φ) = N (E Φ)) (g : GA D V) (h : GA D W) :
    (∀ w₀ Φ Φ', ev Φ' = Heisenberg₂ ψ V W w₀ (ev Φ) → ev (M Φ') = Heisenberg₂ ψ V W (actHom V W g h w₀) (ev (M Φ))) ↔
      HeisenbergWeilMatrices.Implements N (σ (g, h)) := by
  unfold HeisenbergWeilMatrices.Implements
  rw [κ.surjective.forall]
  refine forall_congr' fun u => ?_
  rw [E.surjective.forall]
  refine forall_congr' fun Φ => ?_
  rw [E.surjective.forall]
  refine forall_congr' fun Φ' => ?_
  rw [hκ.2.2.2.2.2, heis_iff hκ hE, heis_iff hκ hE, hM, hM]
end GlobalTheory.WeilTieCompare
