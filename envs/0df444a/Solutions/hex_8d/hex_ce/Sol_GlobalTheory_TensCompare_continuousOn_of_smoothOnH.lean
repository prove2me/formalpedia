-- Prove2me | solution 1 for GlobalTheory.TensCompare.continuousOn_of_smoothOnH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:32:19.0483+00:00
-- url     : https://prove2.me/submissions/2817414f-7a58-4cf5-99d4-237099580c07

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt
import Definitions.hex_e3.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SmoothDecompositionForms
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousRepSmoothOnUH
import Definitions.hex_c7.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CasimirEigenvalueCoefficients
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_5e.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_HeckeMultiplication
import Definitions.hex_52.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousOnOfSmoothOnH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TensCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SmoothDecompositionForms (HRep IsSmoothMap IsSmoothMapInto IsSmoothMapFrom IsSmoothDecomp IsSignedDecomp IsFormRep
  tensSmooth tensAct tensForm pureT contr LieWord Mx Ix)
variable {k r : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ρ : Mx k r → Matrix ι ι ℂ} {Γ : Matrix ι ι ℂ} {R : HRep k r} {Rs : κ → HRep k r}
  {io : ∀ I, (Rs I).H → ι → R.H} {pr : ∀ I, ι → R.H → (Rs I).H} {p : ∀ I, (ι → R.H) → (Rs I).H} {ep : κ → ℝ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.TensCompare
theorem _root_.solution {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hf : SmoothOnH H f) : ContinuousOn f (UH H) := by
  intro g₀ hg₀
  obtain ⟨U, F, hU, hg, hF, hag⟩ := hf g₀ hg₀
  have h1 : ContinuousAt F g₀ := hF.continuousOn.continuousAt (hU.mem_nhds hg)
  refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ (hag g₀ hg hg₀)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hg), self_mem_nhdsWithin] with g h1 h2
  exact hag g h1 h2
end GlobalTheory.TensCompare
