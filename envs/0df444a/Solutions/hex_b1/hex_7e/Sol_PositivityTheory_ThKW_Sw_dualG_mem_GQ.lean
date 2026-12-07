-- Prove2me | solution 1 for PositivityTheory.ThKW.Sw.dualG_mem_GQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:32:14.647253+00:00
-- url     : https://prove2.me/submissions/3aaa3f6f-60e4-465a-b156-96c7b8d4dc40

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_8a.hex_f9.Thm_GlobalTheory_DualSwap_bc_invT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
open Formalism.IndefR.DatumF GlobalTheory.DualSwap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
namespace PositivityTheory.ThKW.Sw
theorem _root_.solution {n : ℕ} {J J' : Matrix (Fin n) (Fin n) E} (h : J'ᵀ * J = 1) {γ : GAF σ J'} (hγ : γ ∈ GQF σ J') :
    dualG σ h γ ∈ GQF σ J := by
  have hγ' : matHomF σ J' γ ∈ HFin (AF F) σ J' := hγ
  obtain ⟨g, hg, hgγ⟩ := hγ'
  have h2 : invT (matHomF σ J' γ) ∈ HFin (AF F) σ J := ⟨invT g, invT_mem _ h hg, by rw [bc_invT, hgγ]⟩
  exact h2
end PositivityTheory.ThKW.Sw
