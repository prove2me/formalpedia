-- Prove2me | solution 1 for GlobalTheory.HolDict.Chart.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:51:42.323115+00:00
-- url     : https://prove2.me/submissions/02191dc3-ba75-4493-95dc-84e3a27d18ff

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Theorems.hex_c0.hex_0c.Thm_GlobalTheory_HolDict_Chart_chain_at
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HolDict GlobalTheory.SmoothForms NormedSpace
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Chart
namespace GlobalTheory.HolDict.Chart
theorem _root_.solution : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Hm : ι → Mt n),
    (∀ τ, (Hm τ).IsHermitian ∧ (Hm τ).det ≠ 0) → ∀ f, SmFn Hm f →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (U : Set E)
      (γ : E → ι → Fin n → Fin n → ℂ), IsOpen U → ContDiffOn ℝ ∞ γ U →
      (∀ x ∈ U, (fun τ => Matrix.of (γ x τ)) ∈ UG Hm) →
      ContDiffOn ℝ ∞ (fun x => f fun τ => Matrix.of (γ x τ)) U ∧ ∀ x ∈ U, ∀ v : E,
        fderiv ℝ (fun y => f fun τ => Matrix.of (γ y τ)) x v =
          ∑ τ, der τ ((Matrix.of (γ x τ))⁻¹ * Matrix.of (fderiv ℝ γ x v τ)) f (fun τ => Matrix.of (γ x τ)) := by
  intro n ι _ _ Hm hH f hf E _ _ _ U γ hU hγ hu
  have key := fun x (hx : x ∈ U) => chain_at hH hf (hγ.contDiffAt (hU.mem_nhds hx))
    (Filter.eventually_of_mem (hU.mem_nhds hx) hu)
  exact ⟨fun x hx => (key x hx).1.contDiffWithinAt, fun x hx => (key x hx).2⟩
end GlobalTheory.HolDict.Chart
