-- Prove2me | solution 1 for GlobalTheory.Jet.Coef.act_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:52:36.837697+00:00
-- url     : https://prove2.me/submissions/59fd777d-60be-43cf-8a9a-56e05254f770

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Theorems.hex_7a.hex_84.Thm_GlobalTheory_Jet_Coef_act_apply
import Theorems.hex_d4.hex_b4.Thm_GlobalTheory_Jet_Coef_inK_smul
import Theorems.hex_cd.hex_70.Thm_Formalism_REAL_kFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Coef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.Jet.Coef
theorem _root_.solution (hD : IsDer ε σ V E) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inK ε X)
    (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hW : IsKStableOn ε σ (W.map V.subtype)) :
    ∀ w ∈ W, act E X w ∈ W := by
  intro w hw
  have hXg : Formalism.REAL.inG ε X := (show Formalism.REAL.inG ε X ∧ X * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * X from hX).1
  have hd := hD.2.2.1 X hXg w
  have hcl : IsClosed ((W.map V.subtype : Submodule ℂ H) : Set H) :=
    Submodule.closed_of_finiteDimensional _
  have hmem : ∀ t : ℝ, σ (NormedSpace.exp ((t : ℂ) • X)) (w : H) ∈ W.map V.subtype := fun t =>
    hW _ ((Formalism.REAL.kFacts n ε).2.2.2.1 _ (inK_smul hX t)) _ (Submodule.mem_map_of_mem hw)
  have hin : ((∑ a, ∑ b, X a b • E a b w : V) : H) ∈ W.map V.subtype := by
    refine hcl.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd) (Filter.Eventually.of_forall fun t => ?_)
    rw [slope_def_module]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _ (hmem t) (hmem 0))
  rw [← act_apply] at hin
  obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.mp hin
  have hue : u = act E X w := Subtype.ext hu'
  exact hue ▸ hu
end GlobalTheory.Jet.Coef
