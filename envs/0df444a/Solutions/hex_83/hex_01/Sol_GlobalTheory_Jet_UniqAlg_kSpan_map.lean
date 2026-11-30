-- Prove2me | solution 1 for GlobalTheory.Jet.UniqAlg.kSpan_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:56:02.039404+00:00
-- url     : https://prove2.me/submissions/a1c1f068-e535-4f65-9809-4d95988d95e3

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlicesStatement
import Definitions.hex_dd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraic
import Theorems.hex_60.hex_27.Thm_Formalism_REAL_compactSpan_isCompactInvariant
import Theorems.hex_f7.hex_60.Thm_Formalism_REAL_compactSpan_le_of_mem
import Theorems.hex_4d.hex_55.Thm_Formalism_REAL_mem_compactSpan_self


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
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.UniqAlg
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {n : ℕ}
variable (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (E' : Fin n → Fin n → Module.End ℂ V')
  (ι : V →ₗ[ℂ] V') (u : V)
namespace GlobalTheory.Jet.UniqAlg
theorem _root_.solution (hι : ∀ c d, ε c = ε d → ∀ x ∈ kSpan ε E u, ι (E c d x) = E' c d (ι x)) :
    kSpan ε E' (ι u) = (kSpan ε E u).map ι := by
  apply le_antisymm
  · apply compactSpan_le_of_mem ε E' (Submodule.mem_map_of_mem (mem_compactSpan_self ε E u))
    intro c d hcd y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← hι c d hcd x hx]
    exact Submodule.mem_map_of_mem (compactSpan_isCompactInvariant ε E u c d hcd x hx)
  · rw [Submodule.map_le_iff_le_comap]
    have hS : KStable ε E (kSpan ε E u ⊓ (kSpan ε E' (ι u)).comap ι) := by
      intro c d hcd x hx
      rw [Submodule.mem_inf, Submodule.mem_comap] at hx ⊢
      refine ⟨compactSpan_isCompactInvariant ε E u c d hcd x hx.1, ?_⟩
      rw [hι c d hcd x hx.1]
      exact compactSpan_isCompactInvariant ε E' (ι u) c d hcd _ hx.2
    have hu : u ∈ kSpan ε E u ⊓ (kSpan ε E' (ι u)).comap ι :=
      Submodule.mem_inf.mpr ⟨mem_compactSpan_self ε E u, mem_compactSpan_self ε E' (ι u)⟩
    exact (compactSpan_le_of_mem ε E hu hS).trans inf_le_right
end GlobalTheory.Jet.UniqAlg
