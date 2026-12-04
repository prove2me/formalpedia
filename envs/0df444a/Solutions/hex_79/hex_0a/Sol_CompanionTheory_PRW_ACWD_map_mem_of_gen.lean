-- Prove2me | solution 1 for CompanionTheory.PRW.ACWD.map_mem_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:25:41.24649+00:00
-- url     : https://prove2.me/submissions/0d11db60-de50-4a4b-9dea-3d049dc6330c

import Mathlib
import Definitions.hex_24.hex_48.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_UnitPart
import Definitions.hex_83.hex_f7.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_FinExtIsClosed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory.HeckeGal Polynomial
open CompanionTheory CompanionTheory.PRW CompanionTheory.PRW.ACWD
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]
namespace CompanionTheory.PRW.ACWD
theorem _root_.solution (θ : E) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (φ : E →+* Qbar l) (L : FinExt l)
    (h : φ θ ∈ L.1) (y : E) : φ y ∈ L.1 := by
  let T : Subfield E := L.1.toSubfield.comap φ
  have hq : ∀ q : ℚ, algebraMap ℚ E q ∈ T := fun q => by
    show φ (algebraMap ℚ E q) ∈ L.1
    rw [eq_ratCast, map_ratCast]
    exact SubfieldClass.ratCast_mem L.1 q
  let T' : IntermediateField ℚ E := T.toIntermediateField hq
  have h1 : IntermediateField.adjoin ℚ {θ} ≤ T' := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact h
  have h2 : y ∈ T' := h1 (hθ ▸ IntermediateField.mem_top)
  exact h2
end CompanionTheory.PRW.ACWD
