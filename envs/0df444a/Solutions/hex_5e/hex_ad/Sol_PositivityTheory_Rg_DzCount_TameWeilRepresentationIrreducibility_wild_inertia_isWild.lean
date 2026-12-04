-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility.wild_inertia_isWild
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:37:21.443247+00:00
-- url     : https://prove2.me/submissions/b03e0782-1901-4d8c-b38a-4a088ff8b784

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_0c.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_MemOfTameGeneratorFrobenius
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_70.Thm_GlobalTheory_WeilDeligne_mem_Wild


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
open PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
namespace PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility
theorem _root_.solution {σ : G E Ω} (hσ : σ ∈ GlobalTheory.WeilDeligne.Wild E A) : Formalism.MainNotions.BlochKatoReduction.IsWild A σ := by
  refine ⟨Wild_le_Ine hσ, fun x hx => ?_⟩
  have hlt := (mem_Wild.mp hσ) x hx
  have hx0 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have e : σ x - x = x * (σ x / x - 1) := by
    rw [mul_sub, mul_div_cancel₀ _ hx, mul_one]
  rw [e, map_mul]
  calc A.valuation x * A.valuation (σ x / x - 1) < A.valuation x * 1 :=
        mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hx0)
    _ = A.valuation x := mul_one _
end PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility
