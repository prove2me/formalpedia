-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:43:13.540058+00:00
-- url     : https://prove2.me/submissions/b0eaf99e-eb36-4cc9-bb44-d3930bd40739

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_69.hex_ef.Thm_GlobalTheory_Cris_SmallDescent_exists_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
variable {K : Type} {U : K → X.Opens}
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution (hU : ⨆ i, U i = ⊤) (T : Thick κ s) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → T.B), Gen b ∧
      ∀ (S : Thick κ s) (a : T ⟶ S), (∃ i, IsUnit (a.φ (b i))) → IsSmall κ s U S := by
  obtain ⟨σ, h1, h2⟩ := exists_cover hU T
  refine ⟨(σ : Set T.B), inferInstance, Subtype.val, fun N ↦ ?_, fun S a ⟨i, hi⟩ ↦ h2 _ i.2 S a hi⟩
  have := Ideal.span_range_pow_eq_top _ h1 fun _ ↦ N
  exact Ideal.mem_span_range_iff_exists_fun.1 (this ▸ Submodule.mem_top)
end GlobalTheory.Cris.SmallDescent
