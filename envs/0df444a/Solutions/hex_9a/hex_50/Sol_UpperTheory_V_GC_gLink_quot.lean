-- Prove2me | solution 1 for UpperTheory.V.GC.gLink_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:15:04.300961+00:00
-- url     : https://prove2.me/submissions/b5ed57e6-b255-440e-84d4-e373fbe63f3a

import Definitions.hex_85.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ContinuousCoboundaries2
import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory UpperTheory.V UpperTheory.V.GC
variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] (l : ℕ) [Fact l.Prime]
variable {F Ω}
namespace UpperTheory.V.GC
theorem _root_.solution (hl : l ≠ 2) {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : ContainsAbove S l) {K : Subgroup (G F Ω)}
    (h1 : K.Normal) (h2 : IsOpen (K : Set (G F Ω))) (h3 : ¬ l ∣ K.index)
    [(tameN (S : Set (HeightOneSpectrum (𝓞 F))) K).Normal] :
    GLink l S K (QuotientGroup.mk' (tameN (S : Set (HeightOneSpectrum (𝓞 F))) K)) := by
  refine ⟨hl, hS, h1, h2, h3, ?_, QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk' _⟩
  exact continuous_quot_mk
end UpperTheory.V.GC
