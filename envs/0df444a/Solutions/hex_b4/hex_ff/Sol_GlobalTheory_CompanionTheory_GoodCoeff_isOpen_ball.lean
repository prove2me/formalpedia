-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GoodCoeff.isOpen_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:26:21.721177+00:00
-- url     : https://prove2.me/submissions/dd1e9650-d05c-49c2-9698-a37b83f882d2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Theorems.hex_be.hex_a5.Thm_GlobalTheory_CompanionTheory_GoodCoeff_map_ne_zero_of_irreducible
import Theorems.hex_27.hex_90.Thm_GlobalTheory_CompanionTheory_GoodCoeff_ball_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodCoeff
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
  [Algebra O LL] [IsFractionRing O LL] [TopologicalSpace LL] [T2Space LL] [IsTopologicalRing LL]
namespace GlobalTheory.CompanionTheory.GoodCoeff
theorem _root_.solution (hop : IsOpen (Set.range (algebraMap O LL))) {ϖ : O} (hϖ : Irreducible ϖ)
    (n : ℕ) : IsOpen (ball ϖ n : Set LL) := by
  rw [ball_eq]
  exact (Homeomorph.mulLeft₀ (algebraMap O LL ϖ ^ n)
    (pow_ne_zero _ (map_ne_zero_of_irreducible hϖ))).isOpenMap _ hop
end GlobalTheory.CompanionTheory.GoodCoeff
