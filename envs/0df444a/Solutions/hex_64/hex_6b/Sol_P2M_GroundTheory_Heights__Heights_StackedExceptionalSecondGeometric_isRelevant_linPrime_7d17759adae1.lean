-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_isRelevant_linPrime_7d17759adae1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:16:56.773563+00:00
-- url     : https://prove2.me/submissions/ffbbf8b5-7ff7-4f19-ab20-65197b96d7f6

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond
import Theorems.hex_77.hex_27.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_exists_alpha_ne_8244e516de80
import Theorems.hex_a5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_first_e207aea439ea
import Theorems.hex_9b.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_second_61aadcd9a444


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
theorem _root_.solution {n : ℕ} {α : T → k} {M : T → Fin (n + 1) → k}
    (hα : Submodule.span ℤ (Set.range α) = ⊤) (hM : LinFormsIndep M) : IsRelevant (linPrime α M) := by
  rintro (⟨⟩ | ⟨⟩)
  · obtain ⟨s, hs⟩ := exists_alpha_ne hα
    refine ⟨s, fun h => hs ?_⟩
    have h1 := LinPrimeExample.linPointMap_first α M s
    rw [graphFirst] at h1
    rw [linPrime, RingHom.mem_ker, h1] at h
    have h2 := congrArg (MvPolynomial.eval fun _ => (1 : k)) h
    simpa using h2
  · have hw : (Pi.single 0 1 : Fin (n + 1) → k) ≠ 0 := fun h0 => by
      simpa using congrFun h0 0
    obtain ⟨t, ht⟩ : ∃ t, ∑ j, M t j * (Pi.single 0 1 : Fin (n + 1) → k) j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (hM _ h)
    refine ⟨t, fun h => ht ?_⟩
    have h1 := LinPrimeExample.linPointMap_second α M t
    rw [graphSecond] at h1
    rw [linPrime, RingHom.mem_ker, h1] at h
    have h2 := congrArg
      (MvPolynomial.eval fun o : Option (Fin (n + 1)) => o.elim (0 : k) fun j => (Pi.single 0 1 : Fin (n + 1) → k) j) h
    simpa using h2
end GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
