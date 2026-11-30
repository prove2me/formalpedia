-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__PlOver_sumEF_a8c5fd67c58b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:45.326223+00:00
-- url     : https://prove2.me/submissions/9fe71f4b-9e87-4d0c-8ba8-90d00b3a5f92

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
import Theorems.hex_36.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.PlOver
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] :
    ∑ w : {w : D.what₂.places.Pl // D.what₂.places.resChar w = p},
      D.what₂.places.ramIdx w.1 * padicValNat p (Ideal.absNorm (D.plEq w.1).asIdeal) =
      Module.finrank ℚ D.what₂.LL := by
  have := Int.ideal_span_isMaximal_of_prime p
  rw [← Ideal.sum_ramification_inertia (𝓞 D.what₂.LL) ℚ D.what₂.LL (span_ne_bot p)]
  refine Finset.sum_bij (fun w _ => (D.plEq w.1).asIdeal) (fun w _ => mem_over D p w)
    (fun _ _ _ _ h => Subtype.ext (D.plEq.injective (HeightOneSpectrum.ext h))) ?_ ?_
  · intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff (span_ne_bot p)] at hP
    obtain ⟨w, hw⟩ := exists_over D p P hP
    exact ⟨w, Finset.mem_univ _, hw⟩
  · intro w _
    have := (D.plEq w.1).isPrime
    have : (D.plEq w.1).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      liesOver_of_mem _ ((resChar_eq_iff D p w.1).mp w.2)
    rw [D.ram_eq, Ideal.absNorm_eq_pow_inertiaDeg' (p := p) _ hp.out, padicValNat.prime_pow,
      Ideal.ramificationIdx'_eq_ramificationIdx _ _ (span_ne_bot p)]
    rfl
end Formalism.BasicNotions.Examples₂.PlOver
