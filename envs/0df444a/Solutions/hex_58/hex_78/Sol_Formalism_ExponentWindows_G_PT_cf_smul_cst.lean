-- Prove2me | solution 1 for Formalism.ExponentWindows.G.PT.cf_smul_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:38:07.016073+00:00
-- url     : https://prove2.me/submissions/867ae644-9c5b-4880-9aa1-a65b07430aa1

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.PT
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.PT
theorem _root_.solution (x : HahnSeries ℤ Ks) (d : D) (i : ℤ) :
    cf (x • cstD Ks d) i = x.coeff i • ((1 : Ks) ⊗ₜ[LL] d) := by
  unfold cf cstD
  rw [HahnModule.coeff_smul_right (s := {0}) (Set.isPWO_singleton 0)
    (by simpa using HahnSeries.support_single_subset)]
  by_cases hx : x.coeff i = 0
  · rw [hx, zero_smul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.mem_vaddAntidiagonal] at hij
    obtain ⟨h1, h2, h3⟩ := hij
    have h4 : ij.2 = 0 := h2
    have h5 : ij.1 = i := by
      have : ij.1 + ij.2 = i := h3
      omega
    exact absurd (h5 ▸ hx) h1
  · rw [Finset.sum_eq_single (i, 0)]
    · simp
    · intro ij hij hne
      rw [Finset.mem_vaddAntidiagonal] at hij
      obtain ⟨_, h2, h3⟩ := hij
      have h4 : ij.2 = 0 := h2
      have h5 : ij.1 = i := by
        have : ij.1 + ij.2 = i := h3
        omega
      exact absurd (Prod.ext h5 h4) hne
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_vaddAntidiagonal]
      exact ⟨hx, rfl, by simp⟩
end Formalism.ExponentWindows.G.PT
