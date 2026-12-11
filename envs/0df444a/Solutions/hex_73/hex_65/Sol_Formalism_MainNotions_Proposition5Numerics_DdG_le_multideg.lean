-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DdG.le_multideg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:16.433157+00:00
-- url     : https://prove2.me/submissions/e8f5cf54-beaf-426a-9660-a4e654085a4b

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
namespace Formalism.MainNotions.Proposition5Numerics.DdG
theorem _root_.solution (Dt : SignedChainData p O r J) (mo : ML J Dt.nL r × Fin r →₀ ℕ) (y0 : ML J Dt.nL r)
    (t : TL J Dt.nL r) (k : ℕ) (he : ∀ c, eV Dt (y0, c) = Finsupp.single (t, c) k) :
    k * ∑ c, mo (y0, c) ≤ multideg (∑ v ∈ mo.support, mo v • eV Dt v) t := by
  unfold multideg
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [Finsupp.finset_sum_apply]
  by_cases hc : (y0, c) ∈ mo.support
  · calc k * mo (y0, c) = (mo (y0, c) • eV Dt (y0, c)) (t, c) := by
          rw [he c, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ mo.support, (mo v • eV Dt v) (t, c) :=
          Finset.single_le_sum (f := fun v => (mo v • eV Dt v) (t, c)) (fun _ _ => Nat.zero_le _) hc
  · have h0 : mo (y0, c) = 0 := by rw [Finsupp.mem_support_iff, not_not] at hc; exact hc
    rw [h0, mul_zero]
    exact Nat.zero_le _
end Formalism.MainNotions.Proposition5Numerics.DdG
