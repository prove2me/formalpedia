-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.natCast_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:49:03.821189+00:00
-- url     : https://prove2.me/submissions/74662d6c-7a3e-4e1c-ba51-418b4b47b204

import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {O : Type*} [CommRing O] [IsLocalRing O] {p : ℕ} (hpO : ¬ IsUnit (p : O)) {n : ℕ}
    (hn : Nat.Coprime n p) : IsUnit (n : O) := by
  by_contra hn'
  have hm : (n : O) ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).mpr hn'
  have hp : (p : O) ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).mpr hpO
  have h := Nat.gcd_eq_gcd_ab n p
  rw [hn, Nat.cast_one] at h
  have h' : (1 : O) = (n : O) * (Nat.gcdA n p : O) + (p : O) * (Nat.gcdB n p : O) := by
    have := congrArg (Int.cast : ℤ → O) h
    push_cast at this
    exact this
  have hone : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [h']
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hm) (Ideal.mul_mem_right _ _ hp)
  exact (Ideal.ne_top_iff_one _).mp (IsLocalRing.maximalIdeal.isMaximal O).ne_top hone
end Formalism.MainNotions.ColumnSystems.Pf
