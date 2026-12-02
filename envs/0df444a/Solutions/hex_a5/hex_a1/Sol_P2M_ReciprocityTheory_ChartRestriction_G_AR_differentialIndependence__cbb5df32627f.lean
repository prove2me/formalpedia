-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_AR_differentialIndependence__cbb5df32627f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:00:49.980654+00:00
-- url     : https://prove2.me/submissions/bf6b0689-5a3b-4f21-961e-e0e074e5511d

import Definitions.hex_b5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_DiffIndepStatement
import Definitions.hex_5a.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_TrdegPf
import Theorems.hex_1b.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_AR_kaehlerD_aeval_eq_sum
import Theorems.hex_41.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_exists_pderiv_ne_zero_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR
namespace ReciprocityTheory.ChartRestriction.G.AR
namespace differentialIndependence
theorem _root_.solution.{u, v} : DiffIndepStatement.{u, v} := by
  intro K Ω _ _ _ _ D x hli
  rw [algebraicIndependent_iff]
  have hsum := Fintype.linearIndependent_iff.mp hli
  suffices h : ∀ N (P : MvPolynomial (Fin D) K), P.totalDegree = N →
      MvPolynomial.aeval x P = 0 → P = 0 from fun P hP => h _ P rfl hP
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro P hN hP
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hN
      rw [hN, MvPolynomial.aeval_C] at hP
      have hc : MvPolynomial.coeff 0 P = 0 := (algebraMap K Ω).injective (by rw [hP, map_zero])
      rw [hN, hc, map_zero]
    · obtain ⟨i, hi, hlt⟩ := exists_pderiv_ne_zero_lt P (by omega)
      have hD := kaehlerD_aeval_eq_sum x P
      rw [hP, map_zero] at hD
      exact absurd (ih (MvPolynomial.pderiv i P).totalDegree (by omega) _ rfl (hsum _ hD.symm i)) hi
end differentialIndependence
end ReciprocityTheory.ChartRestriction.G.AR
