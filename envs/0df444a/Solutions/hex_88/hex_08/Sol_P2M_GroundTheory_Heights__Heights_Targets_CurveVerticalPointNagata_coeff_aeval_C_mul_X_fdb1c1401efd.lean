-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointNagata_coeff_aeval_C_mul_X_fdb1c1401efd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:34.839794+00:00
-- url     : https://prove2.me/submissions/341f3557-311a-4550-a119-a17202731d5b

import Mathlib
import Definitions.hex_90.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointNagata
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_6e.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingPow
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveVertPointNagata
import Theorems.hex_b8.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointNagata_aeval_C_mul_X_of_isMultiHomog_1c91891aa8ea
import Theorems.hex_05.hex_79.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingPow_isMultiHomog_iff_06eee657011e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointNagata
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointNagata
theorem _root_.solution {S : Type*} [CommRing S] [Algebra ℤ S] [Algebra ℤ (MvPolynomial K S)] (r : (Σ k, ι k) → S) (f : MRing ι) (n : K →₀ ℕ) :
    (aeval (fun p => MvPolynomial.C (r p) * MvPolynomial.X p.1) f : MvPolynomial K S).coeff n =
      aeval r (comp (⇑n) f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u a0 =>
    have hu : IsMultiHomog (monomial u a0 : MRing ι) (fun k => ∑ i, u ⟨k, i⟩) := by
      intro m hm k
      have := Finset.mem_singleton.mp (support_monomial_subset hm)
      subst this
      rfl
    rw [aeval_C_mul_X_of_isMultiHomog r hu]
    have hmono : ∀ (v : S) (D : K → ℕ), MvPolynomial.C v * ∏ k, (MvPolynomial.X k : MvPolynomial K S) ^ D k =
        monomial (Finsupp.equivFunOnFinite.symm D) v := by
      intro v D
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    rw [hmono, coeff_monomial]
    have hw := Inter.LocRingPow.isMultiHomog_iff.mp hu
    by_cases h : Finsupp.equivFunOnFinite.symm (fun k => ∑ i, u ⟨k, i⟩) = n
    · rw [if_pos h, comp, ← h, Finsupp.coe_equivFunOnFinite_symm, hw.weightedHomogeneousComponent_same]
    · rw [if_neg h, comp, hw.weightedHomogeneousComponent_ne _ (fun e => h (by
        rw [← e, Finsupp.equivFunOnFinite_symm_coe])), map_zero]
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, comp, comp, comp, map_add, map_add]
end GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointNagata
