-- Prove2me | solution 1 for DerivativeChainPhaseLock.rectangle_kappa_le
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T10:57:26.44936+00:00
-- url     : https://prove2.me/submissions/647bbffb-38ce-451e-871a-846cbef816aa

import Mathlib
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_d2.hex_23.Def_DerivativeChainAnalytic_RectangleGeometry
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_98.hex_88.Thm_DerivativeChainPhaseLock_rectangle_balanced_packet
import Theorems.hex_c1.hex_a5.Thm_DerivativeChainPrefixLaws_history_law_endpoint_weights
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate
namespace DerivativeChainPrefixLaws
noncomputable section















theorem rootLawSquareCost_nonneg {n : ℕ} (a : Fin (n+1) → ℂ) (w : Fin (n+1) → ℝ)
    (hw : ∀ i,0 ≤ w i) : 0 ≤ rootLawSquareCost a w :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

theorem ratioValues_nonneg {n : ℕ} (a : Fin (n+1) → ℂ) {q : ℝ}
    (hq : q ∈ ratioValues a) : 0 ≤ q := by
  obtain ⟨w,hw,hv,rfl⟩ := hq
  exact div_nonneg (rootLawSquareCost_nonneg a w hw.1) hv.le



theorem kappa_le_of_weights {n : ℕ} (a : Fin (n+1) → ℂ) (w : Fin (n+1) → ℝ)
    (hw : BalancedWeights a (complexCentroid a) w) (hv : 0 < rootLawVariance a w)
    (K : ℝ) (hcost : rootLawSquareCost a w ≤ K*rootLawVariance a w) : kappa a ≤ K := by
  have hb : BddBelow (ratioValues a) := ⟨0,fun q hq => ratioValues_nonneg a hq⟩
  have hm : rootLawSquareCost a w/rootLawVariance a w ∈ ratioValues a := ⟨w,hw,hv,rfl⟩
  exact (csInf_le hb hm).trans ((div_le_iff₀ hv).2 hcost)













end
end DerivativeChainPrefixLaws


section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
universe v
namespace DerivativeChainPrefixLaws
noncomputable section





theorem kappa_le_of_history_law {n : ℕ} {a : Fin (n+1) → ℂ} {u : ℂ}
    {κ : Type v} [Fintype κ] (L : FiniteBalancedHistoryLaw a u κ)
    (hV : 0 < L.endpointVariance) (K : ℝ)
    (hcost : L.meanSquareCost ≤ K*L.endpointVariance) : kappa a ≤ K := by
  obtain ⟨W,hw,hvar,hC⟩ := history_law_endpoint_weights L
  apply kappa_le_of_weights a W hw (by rwa [hvar]) K
  rw [hvar]
  exact hC.trans hcost



end
end DerivativeChainPrefixLaws


end


set_option autoImplicit false
open DerivativeChainPrivate DerivativeChainFiniteHistory DerivativeChainPrefixLaws
open DerivativeChainPhaseLock

theorem solution (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hxy : x^2+y^2=1) : _root_.DerivativeChainPrefixLaws.kappa (_root_.DerivativeChainPhaseLock.rectangleRoots x y) ≤ 25/16 := by
  obtain ⟨_,_,_,L,_,_,_,_,hv,hbudget⟩ := _root_.DerivativeChainPhaseLock.rectangle_balanced_packet x y hy hyx hxy
  exact _root_.DerivativeChainPrefixLaws.kappa_le_of_history_law L (by rw [hv]; norm_num) (25/16) hbudget
