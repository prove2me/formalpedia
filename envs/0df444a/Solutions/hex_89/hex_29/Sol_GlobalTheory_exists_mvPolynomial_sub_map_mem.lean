-- Prove2me | solution 1 for GlobalTheory.exists_mvPolynomial_sub_map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T04:17:46.722742+00:00
-- url     : https://prove2.me/submissions/9f700ac8-bd02-4fd2-851b-b3c081f96253

import Mathlib
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_c6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_OpIsDVR
import Definitions.hex_bc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsMvPolynomialSubMapMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.T0
open scoped TensorProduct
open GlobalTheory
open IsLocalRing
namespace GlobalTheory
theorem _root_.solution {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (I : Ideal S) (h : ∀ x : S, ∃ a : R, x - φ a ∈ I) (p : MvPolynomial σ S) :
    ∃ q : MvPolynomial σ R,
      p - MvPolynomial.map φ q ∈ Ideal.map (MvPolynomial.C : S →+* MvPolynomial σ S) I := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨a, ha⟩ := h x
    refine ⟨MvPolynomial.C a, ?_⟩
    rw [MvPolynomial.map_C, ← map_sub]
    exact Ideal.mem_map_of_mem _ ha
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    have := Ideal.add_mem _ ha hb
    convert this using 1
    rw [map_add]; ring
  | mul_X p n hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨a * MvPolynomial.X n, ?_⟩
    have := Ideal.mul_mem_right (MvPolynomial.X n) _ ha
    convert this using 1
    rw [map_mul, MvPolynomial.map_X]; ring
end GlobalTheory
