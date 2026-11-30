-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_M_isProjPrime_map_62dc1b4e3f2e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:14.71907+00:00
-- url     : https://prove2.me/submissions/439eb98f-adf5-40d8-8f0d-a0efd931d7ab

import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
import Theorems.hex_c1.hex_df.Thm_P2M_ChowFormHeightComparison__CF_M_comap_map_dd27e24cf9ae
import Theorems.hex_c5.hex_d4.Thm_P2M_ChowFormHeightComparison__CF_M_isPrime_map_b0460a2b0cb2
import Theorems.hex_f1.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_isRelevant_comap_map_iff_ce9d308ab38f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
open GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.M
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "φ" => (MvPolynomial.map (algebraMap (𝓞 K) K) : MvPolynomial (Fin m) (𝓞 K) →+* MvPolynomial (Fin m) K)
local notation "CC" => (C : 𝓞 K →+* MvPolynomial (Fin m) (𝓞 K))
namespace ChowFormHeightComparison₂.CF.M
theorem _root_.solution {W : Ideal (MvPolynomial (Fin m) (𝓞 K))} (hW : IsProjPrime W) (h : W.comap CC = ⊥) :
    IsProjPrime (W.map φ) := by
  refine ⟨isPrime_map hW.isPrime h, ?_, (isRelevant_comap_map_iff _ _).1 ((comap_map hW.isPrime h).symm ▸ hW.isRelevant)⟩
  intro f hf d
  refine Submodule.span_induction (p := fun f _ => ∀ d, homogeneousComponent d f ∈ W.map φ) ?_ (by simp)
    (fun a b _ _ ha hb d => by rw [map_add]; exact Ideal.add_mem _ (ha d) (hb d)) ?_ hf d
  · rintro _ ⟨g, hg, rfl⟩ d
    have e : homogeneousComponent d (φ g) = φ (homogeneousComponent d g) := by
      ext n
      rw [coeff_homogeneousComponent, coeff_map, coeff_map, coeff_homogeneousComponent]
      split_ifs <;> simp
    rw [e]
    exact Ideal.mem_map_of_mem _ (hW.isHomog g hg d)
  · intro a b _ hb d
    rw [smul_eq_mul, ← b.sum_homogeneousComponent, ← a.sum_homogeneousComponent, Finset.sum_mul_sum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i a).mul
      (homogeneousComponent_isHomogeneous j b))]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hb j)
    · exact Ideal.zero_mem _
end ChowFormHeightComparison₂.CF.M
