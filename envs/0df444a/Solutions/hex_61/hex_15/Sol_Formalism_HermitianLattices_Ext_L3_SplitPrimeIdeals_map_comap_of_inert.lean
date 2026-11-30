-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.SplitPrimeIdeals.map_comap_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T00:02:24.895064+00:00
-- url     : https://prove2.me/submissions/23388379-9ed9-4942-9604-87e0712a0d32

import Definitions.hex_9a.hex_14.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NotIsPrimeMapOfSplit
import Definitions.hex_04.hex_e4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSubMemOfInert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.SplitPrimeIdeals
variable {A B : Type*} [CommRing A] [CommRing B] {ι : A →+* B} {σ : B →+* B}
namespace Formalism.HermitianLattices.Ext.L3.SplitPrimeIdeals
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hfix : ∀ x, σ x = x ↔ x ∈ Set.range ι)
    {P : Ideal B} (hP : P.IsMaximal) (hc : P.comap σ = P) {θ : B} (hθ : θ - σ θ ∉ P) :
    (P.comap ι).map ι = P := by
  have hσP : ∀ p ∈ P, σ p ∈ P := fun p hp => Ideal.mem_comap.1 (hc.symm ▸ hp)

  have hmem : ∀ z, σ z = z → z ∈ P → z ∈ (P.comap ι).map ι := by
    intro z hz hzP
    obtain ⟨a, rfl⟩ := (hfix z).1 hz
    exact Ideal.mem_map_of_mem ι (Ideal.mem_comap.2 hzP)
  refine le_antisymm Ideal.map_comap_le fun y hy => ?_
  have hσδ : σ (θ - σ θ) = -(θ - σ θ) := by
    rw [map_sub, hσ]
    ring
  have hDP : (θ - σ θ) * (θ - σ θ) ∉ P := fun h => hθ ((hP.isPrime.mem_or_mem h).elim id id)
  obtain ⟨u, i, hi, hui⟩ := hP.exists_inv hDP
  have h2 : σ u * ((θ - σ θ) * (θ - σ θ)) + σ i = 1 := by
    have := congrArg σ hui
    rwa [map_add, map_mul, map_mul, hσδ, map_one, neg_mul_neg] at this
  set v := u * σ u * ((θ - σ θ) * (θ - σ θ)) with hv
  set j := 1 - v * ((θ - σ θ) * (θ - σ θ)) with hj
  have hjfix : σ j = j := by
    rw [hj, hv]
    simp only [map_sub, map_mul, map_one, hσ]
    ring
  have hjP : j ∈ P := by
    have e : j = i + σ i - i * σ i := by
      rw [hj, hv]
      linear_combination (-σ u * ((θ - σ θ) * (θ - σ θ))) * hui + (-(1 - i)) * h2
    rw [e]
    exact P.sub_mem (P.add_mem hi (hσP i hi)) (P.mul_mem_left _ (hσP i hi))
  have hT : ∀ w ∈ P, w + σ w ∈ (P.comap ι).map ι := fun w hw =>
    hmem _ (by rw [map_add, hσ, add_comm]) (P.add_mem hw (hσP w hw))
  have e : y = y * j + ((y * θ + σ (y * θ)) - σ θ * (y + σ y)) * (v * (θ - σ θ)) := by
    rw [hj, map_mul]
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hmem j hjfix hjP))
    (Ideal.mul_mem_right _ _ (Ideal.sub_mem _ (hT _ (P.mul_mem_right _ hy))
      (Ideal.mul_mem_left _ _ (hT y hy))))
end Formalism.HermitianLattices.Ext.L3.SplitPrimeIdeals
