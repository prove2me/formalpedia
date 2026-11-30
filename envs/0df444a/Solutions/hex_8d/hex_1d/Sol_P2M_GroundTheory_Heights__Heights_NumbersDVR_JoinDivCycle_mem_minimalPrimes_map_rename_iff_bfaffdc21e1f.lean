-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_mem_minimalPrimes_map_rename_iff_bfaffdc21e1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:49:36.697209+00:00
-- url     : https://prove2.me/submissions/4394b9cf-67bf-40da-8e80-c4e69b51c3cc

import Mathlib
import Definitions.hex_22.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsJoinDivCycle
import Definitions.hex_58.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPolynomialLocalizedLength
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Definitions.hex_7b.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PJoinDivCycle
import Theorems.hex_d7.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_comap_map_rename_0a31300effaa
import Theorems.hex_36.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_isPrime_map_rename_f7705f7889ce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (ptIdx liftVar)
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.JoinDivCycle
variable {R : Type} [CommRing R] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
local notation "ψ" => joinPolyEquiv (R := R) (ι := ι)
local notation "ε" => rename (R := R) (liftVar (ι := ι) ptIdx)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.JoinDivCycle
theorem _root_.solution (J : Ideal (MRing ι R))
    (W : Ideal (MvPolynomial (Σ k : K ⊕ Unit, Sum.elim ι ptIdx k) R)) :
    W ∈ (J.map ε).minimalPrimes ↔ ∃ Q ∈ J.minimalPrimes, Q.map ε = W := by
  constructor
  · intro hW
    have : W.IsPrime := hW.1.1
    obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le (Ideal.map_le_iff_le_comap.mp hW.1.2)
    have : Q.IsPrime := hQ.1.1
    have hle : Q.map ε ≤ W := Ideal.map_le_iff_le_comap.mpr hQle
    exact ⟨Q, hQ, le_antisymm hle (hW.2 ⟨isPrime_map_rename Q, Ideal.map_mono hQ.1.2⟩ hle)⟩
  · rintro ⟨Q, hQ, rfl⟩
    have : Q.IsPrime := hQ.1.1
    refine ⟨⟨isPrime_map_rename Q, Ideal.map_mono hQ.1.2⟩, fun W hW hWle => ?_⟩
    have : W.IsPrime := hW.1
    have h1 : W.comap ε ≤ Q := (Ideal.comap_mono hWle).trans (comap_map_rename Q).le
    exact Ideal.map_le_iff_le_comap.mpr (hQ.2 ⟨inferInstance, Ideal.map_le_iff_le_comap.mp hW.2⟩ h1)
end GroundTheory.Heights₂.Heights.NumbersDVR.JoinDivCycle
