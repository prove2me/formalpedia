-- Prove2me | solution 1 for GlobalTheory.FieldExtHeight.height_comap_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:28:34.603906+00:00
-- url     : https://prove2.me/submissions/78ea025a-a749-4b39-b179-d14a130cbb4c

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightMaximalLePrimeAddDim
import Definitions.hex_08.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightEqOfMemMinimalPrimesMap
import Theorems.hex_02.hex_9a.Thm_GlobalTheory_FieldExtHeight_height_eq_of_mem_minimalPrimes_map
import Theorems.hex_e9.hex_a4.Thm_GlobalTheory_FieldExtHeight_height_map_mk_ker
import Theorems.hex_64.hex_9a.Thm_ReciprocityTheory_CA_height_add_height_map_quotient_le
import Theorems.hex_39.hex_6d.Thm_ReciprocityTheory_CA_height_eq_add_of_isCM_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldExtHeight
open ReciprocityTheory.CA TensorProduct
namespace GlobalTheory.FieldExtHeight
theorem _root_.solution {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S] [IsDomain A]
    (π : R →+* A) (ψ : S →+* B) (ι : A →+* B) (hπ : Function.Surjective π)
    (hψ : Function.Surjective ψ) (hcomm : ψ.comp (algebraMap R S) = ι.comp π)
    (hker : RingHom.ker ψ = (RingHom.ker π).map (algebraMap R S))
    (hCM : ∀ (𝔔 : Ideal S) [𝔔.IsPrime], IsCM (Localization.AtPrime 𝔔))
    (P Q : Ideal B) (f : B) (hP : P ∈ minimalPrimes B)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) : (Q.comap ι).height ≤ 1 := by
  haveI hpp : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
  haveI : P.IsPrime := hP.1.1
  haveI : Q.IsPrime := hQ.1.1
  have hP' : P.comap ψ ∈ ((RingHom.ker π).map (algebraMap R S)).minimalPrimes := by
    rw [← hker, RingHom.ker_eq_comap_bot]
    exact Ideal.minimalPrimes_comap_of_surjective hψ hP
  obtain ⟨g, rfl⟩ := hψ f
  have hQ' : Q.comap ψ ∈ (P.comap ψ ⊔ Ideal.span {g}).minimalPrimes := by
    have h1 := Ideal.minimalPrimes_comap_of_surjective hψ hQ
    have h2 : (P ⊔ Ideal.span {ψ g}).comap ψ = P.comap ψ ⊔ Ideal.span {g} := by
      have h3 : P ⊔ Ideal.span {ψ g} = (P.comap ψ ⊔ Ideal.span {g}).map ψ := by
        rw [Ideal.map_sup, Ideal.map_comap_of_surjective _ hψ, Ideal.map_span,
          Set.image_singleton]
      rw [h3, Ideal.comap_map_of_surjective _ hψ]
      exact sup_eq_left.mpr (le_sup_of_le_left (Ideal.comap_mono bot_le))
    rwa [h2] at h1
  have e1 := height_eq_of_mem_minimalPrimes_map _ _ hP'
  have e2 := Ideal.map_height_le_one_of_mem_minimalPrimes hQ'
  have hle : P.comap ψ ≤ Q.comap ψ := le_sup_left.trans hQ'.1.2
  have e3 := height_eq_add_of_isCM_localization (Q.comap ψ) (P.comap ψ) (hCM _) hle
  have hq : (Q.comap ψ).comap (algebraMap R S) = (Q.comap ι).comap π := by
    rw [Ideal.comap_comap, Ideal.comap_comap, hcomm]
  haveI : (Q.comap ψ).LiesOver ((Q.comap ι).comap π) := ⟨hq.symm⟩
  have e4 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown ((Q.comap ι).comap π)
    (Q.comap ψ)
  have e5 := height_add_height_map_quotient_le (RingHom.ker π) ((Q.comap ι).comap π)
    (Ideal.comap_mono bot_le)
  rw [height_map_mk_ker π hπ] at e5
  have hfin : (RingHom.ker π).height ≠ ⊤ := Ideal.height_ne_top hpp.ne_top
  have key : (RingHom.ker π).height + (Q.comap ι).height ≤ (RingHom.ker π).height + 1 := by
    calc _ ≤ ((Q.comap ι).comap π).height := e5
      _ ≤ (Q.comap ψ).height := by rw [e4]; exact le_self_add
      _ ≤ _ := by rw [e3, e1]; exact add_le_add le_rfl e2
  exact (ENat.add_le_add_iff_left hfin).mp key
end GlobalTheory.FieldExtHeight
