-- Prove2me | solution 1 for APSCounting893.Main.finite_type_field_base_change_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T19:00:01.007272+00:00
-- url     : https://prove2.me/submissions/df726539-310d-464d-9c3c-c10e356ffc90

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

-- Integral-dimension helpers adapted from Prove2Me submission fb0d0add-1707-549d-bae9-43fc73bcf273 (Apache 2.0).
private lemma exists_ltSeries_comap_eq_last {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S))
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ L : LTSeries (PrimeSpectrum S), L.length = l.length ∧
      PrimeSpectrum.comap (algebraMap R S) L.last = l.last := by
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  induction l using RelSeries.inductionOn' with
  | singleton x =>
    obtain ⟨q, hq⟩ := Algebra.IsIntegral.comap_surjective R S x
    exact ⟨RelSeries.singleton _ q, rfl, hq⟩
  | snoc l x hx ih =>
    obtain ⟨L, hlen, hlast⟩ := ih
    have hle : L.last.asIdeal.comap (algebraMap R S) ≤ x.asIdeal := by
      have h1 : PrimeSpectrum.comap (algebraMap R S) L.last ≤ x := hlast ▸ le_of_lt hx
      exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr h1
    obtain ⟨Q, hQge, hQprime, hQcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal L.last.asIdeal hle
    have hlx : l.last < x := hx
    have hQlt : L.last < (⟨Q, hQprime⟩ : PrimeSpectrum S) := by
      refine lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hQge) ?_
      intro h
      refine absurd ?_ (ne_of_lt hlx)
      calc l.last = PrimeSpectrum.comap (algebraMap R S) L.last := hlast.symm
        _ = PrimeSpectrum.comap (algebraMap R S) ⟨Q, hQprime⟩ := by rw [h]
        _ = x := PrimeSpectrum.ext hQcomap
    refine ⟨L.snoc ⟨Q, hQprime⟩ hQlt, by simp [hlen], ?_⟩
    simp only [RelSeries.last_snoc]
    exact PrimeSpectrum.ext hQcomap

theorem integral_dimension_eq {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  refine le_antisymm ?_ ?_
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    refine iSup_le fun l => ?_
    obtain ⟨L, hlen, -⟩ := exists_ltSeries_comap_eq_last hinj l
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L
  · change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum R)
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro q1 q2 hlt
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    obtain ⟨y, hy2, hy1⟩ := SetLike.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
      (Algebra.IsIntegral.isIntegral y)


lemma curve_normalization_parameter (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (hdim : ringKrullDim B = 1) (ψ : B →ₐ[ℂ] ℂ) :
    ∃ g : Polynomial ℂ →ₐ[ℂ] B, Function.Injective g ∧ g.Finite ∧ ψ (g Polynomial.X) = 0 := by
  classical
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ B
  have hs : s = 1 := by
    letI : Algebra (MvPolynomial (Fin s) ℂ) B := g.toRingHom.toAlgebra
    letI : Module.Finite (MvPolynomial (Fin s) ℂ) B := hfin
    have hd := integral_dimension_eq (R := MvPolynomial (Fin s) ℂ) (S := B) hinj
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin, hdim] at hd
    exact_mod_cast hd
  subst s
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let g₀ : Polynomial ℂ →ₐ[ℂ] B := g.comp e.symm.toAlgHom
  let c : ℂ := ψ (g₀ Polynomial.X)
  let shift := Polynomial.algEquivAevalXAddC (-c)
  let g₁ : Polynomial ℂ →ₐ[ℂ] B := g₀.comp shift.toAlgHom
  have hg₀ : g₀.Finite := hfin.comp (RingHom.Finite.of_surjective _ e.symm.surjective)
  have hg₁ : g₁.Finite := hg₀.comp (RingHom.Finite.of_surjective _ shift.surjective)
  refine ⟨g₁, (hinj.comp e.symm.injective).comp shift.injective, hg₁, ?_⟩
  change ψ (g₀ (shift Polynomial.X)) = 0
  have hconst (z : ℂ) : ψ (g₀ (Polynomial.C z)) = z := by
    change ψ (g₀ (algebraMap ℂ (Polynomial ℂ) z)) = z
    rw [g₀.commutes, ψ.commutes]
    rfl
  simp [shift, Polynomial.algEquivAevalXAddC, hconst, c]

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
lemma finite_type_field_base_change_dimension_proof (k E S : Type)
    [Field k] [Field E] [Algebra k E] [CommRing S] [Nontrivial S]
    [Algebra k S] [Algebra.FiniteType k S] :
    ringKrullDim (E ⊗[k] S)=ringKrullDim S := by
  classical
  obtain ⟨d,g,hg,hFinite⟩ := exists_finite_inj_algHom_of_fg k S
  let P := MvPolynomial (Fin d) k
  letI : Algebra P S := g.toRingHom.toAlgebra
  letI : Module.Finite P S := hFinite
  have hDimS : ringKrullDim S=d := by
    rw [←integral_dimension_eq (R:=P) hg,MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_eq_fintype_card,Fintype.card_fin]
  let H : (E ⊗[k] P) →ₐ[E] (E ⊗[k] S) := Algebra.TensorProduct.map (AlgHom.id E E) g
  have hH : Function.Injective H := by
    change Function.Injective (TensorProduct.AlgebraTensorModule.lTensor E E g.toLinearMap)
    exact Module.Flat.lTensor_preserves_injective_linearMap g.toLinearMap hg
  have hHF : H.Finite := by
    exact RingHom.Finite.tensorProductMap (f:=AlgHom.id k E) (RingHom.Finite.id E) hFinite
  letI : Algebra (E ⊗[k] P) (E ⊗[k] S) := H.toRingHom.toAlgebra
  letI : Module.Finite (E ⊗[k] P) (E ⊗[k] S) := hHF
  have hDim := integral_dimension_eq (R:=E ⊗[k] P) (S:=E ⊗[k] S) hH
  rw [←hDim,hDimS]
  let e := MvPolynomial.algebraTensorAlgEquiv (σ:=Fin d) k E
  rw [e.toRingEquiv.ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_eq_fintype_card,Fintype.card_fin]
end APSCounting893.Main
end Component_1

open APSCounting893.Main
open scoped TensorProduct
theorem solution (k E S : Type)
    [Field k] [Field E] [Algebra k E] [CommRing S] [Nontrivial S]
    [Algebra k S] [Algebra.FiniteType k S] :
    ringKrullDim (E ⊗[k] S)=ringKrullDim S := by
  exact finite_type_field_base_change_dimension_proof k E S
