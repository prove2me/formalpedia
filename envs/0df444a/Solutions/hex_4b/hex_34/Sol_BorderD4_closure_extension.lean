-- Prove2me | solution 1 for BorderD4.closure_extension
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:36:24.361974+00:00
-- url     : https://prove2.me/submissions/249d1bf1-69a4-4859-bf7e-f3a53952de47

import Mathlib
import Definitions.hex_8b.hex_6c.Def_BorderD4_SPSP
import Definitions.hex_d8.hex_5d.Def_BorderD4_BorderComputes
import Definitions.hex_de.hex_e0.Def_BorderD4_laurentMap
set_option autoImplicit false

open MvPolynomial
open scoped PowerSeries

open BorderD4

namespace P2M_4b34362b

theorem spsp_eval_map {R R' σ : Type*} [CommRing R] [CommRing R'] {k δ : ℕ} (φ : R →+* R')
    (C : SPSP R σ k δ) : (C.map φ).eval = MvPolynomial.map φ C.eval := by
  simp only [SPSP.eval, SPSP.gate, SPSP.bottomPoly, SPSP.map, map_sum, map_mul, map_prod,
    map_pow, MvPolynomial.map_C, MvPolynomial.map_monomial, map_one]
  rfl

theorem size_map {R R' σ : Type*} [CommRing R] [CommRing R'] {k δ : ℕ} (φ : R →+* R')
    (hφ : Function.Injective φ) (C : SPSP R σ k δ) : (C.map φ).size = C.size := by
  classical
  simp only [SPSP.size, SPSP.map, ne_eq, map_eq_zero_iff φ hφ]
  congr

theorem laurentMap_algebraMap_ps {F E : Type*} [Field F] [Field E] (φ : F →+* E) (p : F⟦X⟧) :
    laurentMap φ (algebraMap F⟦X⟧ (LaurentSeries F) p)
      = algebraMap E⟦X⟧ (LaurentSeries E) (PowerSeries.map φ p) := by
  unfold laurentMap
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem algebraMap_eq_ps {F : Type*} [Field F] (a : F) :
    algebraMap F (LaurentSeries F) a = algebraMap F⟦X⟧ (LaurentSeries F) (PowerSeries.C a) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]

theorem laurentMap_algebraMap {F E : Type*} [Field F] [Field E] (φ : F →+* E) (a : F) :
    laurentMap φ (algebraMap F (LaurentSeries F) a) = algebraMap E (LaurentSeries E) (φ a) := by
  rw [algebraMap_eq_ps, algebraMap_eq_ps, laurentMap_algebraMap_ps, PowerSeries.map_C]

theorem laurentMap_epsK {F E : Type*} [Field F] [Field E] (φ : F →+* E) :
    laurentMap φ (epsK F) = epsK E := by
  unfold epsK
  rw [laurentMap_algebraMap_ps, PowerSeries.map_X]

theorem borderComputes_map {F E σ : Type*} [Field F] [Field E] {k δ : ℕ} (φ : F →+* E)
    (C : SPSP (LaurentSeries F) σ k δ) (f : MvPolynomial σ F) (h : BorderComputes C f) :
    BorderComputes (C.map (laurentMap φ)) (MvPolynomial.map φ f) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨MvPolynomial.map (PowerSeries.map φ) S, ?_⟩
  have e1 : (laurentMap φ).comp (algebraMap F (LaurentSeries F))
      = (algebraMap E (LaurentSeries E)).comp φ := by
    exact RingHom.ext fun a => laurentMap_algebraMap φ a
  have e2 : (laurentMap φ).comp (algebraMap F⟦X⟧ (LaurentSeries F))
      = (algebraMap E⟦X⟧ (LaurentSeries E)).comp (PowerSeries.map φ) := by
    exact RingHom.ext fun p => laurentMap_algebraMap_ps φ p
  rw [spsp_eval_map, hS, map_add, map_mul, MvPolynomial.map_C, laurentMap_epsK, MvPolynomial.map_map,
    MvPolynomial.map_map, MvPolynomial.map_map, MvPolynomial.map_map, e1, e2]

end P2M_4b34362b

open P2M_4b34362b in
theorem solution {F E σ : Type*} [Field F] [Field E] [Algebra F E] [IsAlgClosure F E]
    [Fintype σ] [Nonempty σ] {k δ : ℕ} (_hk : 1 ≤ k) (_hδ : 1 ≤ δ) :
    (∀ C : SPSP F σ k δ,
      (C.map (algebraMap F E)).eval = map (algebraMap F E) C.eval ∧
        (C.map (algebraMap F E)).size = C.size) ∧
    (∀ (C : SPSP (LaurentSeries F) σ k δ) (f : MvPolynomial σ F), BorderComputes C f →
      BorderComputes (C.map (laurentMap (algebraMap F E))) (map (algebraMap F E) f) ∧
        (C.map (laurentMap (algebraMap F E))).size = C.size) ∧
    (∀ (f : MvPolynomial σ F) (s : ℕ),
      (∀ C' : SPSP E σ k δ, C'.eval = map (algebraMap F E) f → s ≤ C'.size) →
        ∀ C : SPSP F σ k δ, C.eval = f → s ≤ C.size) ∧
    (∀ (f : MvPolynomial σ F) (s : ℕ),
      (∀ C' : SPSP (LaurentSeries E) σ k δ, BorderComputes C' (map (algebraMap F E) f) → s ≤ C'.size) →
        ∀ C : SPSP (LaurentSeries F) σ k δ, BorderComputes C f → s ≤ C.size) := by
  have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  have hinjL : Function.Injective (laurentMap (algebraMap F E)) :=
    (laurentMap (algebraMap F E)).injective
  refine ⟨fun C => ⟨spsp_eval_map _ C, size_map _ hinj C⟩,
    fun C f hC => ⟨borderComputes_map _ C f hC, size_map _ hinjL C⟩, ?_, ?_⟩
  · intro f s hs C hC
    have := hs (C.map (algebraMap F E)) (by rw [spsp_eval_map, hC])
    rwa [size_map _ hinj C] at this
  · intro f s hs C hC
    have := hs (C.map (laurentMap (algebraMap F E))) (borderComputes_map _ C f hC)
    rwa [size_map _ hinjL C] at this
